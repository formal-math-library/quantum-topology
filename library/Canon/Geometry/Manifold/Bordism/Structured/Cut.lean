import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.Manifold.ClosedCriticalValues
import Canon.Lemmas.Manifold.FamilyTangent
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.Category.PartOrd
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Cuts and cut grids of families of structured manifolds

A cut of a family `p : M → U` divides the manifold `ℜ(M)` by the sign of a height function whose
fiberwise-regular values form an open set around `{0} × U`. A cut grid has a monotone tuple of
cuts in each of the `d` directions, and cuts in different directions are transversal. Both pull
back along morphisms of families, and grids are reindexed along maps of multisimplices.

Existence of maps with an open set of fiberwise-regular values is all that matters: a map with `0`
as a regular value on each fibre can be divided by a positive function so that the sets become
open, without moving the signs (`FEmb.exists_isHeightFunction`,
`FEmb.exists_isJointHeightFunction`). So pullbacks of cuts are cuts.

## Main definitions

* `Manifold.StructuredSite.FEmb.Cut` and `Manifold.StructuredSite.FEmb.cuts`
* `Manifold.StructuredSite.FEmb.CutGrid` and `Manifold.StructuredSite.FEmb.cutGrids`
* `Manifold.StructuredSite.FEmb.CutGrid.IsCompact`,
  `Manifold.StructuredSite.FEmb.CutGrid.IsGlobular`
-/

open CategoryTheory Opposite Set Topology Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

open SmallSmoothManifoldCat.Sanity StructuredManifoldSite.Sanity

namespace StructuredSite

namespace FEmb

variable {S : StructuredSite} {d : ℕ} (X : S.FEmb d)

/-- The manifold underlying the total space of a family. -/
abbrev Tot : Type :=
  S.reduction.obj X.total

/-- The manifold underlying the base of a family. -/
abbrev Bas : Type :=
  S.reduction.obj X.base

/-- The smooth map underlying the projection of a family. -/
abbrev redProj : X.Tot → X.Bas :=
  S.reduction.map X.proj

/-- The pair `(t, u)` is a fiberwise-regular value of `(h, p)`: `t` is a regular value of the
restriction of `h` to the fibre of `p` over `u`, the tangent space of the fibre at a point being
the kernel of the derivative of `p`. -/
def IsFiberwiseRegularValueAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : X.Tot → E) (t : E) (u : X.Bas) : Prop :=
  ∀ x, X.redProj x = u → h x = t → ∀ w : E,
    ∃ v : TangentSpace (𝓡 (S.reduction.obj X.total).dim) x,
      mfderiv (𝓡 (S.reduction.obj X.total).dim) (𝓡 (S.reduction.obj X.base).dim) X.redProj x v = 0 ∧
        mfderiv (𝓡 (S.reduction.obj X.total).dim) 𝓘(ℝ, E) h x v = w

/-- A height function: a smooth real function whose fiberwise-regular values form an open subset
of `ℝ × U` containing `{0} × U`. -/
def IsHeightFunction (h : X.Tot → ℝ) : Prop :=
  ContMDiff (𝓡 (S.reduction.obj X.total).dim) 𝓘(ℝ, ℝ) ∞ h ∧
    IsOpen {q : ℝ × X.Bas | X.IsFiberwiseRegularValueAt h q.1 q.2} ∧
    ∀ u, X.IsFiberwiseRegularValueAt h 0 u

/-- A transversality map: a smooth map to `ℝ^ι` such that `(0, u)` is a fiberwise-regular value
for every `u`, the values regular on all fibres are open in `ℝ^ι`, and the fiberwise-regular
values are open in `ℝ^ι × U`. -/
def IsJointHeightFunction {ι : Type} [Fintype ι] (h : X.Tot → (ι → ℝ)) : Prop :=
  ContMDiff (𝓡 (S.reduction.obj X.total).dim) 𝓘(ℝ, ι → ℝ) ∞ h ∧
    IsOpen {t | ∀ u, X.IsFiberwiseRegularValueAt h t u} ∧
    IsOpen {q : (ι → ℝ) × X.Bas | X.IsFiberwiseRegularValueAt h q.1 q.2} ∧
    ∀ u, X.IsFiberwiseRegularValueAt h 0 u

/-- At a point, regularity along the fibre is surjectivity of the derivative of `(p, h)`. -/
theorem vertical_iff_surjective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : X.Tot → E) (x : X.Tot) :
    (∀ w : E, ∃ v : TangentSpace (𝓡 (S.reduction.obj X.total).dim) x,
        mfderiv (𝓡 (S.reduction.obj X.total).dim) (𝓡 (S.reduction.obj X.base).dim) X.redProj x v
            = 0 ∧
          mfderiv (𝓡 (S.reduction.obj X.total).dim) 𝓘(ℝ, E) h x v = w) ↔
      Function.Surjective fun v =>
        (ClosedCriticalValues.DP (S.reduction.obj X.total).dim (S.reduction.obj X.base).dim
            X.redProj x v,
          ClosedCriticalValues.D (S.reduction.obj X.total).dim h x v) := by
  constructor
  · intro hx b
    obtain ⟨v₀, hv₀⟩ := X.surjective_mfderiv_proj x b.1
    obtain ⟨v, hv, hv'⟩ := hx (b.2 - ClosedCriticalValues.D (S.reduction.obj X.total).dim h x v₀)
    refine ⟨v₀ + v, Prod.ext ?_ ?_⟩
    · exact ((mfderiv (𝓡 _) (𝓡 _) X.redProj x).map_add v₀ v).trans
        ((congrArg₂ (· + ·) hv₀ hv).trans (add_zero _))
    · exact ((mfderiv (𝓡 _) 𝓘(ℝ, E) h x).map_add v₀ v).trans
        ((congrArg₂ (· + ·) rfl hv').trans (add_sub_cancel _ _))
  · intro hx w
    obtain ⟨v, hv⟩ := hx (0, w)
    exact ⟨v, (Prod.ext_iff.1 hv).1, (Prod.ext_iff.1 hv).2⟩

/-- The critical points of the pair of the projection and a map. -/
def critical {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : X.Tot → E) : Set X.Tot :=
  {x | ¬ Function.Surjective fun v =>
    (ClosedCriticalValues.DP (S.reduction.obj X.total).dim (S.reduction.obj X.base).dim
        X.redProj x v,
      ClosedCriticalValues.D (S.reduction.obj X.total).dim h x v)}

/-- The pairs that are not fiberwise-regular values are the values at the critical points. -/
theorem setOf_isFiberwiseRegularValueAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : X.Tot → E) :
    {q : E × X.Bas | X.IsFiberwiseRegularValueAt h q.1 q.2} =
      ((fun x => (h x, X.redProj x)) '' X.critical h)ᶜ := by
  ext ⟨t, u⟩
  constructor
  · rintro hreg ⟨x, hx, hxq⟩
    exact hx ((X.vertical_iff_surjective h x).1
      (hreg x (Prod.ext_iff.1 hxq).2 (Prod.ext_iff.1 hxq).1))
  · intro hq x hu ht
    exact (X.vertical_iff_surjective h x).2 (by_contra fun hx => hq ⟨x, hx, Prod.ext ht hu⟩)

/-- The values that are regular on all fibres are those not attained at critical points. -/
theorem setOf_forall_isFiberwiseRegularValueAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : X.Tot → E) :
    {t | ∀ u, X.IsFiberwiseRegularValueAt h t u} = (h '' X.critical h)ᶜ := by
  ext t
  constructor
  · rintro ht ⟨x, hx, rfl⟩
    exact hx ((X.vertical_iff_surjective h x).1 (ht _ x rfl rfl))
  · intro ht u x _ hxt
    exact (X.vertical_iff_surjective h x).2 (by_contra fun hx => ht ⟨x, hx, hxt⟩)

/-- A smooth function with `0` as a regular value on every fibre has the signs of some height
function. -/
theorem exists_isHeightFunction {h : X.Tot → ℝ}
    (hs : ContMDiff (𝓡 (S.reduction.obj X.total).dim) 𝓘(ℝ, ℝ) ∞ h)
    (h0 : ∀ u, X.IsFiberwiseRegularValueAt h 0 u) :
    ∃ h', X.IsHeightFunction h' ∧
      h' ⁻¹' Iio 0 = h ⁻¹' Iio 0 ∧ h' ⁻¹' {0} = h ⁻¹' {0} ∧ h' ⁻¹' Ioi 0 = h ⁻¹' Ioi 0 := by
  obtain ⟨w, hw, hwpos, ⟨hne, -, hclosed⟩, -⟩ :=
    ClosedCriticalValues.exists_pos_isClosed_criticalValues (p := X.redProj)
      (S.reduction.map X.proj).contMDiff hs
      (fun x hx => (X.vertical_iff_surjective h x).1 (h0 _ x rfl hx))
      (κ := Empty) (f := fun a => a.elim) (fun a => a.elim) (fun a => a.elim)
  refine ⟨fun x => (w x)⁻¹ • h x, ⟨(hw.inv₀ fun y => (hwpos y).ne').smul hs, ?_,
    fun u x _ hx => ?_⟩, ?_, ?_, ?_⟩
  · rw [setOf_isFiberwiseRegularValueAt]
    exact hclosed.isOpen_compl
  · exact (X.vertical_iff_surjective _ x).2 (by_contra fun hc => hne x hc hx)
  all_goals ext x; simp [smul_eq_mul, inv_mul_lt_iff₀ (hwpos x), lt_inv_mul_iff₀ (hwpos x),
    (hwpos x).ne']

/-- A smooth map with `0` as a regular value of it and of its coordinates on every fibre has the
signs of a transversality map with height functions as coordinates. -/
theorem exists_isJointHeightFunction {ι : Type} [Fintype ι] {h : X.Tot → (ι → ℝ)}
    (hs : ContMDiff (𝓡 (S.reduction.obj X.total).dim) 𝓘(ℝ, ι → ℝ) ∞ h)
    (h0 : ∀ u, X.IsFiberwiseRegularValueAt h 0 u)
    (hi : ∀ i u, X.IsFiberwiseRegularValueAt (fun x => h x i) 0 u) :
    ∃ h' : X.Tot → (ι → ℝ), X.IsJointHeightFunction h' ∧ ∀ i,
      X.IsHeightFunction (fun x => h' x i) ∧
      (fun x => h' x i) ⁻¹' Iio 0 = (fun x => h x i) ⁻¹' Iio 0 ∧
      (fun x => h' x i) ⁻¹' {0} = (fun x => h x i) ⁻¹' {0} ∧
      (fun x => h' x i) ⁻¹' Ioi 0 = (fun x => h x i) ⁻¹' Ioi 0 := by
  have hsi : ∀ i, ContMDiff (𝓡 (S.reduction.obj X.total).dim) 𝓘(ℝ, ℝ) ∞ fun x => h x i :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contMDiff.comp hs
  obtain ⟨w, hw, hwpos, ⟨hne, hclosed, hclosed'⟩, hcoord⟩ :=
    ClosedCriticalValues.exists_pos_isClosed_criticalValues (p := X.redProj)
      (S.reduction.map X.proj).contMDiff hs
      (fun x hx => (X.vertical_iff_surjective h x).1 (h0 _ x rfl hx))
      (κ := ι) (f := fun i x => h x i) hsi
      (fun i x hx => (X.vertical_iff_surjective _ x).1 (hi i _ x rfl hx))
  have hinv : ContMDiff (𝓡 (S.reduction.obj X.total).dim) 𝓘(ℝ, ℝ) ∞ fun x => (w x)⁻¹ :=
    hw.inv₀ fun y => (hwpos y).ne'
  refine ⟨fun x => (w x)⁻¹ • h x, ⟨hinv.smul hs, ?_, ?_, fun u x _ hx => ?_⟩, fun i =>
    ⟨⟨hinv.smul (hsi i), ?_, fun u x _ hx => ?_⟩, ?_, ?_, ?_⟩⟩
  · rw [setOf_forall_isFiberwiseRegularValueAt]
    exact hclosed.isOpen_compl
  · rw [setOf_isFiberwiseRegularValueAt]
    exact hclosed'.isOpen_compl
  · exact (X.vertical_iff_surjective _ x).2 (by_contra fun hc => hne x hc hx)
  · rw [setOf_isFiberwiseRegularValueAt]
    exact (hcoord i).2.isOpen_compl
  · exact (X.vertical_iff_surjective _ x).2 (by_contra fun hc => (hcoord i).1 x hc hx)
  all_goals ext x; simp [smul_eq_mul, inv_mul_lt_iff₀ (hwpos x), lt_inv_mul_iff₀ (hwpos x),
    (hwpos x).ne']

/-- A cut of a family `p : M → U`: subsets `lt`, `eq`, `gt` of the manifold underlying `M` that
are the sets where some height function is negative, zero and positive. Cuts are ordered by
inclusion of `lt ∪ eq`.

See more: grady-pavlov-geometric-cobordism-hypothesis p.14

Convention: the fiberwise-regular values form an open subset of `ℝ × U` containing `{0} × U`; tangent vectors of a fibre are the tangent vectors of the total space killed by the derivative of the projection. -/
@[ext]
structure Cut where
  /-- The part below. -/
  lt : Set X.Tot
  /-- The middle part. -/
  eq : Set X.Tot
  /-- The part above. -/
  gt : Set X.Tot
  exists_height : ∃ h : X.Tot → ℝ, X.IsHeightFunction h ∧
    h ⁻¹' Iio 0 = lt ∧ h ⁻¹' {0} = eq ∧ h ⁻¹' Ioi 0 = gt

variable {X}

/-- The closed lower side of a cut. -/
def Cut.leSet (C : X.Cut) : Set X.Tot :=
  C.lt ∪ C.eq

/-- The closed upper side of a cut. -/
def Cut.geSet (C : X.Cut) : Set X.Tot :=
  C.gt ∪ C.eq

/-- A height function takes nearby values of both signs at its zeros. -/
theorem IsHeightFunction.not_eventually_nonpos {h : X.Tot → ℝ} (hh : X.IsHeightFunction h)
    {x : X.Tot} (hx : h x = 0) : ¬ ∀ᶠ y in 𝓝 x, h y ≤ 0 := by
  intro hle
  obtain ⟨v, -, hv⟩ := hh.2.2 _ x rfl hx (1 : ℝ)
  have hd := (hh.1.mdifferentiableAt (x := x) smoothness_ne_zero).hasMFDerivAt.2
  rw [modelWithCornersSelf_coe, range_id] at hd
  have hx₀ : (extChartAt (𝓡 (S.reduction.obj X.total).dim) x).symm
      (extChartAt (𝓡 (S.reduction.obj X.total).dim) x x) = x := extChartAt_to_inv x
  have hmax : IsLocalMax
      (writtenInExtChartAt (𝓡 (S.reduction.obj X.total).dim) 𝓘(ℝ, ℝ) x h)
      (extChartAt (𝓡 (S.reduction.obj X.total).dim) x x) := by
    filter_upwards [(continuousAt_extChartAt_symm x).preimage_mem_nhds (hx₀.symm ▸ hle)] with y hy
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_apply,
      PartialEquiv.refl_coe, id_eq, hx₀, hx]
    exact hy
  have h0 := hmax.hasFDerivAt_eq_zero (hasFDerivWithinAt_univ.1 hd)
  rw [h0] at hv
  exact zero_ne_one (α := ℝ) hv

/-- The part above a cut is the complement of its closed lower side. -/
theorem Cut.gt_eq_compl_leSet (C : X.Cut) : C.gt = C.leSetᶜ := by
  obtain ⟨h, -, hl, he, hg⟩ := C.exists_height
  rw [Cut.leSet, ← hl, ← he, ← hg]
  ext x
  simp only [mem_preimage, mem_Ioi, mem_compl_iff, mem_union, mem_Iio, mem_singleton_iff]
  exact ⟨fun hx h' => h'.elim (fun h' => lt_asymm hx h') fun h' => hx.ne' h', fun hx =>
    lt_of_le_of_ne (not_lt.1 fun h' => hx (Or.inl h')) fun h' => hx (Or.inr h'.symm)⟩

/-- Of two cuts with comparable closed lower sides the parts below are comparable. -/
theorem Cut.lt_subset_lt {C C' : X.Cut} (hC : C.leSet ⊆ C'.leSet) : C.lt ⊆ C'.lt := by
  intro x hx
  rcases hC (Or.inl hx) with hx' | hx'
  · exact hx'
  exfalso
  obtain ⟨h, ⟨hs, -⟩, hl, -, -⟩ := C.exists_height
  obtain ⟨h', hh', hl', he', -⟩ := C'.exists_height
  rw [← he'] at hx'
  refine hh'.not_eventually_nonpos hx' (Filter.mem_of_superset
    ((isOpen_Iio.preimage hs.continuous).mem_nhds (hl ▸ hx : x ∈ h ⁻¹' Iio 0)) fun y hy => ?_)
  rcases hC (Or.inl (hl ▸ hy : y ∈ C.lt)) with hy' | hy'
  · rw [← hl'] at hy'
    exact le_of_lt (show h' y < 0 from hy')
  · rw [← he'] at hy'
    exact le_of_eq (show h' y = 0 from hy')

/-- A cut is determined by its closed lower side. -/
theorem Cut.eq_of_leSet {C C' : X.Cut} (h : C.leSet ⊆ C'.leSet) (h' : C'.leSet ⊆ C.leSet) :
    C = C' := by
  have hlt : C.lt = C'.lt := (Cut.lt_subset_lt h).antisymm (Cut.lt_subset_lt h')
  have heq : ∀ D : X.Cut, D.eq = D.leSet \ D.lt := fun D => by
    obtain ⟨f, -, hl, he, -⟩ := D.exists_height
    rw [Cut.leSet, ← hl, ← he]
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_union, mem_Iio]
    exact ⟨fun hx => ⟨Or.inr hx, hx.not_lt⟩, fun hx => hx.1.resolve_left hx.2⟩
  refine Cut.ext hlt ?_ ?_
  · rw [heq, heq, h.antisymm h', hlt]
  · rw [C.gt_eq_compl_leSet, C'.gt_eq_compl_leSet, h.antisymm h']

/-- Cuts are ordered by inclusion of their closed lower sides. -/
instance Cut.instPartialOrder : PartialOrder X.Cut where
  le C C' := C.leSet ⊆ C'.leSet
  le_refl _ := Subset.rfl
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm _ _ h h' := Cut.eq_of_leSet h h'

/-- The closed upper sides fall as the cuts rise. -/
theorem Cut.geSet_antitone {C C' : X.Cut} (h : C ≤ C') : C'.geSet ⊆ C.geSet := by
  intro x hx
  obtain ⟨a, -, hal, hae, hag⟩ := C.exists_height
  obtain ⟨b, -, hbl, hbe, hbg⟩ := C'.exists_height
  rcases lt_trichotomy (a x) 0 with h0 | h0 | h0
  · have hx' := Cut.lt_subset_lt h (hal ▸ h0 : x ∈ _)
    rw [← hbl] at hx'
    rcases hx with h1 | h1
    · rw [← hbg] at h1
      exact absurd h1 (lt_asymm (show b x < 0 from hx') ·)
    · rw [← hbe] at h1
      exact absurd h1 (show b x < 0 from hx').ne
  · exact Or.inr (hae ▸ h0 : x ∈ _)
  · exact Or.inl (hag ▸ h0 : x ∈ _)

variable {Y Z : S.FEmb d}

/-- The projection commutes with a morphism of families. -/
theorem redProj_map (φ : X ⟶ Y) (x : X.Tot) :
    Y.redProj (S.reduction.map φ.total x) = S.reduction.map φ.base (X.redProj x) := by
  change S.reduction.map Y.proj (S.reduction.map φ.total x) =
    S.reduction.map φ.base (S.reduction.map X.proj x)
  rw [← map_comp_apply, ← map_comp_apply, φ.isFiberwiseOpenEmbedding.1]

/-- Fiberwise-regular values pull back along morphisms of families. -/
theorem IsFiberwiseRegularValueAt.comp (φ : X ⟶ Y) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : Y.Tot → E}
    (hs : ContMDiff (𝓡 (S.reduction.obj Y.total).dim) 𝓘(ℝ, E) ∞ h) {t : E} {u : X.Bas}
    (ht : Y.IsFiberwiseRegularValueAt h t (S.reduction.map φ.base u)) :
    X.IsFiberwiseRegularValueAt (h ∘ S.reduction.map φ.total) t u := by
  intro x hxu hx w
  obtain ⟨v, hv0, hv⟩ := ht (S.reduction.map φ.total x) (by rw [redProj_map, hxu]) hx w
  obtain ⟨u', hu0, hu⟩ := exists_vertical_lift φ x v hv0
  refine ⟨u', hu0, ?_⟩
  rw [((hs.mdifferentiableAt smoothness_ne_zero).hasMFDerivAt.comp x
    (mdiff (S.reduction.map φ.total) x).hasMFDerivAt).mfderiv, ContinuousLinearMap.comp_apply]
  exact (congrArg _ hu).trans hv

/-- The preimages of the parts of a cut have a height function. -/
theorem Cut.exists_height_comap (φ : X ⟶ Y) (C : Y.Cut) :
    ∃ h : X.Tot → ℝ, X.IsHeightFunction h ∧
      h ⁻¹' Iio 0 = S.reduction.map φ.total ⁻¹' C.lt ∧
      h ⁻¹' {0} = S.reduction.map φ.total ⁻¹' C.eq ∧
      h ⁻¹' Ioi 0 = S.reduction.map φ.total ⁻¹' C.gt := by
  obtain ⟨h, hh, hl, he, hg⟩ := C.exists_height
  obtain ⟨h', hh', hl', he', hg'⟩ := X.exists_isHeightFunction
    (hh.1.comp (S.reduction.map φ.total).contMDiff)
    fun u => IsFiberwiseRegularValueAt.comp φ hh.1 (hh.2.2 _)
  exact ⟨h', hh', hl'.trans (congrArg (preimage _) hl), he'.trans (congrArg (preimage _) he),
    hg'.trans (congrArg (preimage _) hg)⟩

/-- Taking preimages respects the order of cuts. -/
theorem Cut.monotone_preimage (φ : X ⟶ Y) :
    Monotone fun C : Y.Cut => (⟨S.reduction.map φ.total ⁻¹' C.lt,
      S.reduction.map φ.total ⁻¹' C.eq, S.reduction.map φ.total ⁻¹' C.gt,
      C.exists_height_comap φ⟩ : X.Cut) :=
  fun _ _ hC _ hx => hC hx

/-- The pullback of cuts along a morphism of families takes preimages of the three parts. -/
def Cut.comap (φ : X ⟶ Y) : Y.Cut →o X.Cut where
  toFun C := ⟨S.reduction.map φ.total ⁻¹' C.lt, S.reduction.map φ.total ⁻¹' C.eq,
    S.reduction.map φ.total ⁻¹' C.gt, C.exists_height_comap φ⟩
  monotone' := Cut.monotone_preimage φ

/-- Pulling a cut back along an identity does nothing. -/
@[simp]
theorem Cut.comap_id (C : X.Cut) : Cut.comap (𝟙 X) C = C := by
  refine Cut.ext ?_ ?_ ?_ <;>
    exact congrArg (fun f : X.Tot → X.Tot => f ⁻¹' _) (funext fun x => map_id_apply x)

/-- Pulling back is contravariantly functorial. -/
theorem Cut.comap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) (C : Z.Cut) :
    Cut.comap (φ ≫ ψ) C = Cut.comap φ (Cut.comap ψ C) := by
  refine Cut.ext ?_ ?_ ?_ <;>
    exact congrArg (fun f : X.Tot → Z.Tot => f ⁻¹' _)
      (funext fun x => map_comp_apply φ.total ψ.total x)

variable (S d) in
/-- The functor of cuts on families: the ordered set of cuts of a family, a morphism taking
preimages.

See more: grady-pavlov-geometric-cobordism-hypothesis p.14 -/
def cuts : (S.FEmb d)ᵒᵖ ⥤ PartOrd where
  obj X := PartOrd.of X.unop.Cut
  map φ := PartOrd.ofHom (Cut.comap φ.unop)
  map_id _ := PartOrd.ext fun C => Cut.comap_id C
  map_comp φ ψ := PartOrd.ext fun C => Cut.comap_comp ψ.unop φ.unop C

variable (X) in
/-- A cut `m`-grid of a family: in each direction `i` a monotone tuple of cuts indexed by the
vertices of `mᵢ`, such that for every set `s` of directions and every choice of one vertex in
each of them some transversality map to `ℝ^s` has as coordinates height functions of the chosen
cuts.

See more: grady-pavlov-extended-field-theories-local p.25

Convention: for the transversality map the values regular on all fibres are open in `ℝ^s` and the fiberwise-regular pairs are open in `ℝ^s × U`, both containing the zero section; either condition alone gives the same grids (proved in the tests). -/
@[ext]
structure CutGrid (m : Multisimplex d) where
  /-- The tuple of cuts of each direction. -/
  tuple : ∀ i, Fin ((m i).len + 1) →o X.Cut
  transversal : ∀ (s : Finset (Fin d)) (j : ∀ i, Fin ((m i).len + 1)),
    ∃ h : X.Tot → (↥s → ℝ), X.IsJointHeightFunction h ∧ ∀ i : s,
      X.IsHeightFunction (fun x => h x i) ∧
      (fun x => h x i) ⁻¹' Iio 0 = (tuple i (j i)).lt ∧
      (fun x => h x i) ⁻¹' {0} = (tuple i (j i)).eq ∧
      (fun x => h x i) ⁻¹' Ioi 0 = (tuple i (j i)).gt

variable {m m' : Multisimplex d}

/-- The reindexing of a grid along a map of multisimplices: a face deletes a cut and a degeneracy
repeats one. -/
def CutGrid.reindex (f : m' ⟶ m) (C : X.CutGrid m) : X.CutGrid m' where
  tuple i := (C.tuple i).comp (f i).toOrderHom
  transversal s j := C.transversal s fun i => (f i).toOrderHom (j i)

/-- The preimages of the cuts of a grid are transversal. -/
theorem CutGrid.transversal_comap (φ : X ⟶ Y) (C : Y.CutGrid m) (s : Finset (Fin d))
    (j : ∀ i, Fin ((m i).len + 1)) :
    ∃ h : X.Tot → (↥s → ℝ), X.IsJointHeightFunction h ∧ ∀ i : s,
      X.IsHeightFunction (fun x => h x i) ∧
      (fun x => h x i) ⁻¹' Iio 0 = (Cut.comap φ (C.tuple i (j i))).lt ∧
      (fun x => h x i) ⁻¹' {0} = (Cut.comap φ (C.tuple i (j i))).eq ∧
      (fun x => h x i) ⁻¹' Ioi 0 = (Cut.comap φ (C.tuple i (j i))).gt := by
  obtain ⟨h, hh, hi⟩ := C.transversal s j
  obtain ⟨h', hh', hi'⟩ := X.exists_isJointHeightFunction
    (hh.1.comp (S.reduction.map φ.total).contMDiff)
    (fun u => IsFiberwiseRegularValueAt.comp φ hh.1 (hh.2.2.2 _))
    (fun i u => IsFiberwiseRegularValueAt.comp (h := fun y => h y i) φ (hi i).1.1
      ((hi i).1.2.2 _))
  refine ⟨h', hh', fun i => ⟨(hi' i).1, ?_, ?_, ?_⟩⟩
  · exact (hi' i).2.1.trans (congrArg (preimage _) (hi i).2.1)
  · exact (hi' i).2.2.1.trans (congrArg (preimage _) (hi i).2.2.1)
  · exact (hi' i).2.2.2.trans (congrArg (preimage _) (hi i).2.2.2)

/-- The pullback of a grid along a morphism of families, cut by cut. -/
def CutGrid.comap (φ : X ⟶ Y) (C : Y.CutGrid m) : X.CutGrid m where
  tuple i := (Cut.comap φ).comp (C.tuple i)
  transversal := C.transversal_comap φ

/-- Pulling a grid back along an identity does nothing. -/
@[simp]
theorem CutGrid.comap_id (C : X.CutGrid m) : CutGrid.comap (𝟙 X) C = C :=
  CutGrid.ext (funext fun _ => OrderHom.ext _ _ (funext fun _ => Cut.comap_id _))

/-- Pulling grids back is contravariantly functorial. -/
theorem CutGrid.comap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) (C : Z.CutGrid m) :
    CutGrid.comap (φ ≫ ψ) C = CutGrid.comap φ (CutGrid.comap ψ C) :=
  CutGrid.ext (funext fun _ => OrderHom.ext _ _ (funext fun _ => Cut.comap_comp φ ψ _))

variable (S d) in
/-- The functor of cut grids of families and multisimplices: a morphism of families takes
preimages and a map of multisimplices reindexes the tuples.

See more: grady-pavlov-extended-field-theories-local p.25 -/
def cutGrids : (Multisimplex d)ᵒᵖ × (S.FEmb d)ᵒᵖ ⥤ Type where
  obj p := p.2.unop.CutGrid p.1.unop
  map f := ↾fun C => (C.comap f.2.unop).reindex f.1.unop
  map_id p := ConcreteCategory.hom_ext _ _ fun C =>
    CutGrid.ext (funext fun i => OrderHom.ext _ _ (funext fun _ => Cut.comap_id _))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun C =>
    CutGrid.ext (funext fun i => OrderHom.ext _ _ (funext fun _ =>
      Cut.comap_comp g.2.unop f.2.unop _))

/-- The region `C_[j, j']` of a grid over all directions. -/
def CutGrid.region (C : X.CutGrid m) (j j' : ∀ i, Fin ((m i).len + 1)) : Set X.Tot :=
  ⋂ i, (C.tuple i (j i)).geSet ∩ (C.tuple i (j' i)).leSet

/-- The whole meshed region `C_[0, m]` of a grid. -/
def CutGrid.hull (C : X.CutGrid m) : Set X.Tot :=
  C.region (fun _ => 0) fun _ => Fin.last _

/-- A cut grid is compact when the projection restricted to each region `C_[j, j']`, taken over
all the directions, is a proper map.

See more: grady-pavlov-extended-field-theories-local p.25 -/
def CutGrid.IsCompact (C : X.CutGrid m) : Prop :=
  ∀ j j' : ∀ i, Fin ((m i).len + 1), (∀ i, j i ≤ j' i) →
    IsProperMap fun x : C.region j j' => X.redProj x

/-- A cut grid is globular when, for each direction `i` and each of its cuts `Cⁱ_j`, on an open
neighbourhood of the part of the middle of `Cⁱ_j` between the outer cuts of the other directions
all cuts of each later direction coincide with the first one.

See more: grady-pavlov-extended-field-theories-local p.26 -/
def CutGrid.IsGlobular (C : X.CutGrid m) : Prop :=
  ∀ i (j : Fin ((m i).len + 1)), ∃ N : Set X.Tot, IsOpen N ∧
    (C.tuple i j).eq ∩
      (⋂ k, ⋂ (_ : k ≠ i), (C.tuple k 0).geSet ∩ (C.tuple k (Fin.last _)).leSet) ⊆ N ∧
    ∀ k, i < k → ∀ l, (C.tuple k l).lt ∩ N = (C.tuple k 0).lt ∩ N ∧
      (C.tuple k l).eq ∩ N = (C.tuple k 0).eq ∩ N ∧ (C.tuple k l).gt ∩ N = (C.tuple k 0).gt ∩ N

/-- The regions grow when the lower index falls and the upper one rises. -/
theorem CutGrid.region_mono (C : X.CutGrid m) {j₁ j₂ j₁' j₂' : ∀ i, Fin ((m i).len + 1)}
    (h : ∀ i, j₁ i ≤ j₂ i) (h' : ∀ i, j₂' i ≤ j₁' i) : C.region j₂ j₂' ⊆ C.region j₁ j₁' :=
  iInter_mono fun i _ hx =>
    ⟨Cut.geSet_antitone ((C.tuple i).monotone (h i)) hx.1, (C.tuple i).monotone (h' i) hx.2⟩

/-- Reindexing preserves compactness. -/
theorem CutGrid.IsCompact.reindex (f : m' ⟶ m) {C : X.CutGrid m} (hC : C.IsCompact) :
    (C.reindex f).IsCompact :=
  fun _ _ hj => hC _ _ fun i => (f i).toOrderHom.monotone (hj i)

/-- Reindexing preserves globularity. -/
theorem CutGrid.IsGlobular.reindex (f : m' ⟶ m) {C : X.CutGrid m} (hC : C.IsGlobular) :
    (C.reindex f).IsGlobular := by
  intro i j
  obtain ⟨N, hNo, hsub, hagree⟩ := hC i ((f i).toOrderHom j)
  refine ⟨N, hNo, fun x hx => hsub ⟨hx.1, ?_⟩, fun k hik l => ?_⟩
  · simp only [mem_iInter]
    intro k hk
    have h2 := mem_iInter₂.1 hx.2 k hk
    exact ⟨Cut.geSet_antitone ((C.tuple k).monotone (Fin.zero_le _)) h2.1,
      (C.tuple k).monotone (Fin.le_last _) h2.2⟩
  · obtain ⟨a1, a2, a3⟩ := hagree k hik ((f k).toOrderHom l)
    obtain ⟨b1, b2, b3⟩ := hagree k hik ((f k).toOrderHom 0)
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩

/-- Pullback preserves globularity. -/
theorem CutGrid.IsGlobular.comap (φ : X ⟶ Y) {C : Y.CutGrid m} (hC : C.IsGlobular) :
    (CutGrid.comap φ C).IsGlobular := by
  intro i j
  obtain ⟨N, hNo, hsub, hagree⟩ := hC i j
  refine ⟨S.reduction.map φ.total ⁻¹' N, hNo.preimage (S.reduction.map φ.total).contMDiff.continuous,
    fun x hx => hsub ⟨hx.1, ?_⟩, fun k hik l => ?_⟩
  · simp only [mem_iInter]
    exact fun k hk => mem_iInter₂.1 hx.2 k hk
  · obtain ⟨a1, a2, a3⟩ := hagree k hik l
    exact ⟨congrArg (preimage (S.reduction.map φ.total)) a1,
      congrArg (preimage (S.reduction.map φ.total)) a2,
      congrArg (preimage (S.reduction.map φ.total)) a3⟩

end FEmb

end StructuredSite

end Manifold

end
