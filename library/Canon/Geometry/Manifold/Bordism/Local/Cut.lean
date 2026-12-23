import Canon.Geometry.Manifold.StructuredManifold.Site
import Canon.Lemmas.Manifold.StructuredSiteComparison
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Order.Category.PartOrd
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.NhdsSet

/-!
# Cuts, cut tuples and cut grids of an object of `FEmb_d`

For an object `p : M → U` of `FEmb_d`, a cut is a triple `(C_<, C_=, C_>)` of subsets of the
underlying manifold `ℜ(M)` given by the signs of a height function: a smooth function
`h : ℜ(M) → ℝ` whose fiberwise-regular values (the pairs `(t, u)` with `t` a regular value of the
restriction of `h` to the fibre over `u`) form a neighbourhood of `{0} × U` in `ℝ × U`.  Cut tuples
are monotone families of cuts, cut grids are families of cut tuples, one for each of the `d`
directions, that are jointly transversal; both pull back along the morphisms of `FEmb_d` and are
reindexed along maps of (multi)simplices.

The pullbacks exist over every site of structured manifolds: a morphism of `FEmb_d` is a fiberwise
open embedding, and the tangent vectors along the fibres lift along it
(`StructuredManifoldSite.exists_vertical_lift`), so that the composite of a height function with a
morphism of `FEmb_d` is a height function (`IsHeightFunction.comp`).

## Main definitions

* `StructuredManifoldSite.FEmb.Cut`, with its sides `Cut.leSet`, `Cut.geSet`, its partial order and
  the pullback `Cut.comap`; `cutFunctor`.
* `StructuredManifoldSite.FEmb.CutTuple`, with the regions `CutTuple.openRegion`,
  `CutTuple.closedRegion` between two cuts and the subtuple `CutTuple.restrict`;
  `cutTupleBifunctor`.
* `StructuredManifoldSite.FEmb.CutGrid`, with `CutGrid.closedRegion`, `CutGrid.openRegion`,
  `CutGrid.restrict`, the compact grids `CutGrid.IsCompact` and the globular grids
  `CutGrid.IsGlobular`; `cutGridBifunctor`, `globularCutGridBifunctor`.

## Implementation notes

The source asks that the fiberwise-regular values of a height function `h` form an open subset of
`ℝ × U` containing `{0} × U`; here they are asked to contain such a subset (`IsHeightFunction`),
and likewise for the maps to `ℝ^s` of a grid (`IsJointHeightFunction`).  A height function of the
source is one here.  For a fixed function only the second condition is kept by composition with a
morphism of `FEmb_d`, since the restriction to an open subset of `M` can lose critical points and
keep critical values that no longer form a closed set: for `h (x, u) = x (7 - x)` on `ℝ × ℝ` over
the second factor the pairs that are not fiberwise regular are the `(49/4, u)`, and on the
complement of the points with `3 ≤ x ≤ 4` and `u ≤ 0` they are those with `u > 0`.

The two conditions define the same cuts and the same grids
(`CutSanity.exists_cut_iff_exists_isOpen`, `CutSanity.exists_cutGrid_iff_exists_isOpen`): divided
by a small enough positive weight a height function becomes proper on its fiberwise-critical
points, so that their values form a closed set (`Canon.Lemmas.Manifold.CutHeight`).
-/

open CategoryTheory Opposite Set Topology Simplicial
open scoped Manifold ContDiff

noncomputable section

theorem SmallSmoothManifoldCat.mfderiv_eq_zero_of_isLocalMax {M : SmallSmoothManifoldCat}
    {h : M → ℝ} {x : M} (hmax : IsLocalMax h x) : mfderiv (𝓡 M.dim) 𝓘(ℝ, ℝ) h x = 0 := by
  by_cases hd : MDifferentiableAt (𝓡 M.dim) 𝓘(ℝ, ℝ) h x
  · rw [hd.mfderiv, show range (𝓡 M.dim) = univ by simp only [modelWithCornersSelf_coe, range_id],
      fderivWithin_univ]
    apply IsLocalMax.fderiv_eq_zero
    have e : writtenInExtChartAt (𝓡 M.dim) 𝓘(ℝ, ℝ) x h = h ∘ (extChartAt (𝓡 M.dim) x).symm := by
      ext y
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
        OpenPartialHomeomorph.refl_partialEquiv, modelWithCornersSelf_partialEquiv,
        PartialEquiv.trans_refl, PartialEquiv.refl_coe, PartialHomeomorph.coe_toPartialEquiv_symm,
        OpenPartialHomeomorph.coe_toPartialHomeomorph_symm, Function.comp_apply, id_eq]
    rw [e]
    refine IsLocalMax.comp_continuous ?_ (continuousAt_extChartAt_symm x)
    rw [extChartAt_to_inv]
    exact hmax
  · exact mfderiv_zero_of_not_mdifferentiableAt hd

theorem SmallSmoothManifoldCat.mfderiv_eq_zero_of_isLocalMin {M : SmallSmoothManifoldCat}
    {h : M → ℝ} {x : M} (hmin : IsLocalMin h x) : mfderiv (𝓡 M.dim) 𝓘(ℝ, ℝ) h x = 0 := by
  have e : mfderiv (𝓡 M.dim) 𝓘(ℝ, ℝ) (-h) x = -mfderiv (𝓡 M.dim) 𝓘(ℝ, ℝ) h x := mfderiv_neg
  have hmax : IsLocalMax (-h) x := hmin.neg
  rw [SmallSmoothManifoldCat.mfderiv_eq_zero_of_isLocalMax hmax] at e
  exact neg_eq_zero.1 e.symm

namespace StructuredManifoldSite

variable {S : StructuredManifoldSite} {d : ℕ}

namespace FEmb

variable (X : S.FEmb d)

/-- The underlying smooth map `ℜ(p) : ℜ(M) → ℜ(U)` of an object `p : M → U` of `FEmb_d`, as an
arrow of ordinary manifolds. -/
abbrev redArrow : Arrow SmallSmoothManifoldCat where
  left := S.reduction.obj X.obj.obj.left
  right := S.reduction.obj X.obj.obj.right
  hom := S.reduction.map X.obj.obj.hom

/-- The underlying ordinary manifold `ℜ(M)` of the total space of an object `p : M → U` of
`FEmb_d`. -/
abbrev redTotal : SmallSmoothManifoldCat := X.redArrow.left

/-- The underlying ordinary manifold `ℜ(U)` of the base of an object `p : M → U` of `FEmb_d`. -/
abbrev redBase : SmallSmoothManifoldCat := X.redArrow.right

/-- The underlying smooth map `ℜ(p) : ℜ(M) → ℜ(U)` of an object `p : M → U` of `FEmb_d`. -/
abbrev redProj : X.redTotal ⟶ X.redBase := X.redArrow.hom

/-- `(t, u)` is a fiberwise-regular value of `(h, p)`: `t` is a regular value of the restriction
of `h` to the fibre of `p` over `u`.  That is, at every point `x` of this fibre with `h x = t` the
derivative of `h` maps the vertical tangent vectors at `x`, those killed by the derivative of `p`,
onto the target. -/
def IsFiberwiseRegularValueAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : X.redTotal → E) (t : E) (u : X.redBase) : Prop :=
  ∀ x, X.redProj x = u → h x = t → ∀ w : E, ∃ v : TangentSpace (𝓡 X.redTotal.dim) x,
    mfderiv (𝓡 X.redTotal.dim) (𝓡 X.redBase.dim) X.redProj x v = 0 ∧
      mfderiv (𝓡 X.redTotal.dim) 𝓘(ℝ, E) h x v = w

/-- `t` is a regular value of the restriction of `h` to each fibre of `p`. -/
def IsFiberwiseRegularValue {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : X.redTotal → E) (t : E) : Prop :=
  ∀ u, X.IsFiberwiseRegularValueAt h t u

/-- A height function of an object `p : M → U` of `FEmb_d`: a smooth function `h : ℜ(M) → ℝ` whose
fiberwise-regular values form a neighbourhood of `{0} × U` in `ℝ × U`. -/
def IsHeightFunction (h : X.redTotal → ℝ) : Prop :=
  ContMDiff (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) ∞ h ∧
    {q : ℝ × X.redBase | X.IsFiberwiseRegularValueAt h q.1 q.2} ∈
      𝓝ˢ (({0} : Set ℝ) ×ˢ (univ : Set X.redBase))

/-- A smooth map from `ℜ(M)` to a normed space whose fiberwise-regular values, the values that
are regular on each fibre of `p`, form a neighbourhood of `0`. -/
def IsJointHeightFunction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : X.redTotal → E) : Prop :=
  ContMDiff (𝓡 X.redTotal.dim) 𝓘(ℝ, E) ∞ h ∧ {t | X.IsFiberwiseRegularValue h t} ∈ 𝓝 0

/-- `h` is a height function, and `lt`, `eq`, `gt` are the sets on which it is negative, zero and
positive. -/
def IsHeightFunctionFor (h : X.redTotal → ℝ) (lt eq gt : Set X.redTotal) : Prop :=
  X.IsHeightFunction h ∧ h ⁻¹' Iio 0 = lt ∧ h ⁻¹' {0} = eq ∧ h ⁻¹' Ioi 0 = gt

/-- A cut of an object `p : M → U` of `FEmb_d`: a triple `(C_<, C_=, C_>)` of subsets of `ℜ(M)`,
the sets on which some height function is negative, zero and positive.

Convention: the fiberwise-regular values need only form a neighbourhood of `{0} × U`, which pullback keeps for each height function; a cut then also has a height function for which they form an open set, so the cuts are the same (proved: `CutSanity.exists_cut_iff_exists_isOpen`). -/
@[ext] structure Cut where
  lt : Set X.redTotal
  eq : Set X.redTotal
  gt : Set X.redTotal
  exists_height : ∃ h : X.redTotal → ℝ, X.IsHeightFunctionFor h lt eq gt

variable {X}

/-- The side `C_≤ = C_< ∪ C_=` of a cut. -/
def Cut.leSet (C : X.Cut) : Set X.redTotal := C.lt ∪ C.eq

/-- The side `C_≥ = C_> ∪ C_=` of a cut. -/
def Cut.geSet (C : X.Cut) : Set X.redTotal := C.gt ∪ C.eq

theorem isHeightFunction_of_mem_nhds {h : X.redTotal → ℝ}
    (hs : ContMDiff (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) ∞ h)
    (hr : {t | X.IsFiberwiseRegularValue h t} ∈ 𝓝 0) : X.IsHeightFunction h := by
  refine ⟨hs, mem_nhdsSet_iff_forall.2 ?_⟩
  rintro ⟨t, u⟩ ⟨ht, -⟩
  obtain rfl : t = 0 := ht
  rw [nhds_prod_eq]
  exact Filter.mem_of_superset (Filter.prod_mem_prod hr Filter.univ_mem) fun q hq => hq.1 q.2

theorem IsHeightFunction.isFiberwiseRegularValueAt_zero {h : X.redTotal → ℝ}
    (hh : X.IsHeightFunction h) (u : X.redBase) : X.IsFiberwiseRegularValueAt h 0 u :=
  subset_of_mem_nhdsSet hh.2 (show ((0 : ℝ), u) ∈ ({0} : Set ℝ) ×ˢ (univ : Set X.redBase) from
    ⟨rfl, trivial⟩)

theorem IsHeightFunction.not_isLocalMax {h : X.redTotal → ℝ} (hh : X.IsHeightFunction h)
    {x : X.redTotal} (hx : h x = 0) : ¬ IsLocalMax h x := fun hmax => by
  obtain ⟨v, -, hv⟩ := hh.isFiberwiseRegularValueAt_zero _ x rfl hx (1 : ℝ)
  rw [SmallSmoothManifoldCat.mfderiv_eq_zero_of_isLocalMax hmax] at hv
  exact zero_ne_one (α := ℝ) hv

theorem IsHeightFunction.not_isLocalMin {h : X.redTotal → ℝ} (hh : X.IsHeightFunction h)
    {x : X.redTotal} (hx : h x = 0) : ¬ IsLocalMin h x := fun hmin => by
  obtain ⟨v, -, hv⟩ := hh.isFiberwiseRegularValueAt_zero _ x rfl hx (1 : ℝ)
  rw [SmallSmoothManifoldCat.mfderiv_eq_zero_of_isLocalMin hmin] at hv
  exact zero_ne_one (α := ℝ) hv

theorem Cut.gt_eq_compl_leSet (C : X.Cut) : C.gt = C.leSetᶜ := by
  obtain ⟨h, -, hl, he, hg⟩ := C.exists_height
  rw [Cut.leSet, ← hl, ← he, ← hg]
  ext x
  simp only [mem_preimage, mem_Ioi, mem_compl_iff, mem_union, mem_Iio, mem_singleton_iff]
  constructor
  · intro hx; rintro (hx' | hx') <;> linarith
  · intro hx; push Not at hx; exact lt_of_le_of_ne hx.1 (Ne.symm hx.2)

theorem Cut.eq_eq_leSet_diff_lt (C : X.Cut) : C.eq = C.leSet \ C.lt := by
  obtain ⟨h, -, hl, he, -⟩ := C.exists_height
  rw [Cut.leSet, ← hl, ← he]
  ext x
  simp only [mem_preimage, mem_union, mem_Iio, mem_singleton_iff, mem_sdiff]
  constructor
  · intro hx; exact ⟨Or.inr hx, by linarith⟩
  · rintro ⟨hx | hx, hx'⟩; exacts [absurd hx hx', hx]

theorem Cut.geSet_eq_compl_lt (C : X.Cut) : C.geSet = C.ltᶜ := by
  obtain ⟨h, -, hl, he, hg⟩ := C.exists_height
  rw [Cut.geSet, ← hl, ← he, ← hg]
  ext x
  simp only [mem_union, mem_preimage, mem_Ioi, mem_singleton_iff, mem_compl_iff, mem_Iio, not_lt]
  exact ⟨fun hx => hx.elim le_of_lt ge_of_eq, fun hx => (eq_or_lt_of_le hx).elim
    (fun h0 => Or.inr h0.symm) Or.inl⟩

theorem Cut.lt_subset_lt_of_leSet_subset {C C' : X.Cut} (hC : C.leSet ⊆ C'.leSet) :
    C.lt ⊆ C'.lt := fun x hx => by
  rcases hC (Or.inl hx) with hx' | hx'
  · exact hx'
  exfalso
  obtain ⟨h, ⟨hs, -⟩, hlt, -, -⟩ := C.exists_height
  obtain ⟨h', ⟨hh', hlt', heq', -⟩⟩ := C'.exists_height
  have hx0 : h' x = 0 := by rw [← heq'] at hx'; exact hx'
  refine hh'.not_isLocalMax hx0 ?_
  have hU : h ⁻¹' Iio 0 ∈ 𝓝 x :=
    (isOpen_Iio.preimage hs.continuous).mem_nhds (by rw [hlt]; exact hx)
  filter_upwards [hU] with y hy
  rw [hx0]
  refine not_lt.1 fun hy' => ?_
  have hyC : y ∈ C'.leSet := hC (Or.inl (by rw [← hlt]; exact hy))
  rcases hyC with hy'' | hy'' <;>
    [rw [← hlt'] at hy''; rw [← heq'] at hy''] <;>
    simp only [mem_preimage, mem_Iio, mem_singleton_iff] at hy'' <;> linarith

theorem Cut.eq_of_leSet_subset {C C' : X.Cut} (h : C.leSet ⊆ C'.leSet) (h' : C'.leSet ⊆ C.leSet) :
    C = C' := by
  have hle : C.leSet = C'.leSet := h.antisymm h'
  have hlt : C.lt = C'.lt :=
    (Cut.lt_subset_lt_of_leSet_subset h).antisymm (Cut.lt_subset_lt_of_leSet_subset h')
  exact Cut.ext hlt (by rw [C.eq_eq_leSet_diff_lt, C'.eq_eq_leSet_diff_lt, hle, hlt])
    (by rw [C.gt_eq_compl_leSet, C'.gt_eq_compl_leSet, hle])

/-- Cuts are ordered by the inclusion of their sides `C_≤`. -/
instance Cut.instPartialOrder : PartialOrder X.Cut where
  le C C' := C.leSet ⊆ C'.leSet
  le_refl _ := Subset.rfl
  le_trans _ _ _ h h' := h.trans h'
  le_antisymm _ _ := Cut.eq_of_leSet_subset

theorem Cut.geSet_subset_geSet_of_le {C C' : X.Cut} (h : C ≤ C') : C'.geSet ⊆ C.geSet := by
  rw [C.geSet_eq_compl_lt, C'.geSet_eq_compl_lt]
  exact compl_subset_compl.2 (Cut.lt_subset_lt_of_leSet_subset h)

variable {Y Z : S.FEmb d}

theorem redProj_map_left (φ : X ⟶ Y) (x : X.redTotal) :
    Y.redProj (S.reduction.map φ.hom.hom.left x) =
      S.reduction.map φ.hom.hom.right (X.redProj x) :=
  congrArg (fun f : X.redTotal ⟶ Y.redBase => f x)
    (show S.reduction.map φ.hom.hom.left ≫ S.reduction.map Y.obj.obj.hom =
        S.reduction.map X.obj.obj.hom ≫ S.reduction.map φ.hom.hom.right by
      rw [← Functor.map_comp, ← Functor.map_comp, Arrow.w])

theorem IsFiberwiseRegularValueAt.comp (φ : X ⟶ Y) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : Y.redTotal → E}
    (hs : ContMDiff (𝓡 Y.redTotal.dim) 𝓘(ℝ, E) ∞ h) {t : E} {u : X.redBase}
    (ht : Y.IsFiberwiseRegularValueAt h t (S.reduction.map φ.hom.hom.right u)) :
    X.IsFiberwiseRegularValueAt (h ∘ S.reduction.map φ.hom.hom.left) t u := by
  intro x hxu hx w
  obtain ⟨v, hv0, hv⟩ := ht (S.reduction.map φ.hom.hom.left x)
    (by rw [redProj_map_left, hxu]) hx w
  obtain ⟨u', hu0, hu⟩ := exists_vertical_lift φ.hom φ.property x v hv0
  refine ⟨u', hu0, ?_⟩
  rw [((hs.mdifferentiableAt smoothness_ne_zero).hasMFDerivAt.comp x
    (Sanity.mdiff _ x).hasMFDerivAt).mfderiv, ContinuousLinearMap.comp_apply]
  exact (congrArg _ hu).trans hv

theorem IsHeightFunction.comp (φ : X ⟶ Y) {h : Y.redTotal → ℝ} (hh : Y.IsHeightFunction h) :
    X.IsHeightFunction (h ∘ S.reduction.map φ.hom.hom.left) := by
  refine ⟨hh.1.comp (ContMDiffMap.contMDiff _), ?_⟩
  have hc : Continuous (Prod.map id (S.reduction.map φ.hom.hom.right) :
      ℝ × X.redBase → ℝ × Y.redBase) :=
    continuous_id.prodMap (ContMDiffMap.contMDiff _).continuous
  have hm : MapsTo (Prod.map id (S.reduction.map φ.hom.hom.right) :
      ℝ × X.redBase → ℝ × Y.redBase) (({0} : Set ℝ) ×ˢ (univ : Set X.redBase))
      (({0} : Set ℝ) ×ˢ (univ : Set Y.redBase)) := fun q hq => ⟨hq.1, trivial⟩
  exact Filter.mem_of_superset (hc.tendsto_nhdsSet hm hh.2) fun q hq =>
    IsFiberwiseRegularValueAt.comp φ hh.1 hq

theorem IsHeightFunctionFor.comp (φ : X ⟶ Y) {h : Y.redTotal → ℝ} {lt eq gt : Set Y.redTotal}
    (hh : Y.IsHeightFunctionFor h lt eq gt) :
    X.IsHeightFunctionFor (h ∘ S.reduction.map φ.hom.hom.left)
      (S.reduction.map φ.hom.hom.left ⁻¹' lt) (S.reduction.map φ.hom.hom.left ⁻¹' eq)
      (S.reduction.map φ.hom.hom.left ⁻¹' gt) :=
  ⟨hh.1.comp φ, congrArg (preimage _) hh.2.1, congrArg (preimage _) hh.2.2.1,
    congrArg (preimage _) hh.2.2.2⟩

/-- The pullback of cuts along a morphism `(f, g)` of `FEmb_d`: each of the three parts is replaced
by its preimage under `ℜ(f)`.  It is monotone. -/
def Cut.comap (φ : X ⟶ Y) : Y.Cut →o X.Cut where
  toFun C :=
    { lt := S.reduction.map φ.hom.hom.left ⁻¹' C.lt
      eq := S.reduction.map φ.hom.hom.left ⁻¹' C.eq
      gt := S.reduction.map φ.hom.hom.left ⁻¹' C.gt
      exists_height := let ⟨_, hh⟩ := C.exists_height; ⟨_, hh.comp φ⟩ }
  monotone' _ _ hC _ hx := hC hx

@[simp]
theorem Cut.comap_id (C : X.Cut) : Cut.comap (𝟙 X) C = C := by
  ext x <;> simp only [Cut.comap, WideSubcategory.id_def, ObjectProperty.FullSubcategory.id_hom,
    Arrow.id_left, CategoryTheory.Functor.map_id, OrderHom.coe_mk, mem_preimage] <;> rfl

theorem Cut.comap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) (C : Z.Cut) :
    Cut.comap (φ ≫ ψ) C = Cut.comap φ (Cut.comap ψ C) := by
  ext x <;> simp only [Cut.comap, WideSubcategory.comp_def,
    ObjectProperty.FullSubcategory.comp_hom, Arrow.comp_left, Functor.map_comp, OrderHom.coe_mk,
    mem_preimage] <;> rfl

theorem IsJointHeightFunction.comp (φ : X ⟶ Y) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : Y.redTotal → E} (hh : Y.IsJointHeightFunction h) :
    X.IsJointHeightFunction (h ∘ S.reduction.map φ.hom.hom.left) :=
  ⟨hh.1.comp (ContMDiffMap.contMDiff _), Filter.mem_of_superset hh.2 fun _ ht _ =>
    IsFiberwiseRegularValueAt.comp φ hh.1 (ht _)⟩

variable (S d) in
/-- The functor `Cut` from `FEmb_dᵒᵖ` to partially ordered sets: the cuts of an object, pulled back
along morphisms. -/
def cutFunctor : (S.FEmb d)ᵒᵖ ⥤ PartOrd where
  obj X := PartOrd.of X.unop.Cut
  map φ := PartOrd.ofHom (Cut.comap φ.unop)
  map_id _ := PartOrd.ext fun C => Cut.comap_id C
  map_comp f g := PartOrd.ext fun C => Cut.comap_comp g.unop f.unop C

variable (X)

/-- A cut `[n]`-tuple of `X`: cuts `C_0 ≤ C_1 ≤ ⋯ ≤ C_n`. -/
abbrev CutTuple (n : ℕ) : Type := Fin (n + 1) →o X.Cut

/-- The cut tuples of `X` as a simplicial set: a map of simplices reindexes the tuple, so a face
map removes a cut and a degeneracy map repeats one. -/
def cutTupleFunctor : SimplexCategoryᵒᵖ ⥤ Type where
  obj n := X.CutTuple n.unop.len
  map f := ↾fun C => C.comp f.unop.toOrderHom

variable {X} {n : ℕ}

/-- The pullback of a cut tuple along a morphism of `FEmb_d`, cut by cut. -/
def CutTuple.comap (φ : X ⟶ Y) (C : Y.CutTuple n) : X.CutTuple n :=
  (Cut.comap φ).comp C

variable (S d) in
/-- The functor `Cut` on `Δᵒᵖ × FEmb_dᵒᵖ` of cut tuples: reindexing along maps of simplices and
pullback along morphisms of `FEmb_d`. -/
def cutTupleBifunctor : SimplexCategoryᵒᵖ × (S.FEmb d)ᵒᵖ ⥤ Type where
  obj p := p.2.unop.CutTuple p.1.unop.len
  map f := ↾fun C => (CutTuple.comap f.2.unop C).comp f.1.unop.toOrderHom
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => OrderHom.ext _ _ (funext fun _ =>
    Cut.comap_id _)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun _ => OrderHom.ext _ _ (funext fun _ =>
    Cut.comap_comp g.2.unop f.2.unop _)

/-- The region `C_(j,j') = C_{>j} ∩ C_{<j'}` strictly between two cuts of a tuple.

Convention: the source writes `C_(j,j')` for `j ≤ j'` only; the same formula is used for every pair of indices, and it gives the empty set when `j' ≤ j`. -/
def CutTuple.openRegion (C : X.CutTuple n) (j j' : Fin (n + 1)) : Set X.redTotal :=
  (C j).gt ∩ (C j').lt

/-- The region `C_[j,j'] = C_{≥j} ∩ C_{≤j'}` between two cuts of a tuple, the two level sets
included.

Convention: the source writes `C_[j,j']` for `j ≤ j'` only; the same formula is used for every pair of indices, and it gives the common part `C_{=j} ∩ C_{=j'}` of the two level sets when `j' ≤ j`. -/
def CutTuple.closedRegion (C : X.CutTuple n) (j j' : Fin (n + 1)) : Set X.redTotal :=
  (C j).geSet ∩ (C j').leSet

/-- The cut `[l]`-tuple `C_⟨j,j+l⟩ = (C_j, C_{j+1}, …, C_{j+l})` of consecutive cuts of a tuple. -/
def CutTuple.restrict (C : X.CutTuple n) (j l : ℕ) (h : j + l ≤ n) : X.CutTuple l :=
  (cutTupleFunctor X).map (SimplexCategory.subinterval j l h).op C

theorem CutTuple.closedRegion_subset_closedRegion (C : X.CutTuple n) {j₁ j₂ j₁' j₂' : Fin (n + 1)}
    (h : j₁ ≤ j₂) (h' : j₂' ≤ j₁') : C.closedRegion j₂ j₂' ⊆ C.closedRegion j₁ j₁' :=
  fun _ hx => ⟨Cut.geSet_subset_geSet_of_le (C.monotone h) hx.1, C.monotone h' hx.2⟩

variable (X) (m : Multisimplex d)

/-- A cut `m`-grid of `X`: a cut `[mᵢ]`-tuple `Cⁱ` in each direction `i`, with the transversality
property: for every set `s` of directions and every choice `j` of one cut in each direction there
is a smooth map `ℜ(M) → ℝ^s` whose fiberwise-regular values form a neighbourhood of `0` and whose
`i`-th coordinate is, for each `i` in `s`, a height function of the chosen cut `Cⁱ_{jᵢ}`.

Convention: the fiberwise-regular values need only form a neighbourhood of `0`, which pullback keeps for each map; a grid then also has maps for which they and those of the coordinates form open sets, so the grids are the same (proved: `CutSanity.exists_cutGrid_iff_exists_isOpen`). -/
@[ext] structure CutGrid where
  tuple : ∀ i, X.CutTuple (m i).len
  transversal : ∀ (s : Finset (Fin d)) (j : ∀ i, Fin ((m i).len + 1)),
    ∃ h : X.redTotal → (↥s → ℝ), X.IsJointHeightFunction h ∧ ∀ i : s,
      X.IsHeightFunctionFor (fun x => h x i)
        (tuple i (j i)).lt (tuple i (j i)).eq (tuple i (j i)).gt

/-- The cut grids of `X` as a functor on multisimplices: a map of multisimplices reindexes the cut
tuple of each direction. -/
def cutGridFunctor : (Multisimplex d)ᵒᵖ ⥤ Type where
  obj m := X.CutGrid m.unop
  map f := ↾fun C =>
    { tuple := fun i => (C.tuple i).comp (f.unop i).toOrderHom
      transversal := fun s j => C.transversal s fun i => (f.unop i).toOrderHom (j i) }

variable {X m}

/-- The pullback of a cut grid along a morphism of `FEmb_d`, cut by cut. -/
def CutGrid.comap (φ : X ⟶ Y) (C : Y.CutGrid m) : X.CutGrid m where
  tuple i := (Cut.comap φ).comp (C.tuple i)
  transversal s j :=
    let ⟨_, hh, hi⟩ := C.transversal s j
    ⟨_, hh.comp φ, fun i => (hi i).comp φ⟩

@[simp]
theorem CutGrid.comap_id (C : X.CutGrid m) : CutGrid.comap (𝟙 X) C = C :=
  CutGrid.ext (funext fun _ => OrderHom.ext _ _ (funext fun _ => Cut.comap_id _))

theorem CutGrid.comap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) (C : Z.CutGrid m) :
    CutGrid.comap (φ ≫ ψ) C = CutGrid.comap φ (CutGrid.comap ψ C) :=
  CutGrid.ext (funext fun _ => OrderHom.ext _ _ (funext fun _ => Cut.comap_comp φ ψ _))

/-- Reindexing a cut grid along a map of multisimplices commutes with pulling it back. -/
theorem cutGridFunctor_map_comap {n n' : (Multisimplex d)ᵒᵖ} (f : n ⟶ n') (φ : X ⟶ Y)
    (C : Y.CutGrid n.unop) :
    (cutGridFunctor X).map f (CutGrid.comap φ C) =
      CutGrid.comap φ ((cutGridFunctor Y).map f C) :=
  rfl

variable (S d) in
/-- The cut grid functor on `(Δ^{×d})ᵒᵖ × FEmb_dᵒᵖ`: reindexing along maps of multisimplices and
pullback along morphisms of `FEmb_d`. -/
def cutGridBifunctor : (Multisimplex d)ᵒᵖ × (S.FEmb d)ᵒᵖ ⥤ Type where
  obj p := p.2.unop.CutGrid p.1.unop
  map f := ↾fun C => (cutGridFunctor _).map f.1 (CutGrid.comap f.2.unop C)
  map_id p := ConcreteCategory.hom_ext _ _ fun C => by
    show (cutGridFunctor _).map (𝟙 p.1) (CutGrid.comap (𝟙 p.2.unop) C) = C
    rw [CutGrid.comap_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := ConcreteCategory.hom_ext _ _ fun C => by
    show (cutGridFunctor _).map (f.1 ≫ g.1) (CutGrid.comap (g.2.unop ≫ f.2.unop) C) =
      (cutGridFunctor _).map g.1 (CutGrid.comap g.2.unop
        ((cutGridFunctor _).map f.1 (CutGrid.comap f.2.unop C)))
    rw [CutGrid.comap_comp, ← cutGridFunctor_map_comap, CategoryTheory.Functor.map_comp]
    rfl

/-- The region `C_[j,j'] = ⋂_{i ∈ s} Cⁱ_[jᵢ,j'ᵢ]` of a cut grid, for a set `s` of directions.

Convention: the source takes `j`, `j'` on `s` with `jᵢ ≤ j'ᵢ`; here they are given in every direction, only their values on `s` matter, and the same formula is used for all of them, each direction following the convention of `CutTuple.closedRegion`. -/
def CutGrid.closedRegion (C : X.CutGrid m) (s : Finset (Fin d)) (j j' : ∀ i, Fin ((m i).len + 1)) :
    Set X.redTotal := ⋂ i ∈ s, (C.tuple i).closedRegion (j i) (j' i)

/-- The region `C_(j,j') = ⋂_{i ∈ s} Cⁱ_(jᵢ,j'ᵢ)` of a cut grid, for a set `s` of directions.

Convention: the source takes `j`, `j'` on `s` with `jᵢ ≤ j'ᵢ`; here they are given in every direction, only their values on `s` matter, and the same formula is used for all of them, each direction following the convention of `CutTuple.openRegion`. -/
def CutGrid.openRegion (C : X.CutGrid m) (s : Finset (Fin d)) (j j' : ∀ i, Fin ((m i).len + 1)) :
    Set X.redTotal := ⋂ i ∈ s, (C.tuple i).openRegion (j i) (j' i)

/-- The cut grid `C_⟨j,j+l⟩` whose tuple in direction `i` is the subtuple
`(Cⁱ_{jᵢ}, …, Cⁱ_{jᵢ+lᵢ})`. -/
def CutGrid.restrict (C : X.CutGrid m) (j l : Fin d → ℕ) (h : ∀ i, j i + l i ≤ (m i).len) :
    X.CutGrid fun i => ⦋l i⦌ :=
  (cutGridFunctor X).map (Quiver.Hom.op fun i => SimplexCategory.subinterval (j i) (l i) (h i)) C

/-- A cut grid is compact when `ℜ(p)` restricted to each region `C_[j,j']`, taken over all
directions, is a proper map. -/
def CutGrid.IsCompact (C : X.CutGrid m) : Prop :=
  ∀ j j' : ∀ i, Fin ((m i).len + 1), (∀ i, j i ≤ j' i) →
    IsProperMap ((C.closedRegion Finset.univ j j').domRestrict X.redProj)

/-- A cut grid is globular when, for each direction `i` and each cut `Cⁱ_j` of it, there is an open
set `N` containing the part of the level set `Cⁱ_{=j}` that lies in the regions `Cᵏ_[0,mₖ]` of the
other directions `k` (this part is the region `C_[0,m']`, over all directions, of the grid that
keeps the one cut `Cⁱ_j` in direction `i`), on which in every later direction `k > i` all the cuts
have the same sides `C_≤` and `C_≥` as the first cut `Cᵏ_0`. -/
def CutGrid.IsGlobular (C : X.CutGrid m) : Prop :=
  ∀ i (j : Fin ((m i).len + 1)), ∃ N : Set X.redTotal, IsOpen N ∧
    (C.tuple i j).eq ∩ (⋂ k, ⋂ (_ : k ≠ i), (C.tuple k).closedRegion 0 (Fin.last _)) ⊆ N ∧
    ∀ k, i < k → ∀ l, (C.tuple k l).leSet ∩ N = (C.tuple k 0).leSet ∩ N ∧
      (C.tuple k l).geSet ∩ N = (C.tuple k 0).geSet ∩ N

theorem CutGrid.IsGlobular.map {m m' : (Multisimplex d)ᵒᵖ} (f : m ⟶ m') {C : X.CutGrid m.unop}
    (hC : C.IsGlobular) : ((cutGridFunctor X).map f C).IsGlobular := by
  intro i j
  obtain ⟨N, hNo, hcore, hagree⟩ := hC i ((f.unop i).toOrderHom j)
  refine ⟨N, hNo, fun x hx => hcore ⟨hx.1, ?_⟩, fun k hik l => ?_⟩
  · have h2 := hx.2
    simp only [mem_iInter] at h2 ⊢
    exact fun k hk => (C.tuple k).closedRegion_subset_closedRegion (Fin.zero_le _)
      (Fin.le_last _) (h2 k hk)
  · obtain ⟨a1, a2⟩ := hagree k hik ((f.unop k).toOrderHom l)
    obtain ⟨b1, b2⟩ := hagree k hik ((f.unop k).toOrderHom 0)
    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩

theorem CutGrid.IsGlobular.comap (φ : X ⟶ Y) {C : Y.CutGrid m} (hC : C.IsGlobular) :
    (CutGrid.comap φ C).IsGlobular := by
  intro i j
  obtain ⟨N, hNo, hcore, hagree⟩ := hC i j
  refine ⟨S.reduction.map φ.hom.hom.left ⁻¹' N,
    hNo.preimage (ContMDiffMap.contMDiff _).continuous, fun x hx => hcore ⟨hx.1, ?_⟩,
    fun k hik l => ?_⟩
  · have h2 := hx.2
    simp only [mem_iInter] at h2 ⊢
    exact h2
  · obtain ⟨a1, a2⟩ := hagree k hik l
    exact ⟨congrArg (preimage (S.reduction.map φ.hom.hom.left)) a1,
      congrArg (preimage (S.reduction.map φ.hom.hom.left)) a2⟩

variable (X) in
/-- The globular cut grids of `X` as a functor on multisimplices. -/
def globularCutGridFunctor : (Multisimplex d)ᵒᵖ ⥤ Type where
  obj m := {C : X.CutGrid m.unop // C.IsGlobular}
  map f := ↾fun C => ⟨(cutGridFunctor X).map f C.1, C.2.map f⟩

variable (S d) in
/-- The functor of globular cut grids on `(Δ^{×d})ᵒᵖ × FEmb_dᵒᵖ`. -/
def globularCutGridBifunctor : (Multisimplex d)ᵒᵖ × (S.FEmb d)ᵒᵖ ⥤ Type where
  obj p := {C : p.2.unop.CutGrid p.1.unop // C.IsGlobular}
  map f := ↾fun C => (globularCutGridFunctor _).map f.1 ⟨CutGrid.comap f.2.unop C.1,
    C.2.comap f.2.unop⟩
  map_id p := ConcreteCategory.hom_ext _ _ fun C => Subtype.ext
    (ConcreteCategory.congr_hom ((cutGridBifunctor S d).map_id p) C.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun C => Subtype.ext
    (ConcreteCategory.congr_hom ((cutGridBifunctor S d).map_comp f g) C.1)

end FEmb

end StructuredManifoldSite
