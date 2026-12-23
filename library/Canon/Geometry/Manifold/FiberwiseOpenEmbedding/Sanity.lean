/-
Tests for the site `FEmb_d` of submersions with `d`-dimensional fibers.
-/
import Canon.Geometry.Manifold.FiberwiseOpenEmbedding
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.CategoryTheory.Sites.Sieves
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.LocalAtTarget

/-!
# Tests for the site `FEmb_d`

* Objects: the trivial family `U × ℝᵈ → U` over a cartesian space `U`, and `ℝⁿ⁺ᵈ → ℝⁿ` among
  them; a `d`-dimensional manifold over the point; the identity family `ℝⁿ → ℝⁿ` in `FEmb_0`;
  the restriction of an object to an open subset of its total space, possibly empty; a countable
  discrete space over the point.  The base of an object is connected, the vectors tangent to a
  fiber form a space of dimension `d`, and the projection over a base of positive dimension is
  nowhere locally constant.
* Morphisms: they are bundle maps, injective on the fibers, open on the fibers and immersions
  along the fibers; the inclusions of open subsets and the translations of the trivial family are
  morphisms; over the point the morphisms are the smooth open embeddings of manifolds, among
  them the diffeomorphisms onto open subsets, so that a constant map and the cube of the line
  are not morphisms; between identity families they are all the smooth maps; out of an object
  with empty total space they are the smooth maps of bases.
* Covering families: the inclusions of a family of open subsets are a covering family exactly
  when the subsets cover the total space; the empty family covers exactly the objects with empty
  total space; a family with a member that is not an open embedding, or not an immersion, or a
  family that does not cover, is not a covering family.
* The condition on bundle maps, for the trivial line bundle `ℝ × ℝ → ℝ` over the line: the shear
  `(x, u) ↦ (x + u, u)`, the map `(x, u) ↦ (eˣ, u)` and the map `(x, u) ↦ (x, 0)` over a constant
  map satisfy it; `(x, u) ↦ (0, u)`, `(x, u) ↦ (x³, u)` and the identity of the line from the
  identity `ℝ → ℝ` to the map `ℝ → pt` do not.
-/

noncomputable section

namespace Manifold.FEmbSanity

open Set Topology CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

section Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The derivative of the inclusion of an open subset is the identity. -/
theorem mfderiv_subtype_val (W : Opens M) (x : W) :
    mfderiv I I (Subtype.val : W → M) x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  have hd : MDifferentiableAt I I (Subtype.val : W → M) x :=
    (contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero
  rw [hd.mfderiv]
  have hev : writtenInExtChartAt I I x (Subtype.val : W → M) =ᶠ[𝓝[range I] (extChartAt I x x)]
      id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
    have h2 : extChartAt I x ((extChartAt I x).symm y) = y := (extChartAt I x).right_inv hy
    simp only [writtenInExtChartAt, Function.comp_apply, id]
    conv_rhs => rw [← h2]
    rfl
  rw [hev.fderivWithin_eq (by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv, id]; rfl)]
  exact fderivWithin_id (I.uniqueDiffWithinAt_image)

/-- The derivative of a map into an open subset `U` of a manifold is its derivative as a map
into the manifold. -/
theorem mfderiv_coe (U : Opens N) (f : M → U) (x : M) (hf : MDifferentiableAt I J f x) :
    mfderiv I J (fun y => (f y : N)) x = mfderiv I J f x := by
  have hv : MDifferentiableAt J J (Subtype.val : U → N) (f x) :=
    (contMDiff_subtype_val (n := 1) (f x)).mdifferentiableAt one_ne_zero
  have h := mfderiv_comp x hv hf
  rw [mfderiv_subtype_val] at h
  exact h

end Opens

/-! ### The condition on bundle maps -/

section Predicate

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N]
  {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU] {HU : Type*}
  [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU} {U : Type*} [TopologicalSpace U]
  [ChartedSpace HU U]
  {V : Type*} {p : M → U} {q : N → V} {f : M → N} {g : U → V}

/-- A fiberwise open embedding is a bundle map: the square commutes. -/
theorem comp_eq_comp_of_isFiberwiseOpenEmbedding
    (h : FEmb.IsFiberwiseOpenEmbedding IM IN IU p q f g) : q ∘ f = g ∘ p :=
  funext h.1

/-- A fiberwise open embedding is injective on every fiber. -/
theorem injOn_fiber_of_isFiberwiseOpenEmbedding
    (h : FEmb.IsFiberwiseOpenEmbedding IM IN IU p q f g) (u : U) : InjOn f (p ⁻¹' {u}) := by
  obtain ⟨h₁, h₂, -⟩ := h
  intro x hx y hy hxy
  exact congrArg Subtype.val ((h₂ u).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext hxy))

/-- A fiberwise open embedding carries every fiber `p⁻¹(u)` onto an open subset of the fiber
`q⁻¹(g u)`. -/
theorem exists_isOpen_image_fiber_of_isFiberwiseOpenEmbedding
    (h : FEmb.IsFiberwiseOpenEmbedding IM IN IU p q f g) (u : U) :
    ∃ W : Set N, IsOpen W ∧ f '' (p ⁻¹' {u}) = W ∩ q ⁻¹' {g u} := by
  obtain ⟨h₁, h₂, -⟩ := h
  obtain ⟨W, hW, hWr⟩ := isOpen_induced_iff.1 (h₂ u).isOpen_range
  refine ⟨W, hW, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hm : (⟨f x, (h₁ x).trans (congrArg g hx)⟩ : q ⁻¹' {g u}) ∈
        Subtype.val ⁻¹' W := by
      rw [hWr]
      exact ⟨⟨x, hx⟩, rfl⟩
    exact ⟨hm, (h₁ x).trans (congrArg g hx)⟩
  · rintro ⟨hyW, hy⟩
    have hm : (⟨y, hy⟩ : q ⁻¹' {g u}) ∈ Subtype.val ⁻¹' W := hyW
    rw [hWr] at hm
    obtain ⟨x, hx⟩ := hm
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- A fiberwise open embedding is an immersion along the fibers: its derivative does not vanish
on a nonzero vector tangent to a fiber. -/
theorem mfderiv_apply_ne_zero_of_isFiberwiseOpenEmbedding
    (h : FEmb.IsFiberwiseOpenEmbedding IM IN IU p q f g) (x : M)
    (v : TangentSpace IM x) (hv : mfderiv IM IU p x v = 0) (hv₀ : v ≠ 0) :
    mfderiv IM IN f x v ≠ 0 :=
  fun h₀ => hv₀ (h.2.2 x v hv h₀)

end Predicate

/-! ### Objects -/

/-- The whole space `ℝⁿ` is a cartesian space. -/
def topDiffeo (n : ℕ) :
    (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n) where
  toFun := Subtype.val
  invFun x := ⟨x, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_id

variable {d : ℕ}

/-- The projection `ℝⁿ⁺ᵈ → ℝⁿ` onto the first `n` coordinates. -/
def projFst (n d : ℕ) : EuclideanSpace ℝ (Fin (n + d)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Fin.castAdd d i))

theorem projFst_apply (n d : ℕ) (x : EuclideanSpace ℝ (Fin (n + d))) (i : Fin n) :
    projFst n d x i = x (Fin.castAdd d i) := rfl

theorem surjective_projFst (n d : ℕ) : Function.Surjective (projFst n d) := by
  intro y
  refine ⟨(EuclideanSpace.equiv (Fin (n + d)) ℝ).symm (Fin.append y 0), ?_⟩
  ext i
  rw [projFst_apply]
  exact Fin.append_left (u := (y : Fin n → ℝ)) (v := (0 : Fin d → ℝ)) i

/-- The derivative of a map `x ↦ ⟨L x, _⟩` into the cartesian space `ℝⁿ`, for a continuous
linear map `L`, is `L`. -/
theorem mfderiv_top_mk_apply {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin m)) :
    mfderiv (𝓡 m) (𝓡 n) (fun y => (⟨L y, trivial⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) x v =
      L v := by
  have h := mfderiv_coe (I := 𝓡 m) (J := 𝓡 n) ⊤ (fun y => ⟨L y, trivial⟩) x
    (((ContMDiff.subtypeVal_comp_iff _ _).1 L.contMDiff).mdifferentiableAt (by simp))
  have h2 : mfderiv (𝓡 m) (𝓡 n) (fun y : EuclideanSpace ℝ (Fin m) => L y) x = L := by
    rw [mfderiv_eq_fderiv]
    exact L.hasFDerivAt.fderiv
  rw [h2] at h
  exact (congrArg (fun A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) => A v) h).symm

/-- The trivial family `ℝⁿ⁺ᵈ → ℝⁿ`, the projection onto the first `n` coordinates, with fibers
`ℝᵈ`: an object of `FEmb_d`. -/
abbrev trivialFamily (n d : ℕ) : FEmb d where
  n := n
  base := ⊤
  base_diffeo := ⟨topDiffeo n⟩
  total := EuclideanSpace ℝ (Fin (n + d))
  proj x := ⟨projFst n d x, trivial⟩
  contMDiff_proj := (ContMDiff.subtypeVal_comp_iff _ _).1 (projFst n d).contMDiff
  surjective_mfderiv_proj x := fun w => by
    obtain ⟨v, hv⟩ := surjective_projFst n d w
    exact ⟨v, (mfderiv_top_mk_apply (projFst n d) x v).trans hv⟩

/-- The projection of the trivial family is onto, and its fiber over `u` consists of the points
with first `n` coordinates `u`. -/
theorem trivialFamily_proj (n d : ℕ) :
    Function.Surjective (trivialFamily n d).proj ∧
      ∀ u : (trivialFamily n d).base, (trivialFamily n d).proj ⁻¹' {u} =
        {x : EuclideanSpace ℝ (Fin (n + d)) |
          ∀ i, x (Fin.castAdd d i) = (u : EuclideanSpace ℝ (Fin n)) i} := by
  refine ⟨fun u => ?_, fun u => ?_⟩
  · obtain ⟨x, hx⟩ := surjective_projFst n d u
    exact ⟨x, Subtype.ext hx⟩
  · ext x
    constructor
    · intro hx i
      exact congrArg (fun w : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) =>
        (w : EuclideanSpace ℝ (Fin n)) i) hx
    · intro hx
      exact Subtype.ext (by ext i; exact hx i)

/-- The trivial family `U × ℝᵈ → U` over a cartesian space `U`, an open subset of `ℝⁿ`
diffeomorphic to `ℝⁿ`: its total space is the open subset of `ℝⁿ⁺ᵈ` of the points whose first
`n` coordinates lie in `U`.  It is an object of `FEmb_d`. -/
abbrev trivialFamilyOver (d : ℕ) {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hU : Nonempty (U ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n))) : FEmb d where
  n := n
  base := U
  base_diffeo := hU
  total := (⟨projFst n d ⁻¹' U, U.isOpen.preimage (projFst n d).continuous⟩ :
    Opens (EuclideanSpace ℝ (Fin (n + d))))
  proj x := ⟨projFst n d x, x.2⟩
  contMDiff_proj := (ContMDiff.subtypeVal_comp_iff _ _).1
    ((projFst n d).contMDiff.comp contMDiff_subtype_val)
  surjective_mfderiv_proj x := fun w => by
    obtain ⟨v, hv⟩ := surjective_projFst n d w
    refine ⟨v, ?_⟩
    have h1 := mfderiv_coe (I := 𝓡 (n + d)) (J := 𝓡 n) U
      (fun y : (⟨projFst n d ⁻¹' U, U.isOpen.preimage (projFst n d).continuous⟩ :
        Opens (EuclideanSpace ℝ (Fin (n + d)))) => ⟨projFst n d y, y.2⟩) x
      (((ContMDiff.subtypeVal_comp_iff _ _).1
        ((projFst n d).contMDiff.comp contMDiff_subtype_val)).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp x
      ((show ContMDiff (𝓡 (n + d)) (𝓡 n) ∞ (projFst n d) from
        (projFst n d).contMDiff).mdifferentiableAt (by simp)
        (x := (x : EuclideanSpace ℝ (Fin (n + d)))))
      ((contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero)
    rw [mfderiv_subtype_val, mfderiv_eq_fderiv, (projFst n d).hasFDerivAt.fderiv] at h2
    exact ((congrArg (fun A : EuclideanSpace ℝ (Fin (n + d)) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      A v) h1).symm.trans (congrArg (fun A : EuclideanSpace ℝ (Fin (n + d)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) => A v) h2)).trans hv

/-- Example: the projection of the trivial family over a cartesian space `U` is onto `U`, and a
point lies in the fiber over `u` exactly when its first `n` coordinates are those of `u`. -/
theorem trivialFamilyOver_proj {n : ℕ} (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hU : Nonempty (U ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n))) :
    Function.Surjective (trivialFamilyOver d U hU).proj ∧
      ∀ (u : U) (x : (trivialFamilyOver d U hU).total),
        (trivialFamilyOver d U hU).proj x = u ↔
          ∀ i, (x : EuclideanSpace ℝ (Fin (n + d))) (Fin.castAdd d i) =
            (u : EuclideanSpace ℝ (Fin n)) i := by
  refine ⟨fun u => ?_, fun u x => ?_⟩
  · obtain ⟨x, hx⟩ := surjective_projFst n d u
    exact ⟨⟨x, show projFst n d x ∈ U from hx ▸ u.2⟩, Subtype.ext hx⟩
  · constructor
    · intro hx i
      exact congrArg (fun w : U => (w : EuclideanSpace ℝ (Fin n)) i) hx
    · intro hx
      exact Subtype.ext (by ext i; exact hx i)

/-- A `d`-dimensional manifold `M`, as the object `M → pt` of `FEmb_d` over the point `ℝ⁰`. -/
abbrev overPoint (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (0 + d))) M] [IsManifold (𝓡 (0 + d)) ∞ M] [T2Space M]
    [SecondCountableTopology M] : FEmb d where
  n := 0
  base := ⊤
  base_diffeo := ⟨topDiffeo 0⟩
  total := M
  proj _ := ⟨0, trivial⟩
  contMDiff_proj := contMDiff_const
  surjective_mfderiv_proj _ := fun _ =>
    haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) := (WithLp.equiv 2 (Fin 0 → ℝ)).subsingleton
    ⟨0, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩

/-- The identity family `ℝⁿ → ℝⁿ`, an object of `FEmb_0`. -/
abbrev idFamily (n : ℕ) : FEmb 0 where
  n := n
  base := ⊤
  base_diffeo := ⟨topDiffeo n⟩
  total := EuclideanSpace ℝ (Fin n)
  proj x := ⟨x, trivial⟩
  contMDiff_proj := (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_id
  surjective_mfderiv_proj x := by
    have h := mfderiv_coe (I := 𝓡 n) (J := 𝓡 n) ⊤ (fun y => ⟨y, trivial⟩) x
      (((ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_id).mdifferentiableAt (by simp))
    have h2 : mfderiv (𝓡 n) (𝓡 n) (fun y : EuclideanSpace ℝ (Fin n) => y) x =
        ContinuousLinearMap.id ℝ _ := mfderiv_id
    rw [h2] at h
    intro v
    exact ⟨v, (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v)
      h).symm⟩

/-- The restriction of an object `p : M → U` of `FEmb_d` to an open subset `W` of `M`. -/
abbrev restrict (p : FEmb d) (W : Opens p.total) : FEmb d where
  n := p.n
  base := p.base
  base_diffeo := p.base_diffeo
  total := W
  proj x := p.proj x
  contMDiff_proj := p.contMDiff_proj.comp contMDiff_subtype_val
  surjective_mfderiv_proj x := by
    have h := mfderiv_comp x (p.contMDiff_proj.mdifferentiableAt (by simp) (x := (x : p.total)))
      ((contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero)
    rw [mfderiv_subtype_val] at h
    have h' : mfderiv (𝓡 (p.n + d)) (𝓡 p.n) (fun x : W => p.proj x) x =
        mfderiv (𝓡 (p.n + d)) (𝓡 p.n) p.proj x := h
    rw [h']
    exact p.surjective_mfderiv_proj x

/-- A countable discrete space, a manifold of dimension `0`, as an object of `FEmb_0` over the
point. -/
def discrete (S : Type) [TopologicalSpace S] [DiscreteTopology S] [Countable S] : FEmb 0 :=
  letI : Unique (EuclideanSpace ℝ (Fin (0 + 0))) := (WithLp.equiv 2 (Fin 0 → ℝ)).unique
  letI : ChartedSpace (EuclideanSpace ℝ (Fin (0 + 0))) S := ChartedSpace.ofDiscreteTopology
  haveI : IsManifold (𝓡 (0 + 0)) ∞ S := IsManifold.of_discreteTopology _
  overPoint 0 S

/-- Existence: for every `d` there is an object of `FEmb_d` with a nonempty total space, the
manifold `ℝᵈ` over the point. -/
theorem exists_nonempty_total (d : ℕ) : ∃ p : FEmb d, Nonempty p.total :=
  ⟨overPoint d (EuclideanSpace ℝ (Fin (0 + d))), ⟨(0 : EuclideanSpace ℝ (Fin (0 + d)))⟩⟩

/-- The fibers of an object of `FEmb_d` are `d`-dimensional: at every point the vectors tangent
to the fiber, the kernel of the derivative of the projection, form a space of dimension `d`. -/
theorem finrank_ker_mfderiv_proj (p : FEmb d) (x : p.total) :
    Module.finrank ℝ (LinearMap.ker (mfderiv (𝓡 (p.n + d)) (𝓡 p.n) p.proj x :
      EuclideanSpace ℝ (Fin (p.n + d)) →L[ℝ] EuclideanSpace ℝ (Fin p.n)).toLinearMap) = d := by
  let L : EuclideanSpace ℝ (Fin (p.n + d)) →L[ℝ] EuclideanSpace ℝ (Fin p.n) :=
    mfderiv (𝓡 (p.n + d)) (𝓡 p.n) p.proj x
  have hs : Function.Surjective L := p.surjective_mfderiv_proj x
  have h := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  rw [LinearMap.range_eq_top.2 hs, finrank_top, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at h
  change Module.finrank ℝ (LinearMap.ker L.toLinearMap) = d
  omega

/-- The base of an object of `FEmb_d` is a cartesian space: it is nonempty and connected. -/
theorem connectedSpace_base (p : FEmb d) : ConnectedSpace p.base := by
  obtain ⟨e⟩ := p.base_diffeo
  exact e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous

/-- Non-example: the projection of an object of `FEmb_d` over a base of positive dimension is a
submersion, so it is not constant near any point. -/
theorem not_eventually_proj_eq (p : FEmb d) (hn : 0 < p.n) (x : p.total) :
    ¬ ∀ᶠ y in 𝓝 x, p.proj y = p.proj x := by
  intro h
  have h1 : mfderiv (𝓡 (p.n + d)) (𝓡 p.n) p.proj x =
      mfderiv (𝓡 (p.n + d)) (𝓡 p.n) (fun _ : p.total => p.proj x) x :=
    Filter.EventuallyEq.mfderiv_eq h
  rw [mfderiv_const] at h1
  obtain ⟨v, hv⟩ := p.surjective_mfderiv_proj x (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))
  rw [h1] at hv
  have h2 : (0 : EuclideanSpace ℝ (Fin p.n)) ⟨0, hn⟩ =
      (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin p.n)) ⟨0, hn⟩ :=
    congrArg (fun w : EuclideanSpace ℝ (Fin p.n) => w ⟨0, hn⟩) hv
  simp at h2

/-- The restriction of an object to the empty open subset has an empty total space: the
projection of an object need not be surjective. -/
theorem isEmpty_total_restrict_bot (p : FEmb d) : IsEmpty (restrict p ⊥).total :=
  ⟨fun x => x.2⟩

/-! ### Properties of morphisms -/

/-- A morphism is a bundle map: the square commutes. -/
theorem proj_comp_total {p q : FEmb d} (φ : p ⟶ q) : q.proj ∘ φ.total = φ.base ∘ p.proj :=
  comp_eq_comp_of_isFiberwiseOpenEmbedding φ.isFiberwiseOpenEmbedding

/-- A morphism is injective on every fiber. -/
theorem injOn_total_fiber {p q : FEmb d} (φ : p ⟶ q) (u : p.base) :
    InjOn φ.total (p.proj ⁻¹' {u}) :=
  injOn_fiber_of_isFiberwiseOpenEmbedding φ.isFiberwiseOpenEmbedding u

/-- A morphism carries every fiber `p⁻¹(u)` onto an open subset of the fiber `q⁻¹(g u)`. -/
theorem exists_isOpen_image_fiber {p q : FEmb d} (φ : p ⟶ q) (u : p.base) :
    ∃ W : Set q.total, IsOpen W ∧ φ.total '' (p.proj ⁻¹' {u}) = W ∩ q.proj ⁻¹' {φ.base u} :=
  exists_isOpen_image_fiber_of_isFiberwiseOpenEmbedding φ.isFiberwiseOpenEmbedding u

/-- A morphism is an immersion along the fibers: its derivative does not vanish on a nonzero
vector tangent to a fiber. -/
theorem mfderiv_total_apply_ne_zero {p q : FEmb d} (φ : p ⟶ q) (x : p.total)
    (v : TangentSpace (𝓡 (p.n + d)) x) (hv : mfderiv (𝓡 (p.n + d)) (𝓡 p.n) p.proj x v = 0)
    (hv₀ : v ≠ 0) : mfderiv (𝓡 (p.n + d)) (𝓡 (q.n + d)) φ.total x v ≠ 0 :=
  mfderiv_apply_ne_zero_of_isFiberwiseOpenEmbedding φ.isFiberwiseOpenEmbedding x v hv hv₀

/-- The identity morphism is the pair of identity maps. -/
theorem id_total_base (p : FEmb d) : (𝟙 p : p ⟶ p).total = id ∧ (𝟙 p : p ⟶ p).base = id :=
  ⟨rfl, rfl⟩

/-- Morphisms compose as bundle maps. -/
theorem comp_total_base {p q r : FEmb d} (φ : p ⟶ q) (ψ : q ⟶ r) :
    (φ ≫ ψ).total = ψ.total ∘ φ.total ∧ (φ ≫ ψ).base = ψ.base ∘ φ.base :=
  ⟨rfl, rfl⟩

/-! ### Inclusions of open subsets and translations -/

/-- The inclusion of the restriction of `p` to an open subset `W` of the total space, a morphism
of `FEmb_d` over the identity of the base. -/
def restrictHom (p : FEmb d) (W : Opens p.total) : restrict p W ⟶ p :=
  FEmb.Hom.mk (p := restrict p W) (q := p) Subtype.val id
    (show ContMDiff (𝓡 (p.n + d)) (𝓡 (p.n + d)) ∞ (Subtype.val : W → p.total) from
      contMDiff_subtype_val) contMDiff_id
    ⟨fun _ => rfl, fun u => Set.restrictPreimage_isOpenEmbedding (p.proj ⁻¹' {u})
        W.isOpen.isOpenEmbedding_subtypeVal,
      fun x v _ hv => by
        have h := mfderiv_subtype_val (I := 𝓡 (p.n + d)) W x
        exact (congrArg (fun L : EuclideanSpace ℝ (Fin (p.n + d)) →L[ℝ]
          EuclideanSpace ℝ (Fin (p.n + d)) => L v) h).symm.trans hv⟩

/-- Value: the morphisms from an object with empty total space over `U` to `q : N → V` are the
smooth maps `U → V` of the bases. -/
theorem exists_hom_restrict_bot_iff (p q : FEmb d) (g : p.base → q.base) :
    (∃ φ : restrict p ⊥ ⟶ q, φ.base = g) ↔ ContMDiff (𝓡 p.n) (𝓡 q.n) ∞ g := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact φ.contMDiff_base
  · intro hg
    have he : IsEmpty (⊥ : Opens p.total) := isEmpty_total_restrict_bot p
    refine ⟨FEmb.Hom.mk (p := restrict p ⊥) (q := q) (fun x => (he.false x).elim) g
      (fun x => (he.false x).elim) hg
      ⟨fun x => (he.false x).elim, fun u => ?_, fun x => (he.false x).elim⟩, rfl⟩
    have : IsEmpty ((restrict p ⊥).proj ⁻¹' {u}) := ⟨fun x => he.false x.1⟩
    refine ⟨IsEmbedding.of_subsingleton _, ?_⟩
    rw [range_eq_empty]
    exact isOpen_empty

/-- A bundle map over an injective map of bases whose map of total spaces is an open embedding
restricts to an open embedding of every fiber. -/
theorem isOpenEmbedding_restrict_of_isOpenEmbedding {X Y B C : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {p : X → B} {q : Y → C} {f : X → Y} {g : B → C} (hf : IsOpenEmbedding f)
    (hg : Function.Injective g) (h : ∀ x, q (f x) = g (p x)) (u : B) :
    IsOpenEmbedding (MapsTo.restrict f (p ⁻¹' {u}) (q ⁻¹' {g u})
      fun x hx => (h x).trans (congrArg g hx)) := by
  have hs : p ⁻¹' {u} = f ⁻¹' (q ⁻¹' {g u}) := by
    ext x
    exact ⟨fun hx => (h x).trans (congrArg g hx), fun hx => hg ((h x).symm.trans hx)⟩
  exact (Set.restrictPreimage_isOpenEmbedding (q ⁻¹' {g u}) hf).comp
    (Homeomorph.setCongr hs).isOpenEmbedding

/-- The translation by a vector `a` of `ℝⁿ⁺ᵈ`, a morphism of the trivial family over the
translation of `ℝⁿ` by the projection of `a`. -/
def translationHom (n d : ℕ) (a : EuclideanSpace ℝ (Fin (n + d))) :
    trivialFamily n d ⟶ trivialFamily n d :=
  FEmb.Hom.mk (p := trivialFamily n d) (q := trivialFamily n d) (fun x => x + a)
    (fun u => ⟨u + projFst n d a, trivial⟩)
    (contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const))
    ((ContMDiff.subtypeVal_comp_iff _ _).1
      ((contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)).comp contMDiff_subtype_val))
    ⟨fun x => Subtype.ext (map_add (projFst n d) x a), fun u =>
      isOpenEmbedding_restrict_of_isOpenEmbedding (p := (trivialFamily n d).proj)
        (q := (trivialFamily n d).proj) (f := fun x => x + a)
        (g := fun u => ⟨u + projFst n d a, trivial⟩) (Homeomorph.addRight a).isOpenEmbedding
        (fun u v huv => Subtype.ext (add_right_cancel (congrArg Subtype.val huv)))
        (fun x => Subtype.ext (map_add (projFst n d) x a)) u,
      fun x v _ hv => by
        rw [mfderiv_eq_fderiv] at hv
        have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + d)) => x + a)
            (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).add_const a
        rw [h.fderiv] at hv
        exact hv⟩

/-- Example: the translations of `ℝⁿ⁺ᵈ` are morphisms of the trivial family `ℝⁿ⁺ᵈ → ℝⁿ`, over
the translations of the base. -/
theorem translationHom_total_base (n d : ℕ) (a x : EuclideanSpace ℝ (Fin (n + d)))
    (u : (trivialFamily n d).base) :
    (translationHom n d a).total x = x + a ∧
      ((translationHom n d a).base u : EuclideanSpace ℝ (Fin n)) = u + projFst n d a := by
  constructor <;> rfl

/-! ### Covering families -/

/-- Value: the inclusions of a family of open subsets of the total space `M` form a covering
family exactly when the open subsets cover `M`. -/
theorem ofArrows_restrictHom_mem_precoverage_iff (p : FEmb d) {ι : Type} (W : ι → Opens p.total) :
    Presieve.ofArrows (fun i => restrict p (W i)) (fun i => restrictHom p (W i)) ∈
      FEmb.precoverage d p ↔ ⋃ i, (W i : Set p.total) = univ := by
  constructor
  · rintro ⟨-, h⟩
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨q, φ, hφ, y, rfl⟩ := h x
    obtain ⟨i⟩ := hφ
    exact mem_iUnion.2 ⟨i, y.2⟩
  · intro h
    refine ⟨?_, fun x => ?_⟩
    · intro q φ hφ
      obtain ⟨i⟩ := hφ
      refine ⟨(W i).isOpen.isOpenEmbedding_subtypeVal, fun x => ?_⟩
      have h := mfderiv_subtype_val (I := 𝓡 (p.n + d)) (W i) x
      intro v w hvw
      have e : ∀ v : EuclideanSpace ℝ (Fin (p.n + d)),
          mfderiv (𝓡 (p.n + d)) (𝓡 (p.n + d)) (Subtype.val : W i → p.total) x v = v := fun v =>
        congrArg (fun L : EuclideanSpace ℝ (Fin (p.n + d)) →L[ℝ]
          EuclideanSpace ℝ (Fin (p.n + d)) => L v) h
      exact (e v).symm.trans (hvw.trans (e w))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (h ▸ mem_univ x)
      exact ⟨restrict p (W i), restrictHom p (W i), Presieve.ofArrows.mk i, ⟨x, hi⟩, rfl⟩

/-- The identity alone is a covering family. -/
theorem singleton_id_mem_precoverage (p : FEmb d) :
    Presieve.singleton (𝟙 p) ∈ FEmb.precoverage d p := by
  refine ⟨?_, fun x => ⟨p, 𝟙 p, Presieve.singleton.mk, x, rfl⟩⟩
  intro q φ hφ
  obtain ⟨⟩ := hφ
  refine ⟨IsOpenEmbedding.id, fun x => ?_⟩
  have h : mfderiv (𝓡 (p.n + d)) (𝓡 (p.n + d)) (𝟙 p : p ⟶ p).total x =
      ContinuousLinearMap.id ℝ _ := mfderiv_id
  rw [h]
  exact Function.injective_id

/-- Value: the empty family covers `p : M → U` exactly when `M` is empty. -/
theorem bot_mem_precoverage_iff (p : FEmb d) :
    (⊥ : Presieve p) ∈ FEmb.precoverage d p ↔ IsEmpty p.total := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨q, φ, hφ, -⟩ := h x
    exact hφ
  · intro h
    exact ⟨fun q φ hφ => hφ.elim, fun x => (h.false x).elim⟩

/-- In a covering family of `p : M → U` the maps of total spaces are injective with open
images, and the images cover `M`. -/
theorem iUnion_range_total_of_mem_precoverage {p : FEmb d} {R : Presieve p}
    (hR : R ∈ FEmb.precoverage d p) :
    (∀ ⦃q : FEmb d⦄ ⦃φ : q ⟶ p⦄, R φ → Function.Injective φ.total ∧ IsOpen (range φ.total)) ∧
      ⋃ (q : FEmb d) (φ : q ⟶ p) (_ : R φ), range φ.total = univ := by
  refine ⟨fun q φ hφ => ⟨(hR.1 hφ).1.injective, (hR.1 hφ).1.isOpen_range⟩,
    eq_univ_of_forall fun x => ?_⟩
  obtain ⟨q, φ, hφ, hx⟩ := hR.2 x
  exact mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨φ, mem_iUnion.2 ⟨hφ, hx⟩⟩⟩

/-! ### Identity families: cartesian spaces inside `FEmb_0` -/

/-- The derivative of the projection of the identity family is the identity. -/
theorem mfderiv_idFamily_proj_apply (n : ℕ) (x v : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡 (n + 0)) (𝓡 n) (idFamily n).proj x v = v := by
  have h := mfderiv_coe (I := 𝓡 n) (J := 𝓡 n) ⊤ (fun y => ⟨y, trivial⟩) x
    (((ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_id).mdifferentiableAt (by simp))
  have h2 : mfderiv (𝓡 n) (𝓡 n) (fun y : EuclideanSpace ℝ (Fin n) => y) x =
      ContinuousLinearMap.id ℝ _ := mfderiv_id
  rw [h2] at h
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v) h).symm

/-- A map from a nonempty space with at most one point to a space with at most one point is an
open embedding. -/
theorem isOpenEmbedding_of_subsingleton {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Subsingleton X] [Subsingleton Y] (f : X → Y) : IsOpenEmbedding f := by
  refine ⟨IsEmbedding.of_subsingleton f, ?_⟩
  have : range f = univ := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact eq_univ_of_forall fun y => ⟨x, Subsingleton.elim _ _⟩
  rw [this]
  exact isOpen_univ

/-- A smooth map `f : ℝⁿ → ℝᵐ`, as a morphism of identity families: the fibers are points. -/
def idFamilyHom {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hf : ContMDiff (𝓡 n) (𝓡 m) ∞ f) : idFamily n ⟶ idFamily m :=
  FEmb.Hom.mk (p := idFamily n) (q := idFamily m) f (fun u => ⟨f u, trivial⟩) hf
    ((ContMDiff.subtypeVal_comp_iff _ _).1 (hf.comp contMDiff_subtype_val))
    ⟨fun _ => rfl, fun u => by
      have : Nonempty ((idFamily n).proj ⁻¹' {u}) := ⟨⟨u.1, rfl⟩⟩
      have : Subsingleton ((idFamily n).proj ⁻¹' {u}) :=
        ⟨fun a b => Subtype.ext ((congrArg Subtype.val a.2).trans (congrArg Subtype.val b.2).symm)⟩
      have : Subsingleton ((idFamily m).proj ⁻¹' {(⟨f u, trivial⟩ : (idFamily m).base)}) :=
        ⟨fun a b => Subtype.ext ((congrArg Subtype.val a.2).trans (congrArg Subtype.val b.2).symm)⟩
      exact isOpenEmbedding_of_subsingleton _,
      fun x v hv _ => (mfderiv_idFamily_proj_apply n x v).symm.trans hv⟩

/-- Value: the morphisms of `FEmb_0` between the identity families of `ℝⁿ` and `ℝᵐ` are the
smooth maps `ℝⁿ → ℝᵐ`, the maps of cartesian spaces. -/
theorem exists_hom_idFamily_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    (∃ φ : idFamily n ⟶ idFamily m, φ.total = f) ↔ ContMDiff (𝓡 n) (𝓡 m) ∞ f := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact φ.contMDiff_total
  · intro hf
    exact ⟨idFamilyHom f hf, rfl⟩

/-! ### Manifolds: `FEmb_d` over the point -/

/-- A map between sets that are everything is an open embedding exactly when the map of the
ambient spaces is. -/
theorem isOpenEmbedding_restrict_univ_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) {s : Set X} {t : Set Y} (hs : s = univ) (ht : t = univ) (h : MapsTo f s t) :
    IsOpenEmbedding (MapsTo.restrict f s t h) ↔ IsOpenEmbedding f := by
  subst hs ht
  have e : MapsTo.restrict f univ univ h = (Homeomorph.Set.univ Y).symm ∘ f ∘
      Homeomorph.Set.univ X := rfl
  rw [e]
  constructor
  · intro H
    have H' := ((Homeomorph.Set.univ Y).isOpenEmbedding.comp H).comp
      (Homeomorph.Set.univ X).symm.isOpenEmbedding
    have e' : f = (Homeomorph.Set.univ Y ∘ (Homeomorph.Set.univ Y).symm ∘ f ∘
        Homeomorph.Set.univ X) ∘ (Homeomorph.Set.univ X).symm := rfl
    rw [e']
    exact H'
  · intro H
    exact (Homeomorph.Set.univ Y).symm.isOpenEmbedding.comp
      (H.comp (Homeomorph.Set.univ X).isOpenEmbedding)

section OverPoint

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (0 + d))) M]
  [IsManifold (𝓡 (0 + d)) ∞ M] [T2Space M] [SecondCountableTopology M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (0 + d))) N]
  [IsManifold (𝓡 (0 + d)) ∞ N] [T2Space N] [SecondCountableTopology N]

/-- Value: over the point, `FEmb_d` is the category of `d`-dimensional manifolds and their smooth
open embeddings: a map `f : M → N` is a morphism from `M → pt` to `N → pt` exactly when it is
smooth, a topological open embedding and an immersion. -/
theorem exists_hom_overPoint_iff (f : M → N) :
    (∃ φ : overPoint d M ⟶ overPoint d N, φ.total = f) ↔
      ContMDiff (𝓡 (0 + d)) (𝓡 (0 + d)) ∞ f ∧ IsOpenEmbedding f ∧
        ∀ x, Function.Injective (mfderiv (𝓡 (0 + d)) (𝓡 (0 + d)) f x) := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := (WithLp.equiv 2 (Fin 0 → ℝ)).subsingleton
  have hsub' : Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := φ.isFiberwiseOpenEmbedding
    refine ⟨φ.contMDiff_total, ?_, fun x => ?_⟩
    · exact (isOpenEmbedding_restrict_univ_iff φ.total
        (eq_univ_of_forall fun x => Subsingleton.elim _ _)
        (eq_univ_of_forall fun x => Subsingleton.elim _ _) _).1 (h₂ ⟨0, trivial⟩)
    · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      exact h₃ x v (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _) hv
  · rintro ⟨hf, ho, hi⟩
    refine ⟨FEmb.Hom.mk (p := overPoint d M) (q := overPoint d N) f id hf contMDiff_id
      ⟨fun _ => rfl, fun u => ?_, fun x v _ hv => ?_⟩, rfl⟩
    · exact (isOpenEmbedding_restrict_univ_iff f
        (eq_univ_of_forall fun x => Subsingleton.elim _ _)
        (eq_univ_of_forall fun x => Subsingleton.elim _ _) _).2 ho
    · exact (injective_iff_map_eq_zero _).1 (hi x) v hv

/-- Example: a diffeomorphism of a `d`-dimensional manifold `M` onto an open subset `W` of a
`d`-dimensional manifold `N` is a morphism of `FEmb_d` from `M → pt` to `N → pt`. -/
theorem exists_hom_overPoint_of_diffeomorph (W : Opens N)
    (e : M ≃ₘ⟮𝓡 (0 + d), 𝓡 (0 + d)⟯ W) :
    ∃ φ : overPoint d M ⟶ overPoint d N, φ.total = fun x => (e x : N) := by
  refine (exists_hom_overPoint_iff _).2 ⟨contMDiff_subtype_val.comp e.contMDiff,
    W.isOpen.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding, fun x => ?_⟩
  have he : MDifferentiableAt (𝓡 (0 + d)) (𝓡 (0 + d)) e x :=
    e.contMDiff.mdifferentiableAt (by simp)
  have hs : MDifferentiableAt (𝓡 (0 + d)) (𝓡 (0 + d)) e.symm (e x) :=
    e.symm.contMDiff.mdifferentiableAt (by simp)
  rw [mfderiv_coe W e x he]
  have h := mfderiv_comp x hs he
  have hid : (e.symm ∘ e : M → M) = id := funext e.symm_apply_apply
  rw [hid, mfderiv_id] at h
  intro v w hvw
  have hv : v = mfderiv (𝓡 (0 + d)) (𝓡 (0 + d)) e.symm (e x)
      (mfderiv (𝓡 (0 + d)) (𝓡 (0 + d)) e x v) :=
    congrArg (fun L : TangentSpace (𝓡 (0 + d)) x →L[ℝ] TangentSpace (𝓡 (0 + d)) x => L v) h
  have hw : w = mfderiv (𝓡 (0 + d)) (𝓡 (0 + d)) e.symm (e x)
      (mfderiv (𝓡 (0 + d)) (𝓡 (0 + d)) e x w) :=
    congrArg (fun L : TangentSpace (𝓡 (0 + d)) x →L[ℝ] TangentSpace (𝓡 (0 + d)) x => L w) h
  exact hv.trans ((congrArg _ hvw).trans hw.symm)

end OverPoint

/-! ### The line -/

/-- The coordinate of the line `ℝ¹`. -/
def coord : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- The cube `x ↦ x³` of the line `ℝ¹`. -/
def cubeLine (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  coord.symm (coord x ^ 3)

theorem contMDiff_cubeLine : ContMDiff (𝓡 1) (𝓡 1) ∞ cubeLine :=
  contMDiff_iff_contDiff.2 (coord.symm.contDiff.comp (coord.contDiff.pow 3))

/-- The cube is a homeomorphism of the real line. -/
theorem isOpenEmbedding_cube : IsOpenEmbedding fun x : ℝ => x ^ 3 := by
  have hmono : StrictMono fun x : ℝ => x ^ 3 := Odd.strictMono_pow (by decide)
  have hcont : Continuous fun x : ℝ => x ^ 3 := by fun_prop
  have hsurj : Function.Surjective fun x : ℝ => x ^ 3 := by
    refine hcont.surjective (Filter.tendsto_pow_atTop (by norm_num)) ?_
    have h : (fun x : ℝ => x ^ 3) = fun x => -((-x) ^ 3) := by
      funext x
      ring
    rw [h]
    exact Filter.tendsto_neg_atTop_atBot.comp
      ((Filter.tendsto_pow_atTop (by norm_num)).comp Filter.tendsto_neg_atBot_atTop)
  exact (StrictMono.orderIsoOfSurjective _ hmono hsurj).toHomeomorph.isOpenEmbedding

/-- The cube of the line `ℝ¹` is a homeomorphism. -/
theorem isOpenEmbedding_cubeLine : IsOpenEmbedding cubeLine :=
  coord.symm.toHomeomorph.isOpenEmbedding.comp
    (isOpenEmbedding_cube.comp coord.toHomeomorph.isOpenEmbedding)

theorem surjective_cubeLine : Function.Surjective cubeLine := by
  intro y
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ^ 3 = coord y := by
    have hcont : Continuous fun x : ℝ => x ^ 3 := by fun_prop
    refine hcont.surjective (Filter.tendsto_pow_atTop (by norm_num)) ?_ (coord y)
    have h : (fun x : ℝ => x ^ 3) = fun x => -((-x) ^ 3) := by
      funext x
      ring
    rw [h]
    exact Filter.tendsto_neg_atTop_atBot.comp
      ((Filter.tendsto_pow_atTop (by norm_num)).comp Filter.tendsto_neg_atBot_atTop)
  refine ⟨coord.symm t, ?_⟩
  simp [cubeLine, ht]

/-- The derivative of the cube of the line vanishes at the origin. -/
theorem mfderiv_cubeLine_zero : mfderiv (𝓡 1) (𝓡 1) cubeLine 0 = 0 := by
  rw [mfderiv_eq_fderiv]
  have h1 := (hasDerivAt_pow 3 (coord 0)).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1))
    coord.hasFDerivAt
  have h2 : HasFDerivAt cubeLine _ 0 :=
    coord.symm.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 1)) h1
  rw [h2.fderiv]
  have hz : ((3 : ℕ) : ℝ) * coord 0 ^ (3 - 1) = 0 := by simp
  rw [hz, zero_smul, ContinuousLinearMap.comp_zero]
  rfl

/-- The derivative of the cube of the line at the origin is not injective. -/
theorem not_injective_mfderiv_cubeLine_zero :
    ¬ Function.Injective (mfderiv (𝓡 1) (𝓡 1) cubeLine 0) := by
  intro h
  rw [mfderiv_cubeLine_zero] at h
  have h1 : coord.symm 1 = (0 : EuclideanSpace ℝ (Fin 1)) :=
    h (a₁ := coord.symm 1) (a₂ := 0) rfl
  have h2 : (1 : ℝ) = 0 := by simpa using congrArg coord h1
  exact one_ne_zero h2

/-- A point of the line `ℝ¹` is not open. -/
theorem not_isOpen_singleton_zero : ¬ IsOpen ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by
  intro h
  have h' : IsOpen (coord.symm ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin 1)))) :=
    h.preimage coord.symm.continuous
  have e : coord.symm ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin 1))) = {0} := by
    ext t
    simp
  rw [e] at h'
  exact not_isOpen_singleton (0 : ℝ) h'

/-! ### Families that are not covering -/

/-- Non-example: the cube of the line is a morphism of `FEmb_0` from the identity family of `ℝ¹`
to itself whose map of total spaces is a homeomorphism; alone it is not a covering family, as it
is not an immersion. -/
theorem singleton_cubeLine_not_mem_precoverage :
    IsOpenEmbedding (idFamilyHom cubeLine contMDiff_cubeLine).total ∧
      Function.Surjective (idFamilyHom cubeLine contMDiff_cubeLine).total ∧
      Presieve.singleton (idFamilyHom cubeLine contMDiff_cubeLine) ∉
        FEmb.precoverage 0 (idFamily 1) :=
  ⟨isOpenEmbedding_cubeLine, surjective_cubeLine, fun h =>
    not_injective_mfderiv_cubeLine_zero ((h.1 Presieve.singleton.mk).2 0)⟩

/-- A family of morphisms whose maps of total spaces are homeomorphisms onto open subsets
covering the total space need not be a covering family: the maps must be immersions. -/
theorem exists_isOpenEmbedding_surjective_not_mem_precoverage :
    ∃ (p : FEmb 0) (R : Presieve p),
      (∀ ⦃q : FEmb 0⦄ ⦃φ : q ⟶ p⦄, R φ → IsOpenEmbedding φ.total) ∧
      (∀ x : p.total, ∃ (q : FEmb 0) (φ : q ⟶ p), R φ ∧ x ∈ range φ.total) ∧
      R ∉ FEmb.precoverage 0 p := by
  refine ⟨idFamily 1, Presieve.singleton (idFamilyHom cubeLine contMDiff_cubeLine), ?_, ?_,
    singleton_cubeLine_not_mem_precoverage.2.2⟩
  · intro q φ hφ
    obtain ⟨⟩ := hφ
    exact isOpenEmbedding_cubeLine
  · intro x
    exact ⟨_, _, Presieve.singleton.mk, surjective_cubeLine x⟩

/-- The inclusion of the origin into the line, a morphism of identity families. -/
def originHom : idFamily 0 ⟶ idFamily 1 :=
  idFamilyHom (fun _ => 0) contMDiff_const

/-- A family of immersions whose images cover the total space need not be a covering family:
the identity of the line together with the inclusion of a point, which is not open. -/
theorem exists_immersion_surjective_not_mem_precoverage :
    ∃ (p : FEmb 0) (R : Presieve p),
      (∀ ⦃q : FEmb 0⦄ ⦃φ : q ⟶ p⦄, R φ →
        ∀ x, Function.Injective (mfderiv (𝓡 (q.n + 0)) (𝓡 (p.n + 0)) φ.total x)) ∧
      (∀ x : p.total, ∃ (q : FEmb 0) (φ : q ⟶ p), R φ ∧ x ∈ range φ.total) ∧
      R ∉ FEmb.precoverage 0 p := by
  refine ⟨idFamily 1, fun q => {φ | Presieve.singleton (𝟙 (idFamily 1)) φ ∨
    Presieve.singleton originHom φ}, ?_, ?_, ?_⟩
  · rintro q φ (hφ | hφ)
    · obtain ⟨⟩ := hφ
      intro x
      have h : mfderiv (𝓡 1) (𝓡 1) (𝟙 (idFamily 1) : idFamily 1 ⟶ idFamily 1).total x =
          ContinuousLinearMap.id ℝ _ := mfderiv_id
      rw [h]
      exact Function.injective_id
    · obtain ⟨⟩ := hφ
      intro x
      have : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
        (WithLp.equiv 2 (Fin 0 → ℝ)).subsingleton
      exact Function.injective_of_subsingleton (α := EuclideanSpace ℝ (Fin 0)) _
  · intro x
    exact ⟨idFamily 1, 𝟙 _, Or.inl Presieve.singleton.mk, x, rfl⟩
  · intro h
    have h1 := (h.1 (φ := originHom) (Or.inr Presieve.singleton.mk)).1.isOpen_range
    have e : range originHom.total = {0} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        rfl
      · intro hy
        exact ⟨0, hy.symm⟩
    rw [e] at h1
    exact not_isOpen_singleton_zero h1

/-- A family of open embeddings need not be a covering family: the empty family on a nonempty
manifold. -/
theorem exists_isOpenEmbedding_not_mem_precoverage (d : ℕ) :
    ∃ (p : FEmb d) (R : Presieve p),
      (∀ ⦃q : FEmb d⦄ ⦃φ : q ⟶ p⦄, R φ → IsOpenEmbedding φ.total ∧
        ∀ x, Function.Injective (mfderiv (𝓡 (q.n + d)) (𝓡 (p.n + d)) φ.total x)) ∧
      R ∉ FEmb.precoverage d p := by
  refine ⟨overPoint d (EuclideanSpace ℝ (Fin (0 + d))), ⊥, fun q φ hφ => hφ.elim, fun h => ?_⟩
  exact ((bot_mem_precoverage_iff _).1 h).false (0 : EuclideanSpace ℝ (Fin (0 + d)))

/-! ### Morphisms and maps that are not morphisms -/

/-- Example: the translations of `ℝᵈ` are morphisms of `FEmb_d` over the point. -/
theorem exists_hom_overPoint_add (a : EuclideanSpace ℝ (Fin (0 + d))) :
    ∃ φ : overPoint d (EuclideanSpace ℝ (Fin (0 + d))) ⟶
        overPoint d (EuclideanSpace ℝ (Fin (0 + d))), φ.total = fun x => x + a := by
  refine (exists_hom_overPoint_iff _).2 ⟨contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const),
    (Homeomorph.addRight a).isOpenEmbedding, fun x => ?_⟩
  rw [mfderiv_eq_fderiv]
  have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (0 + d)) => x + a)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).add_const a
  rw [h.fderiv]
  exact Function.injective_id

/-- Non-example: a constant map of the line is smooth and is not a morphism of `FEmb_1` over
the point: it is not injective. -/
theorem not_exists_hom_overPoint_const :
    ¬ ∃ φ : overPoint 1 (EuclideanSpace ℝ (Fin (0 + 1))) ⟶
        overPoint 1 (EuclideanSpace ℝ (Fin (0 + 1))), φ.total = fun _ => 0 := by
  intro h
  have h1 := ((exists_hom_overPoint_iff _).1 h).2.1.injective
    (a₁ := (0 : EuclideanSpace ℝ (Fin 1))) (a₂ := coord.symm 1) rfl
  have h2 : (0 : ℝ) = 1 := by simpa using congrArg coord h1
  exact zero_ne_one h2

/-- Non-example: the cube of the line is a smooth homeomorphism and is not a morphism of
`FEmb_1` over the point: it is not an immersion. -/
theorem not_exists_hom_overPoint_cubeLine :
    ContMDiff (𝓡 1) (𝓡 1) ∞ cubeLine ∧ IsOpenEmbedding cubeLine ∧
      ¬ ∃ φ : overPoint 1 (EuclideanSpace ℝ (Fin (0 + 1))) ⟶
        overPoint 1 (EuclideanSpace ℝ (Fin (0 + 1))), φ.total = cubeLine :=
  ⟨contMDiff_cubeLine, isOpenEmbedding_cubeLine, fun h =>
    not_injective_mfderiv_cubeLine_zero (((exists_hom_overPoint_iff _).1 h).2.2 0)⟩

/-- A smooth bundle map need not be a morphism: a constant map of the line over the point. -/
theorem exists_bundleMap_not_hom :
    ∃ (p q : FEmb 1) (f : p.total → q.total) (g : p.base → q.base),
      ContMDiff (𝓡 (p.n + 1)) (𝓡 (q.n + 1)) ∞ f ∧ ContMDiff (𝓡 p.n) (𝓡 q.n) ∞ g ∧
      (∀ x, q.proj (f x) = g (p.proj x)) ∧ ¬ ∃ φ : p ⟶ q, φ.total = f ∧ φ.base = g := by
  refine ⟨overPoint 1 (EuclideanSpace ℝ (Fin (0 + 1))),
    overPoint 1 (EuclideanSpace ℝ (Fin (0 + 1))), fun _ => 0, id, contMDiff_const, contMDiff_id,
    fun _ => rfl, ?_⟩
  rintro ⟨φ, hφ, -⟩
  exact not_exists_hom_overPoint_const ⟨φ, hφ⟩

/-- A smooth bundle map that restricts to a homeomorphism of every fiber onto an open subset of
a fiber need not be a morphism: the cube of the line over the point is not an immersion. -/
theorem exists_fiberwise_homeomorph_not_hom :
    ∃ (p q : FEmb 1) (f : p.total → q.total) (g : p.base → q.base),
      ContMDiff (𝓡 (p.n + 1)) (𝓡 (q.n + 1)) ∞ f ∧ ContMDiff (𝓡 p.n) (𝓡 q.n) ∞ g ∧
      (∃ h : ∀ x, q.proj (f x) = g (p.proj x), ∀ u, IsOpenEmbedding
        (MapsTo.restrict f (p.proj ⁻¹' {u}) (q.proj ⁻¹' {g u})
          fun x hx => (h x).trans (congrArg g hx))) ∧
      ¬ ∃ φ : p ⟶ q, φ.total = f ∧ φ.base = g := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := (WithLp.equiv 2 (Fin 0 → ℝ)).subsingleton
  have hsub' : Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  refine ⟨overPoint 1 (EuclideanSpace ℝ (Fin (0 + 1))),
    overPoint 1 (EuclideanSpace ℝ (Fin (0 + 1))), cubeLine, id, contMDiff_cubeLine, contMDiff_id,
    ⟨fun _ => rfl, fun u => ?_⟩, ?_⟩
  · exact (isOpenEmbedding_restrict_univ_iff cubeLine
      (eq_univ_of_forall fun x => Subsingleton.elim _ _)
      (eq_univ_of_forall fun x => Subsingleton.elim _ _) _).2 isOpenEmbedding_cubeLine
  · rintro ⟨φ, hφ, -⟩
    exact not_exists_hom_overPoint_cubeLine.2.2 ⟨φ, hφ⟩

/-- A smooth bundle map that is an immersion along the fibers need not be a morphism: the map
from two points to one point, over the point, is not injective. -/
theorem exists_fiberwise_immersion_not_hom :
    ∃ (p q : FEmb 0) (f : p.total → q.total) (g : p.base → q.base),
      ContMDiff (𝓡 (p.n + 0)) (𝓡 (q.n + 0)) ∞ f ∧ ContMDiff (𝓡 p.n) (𝓡 q.n) ∞ g ∧
      (∀ x, q.proj (f x) = g (p.proj x)) ∧
      (∀ (x : p.total) (v : TangentSpace (𝓡 (p.n + 0)) x),
        mfderiv (𝓡 (p.n + 0)) (𝓡 p.n) p.proj x v = 0 →
          mfderiv (𝓡 (p.n + 0)) (𝓡 (q.n + 0)) f x v = 0 → v = 0) ∧
      ¬ ∃ φ : p ⟶ q, φ.total = f ∧ φ.base = g := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := (WithLp.equiv 2 (Fin 0 → ℝ)).subsingleton
  have hsub' : Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have hd : DiscreteTopology (discrete Bool).total := inferInstanceAs (DiscreteTopology Bool)
  refine ⟨discrete Bool, discrete PUnit, fun _ => PUnit.unit, id, contMDiff_of_discreteTopology,
    contMDiff_id, fun _ => rfl,
    fun x v _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _, ?_⟩
  rintro ⟨φ, hφ, -⟩
  have h := injOn_total_fiber φ ((discrete Bool).proj true) (x₁ := true) rfl (x₂ := false)
    (Subsingleton.elim (α := (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))) _ _)
    (Subsingleton.elim (α := PUnit) _ _)
  exact Bool.noConfusion h

/-- A morphism need not be an immersion, only an immersion along the fibers: a constant map of
the line is a morphism of identity families. -/
theorem exists_hom_not_injective_mfderiv :
    ∃ (p q : FEmb 0) (φ : p ⟶ q) (x : p.total),
      ¬ Function.Injective (mfderiv (𝓡 (p.n + 0)) (𝓡 (q.n + 0)) φ.total x) := by
  refine ⟨idFamily 1, idFamily 1, idFamilyHom (fun _ => 0) contMDiff_const, 0, fun h => ?_⟩
  have h0 : mfderiv (𝓡 1) (𝓡 1)
      (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : EuclideanSpace ℝ (Fin 1))) 0 = 0 := mfderiv_const
  have h1 : coord.symm 1 = (0 : EuclideanSpace ℝ (Fin 1)) :=
    h (a₁ := coord.symm 1) (a₂ := 0) ((congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) => L (coord.symm 1)) h0).trans
      (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => L 0) h0).symm)
  have h2 : (1 : ℝ) = 0 := by simpa using congrArg coord h1
  exact one_ne_zero h2

/-! ### The condition on bundle maps, for the trivial line bundle over the line -/

section Line

/-- The fiber of the second projection `F × B → B` over `u` is `F`. -/
def fiberSnd (F : Type*) {B : Type*} [TopologicalSpace F] [TopologicalSpace B] (u : B) :
    (Prod.snd ⁻¹' {u} : Set (F × B)) ≃ₜ F where
  toFun z := z.1.1
  invFun x := ⟨(x, u), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.2.symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := by fun_prop

/-- A bundle map `(x, u) ↦ (φ u x, g u)` of trivial bundles restricts on the fiber over `u` to
the map `φ u`. -/
theorem isOpenEmbedding_restrict_iff {F F' B B' : Type*} [TopologicalSpace F]
    [TopologicalSpace F'] [TopologicalSpace B] [TopologicalSpace B'] (φ : B → F → F')
    (g : B → B') (u : B)
    (h : MapsTo (fun z : F × B => (φ z.2 z.1, g z.2)) (Prod.snd ⁻¹' {u}) (Prod.snd ⁻¹' {g u})) :
    IsOpenEmbedding (MapsTo.restrict (fun z : F × B => (φ z.2 z.1, g z.2)) (Prod.snd ⁻¹' {u})
      (Prod.snd ⁻¹' {g u}) h) ↔ IsOpenEmbedding (φ u) := by
  have e : MapsTo.restrict (fun z : F × B => (φ z.2 z.1, g z.2)) (Prod.snd ⁻¹' {u})
      (Prod.snd ⁻¹' {g u}) h = (fiberSnd F' (g u)).symm ∘ φ u ∘ fiberSnd F u := by
    funext z
    apply Subtype.ext
    have hz : z.1.2 = u := z.2
    change (φ z.1.2 z.1.1, g z.1.2) = (φ u z.1.1, g u)
    rw [hz]
  rw [e]
  constructor
  · intro H
    have H' := ((fiberSnd F' (g u)).isOpenEmbedding.comp H).comp
      (fiberSnd F u).symm.isOpenEmbedding
    have e' : φ u = (fiberSnd F' (g u) ∘ (fiberSnd F' (g u)).symm ∘ φ u ∘ fiberSnd F u) ∘
        (fiberSnd F u).symm := by
      funext x
      simp
    rw [e']
    exact H'
  · intro H
    exact (fiberSnd F' (g u)).symm.isOpenEmbedding.comp (H.comp (fiberSnd F u).isOpenEmbedding)

/-- The derivative of the projection `ℝ × ℝ → ℝ` of the trivial line bundle is the projection:
the vectors tangent to the fibers are the `(a, 0)`. -/
theorem mfderiv_snd_apply (x : ℝ × ℝ) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : ℝ × ℝ → ℝ) x v = v.2 := by
  rw [mfderiv_eq_fderiv]
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fderiv

/-- The derivative of a bundle map `(x, u) ↦ (φ x, u)` at a point where `φ` has derivative `c`
sends the vector `(a, 0)` tangent to the fiber to `(c a, 0)`. -/
theorem mfderiv_fiberMap_apply {φ : ℝ → ℝ} {c : ℝ} (x : ℝ × ℝ) (hφ : HasDerivAt φ c x.1)
    (a : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ => (φ z.1, z.2)) x (a, 0) = (c * a, 0) := by
  have h₁ : HasFDerivAt (fun z : ℝ × ℝ => φ z.1) (c • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    hφ.comp_hasFDerivAt x hasFDerivAt_fst
  have h₂ := h₁.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  have h₃ : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ => (φ z.1, z.2)) x =
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    mfderiv_eq_fderiv.trans h₂.fderiv
  exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (a, 0)) h₃).trans (by simp)

/-- A bundle map `(x, u) ↦ (φ x, u)` of the trivial line bundle over the line, with `φ` an open
embedding of the line whose derivative vanishes nowhere, is a fiberwise open embedding. -/
theorem isFiberwiseOpenEmbedding_fiberMap {φ φ' : ℝ → ℝ} (hφ : IsOpenEmbedding φ)
    (hd : ∀ x, HasDerivAt φ (φ' x) x) (h₀ : ∀ x, φ' x ≠ 0) :
    FEmb.IsFiberwiseOpenEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd Prod.snd
      (fun z : ℝ × ℝ => (φ z.1, z.2)) id := by
  refine ⟨fun _ => rfl, fun u => ?_, fun x v hv hv' => ?_⟩
  · exact (isOpenEmbedding_restrict_iff (fun _ => φ) id u _).2 hφ
  · obtain ⟨a, b⟩ := v
    obtain rfl : b = 0 := (mfderiv_snd_apply x (a, b)).symm.trans hv
    have h := (mfderiv_fiberMap_apply x (hd x.1) a).symm.trans hv'
    have ha : a = 0 := (mul_eq_zero.1 (congrArg Prod.fst h)).resolve_left (h₀ x.1)
    exact congrArg (fun t : ℝ => (t, (0 : ℝ))) ha

/-- Example: the shear `(x, u) ↦ (x + u, u)` of the trivial line bundle over the line is a
fiberwise open embedding over the identity. -/
theorem isFiberwiseOpenEmbedding_shear :
    FEmb.IsFiberwiseOpenEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd Prod.snd
      (fun z : ℝ × ℝ => (z.1 + z.2, z.2)) id := by
  refine ⟨fun _ => rfl, fun u => ?_, fun x v hv hv' => ?_⟩
  · exact (isOpenEmbedding_restrict_iff (fun u x => x + u) id u _).2
      (Homeomorph.addRight u).isOpenEmbedding
  · have hL : HasFDerivAt (fun z : ℝ × ℝ => (z.1 + z.2, z.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
      (hasFDerivAt_fst.add hasFDerivAt_snd).prodMk hasFDerivAt_snd
    have h₃ : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ => (z.1 + z.2, z.2)) x =
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ) := mfderiv_eq_fderiv.trans hL.fderiv
    obtain ⟨a, b⟩ := v
    obtain rfl : b = 0 := (mfderiv_snd_apply x (a, b)).symm.trans hv
    have h : ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (a, 0) = (0 : ℝ × ℝ) :=
      (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (a, 0)) h₃).symm.trans hv'
    have ha : a = 0 := by simpa using congrArg Prod.fst h
    exact congrArg (fun t : ℝ => (t, (0 : ℝ))) ha

/-- Example: `(x, u) ↦ (eˣ, u)` is a fiberwise open embedding of the trivial line bundle over
the line into itself; every fiber is embedded as an open half line, not onto. -/
theorem isFiberwiseOpenEmbedding_exp :
    FEmb.IsFiberwiseOpenEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd Prod.snd
        (fun z : ℝ × ℝ => (Real.exp z.1, z.2)) id ∧
      ((0 : ℝ), (0 : ℝ)) ∉ range fun z : ℝ × ℝ => (Real.exp z.1, z.2) := by
  refine ⟨isFiberwiseOpenEmbedding_fiberMap ?_ Real.hasDerivAt_exp Real.exp_ne_zero, ?_⟩
  · have h : Real.exp = Subtype.val ∘ Real.expOrderIso := by
      funext x
      exact (Real.coe_expOrderIso_apply x).symm
    rw [h]
    exact isOpen_Ioi.isOpenEmbedding_subtypeVal.comp Real.expOrderIso.toHomeomorph.isOpenEmbedding
  · rintro ⟨z, hz⟩
    exact (Real.exp_pos z.1).ne' (congrArg Prod.fst hz)

/-- Example: `(x, u) ↦ (x, 0)` is a fiberwise open embedding over the constant map `u ↦ 0`;
it is not injective. -/
theorem isFiberwiseOpenEmbedding_collapse :
    FEmb.IsFiberwiseOpenEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd Prod.snd
        (fun z : ℝ × ℝ => (z.1, (0 : ℝ))) (fun _ => (0 : ℝ)) ∧
      ¬ Function.Injective fun z : ℝ × ℝ => (z.1, (0 : ℝ)) := by
  refine ⟨⟨fun _ => rfl, fun u => ?_, fun x v hv hv' => ?_⟩, fun h => ?_⟩
  · exact (isOpenEmbedding_restrict_iff (fun _ x => x) (fun _ => (0 : ℝ)) u _).2
      IsOpenEmbedding.id
  · have hL : HasFDerivAt (fun z : ℝ × ℝ => (z.1, (0 : ℝ)))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)) x :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_const (0 : ℝ) x)
    have h₃ : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ × ℝ => (z.1, (0 : ℝ))) x =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ) :=
      mfderiv_eq_fderiv.trans hL.fderiv
    obtain ⟨a, b⟩ := v
    obtain rfl : b = 0 := (mfderiv_snd_apply x (a, b)).symm.trans hv
    have h : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)) (a, 0) =
        (0 : ℝ × ℝ) :=
      (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (a, 0)) h₃).symm.trans hv'
    have ha : a = 0 := by simpa using congrArg Prod.fst h
    exact congrArg (fun t : ℝ => (t, (0 : ℝ))) ha
  · have := h (a₁ := ((0 : ℝ), (0 : ℝ))) (a₂ := ((0 : ℝ), (1 : ℝ))) rfl
    exact zero_ne_one (congrArg Prod.snd this)

/-- Non-example: `(x, u) ↦ (0, u)` is a bundle map over the identity which is constant on the
fibers. -/
theorem not_isFiberwiseOpenEmbedding_zero :
    ¬ FEmb.IsFiberwiseOpenEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd Prod.snd
      (fun z : ℝ × ℝ => ((0 : ℝ), z.2)) id := fun h => by
  have := injOn_fiber_of_isFiberwiseOpenEmbedding h (0 : ℝ)
    (show ((0 : ℝ), (0 : ℝ)) ∈ Prod.snd ⁻¹' {(0 : ℝ)} from rfl)
    (show ((1 : ℝ), (0 : ℝ)) ∈ Prod.snd ⁻¹' {(0 : ℝ)} from rfl) rfl
  exact zero_ne_one (congrArg Prod.fst this)

/-- Non-example: `(x, u) ↦ (x³, u)` restricts to a homeomorphism of every fiber onto a fiber,
and is not a fiberwise open embedding: it is not an immersion along the fiber at `x = 0`. -/
theorem not_isFiberwiseOpenEmbedding_cube :
    (∀ u : ℝ, IsOpenEmbedding (MapsTo.restrict (fun z : ℝ × ℝ => (z.1 ^ 3, z.2))
        (Prod.snd ⁻¹' {u}) (Prod.snd ⁻¹' {u}) fun _ hz => hz)) ∧
      ¬ FEmb.IsFiberwiseOpenEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) Prod.snd Prod.snd
        (fun z : ℝ × ℝ => (z.1 ^ 3, z.2)) id := by
  refine ⟨fun u => (isOpenEmbedding_restrict_iff (fun _ x => x ^ 3) id u _).2
    isOpenEmbedding_cube, fun h => ?_⟩
  have h₁ := mfderiv_fiberMap_apply (φ := fun x : ℝ => x ^ 3) ((0 : ℝ), (0 : ℝ))
    (hasDerivAt_pow 3 (0 : ℝ)) 1
  refine mfderiv_apply_ne_zero_of_isFiberwiseOpenEmbedding h ((0 : ℝ), (0 : ℝ))
    ((1 : ℝ), (0 : ℝ)) (mfderiv_snd_apply _ _) (fun h₀ => one_ne_zero (congrArg Prod.fst h₀))
    (h₁.trans ?_)
  norm_num
  rfl

/-- Non-example: the identity of the line is an open embedding and a bundle map from the
identity `ℝ → ℝ` to the map `ℝ → pt`; the fibers of the first are points, the fiber of the
second is the line, and a point is not open in the line. -/
theorem not_isFiberwiseOpenEmbedding_id_point :
    IsOpenEmbedding (id : ℝ → ℝ) ∧
      ¬ FEmb.IsFiberwiseOpenEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (fun _ : ℝ => PUnit.unit)
        id (fun _ : ℝ => PUnit.unit) := by
  refine ⟨IsOpenEmbedding.id, fun h => ?_⟩
  obtain ⟨W, hW, hWe⟩ := exists_isOpen_image_fiber_of_isFiberwiseOpenEmbedding h (0 : ℝ)
  have h0 : (0 : ℝ) ∈ W := by
    have : (0 : ℝ) ∈ id '' ((id : ℝ → ℝ) ⁻¹' {0}) := ⟨0, rfl, rfl⟩
    rw [hWe] at this
    exact this.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW 0 h0
  have hlt : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hm : ε / 2 ∈ W ∩ (fun _ : ℝ => PUnit.unit) ⁻¹' {PUnit.unit} := ⟨hball hlt, rfl⟩
  rw [← hWe] at hm
  obtain ⟨x, hx, hxe⟩ := hm
  have hx0 : x = 0 := hx
  have : ε / 2 = 0 := by rw [← hxe, hx0]; rfl
  exact (half_pos hε).ne' this

end Line

end Manifold.FEmbSanity

end
