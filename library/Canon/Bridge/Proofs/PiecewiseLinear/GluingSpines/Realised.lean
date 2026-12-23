/-
Realised dual spines up to PL homeomorphism.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.TwoThree

/-!
# Realisations of dual spines pass along PL homeomorphisms

A complex which is PL homeomorphic to a realised dual spine is one itself, so the moves of spines
on the two sides of a 2–3 move hold between any complexes PL homeomorphic to realised dual spines.

## Main results

* `TetrahedralGluing.IsSpineRealisation.exists_of_plEquiv`: realisations pass along.
* `TetrahedralGluing.IsTwoThreeMove.isSpineMove_of_plEquiv`: the moves for PL equivalent complexes.
-/

noncomputable section

open Set Geometry Canon Canon.GluingSpines
open Geometry.SimplicialComplex (IsSpineMoveTwoThree IsSpineMoveThreeTwo PLEquiv)

namespace TetrahedralGluing

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- A PL map of a complex is piecewise affine on its polyhedron. -/
theorem isPiecewiseAffineOn_of_isPLMap [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    {f : K.space → F} (hf : K.IsPLMap f) {g : E → F} (hg : ∀ x : K.space, g x = f x) :
    IsPiecewiseAffineOn g K.space := by
  obtain ⟨-, T, hT, hTK, haff⟩ := hf
  have := hT.to_subtype
  refine isPiecewiseAffineOn_of_finite_cover
    (fun s : T.faces ↦ (s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed)
    (by rw [← hTK, SimplicialComplex.space, biUnion_eq_iUnion]) fun s ↦ ?_
  obtain ⟨a, ha⟩ := haff s.1 s.2
  exact (isPiecewiseAffineOn_continuousAffineMap
    ⟨a, a.continuous_of_finiteDimensional⟩ _).congr fun x hx ↦
      (hg ⟨x, hx.1⟩).trans (ha ⟨x, hx.1⟩ hx.2)

variable {σ : Type} {A : TetrahedralGluing σ} {R : A.space → E} {P : SimplicialComplex ℝ E}

/-- A complex PL homeomorphic to a realised dual spine is a realised dual spine. -/
theorem IsSpineRealisation.exists_of_plEquiv [FiniteDimensional ℝ E]
    (hR : A.IsSpineRealisation R P) {X : SimplicialComplex ℝ G} (e : PLEquiv X P) :
    ∃ R', A.IsSpineRealisation R' X := by
  classical
  let g : E → G := fun x ↦ if hx : x ∈ P.space then (e.invFun ⟨x, hx⟩ : G) else 0
  have hg : ∀ x : P.space, g x = (e.invFun x : G) := fun x ↦ dif_pos x.2
  have hmaps : MapsTo R A.spineSet P.space := hR.image_eq ▸ mapsTo_image R _
  refine ⟨g ∘ R, fun x hx y hy he ↦ hR.injOn hx hy ?_, fun t ↦ ?_, ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, hg ⟨_, hmaps hx⟩, hg ⟨_, hmaps hy⟩] at he
    exact congrArg Subtype.val (e.toEquiv.symm.injective (Subtype.ext he))
  · refine (isPiecewiseAffineOn_of_isPLMap e.isPLMap_invFun hg).comp (hR.isPiecewiseAffineOn t)
      fun x hx ↦ hmaps ?_
    rw [A.spineSet_eq_iUnion]
    exact mem_iUnion.2 ⟨t, mem_image_of_mem _ hx⟩
  · rw [image_comp, hR.image_eq]
    refine subset_antisymm ?_ fun y hy ↦ ⟨_, (e.toFun ⟨y, hy⟩).2, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hg ⟨x, hx⟩ ▸ (e.invFun ⟨x, hx⟩).2
    · rw [hg]
      exact congrArg Subtype.val (e.left_inv ⟨y, hy⟩)

/-- A 2–3 move of gluings gives both moves of spines between complexes PL homeomorphic to realised
dual spines. -/
theorem IsTwoThreeMove.isSpineMove_of_plEquiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ H] [Finite σ] {σ' : Type}
    {B : TetrahedralGluing σ'} (h : A.IsTwoThreeMove B) (hR : A.IsSpineRealisation R P)
    {R' : B.space → F} {P' : SimplicialComplex ℝ F} (hR' : B.IsSpineRealisation R' P')
    {X : SimplicialComplex ℝ G} {Y : SimplicialComplex ℝ H} (eX : PLEquiv X P)
    (eY : PLEquiv Y P') : IsSpineMoveTwoThree X Y ∧ IsSpineMoveThreeTwo Y X := by
  obtain ⟨Q, hQ⟩ := hR.exists_of_plEquiv eX
  obtain ⟨Q', hQ'⟩ := hR'.exists_of_plEquiv eY
  exact h.isSpineMove hQ hQ'

end TetrahedralGluing
