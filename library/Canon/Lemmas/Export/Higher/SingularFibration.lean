import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.Topology.SimplexLift
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# The singular complex of a Serre fibration is a Kan fibration

A lifting problem of a horn against the singular complex of a map `p` is a lifting problem of the
union of all faces but one of a simplex against `p`. Permuting the vertices moves the missing
face to the one opposite to the vertex `0`, where a Serre fibration lifts.

## Main results

* `Export.SingularFibration.fibration_toSSet_map`: the fibration.
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace Export.SingularFibration

/-- The homeomorphism of the simplex that permutes its coordinates. -/
def permute {n : ℕ} (e : Equiv.Perm (Fin n)) : stdSimplex ℝ (Fin n) ≃ₜ stdSimplex ℝ (Fin n) where
  toFun := stdSimplex.map e
  invFun := stdSimplex.map e.symm
  left_inv x := by simp [stdSimplex.map_comp_apply]
  right_inv x := by simp [stdSimplex.map_comp_apply]
  continuous_toFun := stdSimplex.continuous_map _
  continuous_invFun := stdSimplex.continuous_map _

/-- The coordinates of a permuted point. -/
theorem permute_apply {n : ℕ} (e : Equiv.Perm (Fin n)) (x : stdSimplex ℝ (Fin n)) (k : Fin n) :
    permute e x (e k) = x k := by
  classical
  change stdSimplex.map e x (e k) = x k
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single k]
  · intro b hb hbk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact absurd (e.injective hb) hbk
  · intro h
    simp at h

/-- A Serre fibration lifts a map of a simplex relative to the union of its faces other than
the one opposite to any vertex `i`. -/
theorem exists_lift_rel_faces {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {p : C(X, B)}
    (hp : DeltaGeneratedQuillen.IsSerreFibration p) {n : ℕ} (i : Fin (n + 2))
    (f : C(stdSimplex ℝ (Fin (n + 2)), B)) (τ : C(stdSimplex ℝ (Fin (n + 2)), X))
    (h : ∀ x : stdSimplex ℝ (Fin (n + 2)), (∃ j, j ≠ i ∧ x j = 0) → p (τ x) = f x) :
    ∃ g : C(stdSimplex ℝ (Fin (n + 2)), X),
      (∀ x : stdSimplex ℝ (Fin (n + 2)), (∃ j, j ≠ i ∧ x j = 0) → g x = τ x) ∧ p.comp g = f := by
  let e := Equiv.swap 0 i
  let P := permute e
  have hP : ∀ x : stdSimplex ℝ (Fin (n + 2)),
      (∃ j, j ≠ (0 : Fin (n + 2)) ∧ x.1 j = 0) ↔ ∃ j, j ≠ i ∧ P x j = 0 := by
    intro x
    constructor
    · rintro ⟨j, hj, hx⟩
      refine ⟨e j, fun h => hj (e.injective (h.trans (Equiv.swap_apply_left 0 i).symm)), ?_⟩
      rw [permute_apply]
      exact hx
    · rintro ⟨j, hj, hx⟩
      obtain ⟨k, rfl⟩ := e.surjective j
      rw [permute_apply] at hx
      exact ⟨k, fun h => hj (by rw [h]; exact Equiv.swap_apply_left 0 i), hx⟩
  obtain ⟨g, hg, hpg⟩ := stdSimplex.exists_lift_rel_horn hp (f.comp (P : C(stdSimplex ℝ (Fin (n + 2)), stdSimplex ℝ (Fin (n + 2)))))
    ((τ.comp (P : C(stdSimplex ℝ (Fin (n + 2)), stdSimplex ℝ (Fin (n + 2))))).comp
      ⟨Subtype.val, continuous_subtype_val⟩)
    fun x => h (P x.1) ((hP x.1).1 x.2)
  refine ⟨g.comp (P.symm : C(_, _)), fun x hx => ?_, ContinuousMap.ext fun x => ?_⟩
  · have hx' : ∃ j, j ≠ (0 : Fin (n + 2)) ∧ (P.symm x).1 j = 0 :=
      (hP _).2 (by rw [P.apply_symm_apply]; exact hx)
    exact (hg ⟨P.symm x, hx'⟩).trans (congrArg τ (P.apply_symm_apply x))
  · exact (DFunLike.congr_fun hpg (P.symm x)).trans (congrArg f (P.apply_symm_apply x))

/-- The singular complex of a Serre fibration is a Kan fibration. -/
theorem fibration_toSSet_map {R B : TopCat.{u}} (p : R ⟶ B)
    (hp : DeltaGeneratedQuillen.IsSerreFibration p.hom) :
    Fibration (TopCat.toSSet.map p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A C j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.hornFilling t
  let M : ∀ {Z : TopCat.{u}}, ((Δ[n + 1] : SSet.{u}) ⟶ TopCat.toSSet.obj Z) →
      C(stdSimplex ℝ (Fin (n + 2)), Z) := fun {Z} s =>
    TopCat.toSSetObjEquiv Z (op ⦋n + 1⦌) (SSet.yonedaEquiv s)
  -- the restriction to a face
  have face : ∀ {Z : TopCat.{u}} (s : (Δ[n + 1] : SSet.{u}) ⟶ TopCat.toSSet.obj Z) (k : Fin (n + 2))
      (w : stdSimplex ℝ (Fin (n + 1))),
      TopCat.toSSetObjEquiv Z (op ⦋n⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ k ≫ s)) w =
        M s (stdSimplex.map k.succAbove w) := fun {Z} s k w => by
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquiv_δ_apply]
  obtain ⟨g, hg, hpg⟩ := exists_lift_rel_faces hp i (M b) (M φ) fun x ⟨k, hk, hx⟩ => by
    obtain ⟨w, rfl⟩ : ∃ w, stdSimplex.map k.succAbove w = x :=
      ⟨_, SingularKan.map_faceProj k x hx⟩
    have e : SSet.stdSimplex.δ k ≫ φ ≫ TopCat.toSSet.map p = SSet.stdSimplex.δ k ≫ b := by
      rw [← SSet.horn.ι_ι_assoc i k hk, ← SSet.horn.ι_ι_assoc i k hk, ← reassoc_of% hφ, sq.w]
    rw [← face b k w, ← e, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (p : R → B) (face φ k w).symm
  let L : (Δ[n + 1] : SSet.{u}) ⟶ TopCat.toSSet.obj R :=
    SSet.yonedaEquiv.symm ((TopCat.toSSetObjEquiv R (op ⦋n + 1⦌)).symm g)
  have hL : M L = g := by simp [M, L]
  refine CommSq.HasLift.mk' ⟨L, SSet.horn.hom_ext _ _ fun k hk => ?_, ?_⟩
  · rw [hφ]
    rw [← SSet.horn.yonedaEquiv_ι i k hk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    apply congrArg SSet.yonedaEquiv
    apply SSet.yonedaEquiv.injective
    apply (TopCat.toSSetObjEquiv R (op ⦋n⦌)).injective
    refine ContinuousMap.ext fun w => ?_
    rw [SSet.horn.ι_ι_assoc, SSet.horn.ι_ι_assoc, face, face, hL]
    exact hg _ ⟨k, hk, SingularKan.map_succAbove_apply_self k w⟩
  · apply SSet.yonedaEquiv.injective
    apply (TopCat.toSSetObjEquiv B (op ⦋n + 1⦌)).injective
    refine ContinuousMap.ext fun x => ?_
    rw [SSet.yonedaEquiv_comp]
    exact (congrArg (p : R → B) (DFunLike.congr_fun hL x)).trans (DFunLike.congr_fun hpg x)

end Export.SingularFibration
