import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.Cone
import Canon.Lemmas.DerivedGeometry.DGModule.Shift

/-!
# The quotient of a cone by the cells of its target

## Main results

* `DerivedGeometry.SemifreeModule.exists_isCellQuotient_cone_inr`
* `DerivedGeometry.SemifreeModule.exists_isCellQuotient_cone`
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} (M : SemifreeModule A)

/-- The cone of a map, modulo its target, is the shift of the source by one, generator by
generator. -/
theorem exists_isCellQuotient_cone_inr {N : SemifreeModule A}
    (f : M.toDGModule ⟶ N.toDGModule) :
    ∃ q : (cone f).toDGModule ⟶ (M.shift 1).toDGModule,
      IsCellQuotient (coneIncl f) q Sum.inl fun p => (Sum.inr p : N.basis ⊕ M.basis) := by
  let S := M.shift 1
  let K := cone f
  let v : M.basis → S.toDGModule.carrier := fun i => (S.gen i).val
  have hh : IsNullHomotopy f (0 : N.toDGModule ⟶ S.toDGModule) v := by
    refine ⟨fun i => S.gen_mem i, fun i => ?_⟩
    rw [show S.toDGModule.d (v i) = _ from S.d_gen i,
      show S.differential i = -((M.differential i).mapRange (Twist.twist A) (map_zero _)) by
        ext j
        simp [S, shift, shiftDifferential, suspend, Twist.twistPow]]
    have key : ∀ y : M.basis →₀ A.carrier,
        Finsupp.linearCombination A.carrier v y = y := fun y => by
      rw [Finsupp.linearCombination_apply]
      refine Eq.trans ?_ (Finsupp.sum_single y)
      exact Finsupp.sum_congr fun j _ => Finsupp.smul_single_one j _
    rw [key]
    exact neg_add_cancel ((M.differential i).mapRange (Twist.twist A) (map_zero _))
  exact ⟨coneLift f 0 v hh,
    { injective := Sum.inl_injective
      injective_section := Sum.inr_injective
      range_section := Set.compl_range_inl.symm
      degree := fun _ => rfl
      degree_section := fun _ => rfl
      map_gen := mapBasis_gen (M := N) (M' := K) _ _ _
      proj_incl := fun l => K.lift_gen _ _ _ (Sum.inl l : N.basis ⊕ M.basis)
      proj_gen := fun p => K.lift_gen _ _ _ (Sum.inr p : N.basis ⊕ M.basis) }⟩

/-- The cone of a map, modulo its target, is the shift of the source by one. -/
theorem exists_isCellQuotient_cone {N : SemifreeModule A} (f : M.toDGModule ⟶ N.toDGModule) :
    ∃ (q : (cone f).toDGModule ⟶ (M.shift 1).toDGModule)
      (e : (M.shift 1).basis → (cone f).basis),
      IsCellQuotient (coneIncl f) q Sum.inl e :=
  (M.exists_isCellQuotient_cone_inr f).imp fun _ hq => ⟨_, hq⟩

end DerivedGeometry.SemifreeModule
