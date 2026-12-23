import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportLocality

/-!
# Elements of the graded centre

A natural map `θ : 𝟭 ⟶ shiftFunctor C a` is an element of degree `a` of the graded centre when
its value at `X⟦s⟧` is, up to the sign `u s`, the shift of its value at `X` followed by the
interchange of the two shifts. Such families satisfy both hypotheses used for killed objects and
Koszul objects, so the objects they kill form a thick subcategory, which generates the objects on
which they are locally nilpotent.

* `CategoryTheory.ShiftedEndomorphism.exists_iso_of_graded`: commutation with every shift.
* `CategoryTheory.ShiftedEndomorphism.exists_unit_of_graded`: with the shift by its own degree.
* `CategoryTheory.ShiftedEndomorphism.killed_isTriangulated_of_graded`: the thick subcategory.
* `CategoryTheory.ShiftedEndomorphism.eq_zero_of_forall_killed_of_graded`: generation.
-/

namespace CategoryTheory.ShiftedEndomorphism

open Category Limits

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]

section One

variable {a : ℤ} {θ : 𝟭 C ⟶ shiftFunctor C a} {u : ℤ → ℤˣ}
  (hθ : ∀ (X : C) (s : ℤ),
    θ.app (X⟦s⟧) = u s • ((θ.app X)⟦s⟧' ≫ (shiftFunctorComm C a s).hom.app X))

include hθ in
/-- An element of the graded centre commutes with every shift up to a natural isomorphism. -/
lemma exists_iso_of_graded (s : ℤ) :
    ∃ c : shiftFunctor C a ⋙ shiftFunctor C s ≅ shiftFunctor C s ⋙ shiftFunctor C a,
      ∀ X, θ.app (X⟦s⟧) = (θ.app X)⟦s⟧' ≫ c.hom.app X := by
  refine ⟨⟨u s • (shiftFunctorComm C a s).hom, (u s)⁻¹ • (shiftFunctorComm C a s).inv, ?_, ?_⟩,
    fun X => ?_⟩
  · rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, mul_inv_cancel,
      Iso.hom_inv_id, one_smul]
  · rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, inv_mul_cancel,
      Iso.inv_hom_id, one_smul]
  · rw [hθ, ← Linear.comp_units_smul]
    rfl

include hθ in
/-- An element of the graded centre commutes with the shift by its own degree up to a sign. -/
lemma exists_unit_of_graded (X : C) : ∃ v : ℤˣ, θ.app (X⟦a⟧) = v • (θ.app X)⟦a⟧' :=
  ⟨u a, by rw [hθ, shiftFunctorComm_eq_refl, Iso.refl_hom, NatTrans.id_app]; simp⟩

end One

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C] {ι : Type*}
  {d : ι → ℤ} (θ : (i : ι) → 𝟭 C ⟶ shiftFunctor C (d i)) (u : ι → ℤ → ℤˣ)
  (hθ : ∀ (i : ι) (X : C) (s : ℤ), (θ i).app (X⟦s⟧) =
    u i s • (((θ i).app X)⟦s⟧' ≫ (shiftFunctorComm C (d i) s).hom.app X))

include hθ in
/-- The objects killed by powers of elements of the graded centre form a thick subcategory. -/
lemma killed_isTriangulated_of_graded : (killed θ).IsTriangulated :=
  killed_isTriangulated θ fun i => exists_iso_of_graded (hθ i)

include hθ in
/-- For finitely many elements of the graded centre, the killed objects of a triangulated
subcategory containing `S` detect the objects on which they are locally nilpotent from `S`. -/
theorem eq_zero_of_forall_killed_of_graded [Fintype ι] {S Q : ObjectProperty C} [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] (hS : S ≤ Q) {K : C} (hK : ∀ i, S ≤ locallyKilled (θ i) K)
    (hZ : ∀ Z, Q Z → killed θ Z → ∀ Y, IsShiftOf K Y → ∀ φ : Z ⟶ Y, φ = 0)
    {c : C} (hc : S c) {Y : C} (hY : IsShiftOf K Y) (f : c ⟶ Y) : f = 0 :=
  eq_zero_of_forall_killed θ hS (fun i => exists_iso_of_graded (hθ i))
    (fun i => exists_unit_of_graded (hθ i)) Finset.univ.toList
    (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) hK hZ hc hY f

end CategoryTheory.ShiftedEndomorphism
