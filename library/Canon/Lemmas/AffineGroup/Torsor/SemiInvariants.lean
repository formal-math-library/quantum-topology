/-
Functions on affine torsors on which the group acts by a character.
-/
import Canon.Lemmas.AffineGroup.Torsor.Frame
import Canon.Lemmas.AffineGroup.Torsor.Hom

/-!
# Semi-invariant functions on affine torsors

The functions on an affine torsor over a local ring on which the group acts by a character are the
multiples of a unit.

## Main results

* `HopfAlgebra.AffineTorsor.exists_isUnit_coact_eq`: the unit.
* `HopfAlgebra.AffineTorsor.exists_algebraMap_mul_eq`: its multiples.
-/

open TensorProduct

universe u

/-- A character as a matrix. -/
theorem IsGroupLikeElem.isComatrix {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {χ : H}
    (hχ : IsGroupLikeElem k χ) : FDComod.IsComatrix (k := k) fun _ _ : Fin 1 ↦ χ :=
  ⟨fun _ _ ↦ by simp [hχ.comul_eq_tmul_self], fun i j ↦ by
    simp [hχ.counit_eq_one, Subsingleton.elim i j]⟩

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {χ : H}

/-- Maps of torsors keep the functions on which the group acts by a character. -/
theorem Hom.coact_apply {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (f : Hom ψ P P') {a : P.A} (ha : P.coaction.coact a = a ⊗ₜ χ) :
    P'.coaction.coact (f.toAlgHom a) = f.toAlgHom a ⊗ₜ χ := by
  refine (f.isEquivariant.apply a).symm.trans ?_
  rw [ha]
  rfl

/-- Functions with such an image under an injective map are of this kind. -/
theorem Hom.coact_eq_of_injective {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B}
    {P' : AffineTorsor k H B'} (f : Hom ψ P P') (hf : Function.Injective f.toAlgHom) {a : P.A}
    (ha : P'.coaction.coact (f.toAlgHom a) = f.toAlgHom a ⊗ₜ χ) : P.coaction.coact a = a ⊗ₜ χ :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := H) f.toAlgHom.toLinearMap hf
    ((f.isEquivariant.apply a).trans ha)

variable (P : AffineTorsor k H B)

/-- Multiples of functions on which the group acts by a character. -/
theorem coact_algebraMap_mul {a : P.A} (ha : P.coaction.coact a = a ⊗ₜ χ) (b : B) :
    P.coaction.coact (algebraMap B P.A b * a) = (algebraMap B P.A b * a) ⊗ₜ χ := by
  have h : P.coaction.coact (algebraMap B P.A b) = algebraMap B P.A b ⊗ₜ 1 :=
    P.isTorsor.isInvariantOver b
  rw [P.isAlgebraCoaction.coact_mul, ha, h, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Functions on which the group acts by one character are multiples of each unit among them. -/
theorem exists_algebraMap_mul_eq {e x : P.A} (hu : IsUnit e) (he : P.coaction.coact e = e ⊗ₜ χ)
    (hx : P.coaction.coact x = x ⊗ₜ χ) : ∃ b, algebraMap B P.A b * e = x := by
  obtain ⟨e', he'⟩ := hu.exists_left_inv
  have h1 : IsUnit (P.coaction.coact e) := hu.map P.isAlgebraCoaction.algHom
  have h2 : x * e' ∈ P.coaction.invariants := by
    refine RightComodule.mem_invariants.2 (h1.mul_right_cancel ?_)
    rw [← P.isAlgebraCoaction.coact_mul, mul_assoc, he', mul_one, hx, he,
      Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, he', mul_one, one_mul]
  obtain ⟨b, hb⟩ := P.isTorsor.mem_range_algebraMap h2
  exact ⟨b, by rw [hb, mul_assoc, he', mul_one]⟩

/-- **Over a local ring the group acts on a unit by each character.** -/
theorem exists_isUnit_coact_eq [IsLocalRing B] (hχ : IsGroupLikeElem k χ) :
    ∃ e, IsUnit e ∧ P.coaction.coact e = e ⊗ₜ χ := by
  have := P.isTorsor.faithfullyFlat
  have := P.isTorsor.finite_equivariantRows hχ.isComatrix
  have := P.isTorsor.projective_equivariantRows hχ.isComatrix
  let E := P.isAlgebraCoaction.equivariantRows (fun _ _ : Fin 1 ↦ χ) P.isTorsor.isInvariantOver
  have : Module.Free B E := Module.free_of_flat_of_isLocalRing
  let e : P.A ⊗[B] E ≃ₗ[P.A] Fin 1 → P.A :=
    .ofBijective _ (P.isTorsor.bijective_rowsMap hχ.isComatrix)
  have : Nontrivial P.A := (FaithfulSMul.algebraMap_injective B P.A).nontrivial
  have h1 : Module.finrank B E = 1 := by
    rw [← Module.finrank_baseChange (R := P.A) (M' := E), e.finrank_eq, Module.finrank_fin_fun]
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h1
  have h2 (z : P.A ⊗[B] E) : (v : Fin 1 → P.A) 0 ∣ e z 0 := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact dvd_add hx hy
    | tmul a w =>
      obtain ⟨b, rfl⟩ := hv w
      refine ⟨a * algebraMap B P.A b, ?_⟩
      refine (congrFun (P.isTorsor.rowsMap_tmul a (b • v)) 0).trans ?_
      show a * b • (v : Fin 1 → P.A) 0 = _
      rw [Algebra.smul_def]
      ring
  obtain ⟨z, hz⟩ := e.surjective 1
  refine ⟨(v : Fin 1 → P.A) 0, isUnit_of_dvd_one (by simpa [hz] using h2 z), ?_⟩
  simpa using (P.isAlgebraCoaction.mem_equivariantRows P.isTorsor.isInvariantOver).1 v.2 0

end HopfAlgebra.AffineTorsor
