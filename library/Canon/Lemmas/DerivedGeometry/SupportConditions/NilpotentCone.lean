import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroLocusFunctionals
import Canon.Lemmas.DerivedGeometry.SupportConditions.AffineConditions

/-!
# The nilpotent cone as a support condition

Let the point be cut out of itself by three equations that are zero: this is the derived
intersection of the origin of `sl₂` with itself.  Its singularities are the dual of `sl₂`, and the
nilpotent elements of the latter are a closed conical subset, so a support condition.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 1.1 and 12.

## Main results

* `Matrix.isNilpotent_traceless_iff`: nilpotent elements of `sl₂`.
* `DerivedGeometry.DG.exists_coordinates_koszul`: the singularities over the point.
* `DerivedGeometry.Prestack.exists_isConicalSupportCondition_nilpotentCone`
-/

universe u

open CategoryTheory CommDGAlgCat

/-- An element of `sl₂` is nilpotent exactly when its determinant vanishes. -/
theorem Matrix.isNilpotent_traceless_iff {K : Type*} [CommRing K] [IsDomain K] (a b c : K) :
    IsNilpotent !![a, b; c, -a] ↔ a ^ 2 + b * c = 0 := by
  have h : !![a, b; c, -a] ^ 2 = (a ^ 2 + b * c) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h0 => ⟨2, by rw [h, h0, zero_smul]⟩⟩
  have hn' : ((a ^ 2 + b * c) • (1 : Matrix (Fin 2) (Fin 2) K)) ^ n = 0 := by
    rw [← h, ← pow_mul, mul_comm, pow_mul, hn, zero_pow two_ne_zero]
  rw [smul_pow, one_pow] at hn'
  have h0 := congrFun (congrFun hn' 0) 0
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  exact IsNilpotent.eq_zero ⟨n, h0⟩

noncomputable section

namespace DerivedGeometry

namespace DG

section Quadric

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
  (ξ η ζ : DegreeTwoClass R)

/-- A quadratic function on the singularities. -/
def quadric : SingularityRing R :=
  SymmetricAlgebra.ι _ _ ξ ^ 2 + SymmetricAlgebra.ι _ _ η * SymmetricAlgebra.ι _ _ ζ

theorem quadric_mem_degreePart : quadric ξ η ζ ∈ degreePart R 2 := by
  rw [quadric, degreePart, sq, sq]
  exact add_mem (Submodule.mul_mem_mul ⟨ξ, rfl⟩ ⟨ξ, rfl⟩) (Submodule.mul_mem_mul ⟨η, rfl⟩ ⟨ζ, rfl⟩)

/-- It vanishes at the point of a functional exactly when its value there is zero. -/
theorem quadric_mem_functionalPoint_iff {K : Type u} [CommRing K] [IsDomain K]
    {ev : zeroHomology R →+* K} (A : singularityFunctionals ev) :
    quadric ξ η ζ ∈ (functionalPoint ev A).asIdeal ↔ A.1 ξ ^ 2 + A.1 η * A.1 ζ = 0 := by
  let _ : Algebra (zeroHomology R) K := ev.toAlgebra
  let l : DegreeTwoClass R →ₗ[zeroHomology R] K :=
    { toFun := A.1, map_add' := map_add A.1, map_smul' := A.2 }
  have hl (χ) : (SymmetricAlgebra.lift l).toRingHom (SymmetricAlgebra.ι _ _ χ) = A.1 χ :=
    SymmetricAlgebra.lift_ι_apply l χ
  show (SymmetricAlgebra.lift l).toRingHom _ = 0 ↔ _
  rw [quadric, map_add, map_pow, map_mul, hl, hl, hl]

end Quadric

/-- On a derived intersection in the point the equations are coordinates of the singularities. -/
theorem exists_coordinates_koszul {F : Type u} [Field F] [CharZero F] {m : ℕ}
    {f : Fin m → MvPolynomial (Fin 0) F} {B : CommDGAlgCat.{u} F} [Fact (IsSemifree B)]
    (hB : B = Koszul.algebra f) :
    ∃ c : Fin m → DegreeTwoClass B, ∀ {K : Type u} [Field K] (ev : zeroHomology B →+* K)
      (x : Fin m → K), ∃! A : singularityFunctionals ev, ∀ i, A.1 (c i) = x i := by
  classical
  subst hB
  obtain ⟨e⟩ := exists_degreeTwoClass_equiv_jacobian f
  let H := (Koszul.algebra f).zeroHomology
  let s : Set (Fin m → H) := Set.range fun l j =>
    Presentation.classMap (Koszul.coordinate f) (MvPolynomial.pderiv l (f j))
  let c : Fin m → DegreeTwoClass (Koszul.algebra f) := fun j =>
    e (Submodule.Quotient.mk (Pi.single j 1))
  have hc : Fintype.linearCombination H c = e.toLinearMap.comp (Submodule.span H s).mkQ :=
    LinearMap.pi_ext' fun j => LinearMap.ext_ring
      ((Fintype.linearCombination_apply_single H c j (1 : H)).trans (one_smul H (c j)))
  have hsurj : Function.Surjective (Fintype.linearCombination H c) := by
    rw [hc]
    exact e.surjective.comp (Submodule.mkQ_surjective _)
  have hker : LinearMap.ker (Fintype.linearCombination H c) = Submodule.span H s := by
    rw [hc, LinearEquiv.ker_comp, Submodule.ker_mkQ]
  refine ⟨c, fun {K} _ ev x => existsUnique_of_exists_of_unique ?_ fun A B hA hB =>
    singularityFunctionals_ext_of_surjective hsurj fun i => (hA i).trans (hB i).symm⟩
  exact (exists_singularityFunctionals_apply_eq_iff hsurj hker x).2
    (Set.forall_mem_range.2 fun l => l.elim0)

end DG

namespace Prestack

open DG

variable {F : Type u} [Field F] [CharZero F]

/-- On a quasi-smooth affine of finite type three classes of degree two give a support condition:
the points at which their values are those of a nilpotent element of `sl₂`. -/
theorem exists_isConicalSupportCondition_quadric {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
    (hR : Algebra.FiniteType F R.1.zeroHomology ∧ IsQuasiSmoothAlgebra R)
    (ξ η ζ : DegreeTwoClass R.1) :
    ∃ N : SupportCondition (Spec ((toAnimated F).app _ (algebraVertex R))),
      IsConicalSupportCondition _ N ∧ ∀ {K : Type u} [Field K] (ev : R.1.zeroHomology →+* K)
        (A : singularityFunctionals ev), functionalPoint ev A ∈
            N ⟨_, Spec.dgIdentityPoint_mem_smoothPoints (algebraVertex R)⟩ ↔
          IsNilpotent !![A.1 ξ, A.1 η; A.1 ζ, -A.1 ξ] := by
  obtain ⟨N, hC⟩ := (SupportCondition.bijective_apply_spec hR).2
    (PrimeSpectrum.zeroLocus {quadric ξ η ζ})
  refine ⟨N, (isConicalSupportCondition_spec_iff hR).2 ((congrArg IsConicClosed hC).mpr
    (isConicClosed_zeroLocus _ (by
      rintro _ rfl
      exact ⟨2, quadric_mem_degreePart _ _ _⟩))), fun {K} _ ev A => ?_⟩
  exact ((Set.ext_iff.1 hC _).trans Set.singleton_subset_iff).trans
    ((quadric_mem_functionalPoint_iff ξ η ζ A).trans
      (Matrix.isNilpotent_traceless_iff _ _ _).symm)

/-- **The nilpotent cone as a support condition**: the points of the singularities are given by
elements of the dual of `sl₂`, and those of nilpotent ones are in it. -/
theorem exists_isConicalSupportCondition_nilpotentCone {f : Fin 3 → MvPolynomial (Fin 0) F}
    {R : {R : CommDGAlgCat.{u} F // IsSemifree R}} (hR : R.1 = Koszul.algebra f) :
    ∃ (c : Fin 3 → DegreeTwoClass R.1)
      (N : SupportCondition (Spec ((toAnimated F).app _ (algebraVertex R)))),
      IsConicalSupportCondition _ N ∧ ∀ {K : Type u} [Field K] (ev : R.1.zeroHomology →+* K),
        (∀ x : Fin 3 → K, ∃! A : singularityFunctionals ev, ∀ i, A.1 (c i) = x i) ∧
          ∀ A : singularityFunctionals ev, functionalPoint ev A ∈
              N ⟨_, Spec.dgIdentityPoint_mem_smoothPoints (algebraVertex R)⟩ ↔
            IsNilpotent !![A.1 (c 0), A.1 (c 1); A.1 (c 2), -A.1 (c 0)] := by
  obtain ⟨c, hc⟩ := exists_coordinates_koszul hR
  have h : Algebra.FiniteType F R.1.zeroHomology ∧ IsQuasiSmoothAlgebra R := by
    obtain ⟨_, _⟩ := R
    subst hR
    exact ⟨.of_surjective (Presentation.classMap (Koszul.coordinate f)) (Koszul.classMap_surjective f),
      isPerfectOfTorAmplitude_koszul f⟩
  obtain ⟨N, hN, hC⟩ := exists_isConicalSupportCondition_quadric h (c 0) (c 1) (c 2)
  exact ⟨c, N, hN, fun {K} _ ev => ⟨hc ev, hC ev⟩⟩

end Prestack

end DerivedGeometry

end
