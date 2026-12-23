/-
Torsors under smooth affine groups are trivial locally for the étale topology.
-/
import Canon.CharacterStack.Torsor.Sanity
import Canon.Lemmas.Checks.RingTheory.SmoothEtaleCovering
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.RingHom.Etale

/-!
# Torsors under smooth affine groups

A torsor under a smooth affine group scheme is smooth over its base, by descent along the torsor
itself, so it has a point, and with it a trivialisation, over an étale covering of the base.

## Main results

* `Checks.EtaleTorsor.smooth`
* `Checks.EtaleTorsor.exists_etale_isHom_trivial`
-/

universe u

open TensorProduct AffineGroup AffineGroup.Torsor

noncomputable section

namespace Checks.EtaleTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R]

/-- A torsor under a smooth group is smooth over its base. -/
theorem smooth [Algebra.Smooth k H] (P : Torsor k H R) : P.str.toRingHom.Smooth := by
  let _ : Algebra R P.carrier := P.str.toRingHom.toAlgebra
  have : IsScalarTower k R P.carrier := .of_algebraMap_eq fun c ↦ (P.str.commutes c).symm
  have : Module.FaithfullyFlat R P.carrier := P.faithfullyFlat
  let ρ : P.carrier →ₐ[R] P.carrier ⊗[k] H :=
    { P.coact.toRingHom with commutes' := P.coact_str }
  let can : P.carrier ⊗[R] P.carrier →ₐ[P.carrier] P.carrier ⊗[k] H :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) ρ fun _ _ ↦ Commute.all _ _
  let pr : P.carrier ⊗[k] P.carrier →ₐ[k] P.carrier ⊗[R] P.carrier :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := R) (S := R)).restrictScalars k)
      ((Algebra.TensorProduct.includeRight (R := R)).restrictScalars k) fun _ _ ↦ Commute.all _ _
  have hpr : ∀ x, can (pr x) = canonicalMap P.coact x := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [can, pr, canonicalMap, ρ]
  have hsurj : Function.Surjective pr := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩
    | tmul a b => exact ⟨a ⊗ₜ b, by simp [pr]⟩
  have hbij : Function.Bijective can := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hsurj z
      have hx : x ∈ RingHom.ker (canonicalMap P.coact) := (hpr x).symm.trans hz
      rw [P.ker_canonicalMap] at hx
      have hle : Ideal.span (Set.range fun r : R ↦
          P.str r ⊗ₜ[k] (1 : P.carrier) - (1 : P.carrier) ⊗ₜ[k] P.str r) ≤ RingHom.ker pr := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨r, rfl⟩
        have h1 : pr (P.str r ⊗ₜ 1) = algebraMap R (P.carrier ⊗[R] P.carrier) r := by
          simp only [pr, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
          rfl
        have h2 : pr (1 ⊗ₜ P.str r) = algebraMap R (P.carrier ⊗[R] P.carrier) r := by
          simp only [pr, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
          exact (Algebra.TensorProduct.includeRight :
            P.carrier →ₐ[R] P.carrier ⊗[R] P.carrier).commutes r
        exact (map_sub pr _ _).trans (sub_eq_zero.2 (h1.trans h2.symm))
      exact hle hx
    · obtain ⟨x, rfl⟩ := P.canonicalMap_surjective z
      exact ⟨pr x, hpr x⟩
  have : Algebra.Smooth P.carrier (P.carrier ⊗[R] P.carrier) :=
    .of_equiv (AlgEquiv.ofBijective can hbij).symm
  exact .of_smooth_tensorProduct_of_faithfullyFlat P.carrier

/-- A map of bases gives a map of trivial torsors. -/
theorem isHom_trivial_map {S : Type u} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) :
    IsHom f (trivial k H R) (trivial k H S) (Algebra.TensorProduct.map f (AlgHom.id k H)) := by
  refine ⟨fun r ↦ ?_, fun b ↦ ?_⟩
  · show Algebra.TensorProduct.map f (AlgHom.id k H) (r ⊗ₜ 1) = f r ⊗ₜ 1
    simp
  have key : ∀ (r : R) (t : H ⊗[k] H),
      Algebra.TensorProduct.map (Algebra.TensorProduct.map f (AlgHom.id k H)) (AlgHom.id k H)
          ((TensorProduct.assoc k R H H).symm (r ⊗ₜ t)) =
        (TensorProduct.assoc k S H H).symm (f r ⊗ₜ t) := fun r t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
  show trivialCoact k H S (Algebra.TensorProduct.map f (AlgHom.id k H) b) =
    Algebra.TensorProduct.map (Algebra.TensorProduct.map f (AlgHom.id k H)) (AlgHom.id k H)
      (trivialCoact k H R b)
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul r h => exact (key r (Coalgebra.comul h)).symm

/-- **Torsors under a smooth group are trivial locally for the étale topology**: over an étale
covering of the base there is a map from the trivial torsor. -/
theorem exists_etale_isHom_trivial [Algebra.Smooth k H] (P : Torsor k H R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (f : R →ₐ[k] S)
      (φ : P.carrier →ₐ[k] (trivial k H S).carrier),
      f.toRingHom.Etale ∧ f.toRingHom.FaithfullyFlat ∧ IsHom f P (trivial k H S) φ := by
  let _ : Algebra R P.carrier := P.str.toRingHom.toAlgebra
  have : IsScalarTower k R P.carrier := .of_algebraMap_eq fun c ↦ (P.str.commutes c).symm
  have : Module.FaithfullyFlat R P.carrier := P.faithfullyFlat
  have : Algebra.Smooth R P.carrier := smooth P
  obtain ⟨S, _, _, hE, hF, ⟨x⟩⟩ := SmoothEtale.exists_etale_section (R := R) (A := P.carrier)
    PrimeSpectrum.comap_surjective_of_faithfullyFlat
  let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun _ ↦ rfl
  have hx : (x.restrictScalars k).comp P.str = IsScalarTower.toAlgHom k R S :=
    AlgHom.ext fun r ↦ x.commutes r
  refine ⟨S, inferInstance, inferInstance, IsScalarTower.toAlgHom k R S,
    (Algebra.TensorProduct.map (x.restrictScalars k) (AlgHom.id k H)).comp P.coact,
    RingHom.etale_algebraMap.2 hE, RingHom.faithfullyFlat_algebraMap_iff.2 hF, ?_⟩
  rw [← hx]
  exact (isHom_coact P).comp (isHom_trivial_map (x.restrictScalars k))

end Checks.EtaleTorsor
