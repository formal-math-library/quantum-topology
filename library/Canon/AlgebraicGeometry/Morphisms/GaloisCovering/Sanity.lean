import Canon.AlgebraicGeometry.Morphisms.GaloisCovering
import Canon.AlgebraicGeometry.Group.Torsor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry

section GaloisAlgebra

variable {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

/-- The Galois homomorphism sends `b ⊗ b'` to `(b · g(b'))_g` (the left factor is not moved by
`G`). Checks `nt-def-galois-algebra`. -/
@[simp]
theorem Algebra.galoisTensorHom_tmul (b b' : B) (g : G) :
    Algebra.galoisTensorHom A B G (b ⊗ₜ b') g = b * g • b' := by
  simp [Algebra.galoisTensorHom]

/-- The zero ring is not a Galois algebra over a nonzero ring (`Spec B = ∅` does not cover
`Spec A`), whatever the group. Checks `nt-def-galois-algebra`. -/
theorem IsGaloisAlgebra.not_of_subsingleton [Finite G] [Nontrivial A] [Subsingleton B] :
    ¬ IsGaloisAlgebra G A B := by
  intro h
  have := h.faithfullyFlat
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  refine Module.FaithfullyFlat.submodule_ne_top (M := B) hm (eq_top_iff.2 fun x _ => ?_)
  rw [Subsingleton.elim x 0]
  exact Submodule.zero_mem _

end GaloisAlgebra

section TrivialAction

variable (A : Type*) [CommRing A]

/-- The trivial action of the group of order two on a ring (a helper for a non-instance). -/
local instance trivialC2Action : MulSemiringAction (Multiplicative (ZMod 2)) A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- The trivial action commutes with `A`. -/
local instance trivialC2Action_smulCommClass : SMulCommClass (Multiplicative (ZMod 2)) A A :=
  ⟨fun _ _ _ => rfl⟩

/-- A nonzero ring with the trivial action of the group of order two is not a Galois algebra over
itself: `A ⊗_A A = A` cannot fill `A × A`. Checks `nt-def-galois-algebra`. -/
theorem IsGaloisAlgebra.not_trivialC2 [Nontrivial A] :
    ¬ IsGaloisAlgebra (Multiplicative (ZMod 2)) A A := by
  intro h
  have key : ∀ x : A ⊗[A] A, Algebra.galoisTensorHom A A (Multiplicative (ZMod 2)) x
      (.ofAdd 1) = Algebra.galoisTensorHom A A (Multiplicative (ZMod 2)) x 1 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [Algebra.galoisTensorHom_tmul]; rfl
    | add x y hx hy => simp [hx, hy]
  obtain ⟨x, hx⟩ := h.bijective_galoisTensorHom.2 (Pi.single 1 1)
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have := key x
  rw [hx, Pi.single_eq_of_ne hne, Pi.single_eq_same] at this
  exact zero_ne_one this

end TrivialAction

namespace IsGalois

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Example (Milne, Remark 6.9): a finite extension `L/K` is Galois iff `L` is a Galois
`K`-algebra under `Gal(L/K)`. -/
theorem iff_isGaloisAlgebra : IsGalois K L ↔ IsGaloisAlgebra Gal(L/K) K L := by
  constructor
  · intro _
    exact ⟨inferInstance, (IsGalois.tensorEquivPi K L).bijective⟩
  · intro h
    classical
    have : Fintype Gal(L/K) := Fintype.ofFinite _
    have hr := (AlgEquiv.ofBijective _ h.bijective_galoisTensorHom).toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card,
      ← Nat.card_eq_fintype_card] at hr
    exact IsGalois.of_card_aut_eq_finrank K L hr.symm

variable [IsGalois K L]

/-- `L ⊗_K L ≃ ∏_σ L` sends `a ⊗ b` to `(a · σ(b))_σ`, not `(a · σ⁻¹(b))_σ`.
Checks `nt-con-identification-of-s-and-s-with-s-g-in-the-galois-case`. -/
@[simp]
theorem tensorEquivPi_tmul (a b : L) (σ : Gal(L/K)) :
    tensorEquivPi K L (a ⊗ₜ b) σ = a * σ b := by
  show Algebra.galoisTensorHom K L Gal(L/K) (a ⊗ₜ b) σ = a * σ b
  simp

/-- On the `σ`-th copy of `Spec L`, the identification `S' × G ≅ S' ×_S S'` followed by the first
projection is the identity. Checks
`nt-con-identification-of-s-and-s-with-s-g-in-the-galois-case`. -/
theorem sigmaSpecIsoPullback_fst (σ : Gal(L/K)) :
    Sigma.ι (fun _ : Gal(L/K) => Spec (.of L)) σ ≫ (sigmaSpecIsoPullback K L).hom ≫
      pullback.fst _ _ = 𝟙 _ := by
  simp only [sigmaSpecIsoPullback, Iso.trans_hom, asIso_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_hom,
    Category.assoc, pullbackSpecIso_inv_fst, ι_sigmaSpec_assoc]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp

/-- On the `σ`-th copy of `Spec L`, the identification followed by the second projection is
`Spec σ`: the copy `S' × {σ}` maps by `(id, σ)`. Checks
`nt-con-identification-of-s-and-s-with-s-g-in-the-galois-case`. -/
theorem sigmaSpecIsoPullback_snd (σ : Gal(L/K)) :
    Sigma.ι (fun _ : Gal(L/K) => Spec (.of L)) σ ≫ (sigmaSpecIsoPullback K L).hom ≫
      pullback.snd _ _ = Spec.map (CommRingCat.ofHom (σ : L →+* L)) := by
  simp only [sigmaSpecIsoPullback, Iso.trans_hom, asIso_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_hom,
    Category.assoc, pullbackSpecIso_inv_snd, ι_sigmaSpec_assoc]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  simp

/-- `L ⊗_K (L ⊗_K L) ≃ ∏_{σ, τ} L` sends `a ⊗ (b ⊗ c)` to `(a · τ(b) · τσ(c))_{σ, τ}`.
Checks `nt-con-identification-of-s-and-s-with-s-g-in-the-galois-case`. -/
theorem tripleTensorEquivPi_tmul (a b c : L) (σ τ : Gal(L/K)) :
    tripleTensorEquivPi K L (a ⊗ₜ (b ⊗ₜ c)) σ τ = a * τ b * τ (σ c) := by
  simp [tripleTensorEquivPi, mul_assoc]

/-- On the `(σ, τ)`-th copy of `Spec L`, the identification `S' × G × G ≅ S' ×_S (S' ×_S S')`
followed by the first projection is the identity. Checks
`nt-con-identification-of-s-and-s-with-s-g-in-the-galois-case`. -/
theorem sigmaSpecIsoPullbackPullback_fst (σ τ : Gal(L/K)) :
    Sigma.ι (fun _ : Gal(L/K) × Gal(L/K) => Spec (.of L)) (σ, τ) ≫
      (sigmaSpecIsoPullbackPullback K L).hom ≫ pullback.fst _ _ = 𝟙 _ := by
  simp only [sigmaSpecIsoPullbackPullback, Iso.trans_hom, asIso_hom, Functor.mapIso_hom,
    Iso.op_hom, RingEquiv.toCommRingCatIso_hom, Scheme.Spec_map, Quiver.Hom.unop_op, Iso.symm_hom,
    Category.assoc, pullback.lift_fst, Category.comp_id, pullbackSpecIso_inv_fst,
    ι_sigmaSpec_assoc]
  simp only [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  change tripleTensorEquivPi K L (x ⊗ₜ 1) σ τ = x
  simp only [Algebra.TensorProduct.one_def, tripleTensorEquivPi_tmul, map_one, mul_one]

/-- On the `(σ, τ)`-th copy of `Spec L`, the identification followed by the second projection
`S''' → S'` is `Spec τ`. Checks `nt-con-identification-of-s-and-s-with-s-g-in-the-galois-case`. -/
theorem sigmaSpecIsoPullbackPullback_snd_fst (σ τ : Gal(L/K)) :
    Sigma.ι (fun _ : Gal(L/K) × Gal(L/K) => Spec (.of L)) (σ, τ) ≫
      (sigmaSpecIsoPullbackPullback K L).hom ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (τ : L →+* L)) := by
  simp only [sigmaSpecIsoPullbackPullback, Iso.trans_hom, asIso_hom, Functor.mapIso_hom,
    Iso.op_hom, RingEquiv.toCommRingCatIso_hom, Scheme.Spec_map, Quiver.Hom.unop_op, Iso.symm_hom,
    Category.assoc, pullback.lift_snd_assoc, pullbackSpecIso_inv_fst, pullbackSpecIso_inv_snd_assoc,
    ι_sigmaSpec_assoc]
  simp only [← Spec.map_comp]
  congr 1
  ext x
  change tripleTensorEquivPi K L (1 ⊗ₜ (x ⊗ₜ 1)) σ τ = τ x
  simp only [tripleTensorEquivPi_tmul, map_one, one_mul, mul_one]

/-- On the `(σ, τ)`-th copy of `Spec L`, the identification followed by the third projection
`S''' → S'` is `Spec (τσ)`, not `Spec (στ)`. Checks
`nt-con-identification-of-s-and-s-with-s-g-in-the-galois-case`. -/
theorem sigmaSpecIsoPullbackPullback_snd_snd (σ τ : Gal(L/K)) :
    Sigma.ι (fun _ : Gal(L/K) × Gal(L/K) => Spec (.of L)) (σ, τ) ≫
      (sigmaSpecIsoPullbackPullback K L).hom ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom ((τ * σ : Gal(L/K)) : L →+* L)) := by
  simp only [sigmaSpecIsoPullbackPullback, Iso.trans_hom, asIso_hom, Functor.mapIso_hom,
    Iso.op_hom, RingEquiv.toCommRingCatIso_hom, Scheme.Spec_map, Quiver.Hom.unop_op, Iso.symm_hom,
    Category.assoc, pullback.lift_snd_assoc, pullbackSpecIso_inv_snd, pullbackSpecIso_inv_snd_assoc,
    ι_sigmaSpec_assoc]
  simp only [← Spec.map_comp]
  congr 1
  ext x
  change tripleTensorEquivPi K L (1 ⊗ₜ (1 ⊗ₜ x)) σ τ = (τ * σ) x
  simp only [tripleTensorEquivPi_tmul, map_one, one_mul, mul_one, AlgEquiv.mul_apply]

end IsGalois

namespace AlgebraicGeometry

/-- The empty scheme over a nonempty base is not a Galois covering, for any group: it is finite,
flat, and its shear is an isomorphism, but it is not surjective. Checks
`nt-def-galois-covering-tale-scheme-theoretic-sense`. -/
theorem IsGaloisCovering.not_of_isEmpty {S S' : Scheme.{u}} (p : S' ⟶ S) [IsEmpty S']
    [Nonempty S] {G : Type*} [Group G] [Finite G] (ρ : Gᵐᵒᵖ →* Aut (Over.mk p)) :
    ¬ IsGaloisCovering p ρ := by
  intro h
  obtain ⟨x, -⟩ := h.surjective.surj (Classical.arbitrary S)
  exact isEmptyElim x

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- The source's model case (Poonen (4.4.3), Milne Remark 6.9): for `L/K` finite Galois,
`Spec L → Spec K` with `Gal(L/K)` acting by `Spec σ` (`specRightAction`) is a Galois covering.
Checks `nt-def-galois-covering-tale-scheme-theoretic-sense`. -/
theorem isGaloisCovering_spec :
    IsGaloisCovering (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      (specRightAction K L Gal(L/K)) := by
  have hff : (CommRingCat.ofHom (algebraMap K L)).hom.FaithfullyFlat := by
    rw [CommRingCat.hom_ofHom, RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance
  have hfs := (flat_and_surjective_SpecMap_iff _).2 hff
  refine ⟨?_, hfs.1, hfs.2, ?_⟩
  · rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance
  · have : galoisShear _ (specRightAction K L Gal(L/K)) =
        (IsGalois.sigmaSpecIsoPullback K L).hom := by
      refine Sigma.hom_ext _ _ fun σ => pullback.hom_ext ?_ ?_
      · simp only [Category.assoc]
        rw [IsGalois.sigmaSpecIsoPullback_fst]
        simp only [galoisShear, Sigma.ι_desc_assoc]
        exact pullback.lift_fst _ _ _
      · simp only [Category.assoc]
        rw [IsGalois.sigmaSpecIsoPullback_snd]
        simp only [galoisShear, Sigma.ι_desc_assoc]
        exact pullback.lift_snd _ _ _
    rw [this]
    infer_instance

end AlgebraicGeometry

namespace GaloisCoveringPrep

/-- `ℂ` is an algebraic closure of `ℝ` (a helper for the `ℂ / ℝ` witnesses below). -/
instance isAlgClosure_real_complex_prepWitness : IsAlgClosure ℝ ℂ :=
  ⟨Complex.isAlgClosed, inferInstance⟩

/-- `ℂ / ℝ` is Galois: `ℂ` is an algebraic closure of `ℝ`, which has characteristic zero
(a helper for the `ℂ / ℝ` witnesses below). -/
instance isGalois_real_complex_prepWitness : IsGalois ℝ ℂ := ⟨⟩

end GaloisCoveringPrep

/-- `ℂ` is a Galois `ℝ`-algebra with group `Gal(ℂ/ℝ) = {id, conj}` of order two: `ℝ → ℂ` is
faithfully flat and `ℂ ⊗_ℝ ℂ ≃ ℂ × ℂ`, `a ⊗ b ↦ (a · b, a · b̄)`.
Catalogue: nt-def-galois-algebra. -/
theorem IsGalois.isGaloisAlgebra_complex_prepWitness : IsGaloisAlgebra Gal(ℂ/ℝ) ℝ ℂ :=
  haveI := GaloisCoveringPrep.isAlgClosure_real_complex_prepWitness
  (IsGalois.iff_isGaloisAlgebra ℝ ℂ).1 GaloisCoveringPrep.isGalois_real_complex_prepWitness

/-- `Spec ℂ → Spec ℝ`, with `Gal(ℂ/ℝ)` (of order two) acting by `Spec σ`, is a Galois covering.
Catalogue: nt-def-galois-covering-tale-scheme-theoretic-sense. -/
theorem AlgebraicGeometry.isGaloisCovering_complex_prepWitness :
    IsGaloisCovering (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))
      (specRightAction ℝ ℂ Gal(ℂ/ℝ)) :=
  haveI := GaloisCoveringPrep.isGalois_real_complex_prepWitness
  isGaloisCovering_spec ℝ ℂ

namespace GaloisCoveringPrep

open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

/-- `RightActObj` agrees with the source's right action (Milne, §6): a morphism
`act : X ⊗ M ⟶ X` is the action of a `RightActObj M X` iff, on `T`-points for every `T`, the map
`α(g) = (x ↦ x g)` satisfies `α(1) = id` and `α(gh) = α(h) ∘ α(g)`. In `Over S`, `T`-points are
`S`-morphisms, so this is the source's law `α(gh) = α(h) ∘ α(g)` over the base.
Catalogue: nt-def-group-action-on-a-scheme-over-a-base. -/
theorem rightActObj_agreement {M X : C} [MonObj M] (act : X ⊗ M ⟶ X) :
    (∃ h : RightActObj M X, h.act = act) ↔
      ∀ T : C, (fun x : T ⟶ X => CartesianMonoidalCategory.lift x 1 ≫ act) = id ∧
        ∀ g h : T ⟶ M,
          (fun x : T ⟶ X => CartesianMonoidalCategory.lift x (g * h) ≫ act) =
            (fun x => CartesianMonoidalCategory.lift x h ≫ act) ∘
              (fun x => CartesianMonoidalCategory.lift x g ≫ act) := by
  constructor
  · rintro ⟨h, rfl⟩ T
    exact ⟨funext fun x => h.act_one x, fun g g' => funext fun x => h.act_mul x g g'⟩
  · intro H
    exact ⟨⟨act, fun x => congrFun (H _).1 x, fun x g h => congrFun ((H _).2 g h) x⟩, rfl⟩

end GaloisCoveringPrep

