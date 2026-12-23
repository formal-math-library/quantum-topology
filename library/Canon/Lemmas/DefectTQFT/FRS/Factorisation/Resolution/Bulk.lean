/-
Dual bases of bulk fields at the arch.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.AverageSum
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Resolution.Ring

/-!
# Dual bases of bulk fields at the arch

The averaging is self-adjoint, so dual bases of all morphisms with the second averaged give the
sums of dual bases of bulk fields.  So bulk fields joined by the arch, summed over dual bases with
the dimensions as weights, give the cap inside one ring.

## Main results

* `DefectTQFT.sum_bilinear_average_right_eq_sum`: dual bases of bulk fields from one averaged basis.
* `DefectTQFT.sum_bulk_fieldArch_eq_ringArch`: the resolution by bulk fields.
-/

universe w' w v u

open CategoryTheory MonoidalCategory MonObj ComonObj CategoryTheory.Semisimple

noncomputable section

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [TensorCat.IsFusion k C] {A : C} [FrobeniusObj A] {θ : 𝟭 C ≅ 𝟭 C}
  (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A)

include hμΔ hA

/-- **Dual bases of all morphisms with the second averaged give dual bases of bulk fields.** -/
theorem sum_bilinear_average_right_eq_sum {U U' V V' : C} [ExactPairing U U'] [ExactPairing V V']
    (P : (U ⊗ V ⟶ A) →ₗ[k] (U' ⊗ V' ⟶ A) →ₗ[k] k) {r : k} (hr : r ≠ 0)
    (hP : ∀ f g, copairedValue f g = (r * P f g) • 𝟙 (𝟙_ C))
    {J κ E : Type*} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] [AddCommGroup E]
    [Module k E] (e : Module.Basis J k (U ⊗ V ⟶ A)) (e' : Module.Basis J k (U' ⊗ V' ⟶ A))
    (he : ∀ i j, P (e i) (e' j) = (Pi.single i 1 : J → k) j)
    (b : Module.Basis κ k (bulkFields k A U V)) (b' : κ → bulkFields k A U' V')
    (hb : ∀ a a', P (bulkFieldsEquivCentral k U V (b a)).1
      (bulkFieldsEquivCentral k U' V' (b' a')).1 = (Pi.single a 1 : κ → k) a')
    (β : (U ⊗ V ⟶ A) →ₗ[k] (U' ⊗ V' ⟶ A) →ₗ[k] E) :
    ∑ i, β (e i)
        (TensorCat.average (fieldCrossing A U' V').hom (FrobeniusNetwork.copairing A) (e' i)) =
      ∑ a, β (bulkFieldsEquivCentral k U V (b a)).1
        (bulkFieldsEquivCentral k U' V' (b' a)).1 := by
  have := TensorCat.IsFusion.simple_unit k C
  have had : ∀ g f, P.flip
      (TensorCat.averageMap k (fieldCrossing A U' V').hom (FrobeniusNetwork.copairing A) g) f =
        P.flip g (TensorCat.averageMap k (fieldCrossing A U V).hom (FrobeniusNetwork.copairing A)
          f) := fun g f => by
    have h := average_fieldCrossing_adjoint k hA (η_ U U') (η_ V V') f g
    change copairedValue (TensorCat.average _ _ f) g =
      copairedValue f (TensorCat.average _ _ g) at h
    rw [hP, hP, ← sub_eq_zero, ← sub_smul] at h
    exact (mul_left_cancel₀ hr
      (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right (id_nonzero _)))).symm
  exact (LinearMap.sum_bilinear_proj_left_eq (P := P.flip)
    (isProj_averageMap_fieldCrossing k hμΔ U' V') had (injective_copairedValue P hP).2 e' e
    (fun i j => by
      rw [LinearMap.flip_apply, he, Pi.single_apply, Pi.single_apply]
      simp only [eq_comm]) β.flip).trans
    (sum_bilinear_average_eq_sum hμΔ hA P hr hP e e' he b b' hb β)

/-- **Bulk fields at the arch give the cap inside one ring.** -/
theorem sum_bulk_fieldArch_eq_ringArch {V V' : C} [ExactPairing V V'] (hθ : TensorCat.IsRibbon θ)
    {I : Type w'} [Fintype I] {X X' : I → C} [∀ i, ExactPairing (X i) (X' i)]
    (D : Decomposition X (A ⊗ V')) (o : HomOrthogonal X)
    (hscal : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    {d : I → k} (hd : ∀ i, d i ≠ 0)
    (hdim : ∀ i, TensorCat.ribbonDim θ (X i) = d i • 𝟙 (𝟙_ C)) {r : I → k} (hr : ∀ i, r i ≠ 0)
    (P : ∀ i, (X i ⊗ V ⟶ A) →ₗ[k] (X' i ⊗ V' ⟶ A) →ₗ[k] k)
    (hP : ∀ i f g, copairedValue f g = (r i * P i f g) • 𝟙 (𝟙_ C))
    {K : I → Type*} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (b : ∀ i, Module.Basis (K i) k (bulkFields k A (X i) V))
    (b' : ∀ i, K i → bulkFields k A (X' i) V')
    (hb : ∀ i a a', P i (bulkFieldsEquivCentral k (X i) V (b i a)).1
      (bulkFieldsEquivCentral k (X' i) V' (b' i a')).1 = (Pi.single a 1 : K i → k) a') :
    ∑ i, (d i / r i) • ∑ a, fieldArch A (bulkFieldsEquivCentral k (X i) V (b i a)).1
        (bulkFieldsEquivCentral k (X' i) V' (b' i a)).1 =
      ringArch A (backEval θ V V') := by
  classical
  have := TensorCat.IsFusion.simple_unit k C
  have hfin : ∀ i, FiniteDimensional k (X i ⊗ V ⟶ A) := fun i =>
    TensorCat.IsLocallyFinite.finite_hom (k := k) _ _
  have hfin' : ∀ i, FiniteDimensional k (X' i ⊗ V' ⟶ A) := fun i =>
    TensorCat.IsLocallyFinite.finite_hom (k := k) _ _
  have hperf : ∀ i, (P i).IsPerfPair := fun i =>
    LinearMap.IsPerfPair.of_injective (injective_copairedValue (P i) (hP i)).1
      (injective_copairedValue (P i) (hP i)).2
  let e : ∀ i, Module.Basis _ k (X i ⊗ V ⟶ A) := fun i => Module.finBasis k _
  let e' : ∀ i, Module.Basis _ k (X' i ⊗ V' ⟶ A) := fun i =>
    have := hperf i
    (e i).dualBasis.map (P i).flip.toPerfPair.symm
  have he : ∀ i a a', P i (e i a) (e' i a') = (Pi.single a 1 : _ → k) a' := fun i a a' => by
    have := hperf i
    simp [e', Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [← sum_fieldArch_average_right_eq A hθ hA.symmetric D o hscal
    (smul_left_injective k (id_nonzero _)) hd hdim hr P hP e (fun i a => e' i a) he]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  exact (sum_bilinear_average_right_eq_sum hμΔ hA (P i) (hr i) (hP i) (e i) (e' i) (he i) (b i)
    (b' i) (hb i) (LinearMap.mk₂ k (fieldArch A)
      (fun f f' g => by simp [fieldArch, MonoidalPreadditive.add_whiskerRight])
      (fun c f g => by simp [fieldArch])
      (fun f g g' => by simp [fieldArch])
      (fun c f g => by simp [fieldArch]))).symm

end DefectTQFT

end
