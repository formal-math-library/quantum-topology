/-
A Borel subgroup is the product of the torus and the unipotent radical.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.ClassicalLanglands.BorelTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.SquareRoot.ProductInjective

/-!
# `B = T N`

Let `P` be a Borel subgroup `B` with a maximal torus `T` and unipotent radical `N`. If the Lie
algebra of `B` is `Lie T + Lie N`, then multiplication `T × N → B` is injective on functions, so
that a function on `B` is known from its values at the products `t n`.

## Main results

* `HopfAlgebra.BorelTorus.lie_mem_radical`: `Lie B` normalises `Lie N`.
* `HopfAlgebra.BorelTorus.injective_torusRestriction_radicalRestriction`: the product.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

universe u

namespace HopfAlgebra.BorelTorus

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The restriction of functions from `B` to the torus. -/
def torusRestriction [P.borel.IsHopfIdeal k] : H ⧸ P.borel →ₐc[k] AddMonoidAlgebra k X :=
  BialgHom.ofAlgHom (Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
      P.borel_le_ker_torus)
    (AlgHom.ext fun b ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact CoalgHomClass.counit_comp_apply P.torus a)
    (AlgHom.ext fun b ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
      rw [show comul (R := k) (Ideal.Quotient.mk P.borel a) = TensorProduct.map
        (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom.toLinearMap
        (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom.toLinearMap (comul a) from
          (CoalgHomClass.map_comp_comul_apply (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) a).symm]
      refine Eq.trans ?_ (CoalgHomClass.map_comp_comul_apply P.torus a)
      induction comul (R := k) a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => rfl)

/-- The restriction of functions from `B` to its unipotent radical. -/
def radicalRestriction [P.borel.IsHopfIdeal k] [P.radical.IsHopfIdeal k] :
    H ⧸ P.borel →ₐc[k] H ⧸ P.radical :=
  BialgHom.ofAlgHom (Ideal.Quotient.factorₐ k P.isUnipotentRadical.1.1)
    (AlgHom.ext fun b ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      rfl)
    (AlgHom.ext fun b ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
      rw [show comul (R := k) (Ideal.Quotient.mk P.borel a) = TensorProduct.map
        (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom.toLinearMap
        (Bialgebra.Quotient.mkBialgHom (R := k) P.borel).toCoalgHom.toLinearMap (comul a) from
          (CoalgHomClass.map_comp_comul_apply (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) a).symm]
      refine Eq.trans ?_ (CoalgHomClass.map_comp_comul_apply
        (Bialgebra.Quotient.mkBialgHom (R := k) P.radical) a)
      induction comul (R := k) a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => rfl)

variable [Algebra.FiniteType k H]

/-- The Lie algebra of `B` normalises that of `N`. -/
theorem lie_mem_radical {ξ η : PointDerivation k H} (hξ : ξ ∈ P.borelLie)
    (hη : ∀ a ∈ P.radical, PointDerivation.toForm k H η a = 0) {a : H} (ha : a ∈ P.radical) :
    PointDerivation.toForm k H ⁅ξ, η⁆ a = 0 := by
  let R := (H ⧸ P.radical) ⊗[k] (H ⧸ P.borel)
  let φ : H ⊗[k] H →ₐ[k] R :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k P.radical) (Ideal.Quotient.mkₐ k P.borel)
  have hR : φ.comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k P.borel) :=
    AlgHom.ext fun b ↦ by simp [φ, R]
  have hL : φ.comp Algebra.TensorProduct.includeLeft =
      Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ k P.radical) :=
    AlgHom.ext fun b ↦ by simp [φ, R]
  have hzero : φ (conjugationAlgHom k H a) = 0 := by
    have h := congrArg (fun g : Points k H R ↦ g.val.ofConv a) (comp_conjugationAlgHom φ)
    simp only [Points.val_ofAlgHom, ofConv_toConv, AlgHom.comp_apply] at h
    rw [h, hR, hL]
    refine P.isUnipotentRadical.1.2.2.1 R _ _ (fun b hb ↦ ?_) (fun b hb ↦ ?_) a ha
    · simp [Points.val_ofAlgHom, Ideal.Quotient.eq_zero_iff_mem.2 hb]
    · simp [Points.val_ofAlgHom, Ideal.Quotient.eq_zero_iff_mem.2 hb]
  have hξ' := P.mem_borelLie.1 hξ
  let e : R →ₗ[k] k := (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map
    ((P.radical.restrictScalars k).liftQ (PointDerivation.toForm k H η) hη)
    ((P.borel.restrictScalars k).liftQ (PointDerivation.toForm k H ξ) hξ')
  rw [← lieAction_adjointComodule, RightComodule.lieAction_apply,
    toForm_convAction_adjointComodule, ofConv_toConv, ← conjugationAlgHom_eq_conjugationCoaction]
  have hgen : ∀ z : H ⊗[k] H, PointDerivation.toForm k H ξ (TensorProduct.lid k H
      ((PointDerivation.toForm k H η).rTensor H z)) = e (φ z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul]
      rfl
  rw [hgen, hzero, map_zero]

variable [CharZero k]

/-- If `Lie B = Lie T + Lie N`, multiplication `T × N → B` is injective on functions. -/
theorem injective_torusRestriction_radicalRestriction [P.borel.IsHopfIdeal k]
    [P.radical.IsHopfIdeal k]
    (hdec : ∀ ξ ∈ P.borelLie, ∃ τ, ∀ a ∈ P.radical,
      PointDerivation.toForm k H (ξ - PointDerivation.map P.torus τ) a = 0) :
    Function.Injective (TensorProduct.map P.torusRestriction.toCoalgHom.toLinearMap
      P.radicalRestriction.toCoalgHom.toLinearMap ∘ₗ comul (R := k) (A := H ⧸ P.borel)) := by
  have : ConnectedSpace (PrimeSpectrum (H ⧸ P.borel)) := P.isBorel.prop.1.2.2
  have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P.borel)
    Ideal.Quotient.mk_surjective
  let q := Bialgebra.Quotient.mkBialgHom (R := k) P.borel
  let s₁ : Submodule k (PointDerivation k (H ⧸ P.borel)) :=
    LinearMap.range (PointDerivation.map P.torusRestriction).toLinearMap
  let s₂ : Submodule k (PointDerivation k (H ⧸ P.borel)) :=
    LinearMap.range (PointDerivation.map P.radicalRestriction).toLinearMap
  -- a derivation of `B` lies in `Lie N` when it kills the ideal of `N`
  have hs₂ : ∀ ξ, (∀ a ∈ P.radical,
      PointDerivation.toForm k H (PointDerivation.map q ξ) a = 0) → ξ ∈ s₂ := fun ξ h ↦ by
    refine ⟨PointDerivation.mk ((P.radical.restrictScalars k).liftQ
      (PointDerivation.toForm k H (PointDerivation.map q ξ)) h) ?_, PointDerivation.ext fun b ↦ ?_⟩
    · intro x y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact PointDerivation.toForm_mul (PointDerivation.map q ξ) x y
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rfl
  have hmem : ∀ ξ, PointDerivation.map q ξ ∈ P.borelLie := fun ξ ↦ P.mem_borelLie.2 fun a ha ↦ by
    simp [q, Ideal.Quotient.eq_zero_iff_mem.2 ha]
  refine injective_map_comp_comul_of_sup_eq_top P.torusRestriction P.radicalRestriction
    (s₁ := s₁) (s₂ := s₂) ?_ ?_ ?_ ?_
  · refine eq_top_iff.2 fun ξ _ ↦ ?_
    obtain ⟨τ, hτ⟩ := hdec _ (hmem ξ)
    rw [← sub_add_cancel ξ (PointDerivation.map P.torusRestriction τ), add_comm]
    refine Submodule.add_mem_sup ⟨τ, rfl⟩ (hs₂ _ fun a ha ↦ ?_)
    have := hτ a ha
    simp only [map_sub, LinearMap.sub_apply] at this ⊢
    exact this
  · rintro ξ hξ η ⟨ν, rfl⟩
    refine hs₂ _ fun a ha ↦ ?_
    rw [LieHom.map_lie]
    refine P.lie_mem_radical (hmem ξ) (fun b hb ↦ ?_) ha
    show PointDerivation.toForm k (H ⧸ P.radical) ν (Ideal.Quotient.mk P.radical b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero]
  · rintro _ ⟨τ, rfl⟩
    exact ⟨PointDerivation.toForm k _ τ, rfl⟩
  · rintro _ ⟨ν, rfl⟩
    exact ⟨PointDerivation.toForm k _ ν, rfl⟩

end HopfAlgebra.BorelTorus
