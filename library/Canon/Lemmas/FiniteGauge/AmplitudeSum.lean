/-
The amplitude of a disjoint union of two bordisms is the tensor product of their amplitudes.
-/
import Canon.Lemmas.Bordism.GluingBundleIntegral
import Canon.Lemmas.FiniteGauge.AmplitudeExists
import Canon.Lemmas.FiniteGauge.BundleIntegralSum
import Canon.Lemmas.FiniteGauge.StateSpaceTensor

/-!
# The amplitude of a disjoint union

A flat bundle on a disjoint union of two bordisms is a pair of flat bundles, its automorphisms
are the pairs of automorphisms, and its action is the product of the actions.  So the path
integral over the disjoint union is the product of the path integrals, and the amplitude of the
disjoint union is the tensor product of the amplitudes, read through the tensor comparison of
the state spaces.
-/

open AlgebraicTopology BordismB
open scoped TensorProduct Manifold

noncomputable section

namespace FiniteGauge

section Integral

variable {G : Type*} [Group G] {X : Type} [TopologicalSpace X]

/-- The integral over flat bundles of the zero function is zero. -/
theorem bundleIntegral_zero (B : Set X) (C : Set (PathTransport X G)) :
    bundleIntegral B C (fun _ => 0) = 0 := by
  unfold bundleIntegral
  simp only [zero_div, finsum_zero]

end Integral

section Chains

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A rearrangement of a relation between six elements of a commutative group into the sum of
two relations between three. -/
theorem sub_sub_add_sub_sub_eq_zero {A : Type*} [AddCommGroup A] {a b c d e f : A}
    (h : a + b = c + d - (e + f)) : a - (c - e) + (b - (d - f)) = 0 := by
  rw [← sub_eq_zero] at h
  rw [← h]
  abel

/-- A chain of a disjoint union is the sum of a chain of the first summand and a chain of the
second in one way only: if the sum of the images of two chains is zero, both chains are
zero. -/
theorem eq_zero_of_singularChainPush_inl_add_inr {n : ℕ} {a : singularChain X n}
    {b : singularChain Y n}
    (h : singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) a +
      singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) b = 0) : a = 0 ∧ b = 0 := by
  have hdisj : Disjoint (Set.range (Sum.inl : X → X ⊕ Y)) (Set.range (Sum.inr : Y → X ⊕ Y)) :=
    (Set.isCompl_range_inl_range_inr (α := X) (β := Y)).disjoint
  have h1 : singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) a ∈
      singularChainsIn (X ⊕ Y) (Set.range (Sum.inl : X → X ⊕ Y)) n :=
    singularChainPush_mem_singularChainsIn_of_forall n _ (T := Set.range (Sum.inl : X → X ⊕ Y))
      (fun x => ⟨x, rfl⟩) a
  have h2 : singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) b ∈
      singularChainsIn (X ⊕ Y) (Set.range (Sum.inr : Y → X ⊕ Y)) n :=
    singularChainPush_mem_singularChainsIn_of_forall n _ (T := Set.range (Sum.inr : Y → X ⊕ Y))
      (fun y => ⟨y, rfl⟩) b
  have h3 : singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) a ∈
      singularChainsIn (X ⊕ Y) (Set.range (Sum.inr : Y → X ⊕ Y)) n := by
    have e : singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) a =
        -singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) b := eq_neg_of_add_eq_zero_left h
    rw [e]
    exact Submodule.neg_mem _ h2
  have ha : singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) a = 0 :=
    eq_zero_of_mem_singularChainsIn_of_disjoint hdisj h1 h3
  have hb : singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) b = 0 := by
    rwa [ha, zero_add] at h
  have hi : Function.Injective (ContinuousMap.sumInl : C(X, X ⊕ Y)) := Sum.inl_injective
  have hj : Function.Injective (ContinuousMap.sumInr : C(Y, X ⊕ Y)) := Sum.inr_injective
  exact ⟨singularChainPush_injective n hi (ha.trans (map_zero _).symm),
    singularChainPush_injective n hj (hb.trans (map_zero _).symm)⟩

end Chains

variable {G : Type*} [Group G] [Finite G] {α : G → G → G → Circle}
  {hα : groupCohomology.IsMulCocycle₃B α} {S₁ S₂ S₁' S₂' : ClosedOrientedManifold 2}

/-- The amplitude of a disjoint union on a product of two states: the path integral over the
flat bundles on the disjoint union is the product of the two path integrals. -/
theorem isAmplitude_sum_tmul {W₁ : BordismB S₁ S₁'} {W₂ : BordismB S₂ S₂'}
    {Φ₁ : StateSpace₃ α hα S₁ →ₗ[ℂ] StateSpace₃ α hα S₁'}
    {Φ₂ : StateSpace₃ α hα S₂ →ₗ[ℂ] StateSpace₃ α hα S₂'} (h₁ : IsAmplitude₃ α hα W₁ Φ₁)
    (h₂ : IsAmplitude₃ α hα W₂ Φ₂) (f₁ : StateSpace₃ α hα S₁) (f₂ : StateSpace₃ α hα S₂)
    (τ' : PathTransport (S₁'.sum S₂').carrier G) (w : singularChain (W₁.sum W₂).carrier 3)
    (y : singularChain (S₁.sum S₂).carrier 2) (y' : singularChain (S₁'.sum S₂').carrier 2)
    (hw : Manifold.IsFundamentalCycle (W₁.sum W₂).orientation w)
    (hy : Manifold.IsFundamentalCycle (S₁.sum S₂).orientation y)
    (hy' : Manifold.IsFundamentalCycle (S₁'.sum S₂').orientation y')
    (hb : singularChainBoundary (W₁.sum W₂).carrier 3 w =
      singularChainPush 2 (W₁.sum W₂).outEnd y' - singularChainPush 2 (W₁.sum W₂).inEnd y) :
    StateSpace₃.tensorEquiv α hα S₁' S₂' (Φ₁ f₁ ⊗ₜ[ℂ] Φ₂ f₂) τ' y' =
      bundleIntegral (Set.range (W₁.sum W₂).outEnd) {ρ | ρ.comap (W₁.sum W₂).outEnd = τ'}
        fun ρ => (chainPhase (ρ.cochain₃ α) w : ℂ) *
          StateSpace₃.tensorEquiv α hα S₁ S₂ (f₁ ⊗ₜ[ℂ] f₂) (ρ.comap (W₁.sum W₂).inEnd) y := by
  obtain ⟨w₁, w₂, hw₁, hw₂, rfl⟩ :=
    Manifold.IsFundamentalCycle.exists_sum (o := W₁.orientation) (o' := W₂.orientation) hw
  obtain ⟨y₁, y₂, hy₁, hy₂, rfl⟩ :=
    Manifold.IsFundamentalCycle.exists_sum (o := S₁.orientation) (o' := S₂.orientation) hy
  obtain ⟨y₁', y₂', hy₁', hy₂', rfl⟩ :=
    Manifold.IsFundamentalCycle.exists_sum (o := S₁'.orientation) (o' := S₂'.orientation) hy'
  -- the boundary relation splits along the two summands
  have e₁ : singularChainPush 2 (W₁.sum W₂).outEnd (singularChainPush 2
      (ContinuousMap.sumInl : C(S₁'.carrier, (S₁'.sum S₂').carrier)) y₁') =
      singularChainPush 2 (ContinuousMap.sumInl : C(W₁.carrier, (W₁.sum W₂).carrier))
        (singularChainPush 2 W₁.outEnd y₁') :=
    (singularChainPush_comp 2 (W₁.sum W₂).outEnd ContinuousMap.sumInl y₁').symm.trans
      (singularChainPush_comp 2 ContinuousMap.sumInl W₁.outEnd y₁')
  have e₂ : singularChainPush 2 (W₁.sum W₂).outEnd (singularChainPush 2
      (ContinuousMap.sumInr : C(S₂'.carrier, (S₁'.sum S₂').carrier)) y₂') =
      singularChainPush 2 (ContinuousMap.sumInr : C(W₂.carrier, (W₁.sum W₂).carrier))
        (singularChainPush 2 W₂.outEnd y₂') :=
    (singularChainPush_comp 2 (W₁.sum W₂).outEnd ContinuousMap.sumInr y₂').symm.trans
      (singularChainPush_comp 2 ContinuousMap.sumInr W₂.outEnd y₂')
  have e₃ : singularChainPush 2 (W₁.sum W₂).inEnd (singularChainPush 2
      (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) y₁) =
      singularChainPush 2 (ContinuousMap.sumInl : C(W₁.carrier, (W₁.sum W₂).carrier))
        (singularChainPush 2 W₁.inEnd y₁) :=
    (singularChainPush_comp 2 (W₁.sum W₂).inEnd ContinuousMap.sumInl y₁).symm.trans
      (singularChainPush_comp 2 ContinuousMap.sumInl W₁.inEnd y₁)
  have e₄ : singularChainPush 2 (W₁.sum W₂).inEnd (singularChainPush 2
      (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier)) y₂) =
      singularChainPush 2 (ContinuousMap.sumInr : C(W₂.carrier, (W₁.sum W₂).carrier))
        (singularChainPush 2 W₂.inEnd y₂) :=
    (singularChainPush_comp 2 (W₁.sum W₂).inEnd ContinuousMap.sumInr y₂).symm.trans
      (singularChainPush_comp 2 ContinuousMap.sumInr W₂.inEnd y₂)
  have hL : singularChainBoundary (W₁.sum W₂).carrier 3
      (singularChainPush 3 (ContinuousMap.sumInl : C(W₁.carrier, (W₁.sum W₂).carrier)) w₁ +
        singularChainPush 3 (ContinuousMap.sumInr : C(W₂.carrier, (W₁.sum W₂).carrier)) w₂) =
      singularChainPush 2 (ContinuousMap.sumInl : C(W₁.carrier, W₁.carrier ⊕ W₂.carrier))
        (singularChainBoundary W₁.carrier 3 w₁) +
      singularChainPush 2 (ContinuousMap.sumInr : C(W₂.carrier, W₁.carrier ⊕ W₂.carrier))
        (singularChainBoundary W₂.carrier 3 w₂) :=
    (LinearMap.map_add (singularChainBoundary (W₁.sum W₂).carrier 3) _ _).trans
      (congrArg₂ (· + ·) (singularChainBoundary_singularChainPush 3 _ w₁)
        (singularChainBoundary_singularChainPush 3 _ w₂))
  have hR₁ : singularChainPush 2 (W₁.sum W₂).outEnd
      (singularChainPush 2 (ContinuousMap.sumInl : C(S₁'.carrier, (S₁'.sum S₂').carrier)) y₁' +
        singularChainPush 2 (ContinuousMap.sumInr : C(S₂'.carrier, (S₁'.sum S₂').carrier)) y₂') =
      singularChainPush 2 (ContinuousMap.sumInl : C(W₁.carrier, W₁.carrier ⊕ W₂.carrier))
        (singularChainPush 2 W₁.outEnd y₁') +
      singularChainPush 2 (ContinuousMap.sumInr : C(W₂.carrier, W₁.carrier ⊕ W₂.carrier))
        (singularChainPush 2 W₂.outEnd y₂') :=
    (LinearMap.map_add (singularChainPush 2 (W₁.sum W₂).outEnd) _ _).trans
      (congrArg₂ (· + ·) e₁ e₂)
  have hR₂ : singularChainPush 2 (W₁.sum W₂).inEnd
      (singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) y₁ +
        singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier)) y₂) =
      singularChainPush 2 (ContinuousMap.sumInl : C(W₁.carrier, W₁.carrier ⊕ W₂.carrier))
        (singularChainPush 2 W₁.inEnd y₁) +
      singularChainPush 2 (ContinuousMap.sumInr : C(W₂.carrier, W₁.carrier ⊕ W₂.carrier))
        (singularChainPush 2 W₂.inEnd y₂) :=
    (LinearMap.map_add (singularChainPush 2 (W₁.sum W₂).inEnd) _ _).trans
      (congrArg₂ (· + ·) e₃ e₄)
  have hb' := hL.symm.trans (hb.trans (congrArg₂ (· - ·) hR₁ hR₂))
  have hsplit : singularChainPush 2 (ContinuousMap.sumInl : C(W₁.carrier, W₁.carrier ⊕ W₂.carrier))
        (singularChainBoundary W₁.carrier 3 w₁ -
          (singularChainPush 2 W₁.outEnd y₁' - singularChainPush 2 W₁.inEnd y₁)) +
      singularChainPush 2 (ContinuousMap.sumInr : C(W₂.carrier, W₁.carrier ⊕ W₂.carrier))
        (singularChainBoundary W₂.carrier 3 w₂ -
          (singularChainPush 2 W₂.outEnd y₂' - singularChainPush 2 W₂.inEnd y₂)) = 0 := by
    rw [map_sub, map_sub, map_sub, map_sub]
    exact sub_sub_add_sub_sub_eq_zero hb'
  obtain ⟨hb₁, hb₂⟩ := eq_zero_of_singularChainPush_inl_add_inr hsplit
  rw [sub_eq_zero] at hb₁ hb₂
  -- the two amplitudes
  have A₁ := h₁ f₁ (τ'.comap (ContinuousMap.sumInl : C(S₁'.carrier, (S₁'.sum S₂').carrier)))
    w₁ y₁ y₁' hw₁ hy₁ hy₁' hb₁
  have A₂ := h₂ f₂ (τ'.comap (ContinuousMap.sumInr : C(S₂'.carrier, (S₁'.sum S₂').carrier)))
    w₂ y₂ y₂' hw₂ hy₂ hy₂' hb₂
  refine (StateSpace₃.tensorEquiv_tmul_apply (Φ₁ f₁) (Φ₂ f₂) τ' y₁' y₂').trans ?_
  rw [A₁, A₂]
  refine (bundleIntegral_sum (Set.range W₁.outEnd) (Set.range W₂.outEnd) _ _
    (fun ρ => (chainPhase (ρ.cochain₃ α) w₁ : ℂ) * f₁ (ρ.comap W₁.inEnd) y₁)
    (fun ρ => (chainPhase (ρ.cochain₃ α) w₂ : ℂ) * f₂ (ρ.comap W₂.inEnd) y₂)
    (fun ρ k _ _ hk => amplitude_integrand_gauge hα W₁ f₁ w₁ y₁ y₁' hy₁ hy₁' hb₁ ρ k hk)
    (fun ρ k _ _ hk => amplitude_integrand_gauge hα W₂ f₂ w₂ y₂ y₂' hy₂ hy₂' hb₂ ρ k hk)
    (W₁.finite_quotient_gaugeSetoid_outEnd _)
    (W₂.finite_quotient_gaugeSetoid_outEnd _)).symm.trans ?_
  -- the end, the bundles and the integrand of the disjoint union
  have hB : Set.range (W₁.sum W₂).outEnd =
      Sum.inl '' Set.range W₁.outEnd ∪ Sum.inr '' Set.range W₂.outEnd := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with a | b
      · exact Or.inl ⟨_, ⟨a, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨b, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩
  have hC : {ρ : PathTransport (W₁.sum W₂).carrier G | ρ.comap (W₁.sum W₂).outEnd = τ'} =
      {ρ : PathTransport (W₁.carrier ⊕ W₂.carrier) G |
        ρ.comap ⟨Sum.inl, continuous_inl⟩ ∈ {ρ₁ : PathTransport W₁.carrier G |
          ρ₁.comap W₁.outEnd =
            τ'.comap (ContinuousMap.sumInl : C(S₁'.carrier, (S₁'.sum S₂').carrier))} ∧
        ρ.comap ⟨Sum.inr, continuous_inr⟩ ∈ {ρ₂ : PathTransport W₂.carrier G |
          ρ₂.comap W₂.outEnd =
            τ'.comap (ContinuousMap.sumInr : C(S₂'.carrier, (S₁'.sum S₂').carrier))}} := by
    ext ρ
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨e₁, e₂⟩
      exact (PathTransport.eq_sum_comap (ρ.comap (W₁.sum W₂).outEnd)).trans
        ((congrArg₂ PathTransport.sum e₁ e₂).trans (PathTransport.eq_sum_comap τ').symm)
  have hF : (fun ρ : PathTransport (W₁.carrier ⊕ W₂.carrier) G =>
      ((chainPhase ((ρ.comap ⟨Sum.inl, continuous_inl⟩).cochain₃ α) w₁ : ℂ) *
          f₁ ((ρ.comap ⟨Sum.inl, continuous_inl⟩).comap W₁.inEnd) y₁) *
        ((chainPhase ((ρ.comap ⟨Sum.inr, continuous_inr⟩).cochain₃ α) w₂ : ℂ) *
          f₂ ((ρ.comap ⟨Sum.inr, continuous_inr⟩).comap W₂.inEnd) y₂)) =
      fun ρ : PathTransport (W₁.sum W₂).carrier G =>
        (chainPhase (ρ.cochain₃ α)
          (singularChainPush 3 (ContinuousMap.sumInl : C(W₁.carrier, (W₁.sum W₂).carrier)) w₁ +
            singularChainPush 3 (ContinuousMap.sumInr : C(W₂.carrier, (W₁.sum W₂).carrier)) w₂) :
            ℂ) *
          StateSpace₃.tensorEquiv α hα S₁ S₂ (f₁ ⊗ₜ[ℂ] f₂) (ρ.comap (W₁.sum W₂).inEnd)
            (singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) y₁ +
              singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier))
                y₂) := by
    funext ρ
    have c₁ : chainPhase (ρ.cochain₃ α)
        (singularChainPush 3 (ContinuousMap.sumInl : C(W₁.carrier, (W₁.sum W₂).carrier)) w₁ +
          singularChainPush 3 (ContinuousMap.sumInr : C(W₂.carrier, (W₁.sum W₂).carrier)) w₂) =
        chainPhase ((ρ.comap ⟨Sum.inl, continuous_inl⟩).cochain₃ α) w₁ *
          chainPhase ((ρ.comap ⟨Sum.inr, continuous_inr⟩).cochain₃ α) w₂ :=
      (chainPhase_add_right _ _ _).trans (congrArg₂ (· * ·)
        (chainPhase_singularChainPush _ _ w₁) (chainPhase_singularChainPush _ _ w₂))
    have c₂ := StateSpace₃.tensorEquiv_tmul_apply f₁ f₂ (ρ.comap (W₁.sum W₂).inEnd) y₁ y₂
    exact (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ (· * ·)
      ((Circle.coe_mul _ _).symm.trans (congrArg _ c₁.symm)) c₂.symm)
  rw [hB, hC, hF]
  rfl

/-- **The amplitude of a disjoint union** of two bordisms is the tensor product of amplitudes
of the two bordisms, read through the tensor comparisons. -/
theorem IsAmplitude₃.sum {W₁ : BordismB S₁ S₁'} {W₂ : BordismB S₂ S₂'}
    {Φ₁ : StateSpace₃ α hα S₁ →ₗ[ℂ] StateSpace₃ α hα S₁'}
    {Φ₂ : StateSpace₃ α hα S₂ →ₗ[ℂ] StateSpace₃ α hα S₂'} (h₁ : IsAmplitude₃ α hα W₁ Φ₁)
    (h₂ : IsAmplitude₃ α hα W₂ Φ₂) :
    IsAmplitude₃ α hα (W₁.sum W₂)
      ((StateSpace₃.tensorEquiv α hα S₁' S₂').toLinearMap ∘ₗ TensorProduct.map Φ₁ Φ₂ ∘ₗ
        (StateSpace₃.tensorEquiv α hα S₁ S₂).symm.toLinearMap) := by
  intro f τ' w y y' hw hy hy' hb
  have hfin := (W₁.sum W₂).finite_quotient_gaugeSetoid_outEnd (G := G) τ'
  have key : ∀ x : StateSpace₃ α hα S₁ ⊗[ℂ] StateSpace₃ α hα S₂,
      StateSpace₃.tensorEquiv α hα S₁' S₂' (TensorProduct.map Φ₁ Φ₂ x) τ' y' =
        bundleIntegral (Set.range (W₁.sum W₂).outEnd) {ρ | ρ.comap (W₁.sum W₂).outEnd = τ'}
          fun ρ => (chainPhase (ρ.cochain₃ α) w : ℂ) *
            StateSpace₃.tensorEquiv α hα S₁ S₂ x (ρ.comap (W₁.sum W₂).inEnd) y := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact (bundleIntegral_zero _ _).symm.trans
        (congrArg _ (funext fun ρ => (mul_zero _).symm))
    | tmul f₁ f₂ =>
      rw [TensorProduct.map_tmul]
      exact isAmplitude_sum_tmul h₁ h₂ f₁ f₂ τ' w y y' hw hy hy' hb
    | add x x' hx hx' =>
      rw [map_add, map_add, map_add]
      refine (congrArg₂ (· + ·) hx hx').trans ?_
      rw [← bundleIntegral_add]
      exact congrArg _ (funext fun ρ => (mul_add _ _ _).symm)
  have h := key ((StateSpace₃.tensorEquiv α hα S₁ S₂).symm f)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

/-- The amplitude of a disjoint union of two bordisms, after the tensor comparison, is the
tensor product of the amplitudes followed by the tensor comparison. -/
theorem amplitude_sum (W₁ : BordismB S₁ S₁') (W₂ : BordismB S₂ S₂') :
    amplitude α hα (W₁.sum W₂) ∘ₗ (StateSpace₃.tensorEquiv α hα S₁ S₂).toLinearMap =
      (StateSpace₃.tensorEquiv α hα S₁' S₂').toLinearMap ∘ₗ
        TensorProduct.map (amplitude α hα W₁) (amplitude α hα W₂) := by
  rw [← ((isAmplitude_amplitude W₁).sum (isAmplitude_amplitude W₂)).eq_amplitude]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

end FiniteGauge
