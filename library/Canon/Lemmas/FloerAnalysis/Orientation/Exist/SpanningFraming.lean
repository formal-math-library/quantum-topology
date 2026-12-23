/-
Framings with given vectors and functions.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RealisedSigns

/-!
# Framings with given vectors and functions

A Fredholm operator on spaces of sections has a framing whose vectors lie in a given space and whose
functions lie in a given set, if the space and the range span everything and the functions separate
the solutions.

## Main results

* `FloerAnalysis.Orientation.Realisation.exists_framing_of_span`
* `FloerAnalysis.Orientation.Realisation.exists_framing_of_solutions`: framings with given vectors.
-/

open Set SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- Functions that separate the vectors of a space of finite dimension contain a basis of the dual
space. -/
private theorem exists_separating {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {S : Set (Module.Dual ℝ V)} (hS : ∀ v, (∀ φ ∈ S, φ v = 0) → v = 0) :
    ∃ φ : Fin (Module.finrank ℝ V) → Module.Dual ℝ V, (∀ i, φ i ∈ S) ∧
      ∀ v, (∀ i, φ i v = 0) → v = 0 := by
  have h1 : Submodule.span ℝ S = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ S)]
    suffices h : (Submodule.span ℝ S).dualCoannihilator = ⊥ by simp [h]
    refine (Submodule.eq_bot_iff _).2 fun v hv => hS v fun φ hφ => ?_
    exact (Submodule.mem_dualCoannihilator _).1 hv φ (Submodule.subset_span hφ)
  obtain ⟨s, hs, h2, h3⟩ := exists_linearIndependent ℝ S
  rw [h1] at h2
  let γ := Module.Basis.mk h3 (by simp [h2])
  let e := (Module.finBasisOfFinrankEq ℝ _ (Subspace.dual_finrank_eq (V := V))).indexEquiv γ
  refine ⟨fun i => (e i).1, fun i => hs (e i).2, fun v hv => ?_⟩
  refine (Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun φ => ?_
  have h4 : φ ∈ Submodule.span ℝ s := h2 ▸ Submodule.mem_top
  have h5 : Submodule.span ℝ s ≤ LinearMap.ker (Module.Dual.eval ℝ V v) :=
    Submodule.span_le.2 fun ψ hψ => by simpa using hv (e.symm ⟨ψ, hψ⟩)
  exact h5 h4

/-- **Framings with given vectors and functions.** -/
theorem Realisation.exists_framing_of_span [CompleteSpace W] [CompleteSpace E]
    (R : Realisation U0 T0 Q0 W E) {D : U → T} {L : W →L[ℝ] E} (hR : R.Realises D L)
    (hL : IsFredholm L) {T1 : Submodule ℝ T} {Q1 : Set (U → ℝ)} (hQ : Q1 ⊆ Q0)
    (hT : ∀ f ∈ T0, ∃ u ∈ U0, f - D u ∈ T1)
    (hs : ∀ u ∈ U0, D u = 0 → (∀ q ∈ Q1, q u = 0) → u = 0) :
    ∃ b : Border U T,
      b.IsFraming D U0 T0 Q0 ∧ (∀ j, b.ψ j ∈ T1) ∧ ∀ i, (fun u => b.Q u i) ∈ Q1 := by
  have : FiniteDimensional ℝ (E ⧸ L.range) := hL.finite_coker
  have : FiniteDimensional ℝ L.ker := hL.finite_ker
  have : IsClosed (L.range : Set E) := hL.isClosed_range
  have h0 : DenseRange (L.range.mkQ ∘ₗ R.tgt) :=
    L.range.mkQ_surjective.denseRange.comp R.denseRange_tgt continuous_quot_mk
  let β := Module.finBasis ℝ (E ⧸ L.range)
  have h1 (j) : ∃ f : T0, f.1 ∈ T1 ∧ L.range.mkQ (R.tgt f) = β j := by
    obtain ⟨f, hf⟩ := (LinearMap.range (L.range.mkQ ∘ₗ R.tgt)).closed_of_finiteDimensional
      |>.closure_subset_iff.2 le_rfl (h0 (β j))
    obtain ⟨u, hu, h2⟩ := hT f f.2
    refine ⟨f - ⟨D u, hR.mapsTo ⟨u, hu⟩⟩, h2, Eq.trans ?_ hf⟩
    rw [map_sub, map_sub, ← hR.comm ⟨u, hu⟩]
    exact sub_eq_self.2 ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩)
  choose f hf hfβ using h1
  obtain ⟨φ, hφ, h2⟩ := exists_separating (S := {φ : Module.Dual ℝ L.ker | ∃ q ∈ Q1,
    ∀ (u : U0) (h : R.emb u ∈ L.ker), φ ⟨R.emb u, h⟩ = q u}) fun k hk => by
    obtain ⟨u, hu⟩ := hR.regular k 0 (by rw [map_zero]; exact k.2)
    have h3 : R.emb u ∈ L.ker := hu ▸ k.2
    obtain rfl : ⟨R.emb u, h3⟩ = k := Subtype.ext hu
    suffices u = 0 from Subtype.ext ((congrArg R.emb this).trans (map_zero R.emb))
    refine Subtype.ext (hs u u.2 ?_ fun q hq => ?_)
    · have h4 : R.tgt ⟨D u, hR.mapsTo u⟩ = R.tgt 0 := by rw [← hR.comm, map_zero]; exact h3
      exact congrArg Subtype.val (R.tgt_injective h4)
    · obtain ⟨ℓ, hℓ⟩ := R.exists_form q (hQ hq)
      exact (hℓ u).trans (hk (ℓ.toLinearMap ∘ₗ L.ker.subtype) ⟨q, hq, fun v _ => (hℓ v).symm⟩)
  choose q hq hqφ using hφ
  have h3 (u : U0) (p : Fin (Module.finrank ℝ (E ⧸ L.range)) → ℝ)
      (h3 : D u + ∑ j, p j • (f j : T) = 0) (h4 : ∀ i, q i u = 0) : u = 0 ∧ p = 0 := by
    have h5 : L (R.emb u) + ∑ j, p j • R.tgt (f j) = 0 := by
      rw [hR.comm]
      simp only [← map_smul, ← map_sum, ← map_add]
      exact (congrArg R.tgt (Subtype.ext (by simpa using h3))).trans (map_zero _)
    obtain rfl : p = 0 := β.equivFun.symm.map_eq_zero_iff.1 <| by
      have h6 : L.range.mkQ (∑ j, p j • R.tgt (f j)) = 0 := (Submodule.Quotient.mk_eq_zero _).2
        ⟨-R.emb u, (map_neg L _).trans (neg_eq_iff_add_eq_zero.2 h5)⟩
      simpa only [map_sum, map_smul, hfβ, β.equivFun_symm_apply] using h6
    have h6 : R.emb u ∈ L.ker := by simpa using h5
    have h7 := h2 ⟨_, h6⟩ fun i => (hqφ i u h6).trans (h4 i)
    exact ⟨R.emb_injective ((congrArg Subtype.val h7).trans (map_zero R.emb).symm), rfl⟩
  refine ⟨⟨_, _, fun j => f j, fun u i => q i u, 0⟩, R.isFraming_of_injective hR hL
    (fun j => (f j).2) (fun i => hQ (hq i)) (sub_add_cancel _ _) fun u hu p hp => ?_, hf, hq⟩
  obtain ⟨h4, h5⟩ := h3 ⟨u, hu⟩ p (congrArg Prod.fst hp) fun i => by
    have h4 : q i u + Matrix.mulVec 0 p i = 0 := congrFun (congrArg Prod.snd hp) i
    simpa using h4
  exact ⟨congrArg Subtype.val h4, h5⟩

open Matrix in
/-- **Framings with given vectors.**  If the operator has the index zero and there are as many
vectors as solutions with parameters, the vectors are those of a framing. -/
theorem Realisation.exists_framing_of_solutions [CompleteSpace W] [CompleteSpace E]
    (R : Realisation U0 T0 Q0 W E) {D : U → T} {L : W →L[ℝ] E} (hR : R.Realises D L)
    (hL : IsFredholm L) (hi : L.toLinearMap.index = 0) (h0 : 0 ∈ Q0) {d : ℕ} {ψ : Fin d → T}
    (hψ : ∀ k, ψ k ∈ T0) {ν : Fin d → U} (hν : ∀ j, ν j ∈ U0) {A : Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ a : Fin d → ℝ, ∑ j, a j • ν j = 0 → A *ᵥ a = 0 → a = 0)
    (hs : ∀ w ∈ U0, ∀ c : Fin d → ℝ, D w + ∑ k, c k • ψ k = 0 →
      ∃ a : Fin d → ℝ, ∑ j, a j • ν j = w ∧ A *ᵥ a = c) :
    ∃ (Q : U → Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ),
      Border.IsFraming (⟨d, d, ψ, Q, M⟩ : Border U T) D U0 T0 Q0 ∧
        ((Matrix.of fun k j => Q (ν j) k) + M * A).det ≠ 0 := by
  let N (a : Fin d → ℝ) : U0 := ∑ j, a j • ⟨ν j, hν j⟩
  have hN (a) : (N a : U) = ∑ j, a j • ν j := by simp [N]
  have h1 := exists_separating (V := Fin d → ℝ)
    (S := {φ | ∃ q ∈ Q0, ∃ m : Fin d → ℝ, ∀ a, φ a = q (N a) + m ⬝ᵥ A *ᵥ a}) fun a h1 => by
      have h2 (q) (hq : q ∈ Q0) (m : Fin d → ℝ) : q (N a) + m ⬝ᵥ A *ᵥ a = 0 := by
        obtain ⟨ℓ, hℓ⟩ := R.exists_form q hq
        have h3 (b) : (ℓ.toLinearMap ∘ₗ R.emb ∘ₗ Fintype.linearCombination ℝ
            (fun j => (⟨ν j, hν j⟩ : U0)) + dotProductBilin ℝ ℝ m ∘ₗ A.mulVecLin) b =
              q (N b) + m ⬝ᵥ A *ᵥ b := congrArg (· + _) (hℓ (N b)).symm
        exact (h3 a).symm.trans (h1 _ ⟨q, hq, m, h3⟩)
      refine ha a ?_ (funext fun k => ?_)
      · rw [← hN, R.forms_separate (N a) fun q hq => by simpa using h2 q hq 0, ZeroMemClass.coe_zero]
      · simpa using h2 0 h0 (Pi.single k 1)
  rw [Module.finrank_fin_fun] at h1
  obtain ⟨φ, hφ, h1⟩ := h1
  choose q hq m hm using hφ
  refine ⟨fun w i => q i w, Matrix.of m, R.isFraming_of_injective hR hL hψ hq (by simp [hi])
    fun w hw c hc => ?_, fun h2 => ?_⟩
  · obtain ⟨a, rfl, rfl⟩ := hs w hw c (congrArg Prod.fst hc)
    obtain rfl : a = 0 := h1 a fun i => by
      rw [hm, hN]
      exact congrFun (congrArg Prod.snd hc) i
    simp
  · obtain ⟨a, ha0, h3⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h2
    refine ha0 (h1 a fun i => ?_)
    obtain ⟨ℓ, hℓ⟩ := R.exists_form _ (hq i)
    refine (hm i a).trans (Eq.trans ?_ (congrFun h3 i))
    rw [Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec]
    refine congrArg (· + _) ((hℓ _).trans ?_)
    simp only [N, map_sum, map_smul, ← hℓ, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end FloerAnalysis.Orientation

end
