/-
Solutions with good right-hand sides are good if the index is small.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# Regularity by the index

Let a Fredholm operator between Banach spaces agree with a linear map on good unknowns. Then its
index is at least that of the map. If the indices are equal, then its solutions with good right-hand
sides are good.

## Main results

* `FloerAnalysis.Orientation.Realisation.le_index`: the inequality.
* `FloerAnalysis.Orientation.Realisation.realises_of_index_le`: **regularity**.
-/

open Function Module SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

/-- A part of an isomorphism, off finitely many dimensions. -/
private theorem index_part {X Y V V' : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] (S : (X × V) ≃ₗ[ℝ] Y × V') {D : X →ₗ[ℝ] Y}
    (hD : ∀ x, D x = (S (x, 0)).1) : FiniteDimensional ℝ (Y ⧸ D.range) ∧
      D.index = (finrank ℝ V' : ℤ) - finrank ℝ V := by
  obtain rfl : D = LinearMap.fst ℝ Y V' ∘ₗ S.toLinearMap ∘ₗ LinearMap.inl ℝ X V := LinearMap.ext hD
  have e₁ : ((X × V) ⧸ (LinearMap.inl ℝ X V).range) ≃ₗ[ℝ] V :=
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_inl ℝ X V)).trans
      ((LinearMap.snd ℝ X V).quotKerEquivOfSurjective LinearMap.snd_surjective)
  have e₂ : V' ≃ₗ[ℝ] (LinearMap.fst ℝ Y V').ker :=
    (LinearEquiv.ofInjective _ LinearMap.inr_injective).trans
      (LinearEquiv.ofEq _ _ (LinearMap.ker_fst ℝ Y V').symm)
  have := e₁.symm.finiteDimensional
  have := e₂.finiteDimensional
  have h1 : (LinearMap.inl ℝ X V).ker = ⊥ := LinearMap.ker_eq_bot.2 LinearMap.inl_injective
  have h2 : (LinearMap.fst ℝ Y V').range = ⊤ := LinearMap.range_eq_top.2 LinearMap.fst_surjective
  have : FiniteDimensional ℝ (LinearMap.inl ℝ X V).ker := h1 ▸ inferInstance
  have : FiniteDimensional ℝ S.toLinearMap.ker := S.ker ▸ inferInstance
  have : FiniteDimensional ℝ ((Y × V') ⧸ S.toLinearMap.range) := S.range ▸ inferInstance
  have : FiniteDimensional ℝ (Y ⧸ (LinearMap.fst ℝ Y V').range) := h2 ▸ inferInstance
  have : FiniteDimensional ℝ (S.toLinearMap ∘ₗ LinearMap.inl ℝ X V).ker := by
    rw [LinearMap.ker_comp]
    infer_instance
  have : FiniteDimensional ℝ ((Y × V') ⧸ (S.toLinearMap ∘ₗ LinearMap.inl ℝ X V).range) := by
    rw [LinearMap.range_comp]
    infer_instance
  refine ⟨by rw [LinearMap.range_comp]; infer_instance, ?_⟩
  rw [LinearMap.index_comp, LinearMap.index_comp, S.index_eq_zero,
    LinearMap.index_of_surjective LinearMap.fst_surjective,
    LinearMap.index_of_injective LinearMap.inl_injective, e₁.finrank_eq, ← e₂.finrank_eq]
  ring

section

variable {X Y W E : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : W →L[ℝ] E} {D : X →ₗ[ℝ] Y} {emb : X →ₗ[ℝ] W} {tgt : Y →ₗ[ℝ] E}

/-- The kernels and the cokernels of a linear map and of a Fredholm operator. -/
private theorem index_le_and [FiniteDimensional ℝ (Y ⧸ D.range)] (he : Injective emb)
    (ht : DenseRange tgt) (hL : IsFredholm L) (h : ∀ x, L (emb x) = tgt (D x)) :
    D.index ≤ L.toLinearMap.index ∧
      (L.toLinearMap.index ≤ D.index → ∀ w f, L w = tgt f → ∃ u, emb u = w) := by
  have : FiniteDimensional ℝ L.ker := hL.finite_ker
  have : FiniteDimensional ℝ (E ⧸ L.range) := hL.finite_coker
  have : IsClosed (L.range : Set E) := hL.isClosed_range
  let κ : D.ker →ₗ[ℝ] L.ker := emb.restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    exact (h x).trans (by rw [hx, map_zero])
  let γ : (Y ⧸ D.range) →ₗ[ℝ] E ⧸ L.range := D.range.mapQ L.range tgt (by
    rintro _ ⟨x, rfl⟩
    exact ⟨emb x, h x⟩)
  have h1 : Injective κ := fun x y hxy => Subtype.ext (he (congrArg Subtype.val hxy))
  have h2 : Surjective γ := by
    have h3 : IsClosed (γ.range : Set (E ⧸ L.range)) := Submodule.closed_of_finiteDimensional _
    have h4 : DenseRange (L.range.mkQ ∘ₗ tgt) :=
      L.range.mkQ_surjective.denseRange.comp ht continuous_quot_mk
    refine LinearMap.range_eq_top.1 (SetLike.coe_injective (h3.closure_eq.symm.trans
      (Set.eq_univ_of_univ_subset ?_)))
    rw [← h4.closure_range]
    refine closure_mono ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨D.range.mkQ y, rfl⟩
  have h3 := LinearMap.finrank_le_finrank_of_injective h1
  have h4 := LinearMap.finrank_le_finrank_of_surjective h2
  have h5 := D.index_eq_finrank_sub
  have h6 := L.toLinearMap.index_eq_finrank_sub
  refine ⟨by omega, fun hi w f hw => ?_⟩
  have : FiniteDimensional ℝ D.ker := .of_injective κ h1
  have h7 : Surjective κ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 h1
  have h8 : Injective γ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).2 h2
  obtain ⟨u, hu⟩ : f ∈ D.range := by
    rw [← Submodule.Quotient.mk_eq_zero]
    refine h8 (((Submodule.Quotient.mk_eq_zero L.range).2 ⟨w, hw⟩).trans (map_zero γ).symm)
  obtain ⟨v, hv⟩ := h7 ⟨w - emb u, by
    rw [LinearMap.mem_ker, map_sub, ContinuousLinearMap.coe_coe, hw, h, hu, sub_self]⟩
  exact ⟨v + u, by
    rw [map_add]
    exact eq_sub_iff_add_eq.1 (congrArg Subtype.val hv)⟩

end

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 Q₁ : Set (U → ℝ)} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Realisation U0 T0 Q0 W E} {D : U → T} {L : W →L[ℝ] E} {b : Border U T}

/-- The map with the further unknowns and equations of a framing. -/
private theorem exists_equiv (hD : IsLinearMap ℝ fun u : U0 => D u) (hT : ∀ u : U0, D u ∈ T0)
    (hb : b.IsFraming D U0 T0 Q₁) : ∃ S : (U0 × (Fin b.m → ℝ)) ≃ₗ[ℝ] T0 × (Fin b.n → ℝ),
      ∀ u, (hD.mk' _).codRestrict T0 hT u = (S (u, 0)).1 := by
  obtain ⟨hψ, -, ha, hs, hu⟩ := hb
  have hQ : IsLinearMap ℝ fun u : U0 => b.Q u :=
    ⟨fun u v => ha u u.2 v v.2, fun c u => hs c u u.2⟩
  let F : (U0 × (Fin b.m → ℝ)) →ₗ[ℝ] T0 × (Fin b.n → ℝ) :=
    (((hD.mk' _).codRestrict T0 hT).coprod
      (Fintype.linearCombination ℝ fun j => (⟨b.ψ j, hψ j⟩ : T0))).prod
        ((hQ.mk' _).coprod b.M.mulVecLin)
  have hF (x : U0 × (Fin b.m → ℝ)) (f : T0) (y : Fin b.n → ℝ) : F x = (f, y) ↔
      Border.extend D b.ψ b.Q b.M ((x.1 : U), x.2) = ((f : T), y) := by
    have h (u : U0) : ((hD.mk' _).codRestrict T0 hT u : T) = D u := rfl
    rw [Prod.ext_iff, Prod.ext_iff, Subtype.ext_iff]
    simp [F, h, Border.extend, Fintype.linearCombination_apply]
  refine ⟨.ofBijective F ⟨fun x y hxy => ?_, fun w => ?_⟩, fun u => ?_⟩
  · have h1 := (hu _ (F y).1.2 (F y).2).unique (y₁ := ((x.1 : U), x.2)) (y₂ := ((y.1 : U), y.2))
      ⟨x.1.2, (hF x _ _).1 hxy⟩ ⟨y.1.2, (hF y _ _).1 rfl⟩
    exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  · obtain ⟨x, ⟨h1, h2⟩, -⟩ := hu _ w.1.2 w.2
    exact ⟨(⟨x.1, h1⟩, x.2), (hF _ _ _).2 h2⟩
  · change _ = (F (u, 0)).1
    simp [F]

/-- **The index** of an operator which agrees with a map on good unknowns. -/
theorem Realisation.le_index (hD : IsLinearMap ℝ fun u : U0 => D u) (hT : ∀ u : U0, D u ∈ T0)
    (hb : b.IsFraming D U0 T0 Q₁) (hL : IsFredholm L)
    (h : ∀ u : U0, L (R.emb u) = R.tgt ⟨D u, hT u⟩) : (b.n : ℤ) - b.m ≤ L.toLinearMap.index := by
  obtain ⟨S, hS⟩ := exists_equiv hD hT hb
  obtain ⟨_, h1⟩ := index_part S hS
  rw [finrank_fin_fun, finrank_fin_fun] at h1
  exact h1 ▸ (index_le_and R.emb_injective R.denseRange_tgt hL h).1

/-- **Regularity.** If the index of the operator is not larger than that of the map, then the
solutions with good right-hand sides are good. -/
theorem Realisation.realises_of_index_le (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hT : ∀ u : U0, D u ∈ T0) (hb : b.IsFraming D U0 T0 Q₁) (hL : IsFredholm L)
    (h : ∀ u : U0, L (R.emb u) = R.tgt ⟨D u, hT u⟩)
    (hi : L.toLinearMap.index ≤ (b.n : ℤ) - b.m) : R.Realises D L where
  isLinearMap := hD
  mapsTo := hT
  comm := h
  regular w f hw := by
    obtain ⟨S, hS⟩ := exists_equiv hD hT hb
    obtain ⟨_, h1⟩ := index_part S hS
    rw [finrank_fin_fun, finrank_fin_fun] at h1
    exact (index_le_and R.emb_injective R.denseRange_tgt hL h).2 (hi.trans_eq h1.symm) w f hw

end FloerAnalysis.Orientation
