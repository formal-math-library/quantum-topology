/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Union

/-!
# One part of a union as a functional on the other

When two parts share out a glued system, the sum of the whole is the sum of the first part with a
further functional: the sum of the second with the values at the common middles frozen, with the
weights of the common vertices and edges taken out.

## Main definitions

* `FieldTheoryResults.RimSystem.transferFunctional`: the functional of the second part on the first.

## Main results

* `FieldTheoryResults.RimSystem.transferFunctional_congr`: it sees only the common middles.
* `FieldTheoryResults.RimSystem.systemSumWith_union_transfer`: the sum of the union.
-/

open Function Set StateSum
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

/-- A factor that sees only a part of the labels and states comes out of the nested sum. -/
theorem assignSum_assignSum_mul_of_subset {W J I R : Type*} [CommSemiring R]
    {col : W → Finset J} {st : (W → J) → W → Finset I} {E K : Finset W} {F L : Finset W}
    (hK : K ⊆ E) (hL : L ⊆ F) (b : W → J) (b' : W → I) {P g : (W → J) → (W → I) → R}
    (hP : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑E → EqOn s s' ↑F → P χ s = P χ' s')
    (hg : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑K → EqOn s s' ↑L → g χ s = g χ' s')
    (hstE : ∀ ⦃χ χ'⦄, EqOn χ χ' ↑E → ∀ x ∈ F, st χ x = st χ' x)
    (hstK : ∀ ⦃χ χ'⦄, EqOn χ χ' ↑K → ∀ x ∈ L, st χ x = st χ' x) :
    (assignSum col E b fun χ => assignSum (st χ) F b' fun s => P χ s * g χ s) =
      assignSum col K b fun κ => assignSum (st κ) L b' fun τ =>
        g κ τ * assignSum col E b fun χ => assignSum (st χ) F b' fun s =>
          frozenAt K L κ τ χ s * P χ s := by
  have key := assignSum_assignSum_union_mul (col := col) (st := st) (E₁ := E) (E₂ := K)
    (F₁ := F) (F₂ := L) b b' hP hg hstE hstK (by
      simpa only [Finset.inter_eq_right.2 hK, Finset.inter_eq_right.2 hL] using hstK)
  simp only [Finset.union_eq_left.2 hK, Finset.union_eq_left.2 hL, Finset.inter_eq_right.2 hK,
    Finset.inter_eq_right.2 hL] at key
  rw [key]
  refine assignSum_congr fun κ hκ hb => assignSum_congr fun τ hτ hb' => ?_
  rw [mul_comm]
  refine congrArg (· * _) ?_
  refine Eq.trans (assignSum_congr (F' := fun χ => if ∀ x ∈ K, χ x = κ x then g χ τ else 0)
    fun χ _ _ => ?_) (assignSum_ite_eq_single (fun χ => g χ τ) hκ hb)
  by_cases hχ : ∀ x ∈ K, χ x = κ x
  · rw [if_pos hχ, ← assignSum_ite_eq_single (b := b') (fun s => g χ s)
      (fun x hx => hstK hχ x hx ▸ hτ x hx) hb']
    refine assignSum_congr fun s _ _ => ?_
    by_cases hs : ∀ x ∈ L, s x = τ x
    · rw [frozenAt, if_pos ⟨hχ, hs⟩, one_mul, if_pos hs]
    · rw [frozenAt, if_neg fun h => hs h.2, zero_mul, if_neg hs]
  · rw [if_neg hχ]
    exact Finset.sum_eq_zero fun s _ => mul_eq_zero_of_left (if_neg fun h => hχ h.1) _

variable {W W₁ W₂ : Type} [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂]
  {B : Set W} {B₁ : Set W₁} {B₂ : Set W₂} (T₁ : TetraSystem W₁ B₁) (T₂ : TetraSystem W₂ B₂)
  (i₁ : C(W₁, W)) (i₂ : C(W₂, W)) {G : Type w'} [Group G] {ρ : PathDegree W G}
  {ρ₁ : PathDegree W₁ G} (ρ₂ : PathDegree W₂ G) {k : Type*} [Field k] {J I₀ : Type*}
  (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k)
  (c : k) [Nonempty J] [Nonempty I₀]

/-- **The second part as a functional on the first**: its sum with the values at the common
middles frozen, with the weights of the common vertices and edges taken out. -/
def transferFunctional (Φ₂ : (W₂ → J) → (W₂ → I₀) → k) (χ : W₁ → J) (s : W₁ → I₀) : k :=
  c ^ (T₁.vertexPoints.image i₁ ∩ T₂.vertexPoints.image i₂).card *
      (∏ p ∈ T₁.edgeCentres.filter fun x => i₁ x ∈ T₂.edgeCentres.image i₂, d (χ p))⁻¹ *
    systemSumWith ρ₂ T₂ gp gn col st d c fun χ' s' =>
      frozenAt (T₂.edgeCentres.filter fun x => i₂ x ∈ T₁.edgeCentres.image i₁)
        (T₂.faceCentres.filter fun x => i₂ x ∈ T₁.faceCentres.image i₁)
        (extend i₁ χ (fun _ => Classical.arbitrary J) ∘ i₂)
        (extend i₁ s (fun _ => Classical.arbitrary I₀) ∘ i₂) χ' s' * Φ₂ χ' s'

variable {T₁ T₂ i₁ i₂} {ρ₂}

/-- The functional sees only the values at the common middles. -/
theorem transferFunctional_congr (hi : Injective i₁) (Φ₂ : (W₂ → J) → (W₂ → I₀) → k)
    {χ χ' : W₁ → J} {s s' : W₁ → I₀}
    (hχ : ∀ x ∈ T₁.edgeCentres, i₁ x ∈ T₂.edgeCentres.image i₂ → χ x = χ' x)
    (hs : ∀ x ∈ T₁.faceCentres, i₁ x ∈ T₂.faceCentres.image i₂ → s x = s' x) :
    transferFunctional T₁ T₂ i₁ i₂ ρ₂ gp gn col st d c Φ₂ χ s =
      transferFunctional T₁ T₂ i₁ i₂ ρ₂ gp gn col st d c Φ₂ χ' s' := by
  refine congrArg₂ (· * ·) (congrArg (_ * ·⁻¹) (Finset.prod_congr rfl fun p hp => by
    rw [hχ p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2])) ?_
  refine congrArg (systemSumWith ρ₂ T₂ gp gn col st d c) (funext fun ψ => funext fun r => ?_)
  refine congrArg (· * _) (if_congr (and_congr (forall₂_congr fun y hy => ?_)
    (forall₂_congr fun y hy => ?_)) rfl rfl)
  · obtain ⟨hy, hy'⟩ := Finset.mem_filter.1 hy
    obtain ⟨z, hz, e⟩ := Finset.mem_image.1 hy'
    rw [comp_apply, comp_apply, ← e, hi.extend_apply, hi.extend_apply,
      hχ z hz (e ▸ Finset.mem_image_of_mem _ hy)]
  · obtain ⟨hy, hy'⟩ := Finset.mem_filter.1 hy
    obtain ⟨z, hz, e⟩ := Finset.mem_image.1 hy'
    rw [comp_apply, comp_apply, ← e, hi.extend_apply, hi.extend_apply,
      hs z hz (e ▸ Finset.mem_image_of_mem _ hy)]

variable {U : TetraSystem W B} {ι₁ : Fin T₁.card → Fin U.card} {ι₂ : Fin T₂.card → Fin U.card}

/-- **The sum of a union is the sum of one part with the functional of the other.** -/
theorem systemSumWith_union_transfer (e : Fin T₁.card ⊕ Fin T₂.card ≃ Fin U.card)
    (he₁ : ∀ t, e (Sum.inl t) = ι₁ t) (he₂ : ∀ t, e (Sum.inr t) = ι₂ t)
    (h₁ : IsPart T₁ U i₁ ι₁) (h₂ : IsPart T₂ U i₂ ι₂) (hU : U.IsGlued)
    (hρ₁ : ∀ {x y : W₁} (p : Path x y), ρ₁.deg p = ρ.deg (p.map i₁.continuous))
    (hρ₂ : ∀ {x y : W₂} (p : Path x y), ρ₂.deg p = ρ.deg (p.map i₂.continuous))
    (hc : c ≠ 0) (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0)
    {Φ₁ : (W₁ → J) → (W₁ → I₀) → k} {Φ₂ : (W₂ → J) → (W₂ → I₀) → k}
    (hΦ₁ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T₁.edgeCentres → EqOn s s' ↑T₁.faceCentres →
      Φ₁ χ s = Φ₁ χ' s')
    (hΦ₂ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T₂.edgeCentres → EqOn s s' ↑T₂.faceCentres →
      Φ₂ χ s = Φ₂ χ' s') :
    systemSumWith ρ U gp gn col st d c
        (fun χ s => Φ₁ (χ ∘ i₁) (s ∘ i₁) * Φ₂ (χ ∘ i₂) (s ∘ i₂)) =
      systemSumWith ρ₁ T₁ gp gn col st d c fun χ s =>
        Φ₁ χ s * transferFunctional T₁ T₂ i₁ i₂ ρ₂ gp gn col st d c Φ₂ χ s := by
  set E₁ := T₁.edgeCentres.image i₁
  set E₂ := T₂.edgeCentres.image i₂
  set F₁ := T₁.faceCentres.image i₁
  set F₂ := T₂.faceCentres.image i₂
  set Ψ := transferFunctional T₁ T₂ i₁ i₂ ρ₂ gp gn col st d c Φ₂
  have hE : E₁ ∩ E₂ = (T₁.edgeCentres.filter fun x => i₁ x ∈ E₂).image i₁ := by
    rw [← Finset.filter_mem_eq_inter, Finset.filter_image]
  have hF : F₁ ∩ F₂ = (T₁.faceCentres.filter fun x => i₁ x ∈ F₂).image i₁ := by
    rw [← Finset.filter_mem_eq_inter, Finset.filter_image]
  have hΨ : ∀ ⦃χ χ' : W → J⦄ ⦃s s' : W → I₀⦄, EqOn χ χ' ↑(E₁ ∩ E₂) → EqOn s s' ↑(F₁ ∩ F₂) →
      Ψ (χ ∘ i₁) (s ∘ i₁) = Ψ (χ' ∘ i₁) (s' ∘ i₁) := fun χ χ' s s' he hf =>
    transferFunctional_congr gp gn col st d c h₁.injective Φ₂
      (fun x hx hx' => he (Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ hx, hx'⟩))
      (fun x hx hx' => hf (Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ hx, hx'⟩))
  let P : (W → J) → (W → I₀) → k := fun χ s =>
    (∏ p ∈ E₁, d (χ p)) * (Φ₁ (χ ∘ i₁) (s ∘ i₁) * ∏ t, cellWeight U gp gn (ι₁ t) χ s)
  have hP : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑E₁ → EqOn s s' ↑F₁ → P χ s = P χ' s' :=
    fun χ χ' s s' he hf => congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp => by rw [he hp])
      (congrArg₂ (· * ·) (hΦ₁ (fun x hx => he (Finset.mem_image_of_mem _ hx))
        fun x hx => hf (Finset.mem_image_of_mem _ hx)) (h₁.prod_cellWeight_congr gp gn he hf))
  have hstK : ∀ ⦃χ χ'⦄, EqOn χ χ' ↑(E₁ ∩ E₂) → ∀ x ∈ F₁ ∩ F₂,
      stateSet U st χ x = stateSet U st χ' x := by
    intro χ χ' he x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.1 hx
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 hx₁
    obtain ⟨y₂, hy₂, hy⟩ := Finset.mem_image.1 hx₂
    obtain ⟨t, j, rfl⟩ := T₁.mem_faceCentres.1 hy₁
    obtain ⟨t', j', rfl⟩ := T₂.mem_faceCentres.1 hy₂
    rw [← h₁.faceCentre_eq, ← h₂.faceCentre_eq] at hy
    have hmem : ∀ p q : Fin 3, p < q →
        χ (U.edgeCentre (ι₁ t) (j.succAbove p) (j.succAbove q)) =
          χ' (U.edgeCentre (ι₁ t) (j.succAbove p) (j.succAbove q)) := fun p q hpq => by
      refine he (Finset.mem_coe.2 (Finset.mem_inter.2 ⟨Finset.mem_image.2
        ⟨_, T₁.mem_edgeCentres.2 ⟨t, _, _, Fin.strictMono_succAbove j hpq, rfl⟩,
          (h₁.edgeCentre_eq t _ _).symm⟩, Finset.mem_image.2
        ⟨_, T₂.mem_edgeCentres.2 ⟨t', _, _, Fin.strictMono_succAbove j' hpq, rfl⟩, ?_⟩⟩))
      rw [← h₂.edgeCentre_eq]
      exact U.edgeCentre_eq_of_faceCentre_eq (a := (ι₂ t', j')) (b := (ι₁ t, j)) hy p q
    rw [← h₁.faceCentre_eq, stateSet_faceCentre, stateSet_faceCentre, hmem 1 2 (by decide),
      hmem 0 2 (by decide), hmem 0 1 (by decide)]
  have hpart : ∀ Φ : (W₁ → J) → (W₁ → I₀) → k, systemSumWith ρ₁ T₁ gp gn col st d c Φ =
      c⁻¹ ^ (T₁.vertexPoints.image i₁).card *
        assignSum (fun p => col (colourDeg ρ U p)) E₁ (fun _ => Classical.arbitrary J) fun χ =>
          assignSum (stateSet U st χ) F₁ (fun _ => Classical.arbitrary I₀) fun s =>
            (∏ p ∈ E₁, d (χ p)) *
              (Φ (χ ∘ i₁) (s ∘ i₁) * ∏ t, cellWeight U gp gn (ι₁ t) χ s) := fun Φ => by
    rw [h₁.systemSumWith_eq hρ₁ gp gn col st d c hU]
    exact congrArg _ (assignSum_congr fun χ _ _ => mul_assignSum _ _)
  rw [systemSumWith_union gp gn col st d c e he₁ he₂ h₁ h₂ hU hρ₁ hρ₂ hc hd hΦ₁ hΦ₂,
    hpart fun χ s => Φ₁ χ s * Ψ χ s]
  have hsplit := assignSum_assignSum_mul_of_subset (col := fun p => col (colourDeg ρ U p))
    (st := stateSet U st) (Finset.inter_subset_left (s₁ := E₁) (s₂ := E₂))
    (Finset.inter_subset_left (s₁ := F₁) (s₂ := F₂)) (fun _ => Classical.arbitrary J)
    (fun _ => Classical.arbitrary I₀) (g := fun χ s => Ψ (χ ∘ i₁) (s ∘ i₁)) hP
    (fun _ _ _ _ he hf => hΨ he hf) (fun _ _ he x hx => h₁.stateSet_congr st he hx) hstK
  rw [assignSum_congr (F' := fun χ => assignSum (stateSet U st χ) F₁
      (fun _ => Classical.arbitrary I₀) fun s => P χ s * Ψ (χ ∘ i₁) (s ∘ i₁))
    fun χ _ _ => assignSum_congr fun s _ _ => by simp only [P]; ring,
    hsplit, mul_assignSum]
  refine assignSum_congr fun κ _ _ => ?_
  rw [mul_assignSum]
  refine assignSum_congr fun τ _ _ => ?_
  -- the first part with frozen values
  have hfirst : systemSumWith ρ₁ T₁ gp gn col st d c (fun χ s =>
      frozenAt (T₁.edgeCentres.filter fun x => i₁ x ∈ E₂)
        (T₁.faceCentres.filter fun x => i₁ x ∈ F₂) (κ ∘ i₁) (τ ∘ i₁) χ s * Φ₁ χ s) =
      c⁻¹ ^ (T₁.vertexPoints.image i₁).card *
        assignSum (fun p => col (colourDeg ρ U p)) E₁ (fun _ => Classical.arbitrary J) fun χ =>
          assignSum (stateSet U st χ) F₁ (fun _ => Classical.arbitrary I₀) fun s =>
            frozenAt (E₁ ∩ E₂) (F₁ ∩ F₂) κ τ χ s * P χ s := by
    rw [hpart]
    refine congrArg _ (assignSum_congr fun χ _ _ => assignSum_congr fun s _ _ => ?_)
    simp only [P, IsPart.frozenAt_comp (i := i₁) _ _ _ _ hE hF]
    ring
  -- the functional at the frozen values
  have hvalue : Ψ (κ ∘ i₁) (τ ∘ i₁) =
      c ^ (T₁.vertexPoints.image i₁ ∩ T₂.vertexPoints.image i₂).card *
          (∏ p ∈ E₁ ∩ E₂, d (κ p))⁻¹ *
        systemSumWith ρ₂ T₂ gp gn col st d c fun χ s =>
          frozenAt (T₂.edgeCentres.filter fun x => i₂ x ∈ E₁)
            (T₂.faceCentres.filter fun x => i₂ x ∈ F₁) (κ ∘ i₂) (τ ∘ i₂) χ s * Φ₂ χ s := by
    refine congrArg₂ (· * ·) (congrArg (_ * ·⁻¹) ?_) ?_
    · rw [hE, Finset.prod_image fun x _ y _ h => h₁.injective h]
      rfl
    · refine congrArg (systemSumWith ρ₂ T₂ gp gn col st d c) (funext fun ψ => funext fun r => ?_)
      refine congrArg (· * _) (if_congr (and_congr (forall₂_congr fun y hy => ?_)
        (forall₂_congr fun y hy => ?_)) rfl rfl)
      all_goals
        obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hy).2
        rw [comp_apply, comp_apply, ← hz, h₁.injective.extend_apply, comp_apply]
  rw [hfirst, hvalue]
  ring

end FieldTheoryResults.RimSystem

end
