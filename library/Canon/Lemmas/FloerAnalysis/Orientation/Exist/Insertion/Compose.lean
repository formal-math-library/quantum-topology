/-
The sign of a composite of two insertions.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.NoZero

/-!
# Composite insertions

When an insertion is the composite of two, their signs multiply: the framing after both is, up to
the names of the places, the framing after the composite.

## Main results

* `FloerAnalysis.Orientation.IsInsertion.isInsertionSign_comp`: the sign of a composite.
* `FloerAnalysis.Orientation.IsInsertion.comp_isChange`: an insertion after a change of frame.
-/

open Set Filter Topology HeegaardFloer SingularInstanton
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d n : ℕ}

section Entries

variable (f : StripBorder d) (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
  (Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ) (p : Fin n → ℝ × ℝ)
  (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ)

/-- The old vectors in the border of a sum. -/
theorem sphereSumBorder_ψ_left (j : Fin f.m) :
    (StripRep.sphereSumBorder f M Q p v).ψ (Fin.castAdd (0 * 2) j) = fieldMul M (f.ψ j) := by
  exact Fin.append_left (fun j => fieldMul M (f.ψ j))
    (Border.ofComplex id 0 n Fin.elim0 (fun ξ k => v k (ξ (p k))) 0 : StripBorder d).ψ j

/-- The old equations in the border of a sum. -/
theorem sphereSumBorder_Q_left (u : ℝ × ℝ → Fin d → ℂ) (i : Fin f.n) :
    (StripRep.sphereSumBorder f M Q p v).Q u (Fin.castAdd (n * 2) i) = Q u i := by
  exact Fin.append_left (Q u)
    ((Border.ofComplex id 0 n Fin.elim0 (fun ξ k => v k (ξ (p k))) 0 : StripBorder d).Q u) i

/-- The new equations in the border of a sum. -/
theorem sphereSumBorder_Q_right (u : ℝ × ℝ → Fin d → ℂ) (i : Fin (n * 2)) :
    (StripRep.sphereSumBorder f M Q p v).Q u (Fin.natAdd f.n i) =
      if (i.modNat : ℕ) = 0 then (v i.divNat (u (p i.divNat))).re
      else (v i.divNat (u (p i.divNat))).im := by
  exact Fin.append_right (Q u)
    ((Border.ofComplex id 0 n Fin.elim0 (fun ξ k => v k (ξ (p k))) 0 : StripBorder d).Q u) i

/-- The old matrix in the border of a sum. -/
theorem sphereSumBorder_M_left (i : Fin f.n) (j : Fin f.m) :
    (StripRep.sphereSumBorder f M Q p v).M (Fin.castAdd (n * 2) i) (Fin.castAdd (0 * 2) j) =
      f.M i j := by
  show Fin.addCases (motive := fun _ => ℝ)
    (fun i₁ : Fin f.n => Fin.addCases (motive := fun _ => ℝ) (f.M i₁) (0 : Fin (0 * 2) → ℝ)
      (Fin.castAdd (0 * 2) j))
    (fun i₂ : Fin (n * 2) => Fin.addCases (motive := fun _ => ℝ) (0 : Fin f.m → ℝ)
      ((Border.ofComplex id 0 n Fin.elim0 (fun ξ k => v k (ξ (p k))) 0 : StripBorder d).M i₂)
      (Fin.castAdd (0 * 2) j)) (Fin.castAdd (n * 2) i) = _
  rw [Fin.addCases_left, Fin.addCases_left]

/-- The matrix has no entries on the new equations. -/
theorem sphereSumBorder_M_right (i : Fin (n * 2)) (j : Fin f.m) :
    (StripRep.sphereSumBorder f M Q p v).M (Fin.natAdd f.n i) (Fin.castAdd (0 * 2) j) = 0 := by
  show Fin.addCases (motive := fun _ => ℝ)
    (fun i₁ : Fin f.n => Fin.addCases (motive := fun _ => ℝ) (f.M i₁) (0 : Fin (0 * 2) → ℝ)
      (Fin.castAdd (0 * 2) j))
    (fun i₂ : Fin (n * 2) => Fin.addCases (motive := fun _ => ℝ) (0 : Fin f.m → ℝ)
      ((Border.ofComplex id 0 n Fin.elim0 (fun ξ k => v k (ξ (p k))) 0 : StripBorder d).M i₂)
      (Fin.castAdd (0 * 2) j)) (Fin.natAdd f.n i) = _
  rw [Fin.addCases_right]
  exact Fin.addCases_left j

end Entries

namespace IsInsertion

variable {a b : Fin d → ℝ}

set_option maxHeartbeats 800000 in
-- three blocks of places are compared
/-- **The sign of a composite is the product of the signs.** -/
theorem isInsertionSign_comp {n₁ n₂ : ℕ} {S S₁ S₂ M₁ M₂ M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {p₁ : Fin n₁ → ℝ × ℝ} {v₁ : Fin n₁ → (Fin d → ℂ) →L[ℝ] ℂ}
    {p₂ : Fin n₂ → ℝ × ℝ} {v₂ : Fin n₂ → (Fin d → ℂ) →L[ℝ] ℂ}
    {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}
    {sgn₀ sgn₁ sgn₂ : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h₁ : IsInsertion a b S S₁ M₁ p₁ v₁)
    (h₂ : IsInsertion a (shiftEnd n₁ b) S₁ S₂ M₂ p₂ v₂)
    (h : IsInsertion a b S S₂ M p v) (ha : IsGeneric a) (hb : IsGeneric b)
    (hM : ∀ q ∈ strip, M q = M₂ q * M₁ q) (hn : n₁ + n₂ = n)
    (hp₁ : ∀ k, p (Fin.cast hn (Fin.castAdd n₂ k)) = p₁ k)
    (hp₂ : ∀ k, p (Fin.cast hn (Fin.natAdd n₁ k)) = p₂ k)
    (hv₁ : ∀ k w, v (Fin.cast hn (Fin.castAdd n₂ k)) w = v₁ k (Ring.inverse (M₂ (p₁ k)) w))
    (hv₂ : ∀ k, v (Fin.cast hn (Fin.natAdd n₁ k)) = v₂ k)
    (hs₀ : IsModelSign a b sgn₀) (hs₂ : IsModelSign a (shiftEnd n b) sgn₂) {η₁ η₂ : ℤ}
    (hη₁ : IsInsertionSign sgn₀ sgn₁ S S₁ M₁ p₁ v₁ η₁)
    (hη₂ : IsInsertionSign sgn₁ sgn₂ S₁ S₂ M₂ p₂ v₂ η₂) :
    IsInsertionSign sgn₀ sgn₂ S S₂ M p v (η₂ * η₁) := by
  have hb₁ : IsGeneric (shiftEnd (n₁ : ℤ) b) := isGeneric_shiftEnd _ hb
  obtain ⟨f, q, ℓ, hf, hq⟩ := exists_framing_avoiding ha hb h.potential (finite_range p)
  have hr₁ : range p₁ ⊆ range p := range_subset_iff.2 fun k => ⟨_, hp₁ k⟩
  have hr₂ : range p₂ ⊆ range p := range_subset_iff.2 fun k => ⟨_, hp₂ k⟩
  have hq₁ : Avoids f (range p₁) q ℓ :=
    ⟨fun i => ⟨(hq.mem i).1, fun hx => (hq.mem i).2 (hr₁ hx)⟩, hq.eq⟩
  have hp₁₂ : ∀ k, p₁ k ∉ range p₂ := by
    rintro k ⟨l, hl⟩
    rw [← hp₁, ← hp₂] at hl
    have := congrArg Fin.val (Fin.cast_injective hn (h.injective hl))
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have hps₁ : ∀ k, p₁ k ∈ strip := fun k => ⟨Ioo_subset_Icc_self (h₁.interior k).1, mem_univ _⟩
  -- the framing in between
  let Q₁ := liftForms M₁ q ℓ
  have hQ₁ : IsLift M₁ f Q₁ := h₁.isLift_liftForms hq₁
  let g₁ := StripRep.sphereSumBorder f M₁ Q₁ p₁ v₁
  have hg₁ : IsModelFraming g₁ S₁ := h₁.isFraming_of_isLift ha hb hf hQ₁
  have e₁ : sgn₁ S₁ g₁ = η₁ * sgn₀ S f := hη₁ f Q₁ hf hQ₁
  let q' : Fin g₁.n → ℝ × ℝ := Fin.append q fun i : Fin (n₁ * 2) => p₁ i.divNat
  let ℓ' : Fin g₁.n → (Fin d → ℂ) →L[ℝ] ℝ :=
    Fin.append (fun i => (ℓ i).comp (Ring.inverse (M₁ (q i)))) fun i : Fin (n₁ * 2) =>
      if (i.modNat : ℕ) = 0 then Complex.reCLM.comp (v₁ i.divNat)
      else Complex.imCLM.comp (v₁ i.divNat)
  have hq' : Avoids g₁ (range p₂) q' ℓ' := by
    refine ⟨fun i => ?_, fun u i => ?_⟩
    · change Fin (f.n + n₁ * 2) at i
      show Fin.append q (fun i : Fin (n₁ * 2) => p₁ i.divNat) i ∈ strip \ range p₂
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact ⟨(hq.mem i).1, fun hx => (hq.mem i).2 (hr₂ hx)⟩
      | right i =>
        rw [Fin.append_right]
        exact ⟨hps₁ _, hp₁₂ _⟩
    · change Fin (f.n + n₁ * 2) at i
      induction i using Fin.addCases with
      | left i =>
        refine (sphereSumBorder_Q_left f M₁ Q₁ p₁ v₁ u i).trans ?_
        simp only [ℓ', q', Fin.append_left]
        rfl
      | right i =>
        refine (sphereSumBorder_Q_right f M₁ Q₁ p₁ v₁ u i).trans ?_
        simp only [ℓ', q', Fin.append_right]
        split <;> rfl
  -- the framing after both
  let Q₂ := liftForms M₂ q' ℓ'
  have hQ₂ : IsLift M₂ g₁ Q₂ := h₂.isLift_liftForms hq'
  let g₂ := StripRep.sphereSumBorder g₁ M₂ Q₂ p₂ v₂
  have e₂ : sgn₂ S₂ g₂ = η₂ * sgn₁ S₁ g₁ := hη₂ g₁ Q₂ hg₁ hQ₂
  have hg₂ : IsModelFraming g₂ S₂ := h₂.isFraming_of_isLift ha hb₁ hg₁ hQ₂
  -- the framing after the composite
  let Q := liftForms M q ℓ
  have hQ : IsLift M f Q := h.isLift_liftForms hq
  let G := StripRep.sphereSumBorder f M Q p v
  have hG : IsModelFraming G S₂ := h.isFraming_of_isLift ha hb hf hQ
  refine h.isInsertionSign_of_eq ha hb hs₀ hs₂ hf hQ ?_
  rw [hs₂.mul_relSign S₂ g₂ G h.potential' hg₂ hG, e₂, e₁]
  suffices hrel : modelRelSign S₂ g₂ G = 1 by rw [hrel, mul_one, mul_assoc]
  have hlin :=
    ((stripModel d).realises a _ S₂ ha (isGeneric_shiftEnd _ hb) h.potential').isLinearMap
  have hm : g₂.m = G.m := rfl
  have hnn : g₂.n = G.n := show f.n + n₁ * 2 + n₂ * 2 = f.n + n * 2 by omega
  have hc : n₁ * 2 + n₂ * 2 = n * 2 := by omega
  have il : ∀ i : Fin f.n, Fin.cast hnn (Fin.castAdd (n₂ * 2) (Fin.castAdd (n₁ * 2) i)) =
      Fin.castAdd (n * 2) i := fun i => Fin.ext rfl
  have im : ∀ i : Fin (n₁ * 2), Fin.cast hnn (Fin.castAdd (n₂ * 2) (Fin.natAdd f.n i)) =
      Fin.natAdd f.n (Fin.cast hc (Fin.castAdd (n₂ * 2) i)) := fun i => Fin.ext rfl
  have ir : ∀ i : Fin (n₂ * 2), Fin.cast hnn (Fin.natAdd (f.n + n₁ * 2) i) =
      Fin.natAdd f.n (Fin.cast hc (Fin.natAdd (n₁ * 2) i)) := fun i =>
    Fin.ext (Nat.add_assoc _ _ _)
  have dm : ∀ i : Fin (n₁ * 2), (Fin.cast hc (Fin.castAdd (n₂ * 2) i)).divNat =
      Fin.cast hn (Fin.castAdd n₂ i.divNat) := fun i => Fin.ext rfl
  have dr : ∀ i : Fin (n₂ * 2), (Fin.cast hc (Fin.natAdd (n₁ * 2) i)).divNat =
      Fin.cast hn (Fin.natAdd n₁ i.divNat) ∧
      ((Fin.cast hc (Fin.natAdd (n₁ * 2) i)).modNat : ℕ) = i.modNat := fun i => by
    refine ⟨Fin.ext ?_, ?_⟩ <;>
      simp only [Fin.coe_divNat, Fin.coe_modNat, Fin.val_cast, Fin.val_natAdd] <;> omega
  refine (relSign_reindex (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (Q0 := stripForms d) (f := g₂) (g := G) hlin hm hnn 1 1 (fun j => ?_) (fun u i => ?_)
    (fun i j => ?_) hG).trans (by simp)
  · change Fin (f.m + 0 * 2 + 0 * 2) at j
    induction j using Fin.addCases with
    | right j => exact absurd j.2 (by simp)
    | left j =>
      induction j using Fin.addCases with
      | right j => exact absurd j.2 (by simp)
      | left j =>
        refine (sphereSumBorder_ψ_left g₁ M₂ Q₂ p₂ v₂ _).trans ?_
        rw [show g₁.ψ (Fin.castAdd (0 * 2) j) = fieldMul M₁ (f.ψ j) from
          sphereSumBorder_ψ_left f M₁ Q₁ p₁ v₁ j]
        refine Eq.trans (funext fun x => ?_) (sphereSumBorder_ψ_left f M Q p v j).symm
        simp only [fieldMul_apply]
        by_cases hx : x ∈ strip
        · rw [hM x hx]
          rfl
        · rw [(hf.1 j).1 x hx, map_zero, map_zero, map_zero]
  · change Fin (f.n + n₁ * 2 + n₂ * 2) at i
    show g₂.Q u i = G.Q u (Fin.cast hnn i)
    induction i using Fin.addCases with
    | left i =>
      refine (sphereSumBorder_Q_left g₁ M₂ Q₂ p₂ v₂ u i).trans ?_
      induction i using Fin.addCases with
      | left i =>
        refine Eq.trans ?_
          ((sphereSumBorder_Q_left f M Q p v u i).symm.trans (congrArg (G.Q u) (il i)).symm)
        simp only [Q₂, Q, liftForms, ℓ', q', Fin.append_left]
        obtain ⟨u₁, hu₁⟩ := h₁.isUnit (hq.mem i).1 (hq₁.mem i).2
        obtain ⟨u₂, hu₂⟩ := h₂.isUnit (hq.mem i).1 fun hx => (hq.mem i).2 (hr₂ hx)
        rw [hM _ (hq.mem i).1, ← hu₁, ← hu₂, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit,
          Ring.inverse_unit, mul_inv_rev, Units.val_mul]
        rfl
      | right i =>
        refine Eq.trans ?_
          ((sphereSumBorder_Q_right f M Q p v u _).symm.trans (congrArg (G.Q u) (im i)).symm)
        simp only [Q₂, liftForms, ℓ', q', Fin.append_right, dm, hp₁, hv₁]
        show _ = if (i.modNat : ℕ) = 0 then _ else _
        split <;> rfl
    | right i =>
      refine (sphereSumBorder_Q_right g₁ M₂ Q₂ p₂ v₂ u i).trans ?_
      refine Eq.trans ?_
        ((sphereSumBorder_Q_right f M Q p v u _).symm.trans (congrArg (G.Q u) (ir i)).symm)
      rw [(dr i).1, (dr i).2, hp₂, hv₂]
  · change Fin (f.n + n₁ * 2 + n₂ * 2) at i
    change Fin (f.m + 0 * 2 + 0 * 2) at j
    show g₂.M i j = G.M (Fin.cast hnn i) (Fin.cast hm j)
    induction j using Fin.addCases with
    | right j => exact absurd j.2 (by simp)
    | left j =>
      induction j using Fin.addCases with
      | right j => exact absurd j.2 (by simp)
      | left j =>
        induction i using Fin.addCases with
        | left i =>
          refine (sphereSumBorder_M_left g₁ M₂ Q₂ p₂ v₂ i (Fin.castAdd (0 * 2) j)).trans ?_
          induction i using Fin.addCases with
          | left i =>
            exact (sphereSumBorder_M_left f M₁ Q₁ p₁ v₁ i j).trans
              ((sphereSumBorder_M_left f M Q p v i j).symm.trans
                (congrArg (G.M · (Fin.castAdd (0 * 2) j)) (il i)).symm)
          | right i =>
            exact (sphereSumBorder_M_right f M₁ Q₁ p₁ v₁ i j).trans
              ((sphereSumBorder_M_right f M Q p v _ j).symm.trans
                (congrArg (G.M · (Fin.castAdd (0 * 2) j)) (im i)).symm)
        | right i =>
          exact (sphereSumBorder_M_right g₁ M₂ Q₂ p₂ v₂ i (Fin.castAdd (0 * 2) j)).trans
            ((sphereSumBorder_M_right f M Q p v _ j).symm.trans
              (congrArg (G.M · (Fin.castAdd (0 * 2) j)) (ir i)).symm)

/-- An insertion after a change of frame. -/
theorem comp_isChange {S S₁ S₂ H D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {p₀ : Fin 0 → ℝ × ℝ} {v₀ : Fin 0 → (Fin d → ℂ) →L[ℝ] ℂ}
    {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}
    (hH : IsInsertion a b S S₁ H p₀ v₀) (h : IsInsertion a b S₁ S₂ D p v) :
    IsInsertion a b S S₂ (fun q => D q * H q) p v := by
  have hu : ∀ q ∈ strip, IsUnit (H q) := hH.isChange.isUnit
  have hps : ∀ k, p k ∈ strip := fun k => ⟨Ioo_subset_Icc_self (h.interior k).1, mem_univ _⟩
  have hr : ∀ k, range (D (p k) * H (p k)) = range (D (p k)) := fun k =>
    (ContinuousLinearMap.isUnit_iff_bijective.1 (hu _ (hps k))).2.range_comp (D (p k))
  exact
    { potential := hH.potential
      potential' := h.potential'
      contDiffOn := h.contDiffOn.clm_comp hH.contDiffOn
      map_smul_I := fun q hq =>
        commute_mulI_iff.1 ((h.commute hq).mul_left (hH.commute hq))
      edges := fun t => by
        simp only [(h.edges t).1, (h.edges t).2, (hH.edges t).1, (hH.edges t).2]
        exact ⟨mul_one 1, mul_one 1⟩
      left := ((h.endLimit_left.mul hH.endLimit_left).congr_limit fun s _ => by
        rw [zeroRotation_zero, mul_one]; rfl).convergesAtEnd
      right := ((h.endLimit_right.mul hH.endLimit_right).congr_limit fun s _ => by
        rw [Nat.cast_zero, zeroRotation_zero, mul_one]).convergesAtEnd
      injective := h.injective
      interior := h.interior
      bijective := fun q hq hp =>
        (h.bijective q hq hp).comp (ContinuousLinearMap.isUnit_iff_bijective.1 (hu q hq))
      surjective := h.surjective
      eq_zero_iff := fun k w => by rw [hr k]; exact h.eq_zero_iff k w
      simpleZero := fun k => by
        obtain ⟨w, hw, hw₁, hw₂⟩ := h.simpleZero k
        set x := Ring.inverse (H (p k)) w
        have hx : H (p k) x = w :=
          DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu _ (hps k))) w
        have e : ∀ z : ℝ × ℝ, v k (fderivWithin ℝ (fun q => D q * H q) strip (p k) z x) =
            v k (fderivWithin ℝ D strip (p k) z w) := fun z => by
          rw [fderivWithin_fun_mul' (uniqueDiffOn_strip _ (hps k))
            ((h.contDiffOn _ (hps k)).differentiableWithinAt (by simp))
            ((hH.contDiffOn _ (hps k)).differentiableWithinAt (by simp))]
          show v k (D (p k) (fderivWithin ℝ H strip (p k) z x) +
            fderivWithin ℝ D strip (p k) z (H (p k) x)) = _
          rw [map_add, hx, (h.eq_zero_iff k _).2 ⟨_, rfl⟩, zero_add]
        refine ⟨x, ?_, ?_, ?_⟩
        · show D (p k) (H (p k) x) = 0
          rw [hx, hw]
        · rw [e]; exact hw₁
        · rw [e, e]; exact hw₂
      apply_smul_I := h.apply_smul_I
      operator_comp := fun ξ hξ =>
        (hH.intertwines.comp h.intertwines).operator_comp (hξ.1.2.1.differentiableOn (by simp)) }

/-- The sign of an insertion after a change of frame. -/
theorem isInsertionSign_comp_isChange {S S₁ S₂ H D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {p₀ : Fin 0 → ℝ × ℝ} {v₀ : Fin 0 → (Fin d → ℂ) →L[ℝ] ℂ}
    {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}
    {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hH : IsInsertion a b S S₁ H p₀ v₀) (h : IsInsertion a b S₁ S₂ D p v) (ha : IsGeneric a)
    (hb : IsGeneric b) (hs : IsModelSign a b sgn) (hs' : IsModelSign a (shiftEnd n b) sgn')
    {η : ℤ} (hη : IsInsertionSign sgn sgn' S₁ S₂ D p v η) :
    IsInsertionSign sgn sgn' S S₂ (fun q => D q * H q) p v η := by
  have h' : IsInsertion a (shiftEnd ((0 : ℕ) : ℤ) b) S₁ S₂ D p v := by
    rwa [Nat.cast_zero, shiftEnd_zero]
  have key := hH.isInsertionSign_comp h' (hH.comp_isChange h) ha hb (fun _ _ => rfl)
    (zero_add n) (fun k => k.elim0) (fun k => congrArg p (Fin.ext (zero_add _)))
    (fun k => k.elim0) (fun k => congrArg v (Fin.ext (zero_add _))) hs hs'
    (hH.isInsertionSign_one ha hb hs) hη
  rwa [mul_one] at key

end IsInsertion

end FloerAnalysis.Orientation
