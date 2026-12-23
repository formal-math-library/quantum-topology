import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Assembly
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IAPositive
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IAStates
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Backward
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.OneLeg
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Return
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.Charts

/-!
# Repeating the period of the forced word

Let `g` be a family of compatible points, one of them, `g i`, with one leg. Near a combination of
their shears with non-negative coefficients an `X`-point either satisfies both criteria for `g i`
and returns after every period, or after many periods it satisfies the first criterion and is
near the combination plus a large multiple of the shear of `g i`. The error depends only on the
first error.

## Main statements

* `exists_pairing_bound_sum`: the uniform bound of the pairing.
* `criteria_chart`: both criteria hold in every chart if they hold in one.
* `OneLeg.exists_turns`.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Function IXFlip IA

variable {E : Type*}

/-- A bound for the values of finitely many additive functions at a bounded argument. -/
theorem exists_hom_bound [Fintype E] (fs : List ((E → ℤ) →+ ℤ)) :
    ∃ K : ℤ, 0 ≤ K ∧ ∀ f ∈ fs, ∀ (b : E → ℤ) (B : ℤ), 0 ≤ B → (∀ e, |b e| ≤ B) →
      |f b| ≤ K * B := by
  classical
  induction fs with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons f fs ih =>
    obtain ⟨K, hK, hfs⟩ := ih
    have hK' : 0 ≤ ∑ e, |f (Pi.single e 1)| := Finset.sum_nonneg fun e _ => abs_nonneg _
    refine ⟨K + ∑ e, |f (Pi.single e 1)|, by omega, fun f' hf' b B hB hb => ?_⟩
    rw [add_mul]
    rcases List.mem_cons.1 hf' with rfl | hf'
    · have hdec : b = ∑ e, b e • (Pi.single e 1 : E → ℤ) := by
        funext x
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdec, map_sum]
      refine le_add_of_nonneg_of_le (mul_nonneg hK hB) ?_
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
      rw [map_zsmul, smul_eq_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hb e) (abs_nonneg _)
    · exact (hfs f' hf' b B hB hb).trans (le_add_of_nonneg_right (mul_nonneg hK' hB))

variable [DecidableEq E]

/-- The undoing word, put first, gives back the graph and an `X`-point after the word. -/
theorem tropXChart_undo_append (w : List E) : ∀ (Γ : TrivalentRibbonGraph E) (x : E → ℤ),
    flips (flips Γ w) (undo w ++ w) = flips Γ w ∧
      tropXChart (flips Γ w) x (undo w ++ w) = x := by
  induction w with
  | nil => exact fun _ _ => ⟨rfl, rfl⟩
  | cons k w ih =>
    intro Γ x
    rw [undo, flips_cons, List.append_assoc, List.cons_append, List.cons_append,
      List.cons_append, List.nil_append]
    have hg : flips (flips (Γ.flip k) w) (undo w) = Γ.flip k := by
      rw [← flips_append, flips_append_undo]
    obtain ⟨h1, h2⟩ := ih (Γ.flip k) x
    constructor
    · rw [flips_append, hg]
      simp only [flips_cons, flip_four]
    · rw [tropXChart_append, hg]
      simp only [tropXChart]
      rw [tropXFlip_tropXFlip, tropXFlip_tropXFlip, flip_four]
      rw [tropXChart_append, hg] at h2
      exact h2

variable [Fintype E] {Γ : TrivalentRibbonGraph E}

omit [DecidableEq E] in
/-- The pairing with a bounded point. -/
theorem abs_pairing_le {b m : E → ℤ} {B : ℤ} (hb : ∀ e, |b e| ≤ B) :
    |pairing b m| ≤ B * ∑ e, |m e| := by
  rw [pairing, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb e) (abs_nonneg _)

/-- **The uniform bound**: near the combinations with non-negative coefficients of the shears of
compatible points the pairing is bounded over all the charts. -/
theorem exists_pairing_bound_sum {ι : Type*} [Fintype ι] {g : ι → E → ℤ}
    (hg : ∀ i j, Compatible Γ (g i) (g j)) (i : ι) (B : ℤ) :
    ∃ D : ℤ, ∀ (c : ι → ℤ), (∀ j, 0 ≤ c j) → ∀ v : E → ℤ,
      (∀ e, |v e - (∑ j, c j • shear Γ (g j)) e| ≤ B) → ∀ w,
        pairing (tropAChart Γ (g i) w) (tropXChart Γ v w) ≤ D := by
  set l : ATropicalPoint Γ := ATropicalPoint.ofCoord (g i) with hl
  have hf := mem_goodLaurent_of_mem_goodPositive (canonicalA_mem_goodPositive_xAtlas Γ l)
  refine ⟨∑ m ∈ (iaPoly l).coeff.support, |(B * ∑ e, |m e|)|, fun c hc v hv w => ?_⟩
  let lw : ATropicalPoint (flips Γ w) := ATropicalPoint.ofCoord (tropAChart Γ (g i) w)
  have hQ : evalLP (xAtlas Γ w) (iaPoly lw) = canonicalA Γ l := by
    rw [evalLP_iaPoly lw _ (xAtlas_ne_zero Γ w), ← value_ofCoord_xAtlas_eq Γ l w]
    rfl
  have hP : evalLP (xAtlas Γ []) (iaPoly l) = canonicalA Γ l :=
    (canonicalA_eq_evalLP_iaPoly l).symm
  have h := (forall_pairing_le_xAtlas Γ (w := []) (u := w) (v := v)
    (t := ∑ m ∈ (iaPoly l).coeff.support, |(B * ∑ e, |m e|)|) hf hP (Q := iaPoly lw) hQ).1
    (fun m hm => ?_) _ (coord_mem_support lw)
  · rw [pairing_comm] at h
    exact h
  have hy : pairing (∑ j, c j • shear Γ (g j)) m ≤ 0 := by
    rw [pairing_sum_smul]
    refine Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hc j) ?_
    have h1 := pairing_le_of_leftRightNonneg l (v := shear Γ (g j))
      (by rw [hl, coord_ofCoord]; exact (hg i j).left) hm
    rw [hl, coord_ofCoord] at h1
    rw [pairing_comm (shear Γ (g j)) (g i), (hg i j).pairing_eq] at h1
    exact h1
  have hb : |pairing (v - ∑ j, c j • shear Γ (g j)) m| ≤ B * ∑ e, |m e| :=
    abs_pairing_le fun e => by simpa using hv e
  have hadd := pairing_add_left (v - ∑ j, c j • shear Γ (g j)) (∑ j, c j • shear Γ (g j)) m
  rw [sub_add_cancel] at hadd
  have hsum := Finset.single_le_sum (f := fun m : E → ℤ => |(B * ∑ e, |m e|)|)
    (fun _ _ => abs_nonneg _) hm
  have h2 := (abs_le.1 hb).2
  have h3 := le_abs_self (B * ∑ e, |m e|)
  omega

/-- Both criteria pass to every chart. -/
theorem criteria_chart {x v : E → ℤ} (hL : LeftRightNonneg Γ x v) (hR : RightLeftNonpos Γ x v)
    (w : List E) :
    LeftRightNonneg (flips Γ w) (tropXChart Γ x w) (tropXChart Γ v w) ∧
      RightLeftNonpos (flips Γ w) (tropXChart Γ x w) (tropXChart Γ v w) := by
  induction w generalizing Γ x v with
  | nil => exact ⟨hL, hR⟩
  | cons k w ih =>
    by_cases hk : Γ.IsLoop k
    · rw [flips_cons, show tropXChart Γ x (k :: w) = tropXChart (Γ.flip k) (tropXFlip Γ k x) w
        from rfl, show tropXChart Γ v (k :: w) = tropXChart (Γ.flip k) (tropXFlip Γ k v) w
        from rfl, tropXFlip_of_isLoop Γ k hk, tropXFlip_of_isLoop Γ k hk, flip_of_isLoop Γ k hk]
      exact ih hL hR
    have hsign : 0 ≤ x k * v k := by
      rcases lt_trichotomy (x k) 0 with hx | hx | hx
      · exact mul_nonneg_of_nonpos_of_nonpos hx.le (coord_nonpos_of_rightLeftNonpos Γ hR hx)
      · rw [hx, zero_mul]
      · exact mul_nonneg hx.le (coord_nonneg_of_leftRightNonneg Γ hL hx)
    exact ih (hL.flip hk hsign) (hR.flip hk hsign)

/-- A point compatible with the point of a positive word, or satisfying the first criterion for
it, is free along the word. -/
theorem freeWord_of_leftRightNonneg (w : List E) : ∀ {Γ : TrivalentRibbonGraph E} {a x : E → ℤ},
    PosWord Γ a w → LeftRightNonneg Γ (shear Γ a) x → FreeWord Γ x w := by
  induction w with
  | nil => exact fun _ _ => trivial
  | cons k w ih =>
    intro Γ a x hw h
    obtain ⟨hk, hs, hw⟩ := hw
    have hx := coord_nonneg_of_leftRightNonneg Γ h hs
    refine ⟨hx, ih hw ?_⟩
    rw [shear_tropAFlip]
    exact h.flip hk (mul_nonneg hs.le hx)

/-- A word that is positive and not free strictly increases the pairing. -/
theorem pairing_lt_of_not_freeWord (w : List E) :
    ∀ {Γ : TrivalentRibbonGraph E} {a x : E → ℤ}, PosWord Γ a w → ¬ FreeWord Γ x w →
      pairing a x < pairing (tropAChart Γ a w) (tropXChart Γ x w) := by
  induction w with
  | nil => exact fun _ h => absurd trivial h
  | cons k w ih =>
    intro Γ a x hw h
    obtain ⟨hk, hs, hw⟩ := hw
    by_cases hx : 0 ≤ x k
    · exact (pairing_le_flip_of_shear_nonneg Γ k hk a x hs.le).trans_lt
        (ih hw fun hf => h ⟨hx, hf⟩)
    · exact (pairing_lt_flip Γ k hk a x hs (not_le.1 hx)).trans_le (hw.pairing_le _ _)

variable {ι : Type*} [Fintype ι] {g : ι → E → ℤ} {i : ι} {u : E × Bool} {M : ℤ}

/-- **Turns of the forced word.** Some sequence of positive words returns to the chart, fixes the
points compatible with `g i`, and takes every point near a non-negative combination of the
shears either to itself, when it satisfies both criteria for `g i`, or in the end to a point that
satisfies the first criterion and lies near the combination plus a large multiple of the shear
of `g i`. -/
theorem OneLeg.exists_turns (h : OneLeg Γ (g i) u M) (hg : ∀ i j, Compatible Γ (g i) (g j)) :
    ∃ C : ℕ → List E,
      (∀ n, flips Γ (C n) = Γ ∧ PosWord Γ (g i) (C n) ∧
        ∀ b, Compatible Γ (g i) b → tropAChart Γ b (C n) = b) ∧
      ∀ B : ℤ, ∃ K : ℤ, ∀ (c : ι → ℤ), (∀ j, 0 ≤ c j) → ∀ v : E → ℤ,
        (∀ e, |v e - (∑ j, c j • shear Γ (g j)) e| ≤ B) →
        (LeftRightNonneg Γ (shear Γ (g i)) v ∧ RightLeftNonpos Γ (shear Γ (g i)) v ∧
          ∀ n, tropXChart Γ v (C n) = v) ∨
        ∀ R : ℤ, ∃ n₀, ∀ n, n₀ ≤ n →
          LeftRightNonneg Γ (shear Γ (g i)) (tropXChart Γ v (C n)) ∧
          ∃ q, R ≤ q ∧ ∀ e, |tropXChart Γ v (C n) e -
            (∑ j, c j • shear Γ (g j) + q • shear Γ (g i)) e| ≤ K := by
  obtain ⟨P, hP, hper, hfix, htrans⟩ := h.exists_period
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  set s₀ := legStart Γ u with hs₀
  set e₀ := legVector Γ u with he₀
  have hMe : shear Γ (g i) = M • e₀ := h.shear_eq_smul
  set C : ℕ → List E := fun n => legWord s₀ (n * (P' + 1)) with hC
  have hstate : ∀ n, legStep^[n * (P' + 1)] s₀ = s₀ := fun n =>
    IsPeriodicPt.const_mul (show IsPeriodicPt legStep (P' + 1) s₀ from hper) n
  have hCadd : ∀ n j, C (n + j) = C n ++ C j := fun n j => by
    simp only [hC, add_mul, legWord_add, hstate]
  have hgraph : ∀ n, flips Γ (C n) = Γ := fun n => by
    refine (h.legWord_spec (n * (P' + 1)) (s := s₀)).2.1.trans ?_
    rw [hstate]
    rfl
  have hpos : ∀ n, PosWord Γ (g i) (C n) := fun n =>
    (h.legWord_spec (n * (P' + 1)) (s := s₀)).1
  have hC1 : C 1 = legWord s₀ (P' + 1) := by simp [hC]
  have hfix1 : ∀ b, Compatible Γ (g i) b → tropAChart Γ b (C 1) = b := fun b hb => by
    rw [hC1]
    refine hfix b (h.apply_eq hb.symm.pairing_eq) ?_
    rw [← hC1]
    exact freeWord_of_leftRightNonneg _ (hpos 1) hb.left
  have hfixn : ∀ n b, Compatible Γ (g i) b → tropAChart Γ b (C n) = b := fun n b hb => by
    induction n with
    | zero => simp [hC, legWord, tropAChart]
    | succ n ih => rw [hCadd, tropAChart_append, hgraph, ih, hfix1 b hb]
  refine ⟨C, fun n => ⟨hgraph n, hpos n, hfixn n⟩, fun B => ?_⟩
  have hgi := fun n => hfixn n (g i) (hg i i)
  -- the linear map of one period and its forms
  obtain ⟨F, fs, hfree, hF, hfpos⟩ := exists_linear_of_freeWord (C 1) Γ
  have hse : ∀ f ∈ fs, 1 ≤ f e₀ := fun f hf => by
    have h1 := hfpos (g i) (hpos 1) f hf
    rw [hMe, map_zsmul, smul_eq_mul] at h1
    exact pos_of_mul_pos_right h1 h.pos.le
  have hfs : ∀ j, FreeWord Γ (shear Γ (g j)) (C 1) := fun j =>
    freeWord_of_leftRightNonneg _ (hpos 1) (hg i j).left
  have hFs : ∀ j, F (shear Γ (g j)) = shear Γ (g j) := fun j => by
    rw [← hF _ (hfs j), ← shear_tropAChart, hgraph, hfixn 1 _ (hg i j)]
  have hFe : F e₀ = e₀ := by
    have h1 := hFs i
    rw [hMe, map_zsmul] at h1
    funext e
    exact mul_left_cancel₀ h.pos.ne' (congrFun h1 e)
  have hlin : ∀ x, F x = x + (F x u.1 - x u.1) • e₀ := fun x => by
    set t := (fs.map fun f => |f x|).sum with ht
    have htx : FreeWord Γ (x + t • e₀) (C 1) := (hfree _).2 fun f hf => by
      have h1 : |f x| ≤ t := List.single_le_sum (by simp) _ (List.mem_map_of_mem hf)
      have h0 : 0 ≤ t := le_trans (abs_nonneg (f x)) h1
      rw [map_add, map_zsmul, smul_eq_mul]
      have := neg_abs_le (f x)
      nlinarith [hse f hf]
    have h2 := htrans (x + t • e₀) (by rw [← hC1]; exact htx)
    rw [← hC1, hF _ htx, map_add, map_zsmul, hFe] at h2
    funext e
    have h3 := congrFun h2 e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3 ⊢
    linarith
  obtain ⟨Kf, hKf, hKfb⟩ := exists_hom_bound fs
  obtain ⟨Kφ, hKφ, hKφb⟩ :=
    exists_hom_bound [(Pi.evalAddMonoidHom (fun _ : E => ℤ) u.1).comp F]
  obtain ⟨D, hD⟩ := exists_pairing_bound_sum hg i B
  set C₁ : ℤ := Kf + Kφ + 1 with hC₁
  set qf : ℤ := 5 ^ (C 1).length * (1 + C₁) with hqf
  have hqf1 : 1 ≤ qf := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by omega)
  set N : ℕ := (D + B * ∑ e, |g i e|).toNat with hN
  refine ⟨qf ^ N * B + M, fun c hc v hv => ?_⟩
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hv u.1)
  set y := ∑ j, c j • shear Γ (g j) with hy
  have hyfree : ∀ f ∈ fs, 0 ≤ f y := fun f hf => by
    rw [hy, map_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [map_zsmul, smul_eq_mul]
    exact mul_nonneg (hc j) ((hfree _).1 (hfs j) f hf)
  have hFy : F y = y := by
    rw [hy, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, hFs]
  set seq : ℕ → E → ℤ := fun n => tropXChart Γ v (C n) with hseq
  have hnext : ∀ n j, seq (n + j) = tropXChart Γ (seq n) (C j) := fun n j => by
    simp only [hseq, hCadd, tropXChart_append, hgraph]
  set p : ℕ → ℤ := fun n => pairing (g i) (seq n) with hp
  have hpmono : ∀ n j, p n ≤ p (n + j) := fun n j => by
    have h1 := (hpos j).pairing_le _ (seq n)
    rwa [hgi j, ← hnext] at h1
  have hpD : ∀ n, p n ≤ D := fun n => by
    have h1 := hD c hc v hv (C n)
    rwa [hgi n] at h1
  have hp0 : -(B * ∑ e, |g i e|) ≤ p 0 := by
    have h1 : pairing (v - y) (g i) = pairing v (g i) := by
      have h2 := pairing_add_left (v - y) y (g i)
      rw [sub_add_cancel] at h2
      have h5 : pairing y (g i) = 0 := by
        rw [hy, pairing_sum_smul]
        exact Finset.sum_eq_zero fun j _ => by
          rw [pairing_comm (shear Γ (g j)) (g i), (hg i j).pairing_eq, mul_zero]
      omega
    have h3 := (abs_le.1 (abs_pairing_le (m := g i) fun e => by
      simpa using hv e : |pairing (v - y) (g i)| ≤ _)).1
    have h4 : p 0 = pairing (g i) v := by simp [hp, hseq, hC, legWord, tropXChart]
    rw [h4, pairing_comm, ← h1]
    exact h3
  -- near the combination
  have near : ∀ n, ∃ μ : ℤ, (∀ e, |seq n e - (y + μ • e₀) e| ≤ qf ^ (p n - p 0).toNat * B) ∧
      ∀ f ∈ fs, 0 ≤ f y + (μ + C₁ * (qf ^ (p n - p 0).toNat * B)) * f e₀ := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, fun e => ?_, fun f hf => ?_⟩
      · simpa [hseq, hC, legWord, tropXChart] using hv e
      · have := mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ C₁ by omega)
          (mul_nonneg (pow_nonneg (show (0 : ℤ) ≤ qf by omega) (p 0 - p 0).toNat) hB))
          (show 0 ≤ f e₀ by have := hse f hf; omega)
        have := hyfree f hf
        rw [zero_add]
        omega
    | succ n ih =>
      obtain ⟨μ, hμ, hμf⟩ := ih
      set β := qf ^ (p n - p 0).toNat * B with hβ
      have hβ0 : 0 ≤ β := mul_nonneg (pow_nonneg (by omega) _) hB
      set b := seq n - (y + μ • e₀) with hb
      have hbB : ∀ e, |b e| ≤ β := fun e => by simpa [hb] using hμ e
      have hdec : seq n = y + μ • e₀ + b := by simp [hb]
      by_cases hfr : FreeWord Γ (seq n) (C 1)
      · -- an exact translation
        have hpeq : (p n - p 0).toNat ≤ (p (n + 1) - p 0).toNat :=
          Int.toNat_le_toNat (by have := hpmono n 1; omega)
        have hβ' : β ≤ qf ^ (p (n + 1) - p 0).toNat * B :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hqf1 hpeq) hB
        set φ := F b u.1 - b u.1 with hφ
        have hseq1 : seq (n + 1) = y + (μ + φ) • e₀ + b := by
          rw [hnext, hF _ hfr, hdec, map_add, map_add, map_zsmul, hFe, hFy]
          conv_lhs => rw [hlin b]
          rw [add_smul, ← hφ]
          abel
        have hφb : |φ| ≤ (Kφ + 1) * β := by
          have h1 : |F b u.1| ≤ Kφ * β := hKφb _ List.mem_cons_self b β hβ0 hbB
          have h2 := abs_le.1 h1
          have h3 := abs_le.1 (hbB u.1)
          rw [abs_le, add_mul, one_mul]
          constructor <;> omega
        refine ⟨μ + φ, fun e => ?_, fun f hf => ?_⟩
        · rw [hseq1]
          simpa using (hbB e).trans hβ'
        · have h1 := (hfree _).1 hfr f hf
          rw [hdec, map_add, map_add, map_zsmul, smul_eq_mul] at h1
          have h2 := (abs_le.1 (hKfb f hf b β hβ0 hbB)).2
          have h3 : Kf * β ≤ φ + C₁ * (qf ^ (p (n + 1) - p 0).toNat * B) := by
            have h4 := mul_le_mul_of_nonneg_left hβ' (show (0 : ℤ) ≤ C₁ by omega)
            have h5 : C₁ * β = Kf * β + (Kφ + 1) * β := by rw [hC₁]; ring
            have := (abs_le.1 hφb).1
            omega
          have h6 : 0 ≤ Kf * β := mul_nonneg hKf hβ0
          have h7 : Kf * β ≤ (φ + C₁ * (qf ^ (p (n + 1) - p 0).toNat * B)) * f e₀ :=
            h3.trans (le_mul_of_one_le_right (h6.trans h3) (hse f hf))
          linarith
      · -- a conflict
        have hlt : p n < p (n + 1) := by
          have h1 := pairing_lt_of_not_freeWord _ (hpos 1) hfr
          rwa [hgi 1, ← hnext] at h1
        have hpeq : (p n - p 0).toNat + 1 ≤ (p (n + 1) - p 0).toNat := by
          have := hpmono 0 n
          rw [Nat.zero_add] at this
          omega
        have hβ' : qf * β ≤ qf ^ (p (n + 1) - p 0).toNat * B := by
          rw [hβ, ← mul_assoc, ← pow_succ']
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hqf1 hpeq) hB
        set z := y + (μ + C₁ * β) • e₀ with hz
        have hzfree : FreeWord Γ z (C 1) := (hfree _).2 fun f hf => by
          rw [hz, map_add, map_zsmul, smul_eq_mul]
          exact hμf f hf
        have hFz : tropXChart Γ z (C 1) = z := by
          rw [hF _ hzfree, hz, map_add, map_zsmul, hFe, hFy]
        have hclose : ∀ e, |seq n e - z e| ≤ (1 + C₁) * β := fun e => by
          obtain ⟨-, -, -, kr, -⟩ := IXFlip.ends_ne Γ u.1 rfl h.not_isLoop
          have he : |e₀ e| ≤ 1 := by
            simp only [he₀, legVector, legBack, Pi.sub_apply, Pi.single_apply]
            split_ifs <;> norm_num
          have h1 : |C₁ * β * e₀ e| ≤ C₁ * β := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (show (0 : ℤ) ≤ C₁ by omega) hβ0)]
            exact mul_le_of_le_one_right (mul_nonneg (by omega) hβ0) he
          have h2 : seq n e - z e = b e - C₁ * β * e₀ e := by
            rw [hdec, hz]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [h2, show (1 + C₁) * β = β + C₁ * β by ring]
          exact (abs_sub _ _).trans (add_le_add (hbB e) h1)
        refine ⟨μ + C₁ * β, fun e => ?_, fun f hf => ?_⟩
        · have h1 := abs_tropXChart_sub_le (C 1) (Γ := Γ) hclose e
          rw [← hnext, hFz, ← mul_assoc] at h1
          exact h1.trans hβ'
        · have h1 := hμf f hf
          have h2 : 0 ≤ C₁ * (qf ^ (p (n + 1) - p 0).toNat * B) * f e₀ :=
            mul_nonneg (mul_nonneg (by omega) (mul_nonneg (pow_nonneg (by omega) _) hB))
              (by have := hse f hf; omega)
          linarith
  have hbound : ∀ n, qf ^ (p n - p 0).toNat * B ≤ qf ^ N * B := fun n =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hqf1
      (Int.toNat_le_toNat (by have := hpD n; omega))) hB
  by_cases hq : LeftRightNonneg Γ (shear Γ (g i)) v ∧ RightLeftNonpos Γ (shear Γ (g i)) v
  · -- both criteria
    have hquiet : ∀ w, LeftRightNonneg (flips Γ w)
        (shear (flips Γ w) (tropAChart Γ (g i) w)) (tropXChart Γ v w) := fun w => by
      rw [shear_tropAChart]
      exact (criteria_chart hq.1 hq.2 w).1
    have hfreeat : ∀ w, flips Γ w = Γ → tropAChart Γ (g i) w = g i →
        FreeWord Γ (tropXChart Γ v w) (C 1) := fun w hw hw' => by
      have h1 := hquiet w
      rw [hw, hw'] at h1
      exact freeWord_of_leftRightNonneg _ (hpos 1) h1
    set φ := F v u.1 - v u.1 with hφ
    have hFvn : ∀ t : ℤ, F (v + t • e₀) = v + t • e₀ + φ • e₀ := fun t => by
      rw [map_add, map_zsmul, hFe]
      conv_lhs => rw [hlin v]
      rw [← hφ]
      abel
    have hvn : ∀ n, seq n = v + (n * φ) • e₀ := fun n => by
      induction n with
      | zero => simp [hseq, hC, legWord, tropXChart]
      | succ n ih =>
        rw [hnext, hF (seq n) (hfreeat _ (hgraph n) (hgi n)), ih, hFvn, add_assoc, ← add_smul]
        congr 2
        push_cast
        ring
    have hk0 : e₀ u.1 = 1 := by
      obtain ⟨-, -, -, kr, -⟩ := IXFlip.ends_ne Γ u.1 rfl h.not_isLoop
      simp [he₀, legVector, legBack, Ne.symm kr]
    have hhead : ∀ x, FreeWord Γ x (C 1) → 0 ≤ x u.1 := fun x hx => by
      rw [hC1] at hx
      exact hx.1
    have hge : ∀ n : ℕ, 0 ≤ v u.1 + n * φ := fun n => by
      have h1 := hhead _ (hfreeat _ (hgraph n) (hgi n))
      change 0 ≤ seq n u.1 at h1
      rw [hvn] at h1
      simpa [hk0] using h1
    have hle : ∀ n : ℕ, 0 ≤ v u.1 - n * φ := fun n => by
      have hg1 : flips Γ (undo (C n)) = Γ := by
        have := flips_append_undo Γ (C n)
        rwa [flips_append, hgraph] at this
      have ha1 : tropAChart Γ (g i) (undo (C n)) = g i := by
        have := tropAChart_append_undo Γ (g i) (C n)
        rwa [tropAChart_append, hgraph, hgi] at this
      have hback := (tropXChart_undo_append (C n) Γ v).2
      rw [hgraph, tropXChart_append, hg1] at hback
      set v' := tropXChart Γ v (undo (C n)) with hv'
      -- the translations from the point before
      have hfree' : ∀ m, FreeWord Γ (tropXChart Γ v' (C m)) (C 1) := fun m => by
        have := hfreeat (undo (C n) ++ C m) (by rw [flips_append, hg1, hgraph])
          (by rw [tropAChart_append, hg1, ha1, hgi])
        rwa [tropXChart_append, hg1] at this
      set ψ := F v' u.1 - v' u.1 with hψ
      have hvm : ∀ m : ℕ, tropXChart Γ v' (C m) = v' + (m * ψ) • e₀ := fun m => by
        induction m with
        | zero => simp [hC, legWord, tropXChart]
        | succ m ihm =>
          rw [hCadd, tropXChart_append, hgraph, hF _ (hfree' m), ihm, map_add, map_zsmul, hFe]
          conv_lhs => rw [hlin v']
          rw [← hψ]
          push_cast
          rw [add_mul, add_smul, one_mul]
          abel
      have hv0 : v = v' + (n * ψ) • e₀ := hback.symm.trans (hvm n)
      have hψφ : φ = ψ := by
        rw [hφ, hψ, hv0, map_add, map_zsmul, hFe]
        simp
      have h1 := hhead _ (hfree' 0)
      rw [hvm 0] at h1
      simp [hψφ] at h1 ⊢
      rw [congrFun hv0 u.1]
      simpa [hk0] using h1
    have hφ0 : φ = 0 := by
      have h1 := hge ((v u.1).toNat + 1)
      have h2 := hle ((v u.1).toNat + 1)
      have h3 := Int.self_le_toNat (v u.1)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt <;> push_cast at h1 h2 <;> nlinarith
    exact Or.inl ⟨hq.1, hq.2, fun n => (hvn n).trans (by simp [hφ0])⟩
  -- the pairing becomes constant
  right
  obtain ⟨top, ⟨n₁, hn₁⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun t => ∃ n, t = p n)
    ⟨D, by rintro t ⟨n, rfl⟩; exact hpD n⟩ ⟨p 0, 0, rfl⟩
  subst hn₁
  have hconst : ∀ j, p (n₁ + j) = p n₁ := fun j =>
    le_antisymm (hmax _ ⟨_, rfl⟩) (hpmono n₁ j)
  have hfreen : ∀ j, FreeWord Γ (seq (n₁ + j)) (C 1) := fun j => by
    by_contra hfr
    have h1 := pairing_lt_of_not_freeWord _ (hpos 1) hfr
    rw [hgi 1, ← hnext, Nat.add_assoc] at h1
    exact absurd h1 (by
      have := hconst j
      have := hconst (j + 1)
      simp only [hp] at *
      omega)
  have hLR : ∀ j, LeftRightNonneg Γ (shear Γ (g i)) (seq (n₁ + j)) := fun j => by
    refine h.leftRightNonneg fun w hw => ?_
    have hwl := h.eq_legWord w (s := s₀) hw
    obtain ⟨r, hr⟩ : ∃ r, w.length * (P' + 1) = w.length + r :=
      ⟨w.length * P', by ring⟩
    have hsplit : C w.length = w ++ legWord (legStep^[w.length] s₀) r := by
      simp only [hC, hr, legWord_add, ← hwl]
    have hpw := hpos w.length
    rw [hsplit, posWord_append] at hpw
    refine (hpw.2.pairing_le _ _).trans (le_of_eq ?_)
    rw [← tropAChart_append, ← tropXChart_append, ← hsplit, hgi, ← hnext]
    show p (n₁ + j + w.length) = p (n₁ + j)
    rw [Nat.add_assoc, hconst, hconst]
  set φ := F (seq n₁) u.1 - seq n₁ u.1 with hφ
  have hvn : ∀ j : ℕ, seq (n₁ + j) = seq n₁ + (j * φ) • e₀ := fun j => by
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [← Nat.add_assoc, hnext, hF _ (hfreen j), ihj, map_add, map_zsmul, hFe]
      conv_lhs => rw [hlin (seq n₁)]
      rw [← hφ]
      push_cast
      rw [add_mul, add_smul, one_mul]
      abel
  have hk0 : e₀ u.1 = 1 := by
    obtain ⟨-, -, -, kr, -⟩ := IXFlip.ends_ne Γ u.1 rfl h.not_isLoop
    simp [he₀, legVector, legBack, Ne.symm kr]
  have hφpos : 0 < φ := by
    have hnn : ∀ j : ℕ, 0 ≤ seq n₁ u.1 + j * φ := fun j => by
      have h1 := hfreen j
      rw [hC1] at h1
      have h2 := h1.1
      change 0 ≤ seq (n₁ + j) u.1 at h2
      rw [hvn] at h2
      simpa [hk0] using h2
    have hφ0 : 0 ≤ φ := by
      by_contra hne
      have h1 := hnn ((seq n₁ u.1).toNat + 1)
      have h3 := Int.self_le_toNat (seq n₁ u.1)
      push_cast at h1
      nlinarith
    refine lt_of_le_of_ne hφ0 fun h0 => hq ?_
    -- a periodic point satisfies both criteria, hence the first point does
    have hconstv : ∀ j, tropXChart Γ (seq n₁) (C j) = seq n₁ := fun j => by
      rw [← hnext, hvn, ← h0]
      simp
    have hallfree : ∀ m, FreeWord Γ (seq n₁) (legWord s₀ m) := fun m => by
      have hfC : ∀ j, FreeWord Γ (seq n₁) (C j) := fun j => by
        induction j with
        | zero => simp [hC, legWord, FreeWord]
        | succ j ihj =>
          rw [hCadd, freeWord_append, hgraph, hconstv]
          exact ⟨ihj, hfreen 0⟩
      obtain ⟨r, hr⟩ : ∃ r, m * (P' + 1) = m + r := ⟨m * P', by ring⟩
      have h1 := hfC m
      rw [show C m = legWord s₀ m ++ legWord (legStep^[m] s₀) r by
        simp only [hC, hr, legWord_add], freeWord_append] at h1
      exact h1.1
    have hR := h.rightLeftNonpos_of_periodic (Nat.succ_pos P') hper hallfree hconstv hgi
    have hc := criteria_chart (hLR 0) hR (undo (C n₁))
    have hg1 : flips Γ (undo (C n₁)) = Γ := by
      have := flips_append_undo Γ (C n₁)
      rwa [flips_append, hgraph] at this
    have ha1 : tropAChart Γ (g i) (undo (C n₁)) = g i := by
      have := tropAChart_append_undo Γ (g i) (C n₁)
      rwa [tropAChart_append, hgraph, hgi] at this
    have hv1 : tropXChart Γ (seq n₁) (undo (C n₁)) = v := by
      have := tropXChart_append_undo Γ v (C n₁)
      rwa [tropXChart_append, hgraph] at this
    rw [← shear_tropAChart, hg1, ha1, Nat.add_zero, hv1] at hc
    exact hc
  intro R
  obtain ⟨μ, hμ, -⟩ := near n₁
  refine ⟨n₁ + (M * R - μ).toNat, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show n₁ ≤ n by omega)
  refine ⟨hLR j, (μ + j * φ) / M, ?_, fun e => ?_⟩
  · rw [Int.le_ediv_iff_mul_le h.pos, mul_comm R M]
    have h1 := Int.self_le_toNat (M * R - μ)
    have h2 : ((M * R - μ).toNat : ℤ) ≤ j := by omega
    nlinarith
  · have h1 := Int.emod_add_mul_ediv (μ + j * φ) M
    have h2 := Int.emod_nonneg (μ + j * φ) h.pos.ne'
    have h3 := Int.emod_lt_of_pos (μ + j * φ) h.pos
    have h4 := abs_le.1 ((hμ e).trans (hbound n₁))
    have he : |e₀ e| ≤ 1 := by
      simp only [he₀, legVector, legBack, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> norm_num
    have h5 : tropXChart Γ v (C (n₁ + j)) e - (y + ((μ + j * φ) / M) • shear Γ (g i)) e =
        (seq n₁ e - (y + μ • e₀) e) + (μ + j * φ) % M * e₀ e := by
      rw [show tropXChart Γ v (C (n₁ + j)) = seq (n₁ + j) from rfl, hvn, hMe]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-e₀ e) * h1
    have h6 : |(μ + j * φ) % M * e₀ e| ≤ M := by
      rw [abs_mul, abs_of_nonneg h2]
      exact (mul_le_of_le_one_right h2 he).trans h3.le
    have h7 := abs_le.1 h6
    rw [h5, abs_le]
    constructor <;> linarith

end ConjectureProofs.FGDuality.StableChart
