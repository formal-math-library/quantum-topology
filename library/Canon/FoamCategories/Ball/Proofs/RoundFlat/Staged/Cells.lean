/-
A cell of a grid retiming about a critical point.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.CriticalPlaces
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.Extremum
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.Saddle
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.Schedule
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.Seams
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.StretchMaps

/-!
# Critical cells

If a flat cobordism shows during a cell of a grid the levels of a normal form, passed at the pace
of the step of the grid under a weight that fades out from the critical place, the part during the
cell is a stage with one critical point.

## Main results

* `FloerLinks.EventValues.IsFlatOver.isStaged_cell`.
-/

noncomputable section

open FoamCat Set GlFoam Canon Canon.LinkCobordism
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap MorseFlat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n m n' m' : ℕ} {V : Set (ℝ × ℝ)} {z₀ : ℝ}
  {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {S : Knot.LinkCobordism K L}
  {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {E : Knot.LinkCobordism K' L'}

/-- The step of the grid, scaled, passes two thirds of it at two thirds of the cell. -/
private theorem step_mem {h u : ℝ} (hh : 0 < h) (hu : u ∈ Icc (0 : ℝ) 1) :
    h * gridStep u ∈ Icc (0 : ℝ) (2 * (2 / 3 * h)) ∧ (u < 2 / 3 → h * gridStep u < 2 / 3 * h) ∧
      (2 / 3 < u → 2 / 3 * h < h * gridStep u) := by
  obtain ⟨h₀, h₁⟩ := gridStep_mem u
  refine ⟨⟨mul_nonneg hh.le h₀, by nlinarith⟩, fun hlt => ?_, fun hlt => ?_⟩
  · rw [mul_comm _ h]
    refine mul_lt_mul_of_pos_left ((gridStep_le_self hu.1 (by linarith)).trans_lt hlt) hh
  · rw [mul_comm _ h]
    exact mul_lt_mul_of_pos_left (hlt.trans_le (self_le_gridStep (by linarith) hu.2)) hh

/-- A translated link keeps a regular projection. -/
private theorem isGeneric_translate {p : ℕ}
    {A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p} (v : EuclideanSpace ℝ (Fin 3))
    (h : A.toPeriodOne.IsGeneric) : (A.translate v).toPeriodOne.IsGeneric := by
  have hsh : ∀ i, (A.translate v).toPeriodOne.shadow i =
      fun s => A.toPeriodOne.shadow i s + planeProj v := fun i => funext fun s => rfl
  have hd : ∀ i s, deriv ((A.translate v).toPeriodOne.shadow i) s =
      deriv (A.toPeriodOne.shadow i) s := fun i s => by
    rw [hsh]
    exact deriv_add_const _
  refine ⟨fun i t => by rw [hd]; exact h.immersed i t, fun a b c ha hb hc e e' => ?_,
    fun a b ha hb hne e => ?_⟩
  · rw [hsh, hsh] at e e'
    exact h.double a b c ha hb hc (add_right_cancel e) (add_right_cancel e')
  · rw [hd, hd]
    rw [hsh, hsh] at e
    exact h.transverse a b ha hb hne (add_right_cancel e)

/-- **A critical cell.** -/
theorem IsFlatOver.isStaged_cell (hS : IsFlatOver S V z₀) (hV : IsClosed V)
    (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf K) {a h : ℝ} (hh : 0 < h)
    (hsub : Icc a (a + h) ⊆ Icc (0 : ℝ) 1) {c : ℝ × ℝ} {r δ σ σ' Λ : ℝ} {w : ℝ → ℝ}
    (hr : 0 < r) (hdisc : Canon.roundDisc c r ⊆ interior V) (hhr : 12 * (2 / 3 * h) ≤ r ^ 2)
    (hw01 : ∀ s, w s ∈ Icc (0 : ℝ) 1) (hw1 : ∀ s, 0 ≤ s → s ≤ r ^ 2 / 4 → w s = 1)
    (hw0 : ∀ s, r ^ 2 / 2 ≤ s → w s = 0) (hΛ : 0 ≤ Λ) (hΛh : 2 * (2 / 3 * h) * Λ < 1)
    (hwΛ : ∀ s s', |w s - w s'| ≤ Λ * |s - s'|)
    (hlev : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, (x, a + u * h) ∈ S.carrier ↔
      (x, a + w (distSq c x) * (h * gridStep u)) ∈ E.carrier)
    (hσ : σ = 1 ∧ σ' = 1 ∨ σ = -1 ∧ σ' = -1 ∨ σ = 1 ∧ σ' = -1)
    (hform : (translated E (centring c z₀)).toSlab.HasMorseForm (a + 2 / 3 * h) σ σ' r δ
      fun _ => 0)
    (hhδ : h ≤ δ)
    (hcrit : ∀ p : SpaceTime, S.toSlab.IsCriticalPoint p → p.2 ∈ Icc a (a + h) →
      p = (!₂[c.1, c.2, z₀], a + 2 / 3 * h))
    (hnd : S.toSlab.IsNondegenerateCriticalPoint (!₂[c.1, c.2, z₀], a + 2 / 3 * h))
    {p q : ℕ} {A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
    {B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) q} {Q : Knot.LinkCobordism A B}
    (hQ : Q.toSlab.IsPart S.toSlab a (a + h)) : IsStaged V z₀ Q := by
  have hab : a < a + h := lt_add_of_pos_right a hh
  have hlen : a + h - a = h := add_sub_cancel_left a h
  set θ : ℝ → ℝ := fun u => h * gridStep u
  -- the points of the part
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x,
      (x, u) ∈ Q.carrier ↔ (x, a + w (distSq c x) * θ u) ∈ E.carrier := fun u hu x => by
    rw [mem_carrier_part_iff hab hsub hQ hu, hlen, hlev u hu]
  have hθ0 : θ 0 = 0 := by simp [θ, gridStep_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
  have hrest : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, r ^ 2 / 2 ≤ distSq c x →
      ((x, u) ∈ Q.carrier ↔ (x, (0 : ℝ)) ∈ Q.carrier) := fun u hu x hx => by
    rw [hmem u hu, hmem 0 (left_mem_Icc.2 zero_le_one), hw0 _ hx, zero_mul, zero_mul]
  have hshape : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y : EuclideanSpace ℝ (Fin 3),
      y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 → ((y - centring c z₀, u) ∈ Q.carrier ↔ y 2 = 0 ∧
        w (y 0 ^ 2 + y 1 ^ 2) * θ u = σ * y 0 ^ 2 + σ' * y 1 ^ 2 + 2 / 3 * h) :=
      fun u hu y hy => by
    obtain ⟨⟨h₀, -⟩, -⟩ := step_mem hh hu
    obtain ⟨hg₀, hg₁⟩ := gridStep_mem u
    have hd : distSq c (y - centring c z₀) = y 0 ^ 2 + y 1 ^ 2 := by simp [distSq, centring]
    rw [hmem u hu, hd]
    set W := w (y 0 ^ 2 + y 1 ^ 2)
    have hW := hw01 (y 0 ^ 2 + y 1 ^ 2)
    have hup : W * θ u ≤ h := (mul_le_mul hW.2 (mul_le_of_le_one_right hh.le hg₁) h₀
      zero_le_one).trans_eq (one_mul h)
    have hlo : 0 ≤ W * θ u := mul_nonneg hW.1 h₀
    have hI : a + W * θ u ∈ Icc (0 : ℝ) 1 := hsub ⟨by linarith, by linarith⟩
    have hδ' : |a + W * θ u - (a + 2 / 3 * h)| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
    rw [← mem_carrier_translated, ← mem_carrier_toSlab_iff _ hI, hform y _ hδ' hy]
    exact and_congr_right fun _ => ⟨fun e => by linarith, fun e => by linarith⟩
  -- the critical points and the ends
  have hcritQ : ∀ z, Q.toSlab.IsCriticalPoint z → z = (!₂[c.1, c.2, z₀], 2 / 3) := fun z hz => by
    obtain ⟨x, s⟩ := z
    have hs : s ∈ Ioo (0 : ℝ) 1 := snd_mem_Ioo_of_isCriticalPoint hz
    have h' := (isCriticalPoint_part_iff hQ hab hs).1 hz
    obtain ⟨hx, ht⟩ := Prod.mk.inj (hcrit _ h' (IsPart.mem_Icc_of_mem_Icc hab.le
      (Ioo_subset_Icc_self hs)))
    rw [hlen] at ht
    exact Prod.ext hx (mul_right_cancel₀ hh.ne' (add_left_cancel ht))
  have ht : (2 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hndQ : Q.toSlab.IsNondegenerateCriticalPoint (!₂[c.1, c.2, z₀], 2 / 3) :=
    (isNondegenerateCriticalPoint_part_iff hQ hab ht hsub).2 (by rwa [hlen])
  have hgen : ∀ s : ℝ, s = 0 ∨ s = 1 → Q.toSlab.IsGenericOver s univ := fun s hs => by
    have hsI : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
    refine MorseFlat.isGenericOver_of_isPart hQ hab hsub hsI (hS.isGenericOver_of_regular hV hP
      (hsub (IsPart.mem_Icc_of_mem_Icc hab.le hsI)) fun z hzt hz => ?_)
    have h' := congrArg Prod.snd (hcrit z hz (hzt ▸ IsPart.mem_Icc_of_mem_Icc hab.le hsI))
    rw [hzt, hlen] at h'
    rcases hs with rfl | rfl <;> simp at h' <;> linarith
  have hflatQ := hS.part hab hsub hQ
  obtain ⟨rfl, rfl⟩ | ⟨hσ1, rfl⟩ :
      (σ = 1 ∧ σ' = -1) ∨ ((σ = 1 ∨ σ = -1) ∧ σ' = σ) := by
    rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h12
    exacts [.inr ⟨.inl h1, h2.trans h1.symm⟩, .inr ⟨.inr h1, h2.trans h1.symm⟩, .inl h12]
  · have hslab : IsSaddleSlab (translated Q (centring c z₀)).toSlab (2 / 3) (2 / 3 * h) r w θ :=
      { radius_pos := hr
        eps_pos := by positivity
        eps_le := hhr
        time_mem := ht
        weight_mem := hw01
        weight_lipschitz := ⟨Λ, hΛ, hΛh, hwΛ⟩
        weight_one := hw1
        weight_zero := hw0
        level_mem := fun u hu => step_mem hh hu
        rest := fun u hu y hy => by
          rw [mem_carrier_toSlab_iff _ hu, mem_carrier_toSlab_iff _ (left_mem_Icc.2 zero_le_one),
            mem_carrier_translated, mem_carrier_translated]
          exact hrest u hu _ (by simpa [distSq, centring] using hy)
        shape := fun u hu y hy => by
          rw [mem_carrier_toSlab_iff _ hu, mem_carrier_translated, hshape u hu y hy]
          exact and_congr_right fun _ => ⟨fun e => by linarith, fun e => by linarith⟩
        generic := ⟨IsSliceAt.isGenericOver_univ (translated Q (centring c z₀)).toSlab.slice_zero
            (isGeneric_translate _ (IsSliceAt.isGeneric Q.toSlab.slice_zero (hgen 0 (.inl rfl)))),
          IsSliceAt.isGenericOver_univ (translated Q (centring c z₀)).toSlab.slice_one
            (isGeneric_translate _ (IsSliceAt.isGeneric Q.toSlab.slice_one (hgen 1 (.inr rfl))))⟩ }
    exact .critical hflatQ (isOneCritical_of_isSaddleSlab hdisc hslab hcritQ hndQ)
      fun _ => ⟨_, _, _, _, hslab⟩
  · refine .critical hflatQ (isOneCritical_of_extremum hdisc hσ1 hr ht
      (by positivity : (0 : ℝ) < 2 / 3 * h) hhr (θ := θ)
      (fun u hu => step_mem hh hu) (fun u hu x hx => ?_) (fun u hu x hx => ?_) hcritQ hndQ)
      fun hd => absurd hd (by norm_num)
    · exact (hrest u hu x hx).trans (Q.mem_carrier_zero x)
    · have hy := hshape u hu (x + centring c z₀) (by simpa [centring, ← sub_eq_add_neg] using hx)
      rw [add_sub_cancel_right] at hy
      rw [hy]
      obtain ⟨⟨h₀, h₁⟩, -⟩ := step_mem hh hu
      have hv : ∀ d, 0 ≤ d → d ≤ r ^ 2 → ∀ e : ℝ, |e| = d →
          (w d * θ u = e + 2 / 3 * h ↔ θ u = e + 2 / 3 * h) := fun d hd _ e he => by
        by_cases hd4 : d ≤ r ^ 2 / 4
        · rw [hw1 d hd hd4, one_mul]
        have h₂ : 0 ≤ w d * θ u := mul_nonneg (hw01 d).1 h₀
        have h₃ : w d * θ u ≤ θ u := mul_le_of_le_one_left h₀ (hw01 d).2
        rcases abs_choice e with he' | he' <;> rw [he'] at he
        · exact iff_of_false (fun hh' => by linarith) fun hh' => by linarith
        · exact iff_of_false (fun hh' => by linarith) fun hh' => by linarith
      have hd0 : (0 : ℝ) ≤ (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 := by positivity
      simp only [centring, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← sub_eq_add_neg, sub_eq_zero]
      refine and_congr_right fun _ => ?_
      rw [← mul_add]
      exact hv _ hd0 hx _ (by rw [abs_mul, abs_of_nonneg hd0]; rcases hσ1 with rfl | rfl <;> simp)

end FloerLinks.EventValues

end
