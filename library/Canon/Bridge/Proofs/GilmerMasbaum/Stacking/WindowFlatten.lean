/-
Resolving one crossing of two layered sheets and bringing it to the middle level.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.Layered
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.CrossingWindow

/-!
# The smoothings at the middle level

Where two sheets have only one crossing left above a level, resolving it leaves links without
crossings there, whose heights are scaled down to the middle level.

## Main definitions

* `Canon.BHMVPlanar.windowShadow`: the shadow of the window of a crossing.

## Main results

* `Canon.BHMVPlanar.IsUpright.exists_resolved_flattened`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (modelBox bend smoothingModelA smoothingModelB smoothingWidth)
open Skein.LineKink (Space)
open Skein.Encircling (crossingHeight)

/-- The part of the plane under the window of a crossing. -/
def windowShadow (x₀ y₀ κ δ : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1 - x₀| < κ * δ ∧ |p.2 - y₀| < δ}

variable {x₀ y₀ κ δ : ℝ} {S : Set Space}

/-- A set that is a crossing in a window meets its cube just where it lies over its shadow. -/
lemma sdiff_windowChart_image (hw : IsWindow κ δ)
    (hS : ∀ q : Space, |q 0 - x₀| < κ * δ → |q 1 - y₀| < 2 * δ →
      (q ∈ S ↔ q 0 = x₀ ∧ q 2 = 7 / 16 ∨ q 0 = x₀ + κ * (q 1 - y₀) ∧ q 2 = 9 / 16)) :
    S \ windowChart x₀ y₀ κ δ '' modelBox =
      {q ∈ S | (q 0, q 1) ∉ windowShadow x₀ y₀ κ δ} := by
  have hκ := hw.slope_pos
  have hδ := hw.pos
  have hκδ := mul_pos hκ hδ
  ext q
  simp only [mem_sdiff, mem_ofPred_eq, windowShadow]
  refine and_congr_right fun hq => not_congr ⟨?_, fun ⟨h₀, h₁⟩ => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    have e := windowChart_of_mem (x₀ := x₀) (y₀ := y₀) (κ := κ) (δ := δ) hp
    have h₀ : |windowChart x₀ y₀ κ δ p 0 - x₀| < κ * δ := by
      simpa [e, abs_mul, abs_of_pos hκ, abs_of_pos hδ] using mul_lt_mul_of_pos_left (hp 0) hκδ
    have h₁ : |windowChart x₀ y₀ κ δ p 1 - y₀| < 2 * δ := by
      simp [e, abs_mul, abs_of_pos hδ]
      rw [mul_comm 2 δ]
      exact mul_lt_mul_of_pos_left ((abs_add_le _ _).trans_lt (by linarith [hp 0, hp 1])) hδ
    refine ⟨h₀, ?_⟩
    rcases (hS _ h₀ h₁).1 hq with ⟨hx, -⟩ | ⟨hx, -⟩
    · have hp0 : p 0 = 0 := by simpa [e, hκ.ne', hδ.ne'] using hx
      have hp1 : |p 1| < 1 := hp 1
      simp [e, hp0, abs_mul, abs_of_pos hδ]
      exact mul_lt_of_lt_one_right hδ hp1
    · rw [hx, add_sub_cancel_left, abs_mul, abs_of_pos hκ] at h₀
      exact lt_of_mul_lt_mul_left h₀ hκ.le
  · rcases (hS q h₀ (by linarith)).1 hq with ⟨hx, hz⟩ | ⟨hx, hz⟩
    · have hbox : (!₂[0, (q 1 - y₀) / δ, 0] : Space) ∈ modelBox := fun i => by
        fin_cases i <;> simp [abs_div, abs_of_pos hδ, div_lt_one hδ, h₁]
      refine ⟨_, hbox, ?_⟩
      rw [windowChart_of_mem hbox]
      have hb : bend 0 = 1 / 16 := by
        simp [bend, Real.smoothTransition.one_of_one_le]
      ext i
      fin_cases i
      · simp [hx]
      · simp [hδ.ne', mul_div_cancel₀]
      · simp [hz, hb]
        rw [Skein.Encircling.crossingHeight_eq_self (by norm_num)]
        norm_num
    · set w := (q 1 - y₀) / δ with hw'
      have hw₁ : |w| < 1 := by rw [hw', abs_div, abs_of_pos hδ, div_lt_one hδ]; exact h₁
      have hb : |bend (w ^ 2)| < 1 := by
        have := Skein.Encircling.bend_sq_mem w
        rw [zero_sub, abs_neg] at this
        linarith
      have hbox : (!₂[w, 0, bend (w ^ 2)] : Space) ∈ modelBox := fun i => by
        fin_cases i <;> simp [hw₁, hb]
      refine ⟨_, hbox, ?_⟩
      rw [windowChart_of_mem hbox]
      have hwδ : δ * w = q 1 - y₀ := by rw [hw', mul_div_cancel₀ _ hδ.ne']
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [mul_assoc, hwδ, hx]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, add_zero]
        rw [hwδ]; ring
      · simp [hz, Skein.Encircling.crossingHeight_eq_self (t := 0) (by norm_num)]

variable {g : ℕ} {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {μ μ' : ℝ → ℝ}
  {W₁ W₂ M : Set (ℝ × ℝ)} {R : Type*} [CommRing R] {A : Rˣ}

/-- **The smoothings at the middle level.** Two sheets that cross only once where a new share
vanishes give, up to isotopy, the two smoothings at the middle level there. -/
theorem IsUpright.exists_resolved_flattened
    (hL : IsUpright L (lifted (sheetHeight 1 μ) W₁ ∪ lifted (sheetHeight (-1) μ) W₂ ∪
      lifted (fun _ => 1 / 2) M)) (hw : IsWindow κ δ)
    (hreg : ∀ q : ℝ × ℝ, |q.1 - x₀| < 3 * (κ * δ) → |q.2 - y₀| < 6 * δ → q ∈ planarRegion g)
    (hμ : ∀ t, |t - y₀| < 2 * δ → μ t = 1 ∧ μ' t = 0)
    (hμ'c : ContDiff ℝ ∞ μ') (hμ'I : ∀ t, μ' t ∈ Icc (0 : ℝ) 1)
    (hμ' : ∀ t, μ' t ≠ 0 → μ t = 1)
    (hW₁ : ∀ p : ℝ × ℝ, |p.1 - x₀| < κ * δ → |p.2 - y₀| < 2 * δ →
      (p ∈ W₁ ↔ p.1 = x₀ + κ * (p.2 - y₀)))
    (hW₂ : ∀ p : ℝ × ℝ, |p.1 - x₀| < κ * δ → |p.2 - y₀| < 2 * δ → (p ∈ W₂ ↔ p.1 = x₀))
    (hM : ∀ p ∈ M, μ p.2 = 0)
    (hdisj : ∀ p ∈ W₁, p ∈ W₂ → μ' p.2 = 0 → μ p.2 = 0 ∨ p ∈ windowShadow x₀ y₀ κ δ) :
    ∃ LA LB : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      IsUpright LA (lifted (sheetHeight 1 μ') (W₁ \ windowShadow x₀ y₀ κ δ) ∪
        lifted (sheetHeight (-1) μ') (W₂ \ windowShadow x₀ y₀ κ δ) ∪
        lifted (fun _ => 1 / 2) (M ∪ {p | |(p.2 - y₀) / δ| < 1 ∧
          (p.1 = passArc x₀ y₀ κ δ 1 p.2 ∨ p.1 = passArc x₀ y₀ κ δ (-1) p.2)})) ∧
      IsUpright LB (lifted (sheetHeight 1 μ') (W₁ \ windowShadow x₀ y₀ κ δ) ∪
        lifted (sheetHeight (-1) μ') (W₂ \ windowShadow x₀ y₀ κ δ) ∪
        lifted (fun _ => 1 / 2) (M ∪
          (turnArc x₀ y₀ κ δ 1 '' Ioo (-1) 1 ∪ turnArc x₀ y₀ κ δ (-1) '' Ioo (-1) 1))) ∧
      SkeinModule.mk (standardHandlebodyOrientation [g]) R A L =
        (A : R) • SkeinModule.mk _ R A LA +
          ((A⁻¹ : Rˣ) : R) • SkeinModule.mk _ R A LB := by
  set S := lifted (sheetHeight 1 μ) W₁ ∪ lifted (sheetHeight (-1) μ) W₂ ∪
    lifted (fun _ => 1 / 2) M with hSdef
  set B := windowShadow x₀ y₀ κ δ
  have hMB : ∀ p : ℝ × ℝ, |p.2 - y₀| < 2 * δ → p ∉ M := fun p hp h =>
    one_ne_zero ((hμ _ hp).1.symm.trans (hM p h))
  have hS : ∀ q : Space, |q 0 - x₀| < κ * δ → |q 1 - y₀| < 2 * δ →
      (q ∈ S ↔ q 0 = x₀ ∧ q 2 = 7 / 16 ∨ q 0 = x₀ + κ * (q 1 - y₀) ∧ q 2 = 9 / 16) := by
    intro q h₀ h₁
    simp only [hSdef, mem_union, mem_lifted]
    rw [hW₁ (q 0, q 1) h₀ h₁, hW₂ (q 0, q 1) h₀ h₁,
      sheetHeight_one_of_eq_one (hμ _ h₁).1, sheetHeight_neg_one_of_eq_one (hμ _ h₁).1]
    have := hMB (q 0, q 1) h₁
    tauto
  obtain ⟨LA, LB, hA, hB, hmk⟩ := hL.exists_resolved (A := A) hw hreg hS
  rw [sdiff_windowChart_image hw hS] at hA hB
  -- the common part
  have hrest : ∀ (Mdl : Set Space) (X : Set (ℝ × ℝ))
      (L₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])),
      (∀ p ∈ Mdl, p 2 = 0) →
      (∀ p : ℝ × ℝ, p ∈ (fun q : Space => (q 0, q 1)) ''
        (windowChart x₀ y₀ κ δ '' (Mdl ∩ modelBox)) ↔ p ∈ X) →
      (∀ p ∈ X, p ∈ B) →
      IsUpright L₁ ({q ∈ S | (q 0, q 1) ∉ B} ∪ windowChart x₀ y₀ κ δ '' (Mdl ∩ modelBox)) →
      ∃ L₂ : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L₁.IsIsotopic L₂ ∧
        IsUpright L₂ (lifted (sheetHeight 1 μ') (W₁ \ B) ∪ lifted (sheetHeight (-1) μ') (W₂ \ B) ∪
          lifted (fun _ => 1 / 2) (M ∪ X)) := by
    intro Mdl X L₁ hflat hX hXB hL₁
    set Y := windowChart x₀ y₀ κ δ '' (Mdl ∩ modelBox)
    have hY : ∀ q ∈ Y, (q 0, q 1) ∈ X := fun q hq => (hX _).1 ⟨q, hq, rfl⟩
    have hYB : ∀ q ∈ Y, (q 0, q 1) ∈ B := fun q hq => hXB _ (hY q hq)
    obtain ⟨L₂, hiso, hL₂⟩ := hL₁.exists_flattened hμ'c hμ'I (by
      rintro p ⟨hp, hp0 : μ' (p 1) = 0⟩ q ⟨hq, -⟩ e
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
      simp only at e0 e1
      suffices e2 : p 2 = q 2 by
        ext i
        fin_cases i
        exacts [e0, e1, e2]
      simp only [mem_union, mem_ofPred_eq, hSdef, mem_lifted] at hp hq
      rw [← e0, ← e1] at hq
      have hz : ∀ ε, μ (p 1) = 0 → sheetHeight ε μ (p 0, p 1) = 1 / 2 := fun ε h =>
        sheetHeight_of_eq_zero ε h
      rcases hp with ⟨hp, hpB⟩ | hp
      · rcases hq with ⟨hq, -⟩ | hq
        · rcases hp with (⟨hp, hp2⟩ | ⟨hp, hp2⟩) | ⟨hp, hp2⟩ <;>
            rcases hq with (⟨hq, hq2⟩ | ⟨hq, hq2⟩) | ⟨hq, hq2⟩ <;> rw [hp2, hq2]
          · have := (hdisj _ hp hq hp0).resolve_right hpB
            rw [hz 1 this, hz (-1) this]
          · exact hz 1 (hM _ hq)
          · have := (hdisj _ hq hp hp0).resolve_right hpB
            rw [hz 1 this, hz (-1) this]
          · exact hz (-1) (hM _ hq)
          · exact (hz 1 (hM _ hp)).symm
          · exact (hz (-1) (hM _ hp)).symm
        · exact absurd (e0 ▸ e1 ▸ hYB q hq) hpB
      · rcases hq with ⟨-, hqB⟩ | hq
        · exact absurd (hYB p hp) hqB
        · obtain ⟨a, ⟨ha, ha'⟩, rfl⟩ := hp
          obtain ⟨c, ⟨hc, hc'⟩, rfl⟩ := hq
          have h₀ : a 0 = c 0 := by
            simpa [windowChart_of_mem ha', windowChart_of_mem hc', hw.pos.ne',
              hw.slope_pos.ne'] using e0
          rw [windowChart_of_mem ha', windowChart_of_mem hc']
          simp [h₀, hflat a ha, hflat c hc])
    refine ⟨L₂, hiso, hL₂.trans (congrArg _ ?_)⟩
    have hY' : flattenMap μ' '' Y = lifted (fun _ => 1 / 2) X := by
      ext q
      constructor
      · rintro ⟨w, hw', rfl⟩
        have h1 : |w 1 - y₀| < δ := (hYB w hw').2
        rw [mem_lifted]
        refine ⟨by simpa [flattenMap] using hY w hw', ?_⟩
        simp [flattenMap, (hμ (w 1) (by linarith [hw.pos])).2]
      · intro hq
        obtain ⟨hq, hq2⟩ := mem_lifted.1 hq
        obtain ⟨w, hw', e⟩ := (hX _).2 hq
        obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
        have h1 : |w 1 - y₀| < δ := (hYB w hw').2
        refine ⟨w, hw', ?_⟩
        ext i
        fin_cases i
        exacts [e0, e1, by simp [flattenMap, hq2, (hμ (w 1) (by linarith [hw.pos])).2]]
    have hsplit : {q ∈ S | (q 0, q 1) ∉ B} = lifted (sheetHeight 1 μ) (W₁ \ B) ∪
        lifted (sheetHeight (-1) μ) (W₂ \ B) ∪ lifted (fun _ => 1 / 2) M := by
      ext q
      simp only [hSdef, mem_union, mem_ofPred_eq, mem_lifted, mem_sdiff]
      have : (q 0, q 1) ∈ M → (q 0, q 1) ∉ B := fun h h' =>
        hMB _ (by linarith [h'.2, hw.pos]) h
      tauto
    have hh : ∀ (ε : ℝ) (T : Set (ℝ × ℝ)),
        flattenMap μ' '' lifted (sheetHeight ε μ) T = lifted (sheetHeight ε μ') T := fun ε T => by
      rw [flattenMap_lifted]
      refine lifted_congr fun p _ => ?_
      rcases eq_or_ne (μ' p.2) 0 with h | h
      · simp [sheetHeight, h]
      · simp [sheetHeight, hμ' _ h]; ring
    rw [hsplit, image_union, image_union, image_union, hh, hh, hY', flattenMap_lifted,
      lifted_union (fun _ => 1 / 2) M X, ← union_assoc]
    congr 2
    exact lifted_congr fun p _ => by ring
  have hXB : ∀ p ∈ turnArc x₀ y₀ κ δ 1 '' Ioo (-1) 1 ∪ turnArc x₀ y₀ κ δ (-1) '' Ioo (-1) 1,
      p ∈ B := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;>
    · have ht' : |t| < 1 := abs_lt.2 ht
      have h₁ := smoothingWidth_lt_one ht'
      have h₀ := Skein.smoothingWidth_pos t
      obtain ⟨c₁, c₂⟩ := abs_lt.1 ht'
      have := mul_pos hw.slope_pos hw.pos
      have := hw.pos
      constructor <;> simp only [turnArc] <;> rw [abs_lt] <;> constructor <;> nlinarith
  have hXA : ∀ p : ℝ × ℝ, |(p.2 - y₀) / δ| < 1 ∧ (p.1 = passArc x₀ y₀ κ δ 1 p.2 ∨
      p.1 = passArc x₀ y₀ κ δ (-1) p.2) → p ∈ B := by
    rintro p ⟨ht, h⟩
    set w := (p.2 - y₀) / δ with hwdef
    have h₁ := smoothingWidth_lt_one ht
    have h₀ := Skein.smoothingWidth_pos w
    obtain ⟨c₁, c₂⟩ := abs_lt.1 ht
    have := mul_pos hw.slope_pos hw.pos
    refine ⟨?_, ?_⟩
    · rcases h with h | h <;> rw [h, abs_lt] <;> simp only [passArc, ← hwdef] <;>
        constructor <;> nlinarith
    · rwa [hwdef, abs_div, abs_of_pos hw.pos, div_lt_one hw.pos] at ht
  obtain ⟨LA', hisoA, hA'⟩ := hrest smoothingModelA _ LA
    (fun p hp => (Skein.mem_smoothingModelA_iff.1 hp).2)
    (fun p => mem_shadow_smoothingModelA hw.pos.ne') hXA hA
  obtain ⟨LB', hisoB, hB'⟩ := hrest smoothingModelB _ LB
    (fun p hp => (Skein.mem_smoothingModelB_iff.1 hp).2)
    (fun p => mem_shadow_smoothingModelB) hXB hB
  exact ⟨LA', LB', hA', hB', by rw [hmk, SkeinModule.mk_eq_mk_of_isIsotopic hisoA,
    SkeinModule.mk_eq_mk_of_isIsotopic hisoB]⟩

end Canon.BHMVPlanar

end
