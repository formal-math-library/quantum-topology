/-
The finger lemma, with labelled strands: the forms with the tether after the finger.
-/
import Canon.Lemmas.Braid.ConfLoop.FingerInside
import Canon.Lemmas.Braid.ConfLoop.Visible

/-!
# The finger lemma with labels

The finger lemma for loops of configurations whose points carry labels
(`Braid.lStabEquiv_of_pushed`, `Braid.FingerSlices.lStabEquiv_of_after`,
`Braid.FingerSlices.lStabEquiv_of_inside`, `Braid.FingerSlices.lStabEquiv_of_collinear`):
the points of the loop with the finger carry labels, the two strands `X`, `Y` of the finger
with the same label, and the loop without the finger is labelled through `e`.
-/

namespace Braid

open Set

variable {m : ℕ}

/-- **The finger lemma with a pushed strand, for labelled strands.** A loop on `m + 2` strands
and a loop on `m + 1` strands have the same strands except that the strand `k` of the smaller
loop is replaced by the strands `X` and `Y` of the larger one, `Y` continuing `X` after a full
turn. Suppose that the strand `X` can be pushed along straight segments to a strand `(ξ, η)` so
that after the push: the strand `Y` is seen from the point `(0, q)` of the axis up to the angle
`t₁`, the pushed strand is seen from it from the angle `t₂` on, in between the two are not on
one ray from that point and the triangle they span with it contains no other point; and suppose
that the strand that follows the pushed strand up to `t₁`, then passes to `Y` and follows `Y`
from `t₂` on can be moved to the strand `k` along straight segments. If the points of the larger
loop carry labels `L` with `L X = L Y` and the points of the smaller loop the labels `L ∘ e`,
the holonomies of the two loops with these labels on their strands (`Braid.lbraid`) are Markov
equivalent as labelled braids (`Braid.LStabEquiv`). -/
theorem lStabEquiv_of_pushed {r z : Fin (m + 2) → ℝ → ℝ} {r' z' : Fin (m + 1) → ℝ → ℝ}
    {e : Fin (m + 1) → Fin (m + 2)} {k : Fin (m + 1)} {X Y : Fin (m + 2)} {q t₁ t₂ : ℝ}
    {ξ η : ℝ → ℝ}
    (hr : ∀ a, Continuous (r a)) (hz : ∀ a, Continuous (z a))
    (hpos : ∀ a, ∀ θ ∈ Icc 0 (2 * Real.pi), 0 < r a θ)
    (hloop : ∀ a, ∃ b, r a (2 * Real.pi) = r b 0 ∧ z a (2 * Real.pi) = z b 0)
    (hXY : r X (2 * Real.pi) = r Y 0 ∧ z X (2 * Real.pi) = z Y 0)
    (hr' : ∀ j, Continuous (r' j)) (hz' : ∀ j, Continuous (z' j))
    (hloop' : ∀ j, ∃ i, r' j (2 * Real.pi) = r' i 0 ∧ z' j (2 * Real.pi) = z' i 0)
    (he : Function.Injective e) (hek : e k = X) (heY : ∀ j, e j ≠ Y)
    (hother : ∀ j, j ≠ k → ∀ θ ∈ Icc 0 (2 * Real.pi),
      r' j θ = r (e j) θ ∧ z' j θ = z (e j) θ)
    (hξ : Continuous ξ) (hη : Continuous η) (hξpos : ∀ θ ∈ Icc 0 (2 * Real.pi), 0 < ξ θ)
    (hξ0 : ξ 0 = r X 0 ∧ η 0 = z X 0)
    (hξ1 : ξ (2 * Real.pi) = r X (2 * Real.pi) ∧ η (2 * Real.pi) = z X (2 * Real.pi))
    (ht₁ : 0 < t₁) (ht : t₁ < t₂) (ht₂ : t₂ < 2 * Real.pi)
    (hpush : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ b, b ≠ X → ∀ u, 0 ≤ u → u ≤ 1 →
      r b θ = (1 - u) * r X θ + u * ξ θ → z b θ = (1 - u) * z X θ + u * η θ → False)
    (hvisY : ∀ θ ∈ Icc 0 t₁, ∀ b, b ≠ X → b ≠ Y → ∀ c, 0 < c → c < 1 →
      r b θ = c * r Y θ → z b θ - q = c * (z Y θ - q) → False)
    (hvisY' : ∀ θ ∈ Icc 0 t₁, ∀ c, 0 < c → c < 1 →
      ξ θ = c * r Y θ → η θ - q = c * (z Y θ - q) → False)
    (hvisX : ∀ θ ∈ Icc t₂ (2 * Real.pi), ∀ b, b ≠ X → ∀ c, 0 < c → c < 1 →
      r b θ = c * ξ θ → z b θ - q = c * (η θ - q) → False)
    (hray : ∀ θ ∈ Icc t₁ t₂, (η θ - q) * r Y θ ≠ (z Y θ - q) * ξ θ)
    (hfree : ∀ θ ∈ Icc t₁ t₂, ∀ b, b ≠ X → b ≠ Y →
      ¬ InTriangle 0 q (ξ θ) (η θ) (r Y θ) (z Y θ) (r b θ) (z b θ))
    (hk0 : r' k 0 = r X 0 ∧ z' k 0 = z X 0)
    (hm₁ : ∀ θ ∈ Icc 0 t₁, ∀ b, b ≠ X → b ≠ Y → ∀ c, 0 ≤ c → c ≤ 1 →
      r b θ = (1 - c) * ξ θ + c * r' k θ → z b θ = (1 - c) * η θ + c * z' k θ → False)
    (hm₂ : ∀ θ ∈ Icc t₁ t₂, ∀ b, b ≠ X → b ≠ Y →
      ¬ InTriangle (ξ θ) (η θ) (r Y θ) (z Y θ) (r' k θ) (z' k θ) (r b θ) (z b θ))
    (hm₃ : ∀ θ ∈ Icc t₂ (2 * Real.pi), r' k θ = r Y θ ∧ z' k θ = z Y θ)
    {g : BraidGroup (m + 2)} {g' : BraidGroup (m + 1)}
    (hg : Holonomy r z 0 (2 * Real.pi) g) (hg' : Holonomy r' z' 0 (2 * Real.pi) g')
    {ι : Type*} (L : Fin (m + 2) → ι) (hL : L X = L Y) :
    LStabEquiv (lbraid r z 0 g L) (lbraid r' z' 0 g' (L ∘ e)) := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0m : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, hpi.le⟩
  have hXneY : X ≠ Y := fun h => heY k (hek.trans h)
  have hYX : Y ≠ X := fun h => hXneY h.symm
  have hne : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b → r a θ = r b θ → z a θ = z b θ →
      False := fun θ hθ a b hab h1 h2 =>
    (hg.ne_or_ne hθ hab).elim (fun h => h h1) (fun h => h h2)
  have hne' : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b → r' a θ = r' b θ →
      z' a θ = z' b θ → False := fun θ hθ a b hab h1 h2 =>
    (hg'.ne_or_ne hθ hab).elim (fun h => h h1) (fun h => h h2)
  obtain ⟨p, hpr, hpz⟩ := hg.exists_monodromy hloop
  obtain ⟨p', hpr', hpz'⟩ := hg'.exists_monodromy hloop'
  have hp : ∀ a, r a (2 * Real.pi) = r (p a) 0 ∧ z a (2 * Real.pi) = z (p a) 0 :=
    fun a => ⟨hpr a, hpz a⟩
  have hp' : ∀ j, r' j (2 * Real.pi) = r' (p' j) 0 ∧ z' j (2 * Real.pi) = z' (p' j) 0 :=
    fun j => ⟨hpr' j, hpz' j⟩
  have hpX : p X = Y := by
    by_contra hcon
    exact hne 0 h0m (p X) Y hcon ((hp X).1.symm.trans hXY.1) ((hp X).2.symm.trans hXY.2)
  have hej : ∀ j, j ≠ k → e j ≠ X := fun j hj h => hj (he (h.trans hek.symm))
  -- the loop with the pushed strand
  obtain ⟨R, hRX, hRo⟩ : ∃ R : Fin (m + 2) → ℝ → ℝ, R X = ξ ∧ ∀ a, a ≠ X → R a = r a :=
    ⟨Function.update r X ξ, Function.update_self X ξ r,
      fun a ha => Function.update_of_ne ha ξ r⟩
  obtain ⟨Z, hZX, hZo⟩ : ∃ Z : Fin (m + 2) → ℝ → ℝ, Z X = η ∧ ∀ a, a ≠ X → Z a = z a :=
    ⟨Function.update z X η, Function.update_self X η z,
      fun a ha => Function.update_of_ne ha η z⟩
  have hRc : ∀ a, Continuous (R a) := fun a => by
    by_cases ha : a = X
    · rw [ha, hRX]
      exact hξ
    · rw [hRo a ha]
      exact hr a
  have hZc : ∀ a, Continuous (Z a) := fun a => by
    by_cases ha : a = X
    · rw [ha, hZX]
      exact hη
    · rw [hZo a ha]
      exact hz a
  have hRne : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b → ∀ u, 0 ≤ u → u ≤ 1 →
      (1 - u) * r a θ + u * R a θ = (1 - u) * r b θ + u * R b θ →
      (1 - u) * z a θ + u * Z a θ = (1 - u) * z b θ + u * Z b θ → False := by
    intro θ hθ a b hab u hu0 hu1 h1 h2
    by_cases ha : a = X
    · have hb : b ≠ X := fun h => hab (ha.trans h.symm)
      rw [ha, hRX, hRo b hb] at h1
      rw [ha, hZX, hZo b hb] at h2
      exact hpush θ hθ b hb u hu0 hu1 (by linarith) (by linarith)
    · by_cases hb : b = X
      · rw [hb, hRX, hRo a ha] at h1
        rw [hb, hZX, hZo a ha] at h2
        exact hpush θ hθ a ha u hu0 hu1 (by linarith) (by linarith)
      · rw [hRo a ha, hRo b hb] at h1
        rw [hZo a ha, hZo b hb] at h2
        exact hne θ hθ a b hab (by linarith) (by linarith)
  have hRd : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b → R a θ = R b θ → Z a θ = Z b θ →
      False := fun θ hθ a b hab h1 h2 =>
    hRne θ hθ a b hab 1 zero_le_one le_rfl (by simp [h1]) (by simp [h2])
  have hR0 : ∀ a, R a 0 = r a 0 ∧ Z a 0 = z a 0 := fun a => by
    by_cases ha : a = X
    · rw [ha, hRX, hZX]
      exact hξ0
    · rw [hRo a ha, hZo a ha]
      exact ⟨rfl, rfl⟩
  have hR1 : ∀ a, R a (2 * Real.pi) = r a (2 * Real.pi) ∧ Z a (2 * Real.pi) = z a (2 * Real.pi) :=
    fun a => by
      by_cases ha : a = X
      · rw [ha, hRX, hZX]
        exact hξ1
      · rw [hRo a ha, hZo a ha]
        exact ⟨rfl, rfl⟩
  have hRp : ∀ a, R a (2 * Real.pi) = R (p a) 0 := fun a => by
    rw [(hR1 a).1, (hR0 (p a)).1]
    exact (hp a).1
  have hZp : ∀ a, Z a (2 * Real.pi) = Z (p a) 0 := fun a => by
    rw [(hR1 a).2, (hR0 (p a)).2]
    exact (hp a).2
  obtain ⟨g₁, hg₁, hconj₁⟩ := hg.exists_slotConj_of_segment (π := p) (r₁ := R) (z₁ := Z)
    (fun a => (hr a).continuousOn) (fun a => (hz a).continuousOn)
    (fun a => (hRc a).continuousOn) (fun a => (hZc a).continuousOn)
    (fun u hu θ hθ a b hab => by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hRne θ hθ a b hab u hu.1 hu.2 hcon.1 hcon.2)
    (fun a => (hp a).1) (fun a => (hp a).2) hRp hZp
  -- the merged strand of the pushed loop
  obtain ⟨σr, hσr⟩ : ∃ σr : ℝ → ℝ, ∀ θ, σr θ = ξ θ + ramp t₁ t₂ θ * (r Y θ - ξ θ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨σz, hσz⟩ : ∃ σz : ℝ → ℝ, ∀ θ, σz θ = η θ + ramp t₁ t₂ θ * (z Y θ - η θ) :=
    ⟨_, fun _ => rfl⟩
  have hσrc : Continuous σr := by
    rw [show σr = fun θ => ξ θ + ramp t₁ t₂ θ * (r Y θ - ξ θ) from funext hσr]
    exact hξ.add ((continuous_ramp t₁ t₂).mul ((hr Y).sub hξ))
  have hσzc : Continuous σz := by
    rw [show σz = fun θ => η θ + ramp t₁ t₂ θ * (z Y θ - η θ) from funext hσz]
    exact hη.add ((continuous_ramp t₁ t₂).mul ((hz Y).sub hη))
  have hσ₁ : ∀ θ, θ ≤ t₁ → σr θ = ξ θ ∧ σz θ = η θ := fun θ h => by
    rw [hσr, hσz, ramp_of_le ht.le h]
    constructor <;> ring
  have hσ₂ : ∀ θ, t₂ ≤ θ → σr θ = r Y θ ∧ σz θ = z Y θ := fun θ h => by
    rw [hσr, hσz, ramp_of_ge ht h]
    constructor <;> ring
  obtain ⟨R', hR'k, hR'o⟩ : ∃ R' : Fin (m + 1) → ℝ → ℝ, R' k = σr ∧ ∀ j, j ≠ k → R' j = r' j :=
    ⟨Function.update r' k σr, Function.update_self k σr r',
      fun j hj => Function.update_of_ne hj σr r'⟩
  obtain ⟨Z', hZ'k, hZ'o⟩ : ∃ Z' : Fin (m + 1) → ℝ → ℝ, Z' k = σz ∧ ∀ j, j ≠ k → Z' j = z' j :=
    ⟨Function.update z' k σz, Function.update_self k σz z',
      fun j hj => Function.update_of_ne hj σz z'⟩
  have hR'c : ∀ j, Continuous (R' j) := fun j => by
    by_cases hj : j = k
    · rw [hj, hR'k]
      exact hσrc
    · rw [hR'o j hj]
      exact hr' j
  have hZ'c : ∀ j, Continuous (Z' j) := fun j => by
    by_cases hj : j = k
    · rw [hj, hZ'k]
      exact hσzc
    · rw [hZ'o j hj]
      exact hz' j
  have hkey : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ j, j ≠ k → ∀ u, 0 ≤ u → u ≤ 1 →
      r' j θ = (1 - u) * r' k θ + u * σr θ → z' j θ = (1 - u) * z' k θ + u * σz θ →
      False := by
    intro θ hθ j hj u hu0 hu1 h1 h2
    obtain ⟨e1, e2⟩ := hother j hj θ hθ
    rw [e1] at h1
    rw [e2] at h2
    rcases le_total θ t₁ with h | h
    · obtain ⟨e3, e4⟩ := hσ₁ θ h
      rw [e3] at h1
      rw [e4] at h2
      exact hm₁ θ ⟨hθ.1, h⟩ (e j) (hej j hj) (heY j) (1 - u) (by linarith) (by linarith)
        (by linarith) (by linarith)
    · rcases le_total θ t₂ with h' | h'
      · refine hm₂ θ ⟨h, h'⟩ (e j) (hej j hj) (heY j)
          ⟨u * ramp t₁ t₂ θ, 1 - u, mul_nonneg hu0 (ramp_nonneg _ _ _), by linarith, ?_, ?_, ?_⟩
        · nlinarith [ramp_le_one t₁ t₂ θ, ramp_nonneg t₁ t₂ θ]
        · rw [h1, hσr]
          ring
        · rw [h2, hσz]
          ring
      · obtain ⟨e3, e4⟩ := hσ₂ θ h'
        obtain ⟨e5, e6⟩ := hm₃ θ ⟨h', hθ.2⟩
        rw [e3, ← e5] at h1
        rw [e4, ← e6] at h2
        exact hne' θ hθ j k hj (by rw [e1, h1]; ring) (by rw [e2, h2]; ring)
  have hR'ne : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b → ∀ u, 0 ≤ u → u ≤ 1 →
      (1 - u) * r' a θ + u * R' a θ = (1 - u) * r' b θ + u * R' b θ →
      (1 - u) * z' a θ + u * Z' a θ = (1 - u) * z' b θ + u * Z' b θ → False := by
    intro θ hθ a b hab u hu0 hu1 h1 h2
    by_cases ha : a = k
    · have hb : b ≠ k := fun h => hab (ha.trans h.symm)
      rw [ha, hR'k, hR'o b hb] at h1
      rw [ha, hZ'k, hZ'o b hb] at h2
      exact hkey θ hθ b hb u hu0 hu1 (by linarith) (by linarith)
    · by_cases hb : b = k
      · rw [hb, hR'k, hR'o a ha] at h1
        rw [hb, hZ'k, hZ'o a ha] at h2
        exact hkey θ hθ a ha u hu0 hu1 (by linarith) (by linarith)
      · rw [hR'o a ha, hR'o b hb] at h1
        rw [hZ'o a ha, hZ'o b hb] at h2
        exact hne' θ hθ a b hab (by linarith) (by linarith)
  have hR'0 : ∀ j, R' j 0 = r' j 0 ∧ Z' j 0 = z' j 0 := fun j => by
    by_cases hj : j = k
    · obtain ⟨e1, e2⟩ := hσ₁ 0 ht₁.le
      rw [hj, hR'k, hZ'k, e1, e2, hξ0.1, hξ0.2, hk0.1, hk0.2]
      exact ⟨rfl, rfl⟩
    · rw [hR'o j hj, hZ'o j hj]
      exact ⟨rfl, rfl⟩
  have hR'1 : ∀ j, R' j (2 * Real.pi) = r' j (2 * Real.pi) ∧
      Z' j (2 * Real.pi) = z' j (2 * Real.pi) := fun j => by
    by_cases hj : j = k
    · obtain ⟨e1, e2⟩ := hσ₂ (2 * Real.pi) ht₂.le
      obtain ⟨e3, e4⟩ := hm₃ (2 * Real.pi) ⟨ht₂.le, le_rfl⟩
      rw [hj, hR'k, hZ'k, e1, e2, e3, e4]
      exact ⟨rfl, rfl⟩
    · rw [hR'o j hj, hZ'o j hj]
      exact ⟨rfl, rfl⟩
  have hR'p : ∀ j, R' j (2 * Real.pi) = R' (p' j) 0 := fun j => by
    rw [(hR'1 j).1, (hR'0 (p' j)).1]
    exact (hp' j).1
  have hZ'p : ∀ j, Z' j (2 * Real.pi) = Z' (p' j) 0 := fun j => by
    rw [(hR'1 j).2, (hR'0 (p' j)).2]
    exact (hp' j).2
  obtain ⟨g₂, hg₂, hconj₂⟩ := hg'.exists_slotConj_of_segment (π := p') (r₁ := R') (z₁ := Z')
    (fun j => (hr' j).continuousOn) (fun j => (hz' j).continuousOn)
    (fun j => (hR'c j).continuousOn) (fun j => (hZ'c j).continuousOn)
    (fun u hu θ hθ a b hab => by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hR'ne θ hθ a b hab u hu.1 hu.2 hcon.1 hcon.2)
    (fun j => (hp' j).1) (fun j => (hp' j).2) hR'p hZ'p
  -- the visibility form for the pushed loop
  have hM : LStabEquiv (lbraid R Z 0 g₁ L) (lbraid R' Z' 0 g₂ (L ∘ e)) := by
    refine (Holonomy.lStabEquiv_of_visible (e := e) (A := X) (B := Y)
      (k₀ := k) (q := q) (t₁ := t₁) (t₂ := t₂) (fun a => (hRc a).continuousOn)
      (fun a => (hZc a).continuousOn) (fun j => (hR'c j).continuousOn)
      (fun j => (hZ'c j).continuousOn) ?_ (fun a => ⟨p a, hRp a, hZp a⟩)
      (fun j => ⟨p' j, hR'p j, hZ'p j⟩) (by rw [← hpX]; exact ⟨hRp X, hZp X⟩) hXneY ht₁ ht ht₂
      ?_ ?_ ?_ he heY hek ?_ ?_ ?_ ?_ ?_ hg₁ hg₂ L hL).1
    · intro a θ hθ
      by_cases ha : a = X
      · rw [ha, hRX]
        exact hξpos θ hθ
      · rw [hRo a ha]
        exact hpos a θ hθ
    · rintro θ hθ x hx s hs ⟨h1, h2⟩
      have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨hθ.1, hθ.2.trans (ht.le.trans ht₂.le)⟩
      rcases hs.2.lt_or_eq with hs1 | hs1
      · rw [hRo Y hYX] at h1
        rw [hZo Y hYX] at h2
        by_cases hxX : x = X
        · rw [hxX, hRX] at h1
          rw [hxX, hZX] at h2
          exact hvisY' θ hθ s hs.1 hs1 h1 h2
        · rw [hRo x hxX] at h1
          rw [hZo x hxX] at h2
          exact hvisY θ hθ x hxX hx s hs.1 hs1 h1 h2
      · rw [hs1, one_mul] at h1 h2
        exact hRd θ hθ' x Y hx h1 (by linarith)
    · rintro θ hθ x hx s hs ⟨h1, h2⟩
      have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨(ht₁.le.trans ht.le).trans hθ.1, hθ.2⟩
      rcases hs.2.lt_or_eq with hs1 | hs1
      · rw [hRo x hx, hRX] at h1
        rw [hZo x hx, hZX] at h2
        exact hvisX θ hθ x hx s hs.1 hs1 h1 h2
      · rw [hs1, one_mul] at h1 h2
        exact hRd θ hθ' x X hx h1 (by linarith)
    · intro θ hθ
      rw [hZX, hRX, hRo Y hYX, hZo Y hYX]
      exact hray θ hθ
    · intro j hj θ hθ
      rw [hR'o j hj, hZ'o j hj, hRo _ (hej j hj), hZo _ (hej j hj)]
      exact hother j hj θ hθ
    · intro θ hθ
      rw [hR'k, hZ'k, hRX, hZX]
      exact hσ₁ θ hθ.2
    · intro θ hθ
      rw [hR'k, hZ'k, hRo Y hYX, hZo Y hYX]
      exact hσ₂ θ hθ.1
    · intro θ hθ
      refine ⟨1 - ramp t₁ t₂ θ, ramp t₁ t₂ θ, 0, by linarith [ramp_le_one t₁ t₂ θ],
        ramp_nonneg _ _ _, le_rfl, by ring, ?_, ?_⟩
      · rw [hR'k, hRX, hRo Y hYX, hσr]
        ring
      · rw [hZ'k, hZX, hZo Y hYX, hσz]
        ring
    · rintro θ hθ x hxX hxY a b c ha hb hc habc ⟨h1, h2⟩
      rw [hRo x hxX, hRX, hRo Y hYX] at h1
      rw [hZo x hxX, hZX, hZo Y hYX] at h2
      refine hfree θ hθ x hxX hxY ⟨a, b, ha, hb, by linarith, by rw [h1]; ring, ?_⟩
      have hc' : c = 1 - a - b := by linarith
      rw [h2, hc']
      ring
  exact ((hconj₁.lConjEquiv L).trans_lStabEquiv hM).trans_lConjEquiv
    (hconj₂.lConjEquiv (L ∘ e)).symm

namespace FingerSlices

variable {r z : Fin (m + 2) → ℝ → ℝ} {r' z' : Fin (m + 1) → ℝ → ℝ}
  {e : Fin (m + 1) → Fin (m + 2)} {k : Fin (m + 1)} {X Y : Fin (m + 2)}
  {q θA θB θC : ℝ} {ρ ζ : ℝ → ℝ}

/-- **The finger lemma, window after the junction, for labelled strands.** If, for a short time
after the angle `θB`, the segment from the point of the axis to the strand `Y` misses the
tether, and the two strands `X` and `Y` of the finger carry the same label, the holonomies of
the two loops, with the labels `L` and `L ∘ e` on their strands, differ by one stabilisation as
labelled braids. -/
theorem lStabEquiv_of_after (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ)
    {δ : ℝ} (hδ : 0 < δ)
    (hafter : ∀ θ, θB < θ → θ ≤ θB + δ → θ ≤ θC → ∀ c, 0 ≤ c → c ≤ 1 → ∀ c', 0 ≤ c' → c' ≤ 1 →
      c * r Y θ = (1 - c') * r X θ + c' * ρ θ →
      q + c * (z Y θ - q) = (1 - c') * z X θ + c' * ζ θ → False)
    {g : BraidGroup (m + 2)} {g' : BraidGroup (m + 1)}
    (hg : Holonomy r z 0 (2 * Real.pi) g) (hg' : Holonomy r' z' 0 (2 * Real.pi) g')
    {ι : Type*} (L : Fin (m + 2) → ι) (hL : L X = L Y) :
    LStabEquiv (lbraid r z 0 g L) (lbraid r' z' 0 g' (L ∘ e)) := by
  have hne : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b → r a θ = r b θ → z a θ = z b θ →
      False := fun θ hθ a b hab h1 h2 =>
    (hg.ne_or_ne hθ hab).elim (fun h => h h1) (fun h => h h2)
  have hA := h.pos_A
  have hAB := h.lt_AB
  have hBC := h.lt_BC
  have hC := h.lt_C
  have hXY := h.ne_finger
  obtain ⟨hB1, hB2⟩ := h.merged_B
  have hBl : θB ∈ Icc θA θB := ⟨hAB.le, le_rfl⟩
  obtain ⟨Er, hErdef⟩ : ∃ Er : ℝ → ℝ, Er = tetherEnd (r' k) ρ θA θB θC := ⟨_, rfl⟩
  obtain ⟨Ez, hEzdef⟩ : ∃ Ez : ℝ → ℝ, Ez = tetherEnd (z' k) ζ θA θB θC := ⟨_, rfl⟩
  obtain ⟨Dr, hDrdef⟩ : ∃ Dr : ℝ → ℝ, Dr = tetherDir (r X) (r' k) ρ θA θB θC := ⟨_, rfl⟩
  obtain ⟨Dz, hDzdef⟩ : ∃ Dz : ℝ → ℝ, Dz = tetherDir (z X) (z' k) ζ θA θB θC := ⟨_, rfl⟩
  have hErc : Continuous Er :=
    hErdef ▸ continuous_tetherEnd (h.continuous_radius' k) h.continuousOn_base_radius hBC.le
  have hEzc : Continuous Ez :=
    hEzdef ▸ continuous_tetherEnd (h.continuous_height' k) h.continuousOn_base_height hBC.le
  have hDrc : Continuous Dr := hDrdef ▸ continuous_tetherDir (h.continuous_radius X)
    (h.continuous_radius' k) h.continuousOn_base_radius hBC.le
  have hDzc : Continuous Dz := hDzdef ▸ continuous_tetherDir (h.continuous_height X)
    (h.continuous_height' k) h.continuousOn_base_height hBC.le
  have hEB : Er θB = r Y θB ∧ Ez θB = z Y θB := by
    rw [hErdef, hEzdef, (h.tetherEnd_left hBl).1, (h.tetherEnd_left hBl).2]
    exact ⟨hB1, hB2⟩
  have hER : ∀ θ ∈ Icc θB θC, Er θ = ρ θ ∧ Ez θ = ζ θ := fun θ hθ => by
    rw [hErdef, hEzdef]
    exact h.tetherEnd_right hθ
  have hDR : ∀ θ ∈ Icc θB θC, Dr θ = ρ θ - r X θ ∧ Dz θ = ζ θ - z X θ := fun θ hθ => by
    rw [hDrdef, hDzdef]
    exact h.tetherDir_right hθ
  have hD1 : ∀ θ, θC ≤ θ → Dr θ = 0 ∧ Dz θ = 0 := fun θ hθ => by
    rw [hDrdef, hDzdef]
    exact h.tetherDir_after hθ
  have hfreeT : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ b, b ≠ X → ∀ c, 0 ≤ c → c ≤ 1 →
      r b θ = r X θ + c * Dr θ → z b θ = z X θ + c * Dz θ → b = Y ∧ θ = θB :=
    fun θ hθ b hb c hc0 hc1 h1 h2 =>
      h.tether_free hne hθ hb hc0 hc1 (by rw [← hDrdef]; exact h1) (by rw [← hDzdef]; exact h2)
  -- near `θB` no other point lies in the triangle spanned by the axis point, the end of the
  -- tether and the strand `Y`
  obtain ⟨δ₂, hδ₂, hT₂⟩ := exists_pos_forall_not_inTriangle (x₁ := fun _ => (0 : ℝ))
    (y₁ := fun _ => q) (x₂ := Er) (y₂ := Ez) (x₃ := r Y) (y₃ := z Y) (x := r) (y := z)
    continuous_const continuous_const hErc hEzc (h.continuous_radius Y) (h.continuous_height Y)
    h.continuous_radius h.continuous_height (fun b => b ≠ X ∧ b ≠ Y) (t₀ := θB) (by
      rintro b ⟨hbX, hbY⟩ ⟨u, v, hu, hv, huv, h1, h2⟩
      rw [hEB.1] at h1
      rw [hEB.2] at h2
      exact h.axis_free hne ⟨(hA.trans hAB).le, le_rfl⟩ hbY (add_nonneg hu hv) huv
        (by rw [h1]; ring) (by rw [h2]; ring))
  -- near `θB` no other point lies in the triangle spanned by `X`, the end of the tether and `Y`
  obtain ⟨δ₃, hδ₃, hT₃⟩ := exists_pos_forall_not_inTriangle (x₁ := r X) (y₁ := z X)
    (x₂ := Er) (y₂ := Ez) (x₃ := r Y) (y₃ := z Y) (x := r) (y := z)
    (h.continuous_radius X) (h.continuous_height X) hErc hEzc (h.continuous_radius Y)
    (h.continuous_height Y) h.continuous_radius h.continuous_height
    (fun b => b ≠ X ∧ b ≠ Y) (t₀ := θB) (by
      rintro b ⟨hbX, hbY⟩ ⟨u, v, hu, hv, huv, h1, h2⟩
      rw [hEB.1] at h1
      rw [hEB.2] at h2
      exact hbY (h.tether_AB θB hBl b hbX (u + v) (add_nonneg hu hv) huv
        (by rw [h1, hB1]; ring) (by rw [h2, hB2]; ring)).1)
  obtain ⟨δ', hδ', hδ'δ, hδ'C, hδ'₂⟩ := exists_pos_lt₃ hδ (sub_pos.2 hBC) hδ₂
  obtain ⟨ε, hε, hεδ', hε₃, -⟩ := exists_pos_lt₃ hδ' hδ₃ hδ₃
  -- the profile of the push and the pushed strand
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ → ℝ, τ = ramp θB (θB + ε) := ⟨_, rfl⟩
  have hτc : Continuous τ := hτdef ▸ continuous_ramp _ _
  have hτ0 : ∀ θ, 0 ≤ τ θ := fun θ => hτdef ▸ ramp_nonneg _ _ _
  have hτ1 : ∀ θ, τ θ ≤ 1 := fun θ => hτdef ▸ ramp_le_one _ _ _
  have hτL : ∀ θ, θ ≤ θB → τ θ = 0 := fun θ hθ => by
    rw [hτdef]
    exact ramp_of_le (by linarith) hθ
  have hτR : ∀ θ, θB + ε ≤ θ → τ θ = 1 := fun θ hθ => by
    rw [hτdef]
    exact ramp_of_ge (by linarith) hθ
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℝ → ℝ, ∀ θ, ξ θ = r X θ + τ θ * Dr θ := ⟨_, fun _ => rfl⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ → ℝ, ∀ θ, η θ = z X θ + τ θ * Dz θ := ⟨_, fun _ => rfl⟩
  have hξc : Continuous ξ := by
    rw [show ξ = fun θ => r X θ + τ θ * Dr θ from funext hξdef]
    exact (h.continuous_radius X).add (hτc.mul hDrc)
  have hηc : Continuous η := by
    rw [show η = fun θ => z X θ + τ θ * Dz θ from funext hηdef]
    exact (h.continuous_height X).add (hτc.mul hDzc)
  have hξL : ∀ θ, θ ≤ θB → ξ θ = r X θ ∧ η θ = z X θ := fun θ hθ => by
    rw [hξdef, hηdef, hτL θ hθ]
    constructor <;> ring
  have hξM : ∀ θ ∈ Icc θB θC, ξ θ = (1 - τ θ) * r X θ + τ θ * ρ θ ∧
      η θ = (1 - τ θ) * z X θ + τ θ * ζ θ := fun θ hθ => by
    rw [hξdef, hηdef, (hDR θ hθ).1, (hDR θ hθ).2]
    constructor <;> ring
  have hξE : ∀ θ ∈ Icc (θB + ε) θC, ξ θ = ρ θ ∧ η θ = ζ θ := fun θ hθ => by
    obtain ⟨e1, e2⟩ := hξM θ ⟨by linarith [hθ.1], hθ.2⟩
    rw [e1, e2, hτR θ hθ.1]
    constructor <;> ring
  have hξC : ∀ θ, θC ≤ θ → ξ θ = r X θ ∧ η θ = z X θ := fun θ hθ => by
    rw [hξdef, hηdef, (hD1 θ hθ).1, (hD1 θ hθ).2]
    constructor <;> ring
  refine lStabEquiv_of_pushed (q := q) (t₁ := θB + ε) (t₂ := θB + δ') (ξ := ξ) (η := η)
    h.continuous_radius h.continuous_height h.radius_pos h.loop h.loop_finger
    h.continuous_radius' h.continuous_height' h.loop' h.injective h.map_eq h.map_ne h.other
    hξc hηc ?_ (hξL 0 (by linarith)) (hξC _ hC.le) (by linarith) (by linarith) (by linarith)
    ?_ ?_ ?_ ?_ ?_ ?_ (h.before_A 0 ⟨le_rfl, hA.le⟩) ?_ ?_
    (fun θ hθ => h.after_B θ ⟨by linarith [hθ.1], hθ.2⟩) hg hg' L hL
  · -- the pushed strand has positive radius
    intro θ hθ
    rcases le_total θ θB with hl | hl
    · rw [(hξL θ hl).1]
      exact h.radius_pos X θ hθ
    · rcases le_total θ θC with hr | hr
      · rw [(hξM θ ⟨hl, hr⟩).1]
        exact convex_pos (hτ0 θ) (hτ1 θ) (h.radius_pos X θ hθ) (h.base_pos θ ⟨hl, hr⟩)
      · rw [(hξC θ hr).1]
        exact h.radius_pos X θ hθ
  · -- the push meets no other point
    intro θ hθ b hb u hu0 hu1 h1 h2
    obtain ⟨-, hθB⟩ := hfreeT θ hθ b hb (u * τ θ) (mul_nonneg hu0 (hτ0 θ))
      (mul_le_one₀ hu1 (hτ0 θ) (hτ1 θ)) (by rw [h1, hξdef]; ring) (by rw [h2, hηdef]; ring)
    rw [hθB, (hξL θB le_rfl).1] at h1
    rw [hθB, (hξL θB le_rfl).2] at h2
    exact hne θB h.mem_B b X hb (by rw [h1]; ring) (by rw [h2]; ring)
  · -- `Y` is seen from the axis: the other points
    intro θ hθ b hbX hbY c hc0 hc1 h1 h2
    rcases le_total θ θB with hl | hl
    · exact h.visible_Y θ ⟨hθ.1, hl⟩ b hbY c hc0 hc1 h1 h2
    · exact hT₂ θ (by rw [abs_lt]; constructor <;> linarith [hθ.2]) b ⟨hbX, hbY⟩
        ⟨0, c, le_rfl, hc0.le, by linarith, by rw [h1]; ring, by linarith⟩
  · -- `Y` is seen from the axis: the pushed strand
    intro θ hθ c hc0 hc1 h1 h2
    rcases le_or_gt θ θB with hl | hl
    · rw [(hξL θ hl).1] at h1
      rw [(hξL θ hl).2] at h2
      exact h.visible_Y θ ⟨hθ.1, hl⟩ X hXY c hc0 hc1 h1 h2
    · have hθC : θ ≤ θC := by linarith [hθ.2]
      obtain ⟨e1, e2⟩ := hξM θ ⟨hl.le, hθC⟩
      exact hafter θ hl (by linarith [hθ.2]) hθC c hc0.le hc1.le (τ θ) (hτ0 θ) (hτ1 θ)
        (by rw [← h1, e1]) (by rw [← e2]; linarith)
  · -- the pushed strand is seen from the axis
    intro θ hθ b hb c hc0 hc1 h1 h2
    rcases le_total θ θC with hr | hr
    · obtain ⟨e1, e2⟩ := hξE θ ⟨by linarith [hθ.1], hr⟩
      rw [e1] at h1
      rw [e2] at h2
      exact h.visible_base θ ⟨by linarith [hθ.1], hr⟩ b c hc0 hc1 h1 h2
    · obtain ⟨e1, e2⟩ := hξC θ hr
      rw [e1] at h1
      rw [e2] at h2
      exact h.visible_X θ ⟨hr, hθ.2⟩ b hb c hc0 hc1 h1 h2
  · -- the two strands are not on one ray
    intro θ hθ heq
    have hθBC : θ ∈ Icc θB θC := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hθ2 : θ ∈ Icc 0 (2 * Real.pi) := ⟨by linarith [hθBC.1], by linarith [hθBC.2]⟩
    obtain ⟨e1, e2⟩ := hξE θ ⟨hθ.1, hθBC.2⟩
    rw [e1, e2] at heq
    have hρ := h.base_pos θ hθBC
    have hrY := h.radius_pos Y θ hθ2
    rcases lt_trichotomy (r Y θ) (ρ θ) with hlt | heq' | hgt
    · refine h.visible_base θ hθBC Y (r Y θ / ρ θ) (div_pos hrY hρ) ((div_lt_one hρ).2 hlt)
        ?_ ?_
      · rw [div_mul_cancel₀ _ hρ.ne']
      · rw [div_mul_eq_mul_div, eq_div_iff hρ.ne']
        linarith
    · rw [heq'] at heq
      have hz := mul_right_cancel₀ hρ.ne' heq
      have := (h.tether_BC θ hθBC Y hXY.symm 1 zero_le_one le_rfl (by rw [heq']; ring)
        (by linarith)).2
      linarith [hθ.1]
    · refine hafter θ (by linarith [hθ.1]) (by linarith [hθ.2]) hθBC.2 (ρ θ / r Y θ)
        (div_pos hρ hrY).le ((div_lt_one hrY).2 hgt).le 1 zero_le_one le_rfl ?_ ?_
      · rw [div_mul_cancel₀ _ hrY.ne']
        ring
      · have h3 : ρ θ / r Y θ * (z Y θ - q) = ζ θ - q := by
          rw [div_mul_eq_mul_div, div_eq_iff hrY.ne']
          linarith
        rw [h3]
        ring
  · -- the triangle of the two strands and the axis point is free
    intro θ hθ b hbX hbY hin
    have hθE : θ ∈ Icc (θB + ε) θC := ⟨hθ.1, by linarith [hθ.2]⟩
    obtain ⟨e1, e2⟩ := hξE θ hθE
    obtain ⟨e3, e4⟩ := hER θ ⟨by linarith [hθ.1], hθE.2⟩
    rw [e1, e2, ← e3, ← e4] at hin
    exact hT₂ θ (by rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]) b ⟨hbX, hbY⟩ hin
  · -- the merged strand moves to `k`: before the window
    intro θ hθ b hbX hbY c hc0 hc1 h1 h2
    have hθ2 : θ ∈ Icc 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
    rcases le_total θ θA with hl | hl
    · obtain ⟨e1, e2⟩ := hξL θ (hl.trans hAB.le)
      obtain ⟨e3, e4⟩ := h.before_A θ ⟨hθ.1, hl⟩
      rw [e1, e3] at h1
      rw [e2, e4] at h2
      exact hne θ hθ2 b X hbX (by rw [h1]; ring) (by rw [h2]; ring)
    · rcases le_total θ θB with hm | hm
      · obtain ⟨e1, e2⟩ := hξL θ hm
        rw [e1] at h1
        rw [e2] at h2
        exact hbY (h.tether_AB θ ⟨hl, hm⟩ b hbX c hc0 hc1 h1 h2).1
      · have hθBC : θ ∈ Icc θB θC := ⟨hm, by linarith [hθ.2]⟩
        obtain ⟨e3, e4⟩ := h.after_B θ ⟨hm, hθ2.2⟩
        obtain ⟨e5, e6⟩ := hER θ hθBC
        obtain ⟨e7, e8⟩ := hDR θ hθBC
        refine hT₃ θ (by rw [abs_lt]; constructor <;> linarith [hθ.2]) b ⟨hbX, hbY⟩
          ⟨(1 - c) * τ θ, c, mul_nonneg (by linarith) (hτ0 θ), hc0, ?_, ?_, ?_⟩
        · nlinarith [hτ0 θ, hτ1 θ]
        · rw [h1, hξdef, e3, e5, e7]
          ring
        · rw [h2, hηdef, e4, e6, e8]
          ring
  · -- the merged strand moves to `k`: in the window
    rintro θ hθ b hbX hbY ⟨u, v, hu, hv, huv, h1, h2⟩
    have hθE : θ ∈ Icc (θB + ε) θC := ⟨hθ.1, by linarith [hθ.2]⟩
    obtain ⟨e1, e2⟩ := hξE θ hθE
    obtain ⟨e3, e4⟩ := hER θ ⟨by linarith [hθ.1], hθE.2⟩
    obtain ⟨e5, e6⟩ := h.after_B θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    refine hT₂ θ (by rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]) b ⟨hbX, hbY⟩
      ⟨1 - (u + v), u + v, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [h1, e1, e5, e3]
      ring
    · rw [h2, e2, e6, e4]
      ring

/-- **The stabilisation of a finger whose tooth strand stays inside the slice of the
tetrahedron, for labelled strands.** If, shortly after the angle of `B`, the point `Y` lies in
the non-degenerate triangle spanned by the axis point, the point `X` and the base point, and
the strands `X` and `Y` carry the same label, the holonomies of the two loops, with the labels
`L` and `L ∘ e` on their strands, differ by one stabilisation as labelled braids. -/
theorem lStabEquiv_of_inside (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {δ : ℝ}
    (hδ : 0 < δ)
    (hdet : ∀ θ, θB < θ → θ ≤ θB + δ → θ ≤ θC →
      r X θ * (ζ θ - q) - (z X θ - q) * ρ θ ≠ 0)
    (hin : ∀ θ, θB < θ → θ ≤ θB + δ → θ ≤ θC → ∃ u v, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧
      r Y θ = u * r X θ + v * ρ θ ∧ z Y θ - q = u * (z X θ - q) + v * (ζ θ - q))
    {g : BraidGroup (m + 2)} {g' : BraidGroup (m + 1)}
    (hg : Holonomy r z 0 (2 * Real.pi) g) (hg' : Holonomy r' z' 0 (2 * Real.pi) g')
    {ι : Type*} (L : Fin (m + 2) → ι) (hL : L X = L Y) :
    LStabEquiv (lbraid r z 0 g L) (lbraid r' z' 0 g' (L ∘ e)) :=
  h.lStabEquiv_of_after hδ (h.after_of_inside hdet hin) hg hg' L hL

/-- **The stabilisation of a finger whose tooth and move triangle are coplanar, for labelled
strands.** If, shortly after the angle of `B`, the base point lies between the axis point and
the point `X`, and the strands `X` and `Y` carry the same label, the holonomies of the two
loops, with the labels `L` and `L ∘ e` on their strands, differ by one stabilisation as labelled
braids. -/
theorem lStabEquiv_of_collinear (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {δ : ℝ}
    (hδ : 0 < δ)
    (hcol : ∀ θ, θB ≤ θ → θ ≤ θB + δ → θ ≤ θC → ∃ c, 0 ≤ c ∧ c ≤ 1 ∧ ρ θ = c * r X θ ∧
      ζ θ - q = c * (z X θ - q))
    {g : BraidGroup (m + 2)} {g' : BraidGroup (m + 1)}
    (hg : Holonomy r z 0 (2 * Real.pi) g) (hg' : Holonomy r' z' 0 (2 * Real.pi) g')
    {ι : Type*} (L : Fin (m + 2) → ι) (hL : L X = L Y) :
    LStabEquiv (lbraid r z 0 g L) (lbraid r' z' 0 g' (L ∘ e)) := by
  obtain ⟨δ', hδ', -, hafter⟩ := h.exists_after_of_collinear hδ
    (hg.ne_or_ne ⟨(h.pos_A.trans h.lt_AB).le, (h.lt_BC.trans h.lt_C).le⟩ h.ne_finger) hcol
  exact h.lStabEquiv_of_after hδ' hafter hg hg' L hL

end FingerSlices

end Braid
