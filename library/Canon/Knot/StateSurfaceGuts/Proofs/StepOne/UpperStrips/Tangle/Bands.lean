/-
The certificate on the bands of the tangles of an admissible Montesinos diagram.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Tangle.Piece
import Canon.Lemmas.Diagram.Montesinos.Bands

/-!
# The tangles of an admissible Montesinos diagram

In a tangle of an admissible diagram with slope of absolute value below one all crossings are
added at the top and at the right if the slope is positive, at the top and at the left if it is
negative.  At the top of a positive tangle they are beside, at the right behind; at the left of a
negative one beside, at the top behind.  So every such tangle has a certificate.

Route: Futer–Kalfagianni–Purcell, chapter 8.

## Main results

* `SkeinStructure.Guts.UpperTangle.exists_isCertified_pos`: a positive tangle.
* `SkeinStructure.Guts.UpperTangle.exists_isCertified_neg`: a negative tangle without its last
  crossing.
-/

namespace SkeinStructure.Guts.UpperTangle

open Diagram Sum Montesinos

/-- The ends of a tangle of the sign `pos`, from the one at which the first node leaves. -/
def ends : Bool → Fin 4 → Fin 2 ⊕ Fin 2
  | true => ![endNW, endSW, endSE, endNE]
  | false => ![endSW, endSE, endNE, endNW]

/-- They are the four ends. -/
theorem ends_bijective (pos : Bool) : Function.Bijective (ends pos) := by
  cases pos <;> decide

/-- A crossing on top of a positive tangle is beside. -/
theorem exists_extension_vTwist_true (X : TangleB.PD 2 2) :
    Nonempty (Extension X (vTwist true X) (ends true 0) (ends true 3) 1 2 0 3) :=
  exists_extension X (by decide) (by decide) (by decide) (by decide)

/-- A crossing on the right of a positive tangle is behind. -/
theorem exists_extension_hTwist_true (X : TangleB.PD 2 2) :
    Nonempty (Extension X (hTwist true X) (ends true 3) (ends true 2) 0 1 3 2) :=
  exists_extension X (by decide) (by decide) (by decide) (by decide)

/-- A crossing on the left of a negative tangle is beside. -/
theorem exists_extension_leftTwist_false (X : TangleB.PD 2 2) :
    Nonempty (Extension X (leftTwist false X) (ends false 0) (ends false 3) 1 2 0 3) :=
  exists_extension X (by decide) (by decide) (by decide) (by decide)

/-- A crossing on top of a negative tangle is behind. -/
theorem exists_extension_vTwist_false (X : TangleB.PD 2 2) :
    Nonempty (Extension X (vTwist false X) (ends false 3) (ends false 2) 0 1 3 2) :=
  exists_extension X (by decide) (by decide) (by decide) (by decide)

/-- The first crossings. -/
theorem isCertified_twist_crossingless :
    IsCertified (vTwist true inftyTangle) (ends true) .parallel ∧
      IsCertified (hTwist true zeroTangle) (ends true) .parallel ∧
      IsCertified (leftTwist false zeroTangle) (ends false) .parallel ∧
      IsCertified (vTwist false inftyTangle) (ends false) .parallel :=
  ⟨isCertified_single rfl (ends_bijective _) (by decide),
    isCertified_single rfl (ends_bijective _) (by decide),
    isCertified_single rfl (ends_bijective _) (by decide),
    isCertified_single rfl (ends_bijective _) (by decide)⟩

/-- A tangle with some certificate. -/
def HasCertificate (pos : Bool) (X : TangleB.PD 2 2) : Prop :=
  ∃ s, IsCertified X (ends pos) s

/-- The crossings of the tangles of the sign `pos` keep a certificate. -/
theorem HasCertificate.twist {pos : Bool} {X : TangleB.PD 2 2} (h : HasCertificate pos X) :
    (pos = true → HasCertificate pos (vTwist pos X) ∧ HasCertificate pos (hTwist pos X)) ∧
      (pos = false → HasCertificate pos (vTwist pos X) ∧ HasCertificate pos (leftTwist pos X)) := by
  obtain ⟨s, hs⟩ := h
  constructor <;> rintro rfl
  · obtain ⟨⟨Y⟩, ⟨Z⟩⟩ := And.intro (exists_extension_vTwist_true X) (exists_extension_hTwist_true X)
    exact ⟨⟨_, hs.beside (ends_bijective _) Y⟩, _, hs.behind (ends_bijective _) Z⟩
  · obtain ⟨⟨Y⟩, ⟨Z⟩⟩ :=
      And.intro (exists_extension_vTwist_false X) (exists_extension_leftTwist_false X)
    exact ⟨⟨_, hs.behind (ends_bijective _) Y⟩, _, hs.beside (ends_bijective _) Z⟩

/-- The twists of an admissible band, horizontal if `h` is true, and the crossingless tangle
inside the last one. -/
def bandTwist : Bool → Bool → TangleB.PD 2 2 → TangleB.PD 2 2
  | true, true => hTwist true
  | false, true => leftTwist false
  | pos, false => vTwist pos

/-- A band of placed crossings is a power of one twist. -/
theorem bandDrawing_cons {pos h : Bool} {b : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (hp : IsPlaced pos h (b :: l)) :
    bandDrawing pos h (b :: l) = (bandTwist pos h)^[b.1 + b.2] (bandDrawing pos (!h) l) ∧
      IsPlaced pos (!h) l := by
  obtain ⟨i, j⟩ := b
  cases h <;> cases pos <;> simp [IsPlaced] at hp <;> obtain ⟨rfl, hp⟩ := hp <;>
    simp [bandDrawing, bandTwist, hp]

/-- Placed bands have certificates. -/
theorem hasCertificate_bandDrawing (pos : Bool) : ∀ (l : List (ℕ × ℕ)) (h : Bool), l ≠ [] →
    (∀ b ∈ l, 0 < b.1 + b.2) → IsPlaced pos h l → HasCertificate pos (bandDrawing pos h l)
  | [], _, hl, _, _ => absurd rfl hl
  | b :: l, h, _, hb, hp => by
    obtain ⟨he, hp'⟩ := bandDrawing_cons hp
    rw [he]
    obtain ⟨k, hk⟩ : ∃ k, b.1 + b.2 = k + 1 :=
      ⟨b.1 + b.2 - 1, by have := hb b (List.mem_cons_self ..); omega⟩
    rw [hk, Function.iterate_succ_apply]
    have hstep : ∀ X, HasCertificate pos X → HasCertificate pos (bandTwist pos h X) := by
      intro X hX
      cases pos <;> cases h
      exacts [(hX.twist.2 rfl).1, (hX.twist.2 rfl).2, (hX.twist.1 rfl).1, (hX.twist.1 rfl).2]
    have hiter : ∀ n X, HasCertificate pos X → HasCertificate pos ((bandTwist pos h)^[n] X) := by
      intro n
      induction n with
      | zero => exact fun X hX => hX
      | succ n ih => exact fun X hX => ih _ (hstep X hX)
    refine hiter k _ ?_
    by_cases hl : l = []
    · subst hl
      obtain ⟨h₁, h₂, h₃, h₄⟩ := isCertified_twist_crossingless
      cases pos <;> cases h
      exacts [⟨_, h₄⟩, ⟨_, h₃⟩, ⟨_, h₁⟩, ⟨_, h₂⟩]
    · exact hstep _ (hasCertificate_bandDrawing pos l _ hl
        (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb')) hp')

/-- The outer vertical band of a tangle of slope of absolute value below one. -/
theorem exists_outer_band {q : ℚ} {l : List (ℕ × ℕ)} (h : IsConstantSignBands q l)
    (hq : q.den ≠ 1) (habs : |q| < 1) (hp : IsPlaced (decide (0 < q)) true l) :
    ∃ b l', bandDrawing (decide (0 < q)) true l = bandDrawing (decide (0 < q)) false (b :: l') ∧
      IsPlaced (decide (0 < q)) false (b :: l') ∧ (∀ c ∈ b :: l', 0 < c.1 + c.2) ∧
      (l' = [] → 2 ≤ b.1 + b.2) := by
  obtain ⟨b₀, l₁, rfl, hl₁, ht, h2, h0⟩ := shape_of_isConstantSignBands h hq
  obtain ⟨he, hp'⟩ := bandDrawing_cons hp
  rw [h0 habs] at he
  cases l₁ with
  | nil => exact absurd rfl hl₁
  | cons b l' => exact ⟨b, l', he, hp', ht, fun e => h2 b (e ▸ rfl)⟩

/-- **A positive tangle.** -/
theorem exists_isCertified_pos {q : ℚ} {l : List (ℕ × ℕ)} (h : IsConstantSignBands q l)
    (hq : q.den ≠ 1) (hpos : 0 < q) (habs : |q| < 1) (hp : IsPlaced (decide (0 < q)) true l) :
    ∃ s : Shape, IsCertified (bandDrawing (decide (0 < q)) true l) (ends true) s.beside := by
  obtain ⟨b, l', he, hp', hb, h2⟩ := exists_outer_band h hq habs hp
  rw [decide_eq_true hpos] at he hp' ⊢
  rw [he, (bandDrawing_cons hp').1]
  obtain ⟨k, hk⟩ : ∃ k, b.1 + b.2 = k + 1 :=
    ⟨b.1 + b.2 - 1, by have := hb b (List.mem_cons_self ..); omega⟩
  rw [hk, Function.iterate_succ_apply']
  suffices hin : HasCertificate true ((bandTwist true false)^[k] (bandDrawing true true l')) by
    obtain ⟨s, hs⟩ := hin
    obtain ⟨Y⟩ := exists_extension_vTwist_true _
    exact ⟨s, hs.beside (ends_bijective _) Y⟩
  by_cases hl : l' = []
  · subst hl
    obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := h2 rfl; omega⟩
    have := hasCertificate_bandDrawing true [(0, k + 1)] false (by simp)
      (fun c hc => by simp only [List.mem_singleton] at hc; simp [hc]) (by simp [IsPlaced])
    simpa [bandDrawing, bandTwist] using this
  · have hit : ∀ n X, HasCertificate true X → HasCertificate true ((bandTwist true false)^[n] X) :=
      fun n => by
        induction n with
        | zero => exact fun X hX => hX
        | succ n ih => exact fun X hX => ih _ (hX.twist.1 rfl).1
    exact hit k _ (hasCertificate_bandDrawing true l' true hl
      (fun c hc => hb c (List.mem_cons_of_mem _ hc)) (bandDrawing_cons hp').2)

/-- **A negative tangle** is a crossing on top of a certified one. -/
theorem exists_isCertified_neg {q : ℚ} {l : List (ℕ × ℕ)} (h : IsConstantSignBands q l)
    (hq : q.den ≠ 1) (hneg : ¬0 < q) (habs : |q| < 1) (hp : IsPlaced (decide (0 < q)) true l) :
    ∃ (X : TangleB.PD 2 2) (s : Shape), IsCertified X (ends false) s ∧
      bandDrawing (decide (0 < q)) true l = vTwist false X := by
  obtain ⟨b, l', he, hp', hb, h2⟩ := exists_outer_band h hq habs hp
  rw [decide_eq_false hneg] at he hp' ⊢
  obtain ⟨k, hk⟩ : ∃ k, b.1 + b.2 = k + 1 :=
    ⟨b.1 + b.2 - 1, by have := hb b (List.mem_cons_self ..); omega⟩
  suffices hin : HasCertificate false ((bandTwist false false)^[k] (bandDrawing false true l')) by
    obtain ⟨s, hs⟩ := hin
    refine ⟨_, s, hs, ?_⟩
    rw [he, (bandDrawing_cons hp').1, hk, Function.iterate_succ_apply']
    rfl
  by_cases hl : l' = []
  · subst hl
    obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := h2 rfl; omega⟩
    have := hasCertificate_bandDrawing false [(0, k + 1)] false (by simp)
      (fun c hc => by simp only [List.mem_singleton] at hc; simp [hc]) (by simp [IsPlaced])
    simpa [bandDrawing, bandTwist] using this
  · have hit : ∀ n X, HasCertificate false X →
        HasCertificate false ((bandTwist false false)^[n] X) := fun n => by
      induction n with
      | zero => exact fun X hX => hX
      | succ n ih => exact fun X hX => ih _ (hX.twist.2 rfl).1
    exact hit k _ (hasCertificate_bandDrawing false l' true hl
      (fun c hc => hb c (List.mem_cons_of_mem _ hc)) (bandDrawing_cons hp').2)

end SkeinStructure.Guts.UpperTangle
