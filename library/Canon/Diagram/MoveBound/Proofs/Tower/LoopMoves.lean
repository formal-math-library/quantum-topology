/-
Triangle moves of closed polygons with any numbers of vertices, seen through a piecewise linear
map.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LoopStates

/-!
# Triangle moves under a piecewise linear map

A move across an empty triangle on which the map is affine has count one: it is a single slide in
the image, between polygons that have the middle of the edge as a vertex.

## Main definitions

* `LowDimensionalTopology.Tower.IsFreeTriangle`: the moves that are allowed.

## Main results

* `LowDimensionalTopology.Tower.moves_insert_of_triangle`: the move has count one.
-/

open Set Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k M : ℕ} {E : Type*}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {h : E ≃ₜ E} {s : Finset (E →ᵃ[ℝ] ℝ)} {K n n' : ℕ}

section Insert

variable (P : Loops k E) (i₀ : Fin k) (p : ℕ)

/-- The conditions under which the move across the triangle on the vertices `p`, `p + 1` of the
component `i₀` and the point `z` is allowed. -/
structure IsFreeTriangle (z : E) : Prop where
  /-- The edge is not the last one. -/
  lt_len : p + 1 < P.len i₀
  /-- The triangle is not degenerate. -/
  independent : AffineIndependent ℝ ![P.pt i₀ p, P.pt i₀ (p + 1), z]
  /-- The other polygons avoid the triangle except at the ends of the edge. -/
  others : ∀ i ≠ i₀, ∀ t, P.curve i t ∈ convexHull ℝ {P.pt i₀ p, P.pt i₀ (p + 1), z} →
    P.curve i t = P.pt i₀ p ∨ P.curve i t = P.pt i₀ (p + 1)
  /-- So does the rest of the polygon of the edge. -/
  rest : ∀ t ∈ Icc ((p : ℝ) + 1) (p + P.len i₀),
    P.curve i₀ t ∈ convexHull ℝ {P.pt i₀ p, P.pt i₀ (p + 1), z} →
      P.curve i₀ t = P.pt i₀ p ∨ P.curve i₀ t = P.pt i₀ (p + 1)

private theorem mem_triangle {x y z : E} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a + b + c = 1) :
    a • x + b • y + c • z ∈ convexHull ℝ ({x, y, z} : Set E) := by
  have := (convex_convexHull ℝ ({x, y, z} : Set E)).sum_mem (t := Finset.univ) (w := ![a, b, c])
    (z := ![x, y, z]) (fun i _ => by fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, habc])
    (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
  simpa [Fin.sum_univ_three] using this

/-- While the new vertex runs from the middle of the edge to the apex, simplicity does not
change. -/
theorem IsFreeTriangle.isSimple_insert {P : Loops k E} {i₀ : Fin k} {p : ℕ} {z : E}
    (hT : IsFreeTriangle P i₀ p z) {σ τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hs : (P.insert i₀ p ((1 - σ) • midpoint ℝ (P.pt i₀ p) (P.pt i₀ (p + 1)) + σ • z)).IsSimple) :
    (P.insert i₀ p
      ((1 - τ) • midpoint ℝ (P.pt i₀ p) (P.pt i₀ (p + 1)) + τ • z)).IsSimple := by
  set x := P.pt i₀ p with hx
  set y := P.pt i₀ (p + 1) with hy
  set Q := P.insert i₀ p ((1 - σ) • midpoint ℝ x y + σ • z) with hQ
  set q := (1 - τ) • midpoint ℝ x y + τ • z with hq
  set R := P.insert i₀ p q with hR
  have hn : R.len i₀ = P.len i₀ + 1 := P.len_insert_self i₀ p q
  -- every parameter is in the window or in the rest
  have hcases : ∀ t : ℝ, ∃ w : ℤ, t - w * R.len i₀ ∈ Ioo (p : ℝ) (p + 2) ∨
      t - w * R.len i₀ - 1 ∈ Icc ((p : ℝ) + 1) (p + P.len i₀) := by
    intro t
    have hN : (0 : ℝ) < R.len i₀ := Nat.cast_pos.2 (R.len_pos i₀)
    have h1 := (le_div_iff₀ hN).1 (Int.floor_le ((t - p) / R.len i₀))
    have h2 := (div_lt_iff₀ hN).1 (Int.lt_floor_add_one ((t - p) / R.len i₀))
    have hN' : (R.len i₀ : ℝ) = P.len i₀ + 1 := by rw [hn]; push_cast; ring
    rcases lt_or_ge (t - ⌊(t - p) / R.len i₀⌋ * R.len i₀) ((p : ℝ) + 2) with hlt | hge
    · rcases eq_or_lt_of_le (show (p : ℝ) ≤ t - ⌊(t - p) / R.len i₀⌋ * R.len i₀ by linarith)
        with heq | hgt
      · have h3 : (2 : ℝ) ≤ P.len i₀ := by
          exact_mod_cast (by have := hT.lt_len; omega : 2 ≤ P.len i₀)
        refine ⟨⌊(t - p) / R.len i₀⌋ - 1, .inr ?_⟩
        push_cast
        exact ⟨by linarith, by linarith⟩
      · exact ⟨_, .inl ⟨hgt, hlt⟩⟩
    · exact ⟨_, .inr ⟨by linarith, by linarith⟩⟩
  -- the rest is common to all positions
  let Rest : Fin k → ℝ → Prop := fun i t => i = i₀ → ∃ w : ℤ,
    t - w * R.len i₀ - 1 ∈ Icc ((p : ℝ) + 1) (p + P.len i₀) ∨
    t - w * R.len i₀ ∈ ({(p : ℝ)} : Set ℝ)
  have hcommon : ∀ i t, Rest i t → Q.curve i t = R.curve i t := by
    intro i t ht
    rcases ne_or_eq i i₀ with hi | rfl
    · rw [P.curve_insert_of_ne i₀ p _ hi, P.curve_insert_of_ne i₀ p _ hi]
    obtain ⟨w, hw⟩ := ht rfl
    rw [← Q.curve_add_mul i t (-w), ← R.curve_add_mul i t (-w)]
    rw [show Q.len i = R.len i from rfl]
    rcases hw with hw | hw
    · have hQ' := P.curve_insert_shift i p ((1 - σ) • midpoint ℝ x y + σ • z) hw
      have hR' := P.curve_insert_shift i p q hw
      rw [show t + ((-w : ℤ) : ℝ) * R.len i = t - w * R.len i - 1 + 1 by push_cast; ring]
      exact hQ'.trans hR'.symm
    · rw [show t + ((-w : ℤ) : ℝ) * R.len i = (p : ℝ) + 0 by
        push_cast; rw [Set.mem_singleton_iff] at hw; linarith]
      rw [(P.curve_insert_window i p _ (t := 0) ⟨le_rfl, zero_le_one⟩).1,
        (P.curve_insert_window i p _ (t := 0) ⟨le_rfl, zero_le_one⟩).1]
      simp
  -- the weights of a point of the window
  have hwindow : ∀ u ∈ Icc (0 : ℝ) 2, ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      b - a = u - 1 ∧ R.curve i₀ (p + u) = a • x + b • y + c • z := by
    intro u hu
    have hq' : q = ((1 - τ) / 2) • x + ((1 - τ) / 2) • y + τ • z := by
      rw [hq, midpoint_eq_smul_add]; norm_num; module
    rcases le_total u 1 with hu1 | hu1
    · refine ⟨1 - u + u * ((1 - τ) / 2), u * ((1 - τ) / 2), u * τ, ?_, ?_, ?_, by ring, by ring,
        ?_⟩
      · nlinarith [hu.1, hτ.2]
      · nlinarith [hu.1, hτ.2]
      · nlinarith [hu.1, hτ.1]
      · rw [(P.curve_insert_window i₀ p q ⟨hu.1, hu1⟩).1, ← hx, hq']
        module
    · refine ⟨(2 - u) * ((1 - τ) / 2), u - 1 + (2 - u) * ((1 - τ) / 2), (2 - u) * τ, ?_, ?_, ?_,
        by ring, by ring, ?_⟩
      · nlinarith [hu.2, hτ.2]
      · nlinarith [hu.2, hτ.2]
      · nlinarith [hu.2, hτ.1]
      · have := (P.curve_insert_window i₀ p q (t := u - 1) ⟨by linarith, by linarith [hu.2]⟩).2
        rw [show (p : ℝ) + u = p + 1 + (u - 1) by ring, this, ← hy, hq']
        module
  have hindep : ∀ a b c a' b' c' : ℝ, a + b + c = a' + b' + c' →
      a • x + b • y + c • z = a' • x + b' • y + c' • z → a = a' ∧ b = b' := by
    intro a b c a' b' c' hsum he
    have hw := affineIndependent_iff.1 hT.independent Finset.univ ![a - a', b - b', c - c']
      (by simp [Fin.sum_univ_three]; linarith)
      (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        linear_combination (norm := module) he)
    have h0 := hw 0 (Finset.mem_univ _)
    have h1 := hw 1 (Finset.mem_univ _)
    simp at h0 h1
    exact ⟨by linarith, by linarith⟩
  -- a point of the open window is on no point of the rest
  have hmixed : ∀ i t, Rest i t → ∀ u ∈ Ioo (0 : ℝ) 2, R.curve i₀ (p + u) ≠ R.curve i t := by
    intro i t ht u hu he
    obtain ⟨a, b, c, ha, hb, hc, habc, hba, hpt⟩ := hwindow u (Ioo_subset_Icc_self hu)
    have hmem : R.curve i t ∈ convexHull ℝ ({x, y, z} : Set E) :=
      he ▸ hpt ▸ mem_triangle ha hb hc habc
    have hend : R.curve i t = x ∨ R.curve i t = y := by
      rcases ne_or_eq i i₀ with hi | rfl
      · rw [P.curve_insert_of_ne i₀ p _ hi] at hmem ⊢
        exact hT.others i hi t hmem
      obtain ⟨w, hw⟩ := ht rfl
      rw [← R.curve_add_mul i t (-w)] at hmem ⊢
      rcases hw with hw | hw
      · rw [show t + ((-w : ℤ) : ℝ) * R.len i = t - w * R.len i - 1 + 1 by push_cast; ring,
          P.curve_insert_shift i p q hw] at hmem ⊢
        exact hT.rest _ hw hmem
      · rw [show t + ((-w : ℤ) : ℝ) * R.len i = (p : ℝ) + 0 by
          push_cast; rw [Set.mem_singleton_iff] at hw; linarith,
          (P.curve_insert_window i p _ (t := 0) ⟨le_rfl, zero_le_one⟩).1]
        simp [x]
    rw [← he, hpt] at hend
    rcases hend with hend | hend
    · have := hindep a b c 1 0 0 (by linarith) (hend.trans (by module))
      linarith [hu.1]
    · have := hindep a b c 0 1 0 (by linarith) (hend.trans (by module))
      linarith [hu.2]
  have hsplit : ∀ i t, Rest i t ∨ i = i₀ ∧ ∃ w : ℤ, t - w * R.len i₀ - p ∈ Ioo (0 : ℝ) 2 := by
    intro i t
    rcases ne_or_eq i i₀ with hi | rfl
    · exact .inl fun h => absurd h hi
    obtain ⟨w, hw | hw⟩ := hcases t
    · exact .inr ⟨rfl, w, by linarith [hw.1], by linarith [hw.2]⟩
    · exact .inl fun _ => ⟨w, .inl hw⟩
  have hshift : ∀ t : ℝ, ∀ w : ℤ, R.curve i₀ t = R.curve i₀ (p + (t - w * R.len i₀ - p)) := by
    intro t w
    rw [← R.curve_add_mul i₀ t (-w)]
    congr 1
    push_cast
    ring
  intro i j t t' he
  rcases hsplit i t with ht | ⟨rfl, w, hw⟩ <;> rcases hsplit j t' with ht' | ⟨rfl, w', hw'⟩
  · rw [← hcommon i t ht, ← hcommon j t' ht'] at he
    exact hs i j t t' he
  · exact absurd ((hshift t' w').symm.trans he.symm) (hmixed i t ht _ hw')
  · exact absurd ((hshift t w).symm.trans he) (hmixed j t' ht' _ hw)
  · obtain ⟨a, b, c, -, -, -, habc, hba, hpt⟩ := hwindow _ (Ioo_subset_Icc_self hw)
    obtain ⟨a', b', c', -, -, -, habc', hba', hpt'⟩ := hwindow _ (Ioo_subset_Icc_self hw')
    rw [hshift t w, hshift t' w', hpt, hpt'] at he
    obtain ⟨rfl, rfl⟩ := hindep a b c a' b' c' (by linarith) he
    refine ⟨rfl, w' - w, ?_⟩
    show t' = t + _ * (R.len _ : ℝ)
    push_cast
    linarith

/-- **A move across a triangle on which the map is affine.** -/
theorem moves_insert_of_triangle [NeZero M] (hM2 : 2 ≤ M) {G : ℕ} (hg : CanGlue M G k E)
    (hh : IsAffineOnRegions h s) {P : Loops k E} {i₀ : Fin k} {p : ℕ} {z : E}
    (hT : IsFreeTriangle P i₀ p z)
    (hsign : ∀ g ∈ s,
      (∀ q ∈ convexHull ℝ ({P.pt i₀ p, P.pt i₀ (p + 1), z} : Set E), 0 ≤ g q) ∨
        ∀ q ∈ convexHull ℝ ({P.pt i₀ p, P.pt i₀ (p + 1), z} : Set E), g q ≤ 0) :
    Moves h s M (2 * G + 1) 1 P (P.insert i₀ p z) := by
  set x := P.pt i₀ p with hx
  set y := P.pt i₀ (p + 1) with hy
  set n := P.len i₀ with hn
  let q : ℝ → E := fun τ => (1 - τ) • midpoint ℝ x y + τ • z
  let R : ℝ → Loops k E := fun τ => P.insert i₀ p (q τ)
  have hq1 : q 1 = z := by simp [q]
  have hq0 : q 0 = midpoint ℝ x y := by simp [q]
  have hxy : x ≠ y := fun he => by
    have := hT.independent.injective (a₁ := 0) (a₂ := 1) (by simpa [← hx, ← hy] using he)
    simp at this
  have hrep : P.IsReparam (R 0) := by
    refine P.isReparam_insert i₀ p hT.lt_len ?_
    rw [hq0, ← hx, ← hy, midpoint_eq_smul_add]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hback := Follows.reverse (g := id) (fun _ => rfl) P.per_pos hrep
  have hsimp : ∀ τ ∈ Icc (0 : ℝ) 1, P.IsSimple → (R τ).IsSimple := fun τ hτ hP =>
    hT.isSimple_insert (σ := 0) hτ (hrep.simpleFamily Function.injective_id hP)
  refine ⟨⟨fun hP => hq1 ▸ hsimp 1 ⟨zero_le_one, le_rfl⟩ hP, fun hP => ?_⟩, fun i => ?_,
    fun hP hM u u' hu hu' => ?_⟩
  · refine hback.simpleFamily Function.injective_id (hT.isSimple_insert (σ := 1)
      ⟨le_rfl, zero_le_one⟩ ?_)
    show (P.insert i₀ p (q 1)).IsSimple
    rwa [hq1]
  · rcases ne_or_eq i i₀ with hi | rfl
    · simp [Loops.insert, hi]
    · rw [P.len_insert_self]; omega
  -- the slide in the image
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, q τ ∈ convexHull ℝ ({x, y, z} : Set E) := fun τ hτ => by
    have hxy' : midpoint ℝ x y ∈ convexHull ℝ ({x, y, z} : Set E) :=
      (convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
    exact convex_convexHull ℝ _ hxy' (subset_convexHull ℝ _ (by simp)) (by linarith [hτ.2]) hτ.1
      (by ring)
  have htri : ∀ a ∈ convexHull ℝ ({x, y, z} : Set E), ∀ b ∈ convexHull ℝ ({x, y, z} : Set E),
      ∀ t ∈ Icc (0 : ℝ) 1, h (a + t • (b - a)) = h a + t • (h b - h a) := fun a ha b hb =>
    hh a b fun g hg => (hsign g hg).imp (fun k => ⟨k a ha, k b hb⟩) fun k => ⟨k a ha, k b hb⟩
  have hp2 : (p : ℝ) + 1 / 2 ∈ Ico (0 : ℝ) n := by
    have : ((p + 1 : ℕ) : ℝ) < n := by exact_mod_cast hT.lt_len
    push_cast at this
    exact ⟨by positivity, by linarith⟩
  obtain ⟨T, hTm, hTp, hTX, hTint, hTedge, hTaff⟩ := P.exists_breaks (M := M) hh
    (fun i => if i = i₀ then {(p : ℝ) + 1 / 2} else ∅)
    (fun i => by
      rcases ne_or_eq i i₀ with hi | rfl
      · simp [hi]
      · simpa using hp2) fun i => by
      have := hM i
      have : P.len i * (s.card + 1) ≤
          (P.len i + (P.insert i₀ p z).len i + 1) * (s.card + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      split_ifs <;> simp <;> omega
  obtain ⟨J, hJ⟩ := hTX i₀ ((p : ℝ) + 1 / 2) (by simp)
  obtain ⟨J₀, hJ₀⟩ := hTint i₀ p
  obtain ⟨J₁, hJ₁⟩ := hTint i₀ (p + 1)
  push_cast at hJ₀ hJ₁
  have hedge : ∀ g ∈ s, 0 ≤ g x * g y := fun g hg => by
    rcases hsign g hg with k | k
    · exact mul_nonneg (k _ (subset_convexHull ℝ _ (by simp)))
        (k _ (subset_convexHull ℝ _ (by simp)))
    · exact mul_nonneg_of_nonpos_of_nonpos (k _ (subset_convexHull ℝ _ (by simp)))
        (k _ (subset_convexHull ℝ _ (by simp)))
  have honly : ∀ j, (p : ℝ) < T i₀ j → T i₀ j < p + 1 → j = J := fun j h1 h2 => by
    have := hTedge i₀ p hT.lt_len hedge j h1 h2
    simp at this
    exact (hTm i₀).injective (this.trans (by rw [hJ]; norm_num))
  have hJl : T i₀ (J - 1) = p := by
    have h1 : J₀ < J := (hTm i₀).lt_iff_lt.1 (by rw [hJ₀, hJ]; linarith)
    rcases (show J₀ = J - 1 ∨ J₀ < J - 1 by omega) with he | hlt
    · rw [← he, hJ₀]
    · have := honly (J - 1) (by rw [← hJ₀]; exact hTm i₀ hlt)
        (lt_trans (hTm i₀ (sub_one_lt J)) (by rw [hJ]; linarith))
      omega
  have hJr : T i₀ (J + 1) = (p : ℝ) + 1 := by
    have h1 : J < J₁ := (hTm i₀).lt_iff_lt.1 (by rw [hJ₁, hJ]; linarith)
    rcases (show J₁ = J + 1 ∨ J + 1 < J₁ by omega) with he | hlt
    · rw [← he, hJ₁]
    · have := honly (J + 1) (lt_trans (by rw [hJ]; linarith) (hTm i₀ (lt_add_one J)))
        (by rw [← hJ₁]; exact hTm i₀ hlt)
      omega
  -- parameters for the inserted vertex
  let res : ℤ → ℤ := fun j => (j - J) % (M : ℤ)
  let quo : ℤ → ℤ := fun j => (j - J) / (M : ℤ)
  have hM0 : (0 : ℤ) < M := by omega
  let T' : Fin k → ℤ → ℝ := fun i j => if i = i₀ then
      (if res j = 0 then (p : ℝ) + 1 else T i (J + res j) + 1) + quo j * (n + 1 : ℕ)
    else T i j
  have hres : ∀ j, 0 ≤ res j ∧ res j < M := fun j =>
    ⟨Int.emod_nonneg _ hM0.ne', Int.emod_lt_of_pos _ hM0⟩
  have hdec : ∀ j, j = J + res j + quo j * M := fun j => by
    have := Int.emod_add_mul_ediv (j - J) (M : ℤ)
    simp only [res, quo]
    linarith
  have hsucc : ∀ j, res j + 1 < M ∧ res (j + 1) = res j + 1 ∧ quo (j + 1) = quo j ∨
      res j + 1 = M ∧ res (j + 1) = 0 ∧ quo (j + 1) = quo j + 1 := fun j => by
    have := hres j
    have hd := hdec j
    simp only [res, quo] at *
    rw [show j + 1 - J = (j - J) % (M : ℤ) + 1 + (M : ℤ) * ((j - J) / (M : ℤ)) by linarith]
    rw [Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hM0.ne']
    rcases lt_or_eq_of_le (show (j - J) % (M : ℤ) + 1 ≤ M by omega) with hlt | heq
    · exact .inl ⟨hlt, Int.emod_eq_of_lt (by omega) hlt,
        by rw [Int.ediv_eq_zero_of_lt (by omega) hlt, zero_add]⟩
    · refine .inr ⟨heq, ?_, ?_⟩ <;> rw [heq]
      · exact Int.emod_self
      · rw [Int.ediv_self hM0.ne']; ring
  have hrange : ∀ r : ℤ, 1 ≤ r → r < M → T i₀ (J + r) ∈ Icc ((p : ℝ) + 1) (p + n) := by
    intro r h1 h2
    refine ⟨hJr ▸ (hTm i₀).monotone (by omega), ?_⟩
    have := hTp i₀ (J - 1)
    rw [hJl] at this
    exact this ▸ (hTm i₀).monotone (by omega)
  -- the polygons
  let w : ℝ → Fin k × ZMod M → E := fun τ =>
    Function.update (fun a => h (P.curve a.1 (T a.1 a.2.val))) (i₀, (J : ZMod M)) (h (q τ))
  have hper : ∀ i (j b : ℤ), T i (j + b * M) = T i j + b * P.len i := by
    intro i j b
    induction b using Int.induction_on generalizing j with
    | zero => simp
    | succ b ih =>
      rw [show j + ((b : ℤ) + 1) * M = j + b * M + M by ring, hTp, ih]; push_cast; ring
    | pred b ih =>
      have := hTp i (j + (-(b : ℤ) - 1) * M)
      rw [show j + (-(b : ℤ) - 1) * M + M = j + -(b : ℤ) * M by ring, ih] at this
      push_cast at this ⊢
      linarith
  have hval : ∀ i (j : ℤ), h (P.curve i (T i ((j : ZMod M).val : ℤ))) = h (P.curve i (T i j)) := by
    intro i j
    rw [ZMod.val_intCast]
    conv_rhs => rw [← Int.emod_add_mul_ediv j M, mul_comm, hper, P.curve_add_mul]
  have hzJ : ∀ j : ℤ, (j : ZMod M) = J ↔ res j = 0 := fun j => by
    rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub, ← Int.dvd_iff_emod_eq_zero.symm]
  have himage : ∀ τ ∈ Icc (0 : ℝ) 1, (R τ).IsImageUnder h (w τ) := by
    intro τ hτ
    have hwin := fun t ht => P.curve_insert_window i₀ p (q τ) (t := t) ht
    have hcR : ∀ (r : ℤ), 1 ≤ r → r < M →
        (R τ).curve i₀ (T i₀ (J + r) + 1) = P.curve i₀ (T i₀ (J + r)) := fun r h1 h2 =>
      P.curve_insert_shift i₀ p (q τ) (hrange r h1 h2)
    refine (R τ).isImageUnder_of_breaks h T' (fun i => ?_) (fun i j => ?_) (fun i j t ht => ?_)
      (w τ) fun i j => ?_
    · rcases ne_or_eq i i₀ with hi | rfl
      · simpa [T', hi] using hTm i
      refine strictMono_int_of_lt_succ fun j => ?_
      simp only [T', if_true]
      rcases hsucc j with ⟨hlt, hr, hq'⟩ | ⟨heq, hr, hq'⟩ <;> rw [hr, hq']
      · rw [if_neg (show res j + 1 ≠ 0 by have := hres j; omega)]
        split_ifs with h0
        · have := (hrange (res j + 1) (by omega) hlt).1
          linarith
        · have := hTm i (show J + res j < J + (res j + 1) by omega)
          linarith
      · rw [if_neg (by omega), if_pos rfl]
        have := (hrange (res j) (by omega) (hres j).2).2
        push_cast
        linarith
    · rcases ne_or_eq i i₀ with hi | rfl
      · simp [T', hi, hTp, R, Loops.insert]
      have hq' : quo (j + M) = quo j + 1 := by
        simp only [quo]
        rw [show j + (M : ℤ) - J = j - J + 1 * M by ring, Int.add_mul_ediv_right _ _ hM0.ne']
      have hr' : res (j + M) = res j := by simp [res, add_sub_right_comm]
      simp only [T', if_true, hq', hr', R, P.len_insert_self]
      push_cast
      ring
    · rcases ne_or_eq i i₀ with hi | rfl
      · simpa [T', hi, R, P.curve_insert_of_ne] using hTaff i j t ht
      have hlenR : (R τ).len i = n + 1 := P.len_insert_self i p (q τ)
      simp only [T', if_true]
      rcases hsucc j with ⟨hlt, hr, hq'⟩ | ⟨heq, hr, hq'⟩ <;> rw [hr, hq']
      · rw [if_neg (show res j + 1 ≠ 0 by have := hres j; omega)]
        by_cases h0 : res j = 0
        · rw [if_pos h0, h0]
          simp only [zero_add, hJr]
          rw [show ∀ a b c d : ℝ, a + c + d * (b + c - (a + c)) = a + d * (b - a) + c from
            fun a b c d => by ring, ← hlenR, (R τ).curve_add_mul, (R τ).curve_add_mul,
            (R τ).curve_add_mul, show (p : ℝ) + 1 + t * ((p : ℝ) + 1 + 1 - (p + 1)) = p + 1 + t by
              ring]
          rw [(hwin t ht).2, (hwin 1 ⟨zero_le_one, le_rfl⟩).2,
            show (p : ℝ) + 1 = p + 1 + 0 by ring, (hwin 0 ⟨le_rfl, zero_le_one⟩).2]
          simp only [zero_smul, add_zero, one_smul, add_sub_cancel]
          exact htri _ (hmem τ hτ) _ (subset_convexHull ℝ _ (by simp [y])) t ht
        · rw [if_neg h0]
          rw [show ∀ a b c d : ℝ, a + c + d * (b + c - (a + c)) = a + d * (b - a) + c from
            fun a b c d => by ring, ← hlenR, (R τ).curve_add_mul, (R τ).curve_add_mul,
            (R τ).curve_add_mul]
          have h1 := hrange (res j) (by have := hres j; omega) (hres j).2
          have h2 := hrange (res j + 1) (by have := hres j; omega) hlt
          rw [show ∀ a b d : ℝ, a + 1 + d * (b + 1 - (a + 1)) = a + d * (b - a) + 1 from
            fun a b d => by ring, P.curve_insert_shift i p (q τ) h1,
            P.curve_insert_shift i p (q τ) h2, P.curve_insert_shift i p (q τ)
              ⟨by nlinarith [h1.1, h2.1, ht.1, ht.2], by nlinarith [h1.2, h2.2, ht.1, ht.2]⟩,
            ← add_assoc J (res j) 1]
          exact hTaff i (J + res j) t ht
      · rw [if_neg (show res j ≠ 0 by omega), if_pos rfl]
        have hend : T i (J + res j) = p + n := by
          rw [show J + res j = J - 1 + M by omega, hTp, hJl]
        rw [hend, show ∀ c e d : ℝ, (p : ℝ) + n + 1 + c + d * ((p : ℝ) + 1 + e - (p + n + 1 + c)) =
          p + n + 1 + c + d * (e - c - n) from fun c e d => by ring]
        push_cast
        rw [show (p : ℝ) + n + 1 + (quo j : ℝ) * (n + 1) + t * ((↑(quo j) + 1) * ((n : ℝ) + 1) -
            (quo j : ℝ) * (n + 1) - n) = p + t + ((quo j + 1 : ℤ) : ℝ) * (R τ).len i by
          rw [hlenR]; push_cast; ring,
          show (p : ℝ) + n + 1 + (quo j : ℝ) * (n + 1) =
            p + 0 + ((quo j + 1 : ℤ) : ℝ) * (R τ).len i by rw [hlenR]; push_cast; ring,
          show (p : ℝ) + 1 + ((quo j : ℝ) + 1) * (n + 1) =
            p + 1 + ((quo j + 1 : ℤ) : ℝ) * (R τ).len i by rw [hlenR]; push_cast; ring,
          (R τ).curve_add_mul, (R τ).curve_add_mul, (R τ).curve_add_mul,
          (hwin t ht).1, (hwin 1 ⟨zero_le_one, le_rfl⟩).1, (hwin 0 ⟨le_rfl, zero_le_one⟩).1]
        simp only [zero_smul, add_zero, one_smul, add_sub_cancel]
        exact htri _ (subset_convexHull ℝ _ (by simp [x])) _ (hmem τ hτ) t ht
    · rcases ne_or_eq i i₀ with hi | rfl
      · simp only [w, T', if_neg hi, R, P.curve_insert_of_ne i₀ p _ hi]
        rw [Function.update_of_ne (by simp [hi]), hval]
      simp only [T', if_true]
      rw [show (n + 1 : ℕ) = (R τ).len i from (P.len_insert_self i p _).symm, (R τ).curve_add_mul]
      by_cases h0 : res j = 0
      · rw [if_pos h0, show (i, (j : ZMod M)) = (i, (J : ZMod M)) by rw [(hzJ j).2 h0]]
        simp only [w, Function.update_self]
        rw [show (p : ℝ) + 1 = p + 1 + 0 by ring, (hwin 0 ⟨le_rfl, zero_le_one⟩).2]
        simp
      · rw [if_neg h0, hcR _ (by have := hres j; omega) (hres j).2]
        simp only [w]
        rw [Function.update_of_ne (by simp [hzJ, h0]), hval]
        conv_lhs => rw [hdec j, hper, P.curve_add_mul]
  have hslide : Slide (cyclicNext (Fin k) M) (w 0) (w 1) := by
    refine ⟨(i₀, (J : ZMod M)), h (q 1), by simp [w], fun τ hτ => ?_⟩
    have he : Function.update (w 0) (i₀, (J : ZMod M))
        ((1 - τ) • w 0 (i₀, (J : ZMod M)) + τ • h (q 1)) = w τ := by
      have h01 : q τ = q 0 + τ • (q 1 - q 0) := by simp [q]; module
      simp only [w, Function.update_self, Function.update_idem]
      rw [h01, htri _ (hmem 0 ⟨le_rfl, zero_le_one⟩) _ (hmem 1 ⟨zero_le_one, le_rfl⟩) τ hτ]
      congr 1
      module
    rw [he]
    exact (isEmbedded_iff_simpleFamily _).2
      ((himage τ hτ).simpleFamily h.injective (hsimp τ hτ hP))
  have hlen : ∀ i, P.len i * (s.card + 1) + 1 ≤ M ∧
      (P.insert i₀ p z).len i * (s.card + 1) + 1 ≤ M := fun i => by
    have := hM i
    have : (P.len i + (P.insert i₀ p z).len i + 1) * (s.card + 1) = P.len i * (s.card + 1) +
        (P.insert i₀ p z).len i * (s.card + 1) + (s.card + 1) := by ring
    omega
  have h0 := Loops.IsImageUnder.slidesWithin hM2 hg hh hP (fun i => (hlen i).1) hu
    (hrep.trans (himage 0 ⟨le_rfl, zero_le_one⟩))
  have h1 : SlidesWithin (cyclicNext (Fin k) M) G (w 1) u' :=
    Loops.IsImageUnder.slidesWithin hM2 hg hh (hsimp 1 ⟨zero_le_one, le_rfl⟩ hP)
      (fun i => by simp only [R, hq1]; exact (hlen i).2) (himage 1 ⟨zero_le_one, le_rfl⟩)
      (by simp only [R, hq1]; exact hu')
  exact ((h0.trans (SlidesWithin.single hslide)).trans h1).mono (by omega)

end Insert

end LowDimensionalTopology.Tower
