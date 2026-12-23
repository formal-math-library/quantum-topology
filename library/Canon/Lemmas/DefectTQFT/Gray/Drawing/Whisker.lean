import Canon.Lemmas.DefectTQFT.Gray.Drawing.Sequence
import Canon.Lemmas.DefectTQFT.Gray.Grid.ProfileLeft

/-!
# Drawings of whiskered sequences

The drawing of a sequence with further surfaces after or before it is, up to a piecewise affine map
increasing along every line across the surfaces, the drawing of the sequence in one band and the
straight further surfaces in another. Splitting maps prescribed for the words fix these maps at
the times where steps meet.

## Main results

* `DefectTQFT.SurfaceWord.drawing_comp`: a concatenated word.
* `DefectTQFT.StepSequence.exists_whiskerRight_straightening` and
  `DefectTQFT.StepSequence.exists_whiskerLeft_straightening`.
-/

noncomputable section

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {lo hi c₁ w₁ c₂ w₂ θ : ℝ}

/-- A concatenated word is drawn as its two parts in two bands. -/
theorem SurfaceWord.drawing_comp (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hθ : c₂ + w₂ ≤ θ) (hθ' : θ ≤ c₁)
    (f : SurfaceWord A.data a b) (e : SurfaceWord A.data b c) {J : ℝ → ℝ}
    (hJ : IsSplit f.letters.length e.letters.length lo hi c₁ w₁ c₂ w₂ J) (x : ℝ) :
    (f.comp e).drawing x = if θ ≤ J x then f.drawing ((J x - c₁) / w₁)
      else e.drawing ((J x - c₂) / w₂) := by
  have h := stackMark_bands (s := A.source) (t := A.target) hJ.strictMono hw₁ hw₂ hθ hθ' a
    f.letters e.letters (h := fun i => spot (f.letters ++ e.letters).length i)
    (h₁ := fun i => spot f.letters.length i) (h₂ := fun i => spot e.letters.length i)
    (fun i hi => ?_) (fun i hi => spot_natCast_mem hi) (fun i hi => spot_natCast_mem hi) x
  · rw [IsChainFrom.bulkAfter_length f.isChain] at h
    exact h
  · simp only [bands, List.length_append]
    split_ifs with hi'
    · exact hJ.first i hi'
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi')
      rw [Nat.add_sub_cancel_left]
      exact hJ.second r (Nat.lt_of_add_lt_add_left hi)

variable {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G)

/-- A step with surfaces after it is that step in one band and these surfaces in another. -/
theorem Step.exists_whiskerRight_straightening (hlo : lo ≤ c₂) (hθ : c₂ + w₂ ≤ θ) (hθ' : θ ≤ c₁)
    (hhi : c₁ + w₁ ≤ hi) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {f g : SurfaceWord A.data a b}
    (s : Step G f g) (e : SurfaceWord A.data b c) {J J' : ℝ → ℝ}
    (hJ : IsSplit f.letters.length e.letters.length lo hi c₁ w₁ c₂ w₂ J)
    (hJ' : IsSplit g.letters.length e.letters.length lo hi c₁ w₁ c₂ w₂ J') :
    ∃ F : ℝ × ℝ → ℝ, IsPiecewiseAffine F ∧ (∀ t, StrictMono fun x => F (x, t)) ∧
      (∀ t, ∀ x ≤ 0, F (x, t) = x + lo) ∧ (∀ t x, 1 ≤ x → F (x, t) = x - 1 + hi) ∧
      (∀ t ≤ 0, ∀ x, F (x, t) = J x) ∧ (∀ t, 1 ≤ t → ∀ x, F (x, t) = J' x) ∧
      ∀ t x, (s.whiskerRight e).drawing glyph t x =
        if θ ≤ F (x, t) then s.drawing glyph t ((F (x, t) - c₁) / w₁)
        else e.drawing ((F (x, t) - c₂) / w₂) := by
  obtain ⟨hf, hg⟩ := s.length_letters
  rw [hf] at hJ
  rw [hg] at hJ'
  obtain ⟨F, F1, F2, F3, F4, F5, F6, F7, F8, F9⟩ :=
    exists_profile_straightening hlo (hθ.trans hθ') hhi hw₁ hw₂ hJ hJ'
  refine ⟨F, F1, F2, F3, F4, F5, F6, fun t x => ?_⟩
  simp only [Step.drawing, Step.whiskerRight, SurfaceWord.comp, List.length_append, slot_eq_spot]
  set K := s.left.letters.length
  set R := s.right.letters.length
  set n := e.letters.length
  have hpt : c₁ ≤ c₁ + w₁ * spot (K + 1 + R) K :=
    le_add_of_nonneg_right (mul_nonneg hw₁.le (spot_natCast_mem (by lia)).1.le)
  rw [show K + 1 + (R + n) = K + 1 + R + n by lia]
  by_cases hp : t = 1 / 2 ∧ x = spot (K + 1 + R + n) K
  · obtain ⟨rfl, rfl⟩ := hp
    have hy : (F (spot (K + 1 + R + n) K, 1 / 2) - c₁) / w₁ = spot (K + 1 + R) K := by
      rw [F9]; field_simp; ring
    rw [if_pos (show (1 / 2 : ℝ) = 1 / 2 ∧ spot (K + 1 + R + n) K = _ from ⟨rfl, rfl⟩),
      if_pos (show θ ≤ F (spot (K + 1 + R + n) K, 1 / 2) by rw [F9]; exact hθ'.trans hpt)]
    exact (if_pos ⟨rfl, hy⟩).symm
  rw [if_neg hp]
  have hq : θ ≤ F (x, t) →
      ¬(t = 1 / 2 ∧ (F (x, t) - c₁) / w₁ = spot (K + 1 + R) K) := by
    rintro - ⟨rfl, h⟩
    refine hp ⟨rfl, (F2 (1 / 2)).injective ?_⟩
    show F (x, 1 / 2) = F (_, 1 / 2)
    rw [F9, ← h]
    field_simp
    ring
  have hms := meetShare_mem t
  by_cases ht : t ≤ 1 / 2
  · simp only [if_pos ht]
    erw [converging_eq, converging_eq, stackMark_bands (F2 t) hw₁ hw₂ hθ hθ' a f.letters e.letters
      (h₁ := convergeSpot (meetShare t) K s.src.letters.length f.letters.length)
      (h₂ := fun r => spot n r) (fun i hi => ?_)
      (fun i hi => convergeSpot_mem hms (by lia) hi) (fun i hi => spot_natCast_mem hi),
      IsChainFrom.bulkAfter_length f.isChain]
    · split_ifs with h1 h2
      · exact absurd h2 (hq h1)
      · rfl
      · rfl
    · erw [List.length_append, hf]
      exact F7 t ht i (hi.trans_eq (congrArg (· + _) hf))
  · simp only [if_neg ht]
    erw [converging_eq, converging_eq, stackMark_bands (F2 t) hw₁ hw₂ hθ hθ' a g.letters e.letters
      (h₁ := convergeSpot (meetShare t) K s.tgt.letters.length g.letters.length)
      (h₂ := fun r => spot n r) (fun i hi => ?_)
      (fun i hi => convergeSpot_mem hms (by lia) hi) (fun i hi => spot_natCast_mem hi),
      IsChainFrom.bulkAfter_length g.isChain]
    · split_ifs with h1 h2
      · exact absurd h2 (hq h1)
      · rfl
      · rfl
    · erw [List.length_append, hg]
      exact F8 t (le_of_not_ge ht) i (hi.trans_eq (congrArg (· + _) hg))

/-- A step with surfaces before it is that step in one band and these surfaces in another. -/
theorem Step.exists_whiskerLeft_straightening (hlo : lo ≤ c₂) (hθ : c₂ + w₂ ≤ θ) (hθ' : θ ≤ c₁)
    (hhi : c₁ + w₁ ≤ hi) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {f g : SurfaceWord A.data b c}
    (e : SurfaceWord A.data a b) (s : Step G f g) {J J' : ℝ → ℝ}
    (hJ : IsSplit e.letters.length f.letters.length lo hi c₁ w₁ c₂ w₂ J)
    (hJ' : IsSplit e.letters.length g.letters.length lo hi c₁ w₁ c₂ w₂ J') :
    ∃ F : ℝ × ℝ → ℝ, IsPiecewiseAffine F ∧ (∀ t, StrictMono fun x => F (x, t)) ∧
      (∀ t, ∀ x ≤ 0, F (x, t) = x + lo) ∧ (∀ t x, 1 ≤ x → F (x, t) = x - 1 + hi) ∧
      (∀ t ≤ 0, ∀ x, F (x, t) = J x) ∧ (∀ t, 1 ≤ t → ∀ x, F (x, t) = J' x) ∧
      ∀ t x, (s.whiskerLeft e).drawing glyph t x =
        if θ ≤ F (x, t) then e.drawing ((F (x, t) - c₁) / w₁)
        else s.drawing glyph t ((F (x, t) - c₂) / w₂) := by
  obtain ⟨hf, hg⟩ := s.length_letters
  rw [hf] at hJ
  rw [hg] at hJ'
  obtain ⟨F, F1, F2, F3, F4, F5, F6, F7, F8, F9⟩ :=
    exists_profile_straightening_left hlo (hθ.trans hθ') hhi hw₁ hw₂ hJ hJ'
  refine ⟨F, F1, F2, F3, F4, F5, F6, fun t x => ?_⟩
  simp only [Step.drawing, Step.whiskerLeft, SurfaceWord.comp, List.length_append, slot_eq_spot]
  set K := s.left.letters.length
  set R := s.right.letters.length
  set n := e.letters.length
  have hpt : c₂ + w₂ * spot (K + 1 + R) K < c₂ + w₂ :=
    add_lt_add_right (mul_lt_of_lt_one_right hw₂ (spot_natCast_mem (by lia)).2) _
  rw [show n + K + 1 + R = n + (K + 1 + R) by lia]
  by_cases hp : t = 1 / 2 ∧ x = spot (n + (K + 1 + R)) (n + K : ℕ)
  · obtain ⟨rfl, rfl⟩ := hp
    have hy : (F (spot (n + (K + 1 + R)) (n + K : ℕ), 1 / 2) - c₂) / w₂ = spot (K + 1 + R) K := by
      rw [F9]; field_simp; ring
    rw [if_pos (show (1 / 2 : ℝ) = 1 / 2 ∧ spot (n + (K + 1 + R)) (n + K : ℕ) = _ from ⟨rfl, rfl⟩),
      if_neg (show ¬θ ≤ F (spot (n + (K + 1 + R)) (n + K : ℕ), 1 / 2) by
        rw [F9]; exact not_le.2 (hpt.trans_le hθ))]
    exact (if_pos ⟨rfl, hy⟩).symm
  rw [if_neg hp]
  have hq : ¬(t = 1 / 2 ∧ (F (x, t) - c₂) / w₂ = spot (K + 1 + R) K) := by
    rintro ⟨rfl, h⟩
    refine hp ⟨rfl, (F2 (1 / 2)).injective ?_⟩
    show F (x, 1 / 2) = F (_, 1 / 2)
    rw [F9, ← h]
    field_simp
    ring
  erw [if_neg hq]
  have hms := meetShare_mem t
  by_cases ht : t ≤ 1 / 2
  · simp only [if_pos ht]
    erw [converging_eq, converging_eq, stackMark_bands (F2 t) hw₁ hw₂ hθ hθ' a e.letters f.letters
      (h₁ := fun r => spot n r)
      (h₂ := convergeSpot (meetShare t) K s.src.letters.length f.letters.length)
      (fun i hi => ?_) (fun i hi => spot_natCast_mem hi)
      (fun i hi => convergeSpot_mem hms (by lia) hi), IsChainFrom.bulkAfter_length e.isChain]
    · rfl
    · erw [List.length_append, hf]
      exact F7 t ht i (hi.trans_eq (congrArg (_ + ·) hf))
  · simp only [if_neg ht]
    erw [converging_eq, converging_eq, stackMark_bands (F2 t) hw₁ hw₂ hθ hθ' a e.letters g.letters
      (h₁ := fun r => spot n r)
      (h₂ := convergeSpot (meetShare t) K s.tgt.letters.length g.letters.length)
      (fun i hi => ?_) (fun i hi => spot_natCast_mem hi)
      (fun i hi => convergeSpot_mem hms (by lia) hi), IsChainFrom.bulkAfter_length e.isChain]
    · rfl
    · erw [List.length_append, hg]
      exact F8 t (le_of_not_ge ht) i (hi.trans_eq (congrArg (_ + ·) hg))

namespace StepSequence

/-- Maps given on consecutive times fit together when they agree where they meet. -/
theorem exists_glue_times (lo hi : ℝ) {F F' : ℝ × ℝ → ℝ} {n : ℝ} {J J' K : ℝ → ℝ}
    (hn : 0 ≤ n) (h1 : IsPiecewiseAffine F) (h2 : ∀ t, StrictMono fun x => F (x, t))
    (h3 : ∀ t, ∀ x ≤ 0, F (x, t) = x + lo) (h4 : ∀ t x, 1 ≤ x → F (x, t) = x - 1 + hi)
    (h5 : ∀ t ≤ 0, ∀ x, F (x, t) = J x) (h6 : ∀ t, n ≤ t → ∀ x, F (x, t) = K x)
    (k1 : IsPiecewiseAffine F') (k2 : ∀ t, StrictMono fun x => F' (x, t))
    (k3 : ∀ t, ∀ x ≤ 0, F' (x, t) = x + lo) (k4 : ∀ t x, 1 ≤ x → F' (x, t) = x - 1 + hi)
    (k5 : ∀ t ≤ 0, ∀ x, F' (x, t) = K x) (k6 : ∀ t, 1 ≤ t → ∀ x, F' (x, t) = J' x) :
    ∃ H : ℝ × ℝ → ℝ, IsPiecewiseAffine H ∧ (∀ t, StrictMono fun x => H (x, t)) ∧
      (∀ t, ∀ x ≤ 0, H (x, t) = x + lo) ∧ (∀ t x, 1 ≤ x → H (x, t) = x - 1 + hi) ∧
      (∀ t ≤ 0, ∀ x, H (x, t) = J x) ∧ (∀ t, n + 1 ≤ t → ∀ x, H (x, t) = J' x) ∧
      ∀ t x, H (x, t) = if t ≤ n then F (x, t) else F' (x, t - n) := by
  refine ⟨fun z => if z.2 ≤ n then F z else F' (z.1, z.2 - n), ?_, fun t => ?_, fun t x hx => ?_,
    fun t x hx => ?_, fun t ht x => ?_, fun t ht x => ?_, fun t x => rfl⟩
  · refine IsPiecewiseAffine.if_le h1 (k1.comp (IsPiecewiseAffine.fst.prodMk
      (IsPiecewiseAffine.snd.sub (IsPiecewiseAffine.const n)))) continuous_snd continuous_const
      fun z hz => ?_
    obtain ⟨x, t⟩ := z
    simp only at hz
    subst hz
    rw [h6 t le_rfl, k5 _ (sub_self t).le]
  · by_cases ht : t ≤ n <;> simp only [ht, if_true, if_false]
    exacts [h2 t, k2 _]
  · simp only [h3 t x hx, k3 _ x hx, ite_self]
  · simp only [h4 t x hx, k4 _ x hx, ite_self]
  · simp only [show t ≤ n by linarith, if_true, h5 t ht]
  · simp only [show ¬t ≤ n by linarith, if_false, k6 _ (by linarith : 1 ≤ t - n)]

variable {J : ℕ → ℝ → ℝ}

/-- A sequence with surfaces after it is that sequence in one band and these surfaces in
another. -/
theorem exists_whiskerRight_straightening (hlo : lo ≤ c₂) (hθ : c₂ + w₂ ≤ θ) (hθ' : θ ≤ c₁)
    (hhi : c₁ + w₁ ≤ hi) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {f : SurfaceWord A.data a b}
    (e : SurfaceWord A.data b c)
    (hJ : ∀ n, IsSplit n e.letters.length lo hi c₁ w₁ c₂ w₂ (J n)) :
    ∀ {g : SurfaceWord A.data a b} (X : StepSequence G f g),
    ∃ F : ℝ × ℝ → ℝ, IsPiecewiseAffine F ∧ (∀ t, StrictMono fun x => F (x, t)) ∧
      (∀ t, ∀ x ≤ 0, F (x, t) = x + lo) ∧ (∀ t x, 1 ≤ x → F (x, t) = x - 1 + hi) ∧
      (∀ t ≤ 0, ∀ x, F (x, t) = J f.letters.length x) ∧
      (∀ t, (X.gens.length : ℝ) ≤ t → ∀ x, F (x, t) = J g.letters.length x) ∧
      (X.whiskerRight e).gens.length = X.gens.length ∧
      ∀ t x, (X.whiskerRight e).drawingAt glyph t x =
        if θ ≤ F (x, t) then X.drawingAt glyph t ((F (x, t) - c₁) / w₁)
        else e.drawing ((F (x, t) - c₂) / w₂)
  | _, .nil => ⟨fun z => J f.letters.length z.1, (hJ _).piecewiseAffine.comp IsPiecewiseAffine.fst,
      fun _ => (hJ _).strictMono, fun _ => (hJ _).of_le, fun _ => (hJ _).of_ge, fun _ _ _ => rfl,
      fun _ _ _ => rfl, rfl, fun _ x => SurfaceWord.drawing_comp hw₁ hw₂ hθ hθ' f e (hJ _) x⟩
  | _, .cons p s => by
    obtain ⟨F, h1, h2, h3, h4, h5, h6, hlen, hd⟩ :=
      exists_whiskerRight_straightening hlo hθ hθ' hhi hw₁ hw₂ e hJ p
    obtain ⟨F', k1, k2, k3, k4, k5, k6, kd⟩ :=
      s.exists_whiskerRight_straightening glyph hlo hθ hθ' hhi hw₁ hw₂ e (hJ _) (hJ _)
    obtain ⟨H, H1, H2, H3, H4, H5, H6, Hd⟩ :=
      exists_glue_times lo hi p.gens.length.cast_nonneg h1 h2 h3 h4 h5 h6 k1 k2 k3 k4 k5 k6
    refine ⟨H, H1, H2, H3, H4, H5, fun t ht x => H6 t (by simpa [gens] using ht) x,
      by simp [StepSequence.whiskerRight, gens, hlen], fun t x => ?_⟩
    simp only [StepSequence.whiskerRight, drawingAt, hlen, Hd]
    by_cases ht : t ≤ (p.gens.length : ℝ)
    · simp only [ht, if_true, hd]
    · simp only [ht, if_false, kd]

/-- A sequence with surfaces before it is that sequence in one band and these surfaces in
another. -/
theorem exists_whiskerLeft_straightening (hlo : lo ≤ c₂) (hθ : c₂ + w₂ ≤ θ) (hθ' : θ ≤ c₁)
    (hhi : c₁ + w₁ ≤ hi) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (e : SurfaceWord A.data a b)
    (hJ : ∀ n, IsSplit e.letters.length n lo hi c₁ w₁ c₂ w₂ (J n)) {f : SurfaceWord A.data b c} :
    ∀ {g : SurfaceWord A.data b c} (X : StepSequence G f g),
    ∃ F : ℝ × ℝ → ℝ, IsPiecewiseAffine F ∧ (∀ t, StrictMono fun x => F (x, t)) ∧
      (∀ t, ∀ x ≤ 0, F (x, t) = x + lo) ∧ (∀ t x, 1 ≤ x → F (x, t) = x - 1 + hi) ∧
      (∀ t ≤ 0, ∀ x, F (x, t) = J f.letters.length x) ∧
      (∀ t, (X.gens.length : ℝ) ≤ t → ∀ x, F (x, t) = J g.letters.length x) ∧
      (X.whiskerLeft e).gens.length = X.gens.length ∧
      ∀ t x, (X.whiskerLeft e).drawingAt glyph t x =
        if θ ≤ F (x, t) then e.drawing ((F (x, t) - c₁) / w₁)
        else X.drawingAt glyph t ((F (x, t) - c₂) / w₂)
  | _, .nil => ⟨fun z => J f.letters.length z.1, (hJ _).piecewiseAffine.comp IsPiecewiseAffine.fst,
      fun _ => (hJ _).strictMono, fun _ => (hJ _).of_le, fun _ => (hJ _).of_ge, fun _ _ _ => rfl,
      fun _ _ _ => rfl, rfl, fun _ x => SurfaceWord.drawing_comp hw₁ hw₂ hθ hθ' e f (hJ _) x⟩
  | _, .cons p s => by
    obtain ⟨F, h1, h2, h3, h4, h5, h6, hlen, hd⟩ :=
      exists_whiskerLeft_straightening hlo hθ hθ' hhi hw₁ hw₂ e hJ p
    obtain ⟨F', k1, k2, k3, k4, k5, k6, kd⟩ :=
      s.exists_whiskerLeft_straightening glyph hlo hθ hθ' hhi hw₁ hw₂ e (hJ _) (hJ _)
    obtain ⟨H, H1, H2, H3, H4, H5, H6, Hd⟩ :=
      exists_glue_times lo hi p.gens.length.cast_nonneg h1 h2 h3 h4 h5 h6 k1 k2 k3 k4 k5 k6
    refine ⟨H, H1, H2, H3, H4, H5, fun t ht x => H6 t (by simpa [gens] using ht) x,
      by simp [StepSequence.whiskerLeft, gens, hlen], fun t x => ?_⟩
    simp only [StepSequence.whiskerLeft, drawingAt, hlen, Hd]
    by_cases ht : t ≤ (p.gens.length : ℝ)
    · simp only [ht, if_true, hd]
    · simp only [ht, if_false, kd]

end StepSequence

end DefectTQFT

end
