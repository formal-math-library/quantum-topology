import Canon.Bridge.Proofs.Knot.BridgePlat.Turning
import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedProjection
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotWords
import Canon.Other.Proofs.Lemmas.Knot.Closure.CrossinglessKnot
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlicedValue

/-!
# The word of a knot in sliced position

Read from the bottom to the top, a knot in sliced position that is no unknot consists of a
minimum, crossings of two strands, a second minimum, crossings of four strands, a maximum,
crossings of two strands and a last maximum, and the sliced word of these is a word of the knot.

## Main results

* `Canon.BridgePlat.IsSlicedPosition.exists_word`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgePlat

open SlicedTangle

variable {K : Knot} {t : ℤ → ℝ} {c : ℝ}

/-- A cup between strands goes from their line to the line with its two ends. -/
theorem isPath_cupSlice (l m : List (TangleEnd Unit)) (a : TangleEnd Unit) :
    IsPath (Coupon := NoCoupon Unit) (l ++ m) [⟨l, .cup a, m⟩] (l ++ a :: a.flip :: m) := by
  simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

/-- A cap between strands goes from the line with its two ends to their line. -/
theorem isPath_capSlice (l m : List (TangleEnd Unit)) (a : TangleEnd Unit) :
    IsPath (Coupon := NoCoupon Unit) (l ++ a :: a.flip :: m) [⟨l, .cap a, m⟩] (l ++ m) := by
  simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

namespace IsSlicedPosition

variable (h : IsSlicedPosition K t c)
include h

/-- The shadow of a knot that is no unknot has a double point. -/
theorem exists_isCrossed (hu : ¬ K.1.IsUnknot) : ∃ s, IsCrossed K s := by
  by_contra hno
  refine hu (K.isUnknot_of_shadow_injective h.generic.immersed fun p q hp hq he => ?_)
  by_contra hne
  refine hno ⟨p.2, q.2, fun ⟨k, hk⟩ => hne ?_, ?_⟩
  · have h₁ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hp.2, hq.1]
    have h₂ : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith [hp.1, hq.2]
    have := Int.cast_lt.1 h₁
    have := Int.cast_lt.1 h₂
    obtain rfl : k = 0 := by omega
    exact Prod.ext ((eq_component p.1).trans (eq_component q.1).symm) (by simpa using hk)
  · rw [eq_component p.1, eq_component q.1] at he
    exact he.symm

/-- The heights of the four turning parameters are different. -/
theorem level_ne_of_sub {i j : ℤ} (hij : ¬ (4 : ℤ) ∣ j - i) : level K (t i) ≠ level K (t j) :=
  fun he => by
    obtain ⟨k, hk⟩ := h.eq_add_int_of_deriv_eq_zero (h.peaked_level.crit i)
      (.inr (h.peaked_level.crit j)) he.symm
    rw [← h.peaked_level.add_four_mul] at hk
    exact hij ⟨-k, by linarith [h.peaked_level.strictMono.injective hk]⟩

/-- The heights of turning parameters repeat with their numbers modulo four. -/
theorem level_turning_emod (n : ℤ) : level K (t n) = level K (t (n % 4)) := by
  conv_lhs => rw [show n = n % 4 + 4 * (n / 4) by omega, h.peaked_level.add_four_mul, level_add_int]

/-- All heights lie between those of turning parameters. -/
theorem exists_le_level_le (s : ℝ) : ∃ i j : ℤ, level K (t i) ≤ level K s ∧
    level K s ≤ level K (t j) := by
  obtain ⟨i, -, k, hk⟩ := h.exists_branch s
  have hle := (h.peaked_level.lt_succ i).le
  have := h.level_mem_uIcc (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hk
  rw [level_add_int] at this
  rcases mem_uIcc.1 this with h' | h'
  exacts [⟨i, i + 1, h'⟩, ⟨i + 1, i, h'⟩]

/-- Below any height there is a regular one with no special height between. -/
theorem exists_gap_below {a b : ℝ} (hab : a < b) :
    ∃ u ∈ Ioo a b, Regular K u ∧ ∀ s, Special K s → level K s ∉ Ico u b := by
  have hN : (level K '' {s | Special K s} \ {b})ᶜ ∈ 𝓝 b :=
    h.finite_special_levels.sdiff.isClosed.isOpen_compl.mem_nhds fun hm => hm.2 rfl
  obtain ⟨u, hub, hu⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 (nhdsWithin_le_nhds hN :
    (level K '' {s | Special K s} \ {b})ᶜ ∈ 𝓝[<] b)
  obtain ⟨r, hr⟩ := exists_between (max_lt hub hab)
  refine ⟨r, ⟨(le_max_right u a).trans_lt hr.1, hr.2⟩, fun s hs e => ?_, fun s hs hm => ?_⟩
  · exact hu ⟨((le_max_left u a).trans_lt hr.1).le, hr.2⟩ ⟨⟨s, hs, e⟩, hr.2.ne⟩
  · exact hu ⟨((le_max_left u a).trans_lt hr.1).le.trans hm.1, hm.2⟩ ⟨⟨s, hs, rfl⟩, hm.2.ne⟩

/-- The braid below a turning height, and a band about that height. -/
theorem exists_braid_band {n : ℕ} {i : ℤ} {r b : ℝ} (hr : Regular K r) (hlt : r < level K (t i))
    (hno : ∀ s, deriv (level K) s = 0 → level K s ∉ Ico r (level K (t i)))
    (hb : level K (t i) < b) {L : List ℤ} (hL : IsLine K t r L) (hn : L.length = n) :
    ∃ (w : BraidWord n) (r₁ r₂ : ℝ) (L' : List ℤ)
      (X : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))),
      r ≤ r₁ ∧ IsTurningBand K t i r₁ r₂ ∧ Regular K r₁ ∧ Regular K r₂ ∧ r₂ < b ∧
      (∀ s, Special K s → level K s ∉ Ioc (level K (t i)) r₂) ∧
      IsLine K t r₁ L' ∧ ends L' = braidEnds (ends L) w ∧
      Traced K.1 (braidSlices (ends L) w) (points K t r L) (points K t r₁ L') X ∧
      Covers K X r r₁ := by
  obtain ⟨u, hu, hureg, hubelow⟩ := h.exists_gap_below hlt
  obtain ⟨w, r₁, L', X, hr₁, hreg₁, hclear, hL', hends, htr, hX⟩ := h.exists_braid hr hureg hu.1.le
    (fun s hs hI => hno s hs ⟨hI.1, hI.2.trans_lt hu.2⟩) hL hn
  obtain ⟨r₂, hr₂, hreg₂, habove⟩ := h.exists_gap hb
  refine ⟨w, r₁, r₂, L', X, hr₁.1, ⟨⟨hr₁.2.trans_lt hu.2, hr₂.1⟩, fun s hs hI => ?_⟩, hreg₁, hreg₂,
    hr₂.2, habove, hL', hends, htr, hX⟩
  rcases lt_trichotomy (level K s) (level K (t i)) with hlt' | he | hgt
  · rcases le_or_gt (level K s) u with hsu | hsu
    · exact absurd ⟨hI.1.lt_of_ne (fun e => hreg₁ s hs e.symm), hsu⟩ (hclear s hs)
    · exact absurd ⟨hsu.le, hlt'⟩ (hubelow s hs)
  · exact he
  · exact absurd ⟨hgt, hI.2⟩ (habove s hs)

/-- A knot in sliced position that is no unknot has the word of a minimum, two strands, a second
minimum, four strands, a maximum, two strands and a maximum. -/
theorem exists_word (hu : ¬ K.1.IsUnknot) :
    ∃ (a b a' b' : TangleEnd Unit) (l m l' m' : List (TangleEnd Unit)) (w₁ w₃ : BraidWord 2)
      (w₂ : BraidWord 4),
      braidEnds [a, a.flip] w₁ = l ++ m ∧
      braidEnds (l ++ b :: b.flip :: m) w₂ = l' ++ a' :: a'.flip :: m' ∧
      braidEnds (l' ++ m') w₃ = [b', b'.flip] ∧
      K.HasWord ([⟨[], .cup a, []⟩] ++ (braidSlices [a, a.flip] w₁ ++
        ([⟨l, .cup b, m⟩] ++ (braidSlices (l ++ b :: b.flip :: m) w₂ ++
          ([⟨l', .cap a', m'⟩] ++ (braidSlices (l' ++ m') w₃ ++ [⟨[], .cap b', []⟩])))))) := by
  have hpk := h.peaked_level
  obtain ⟨i₀, i₂, he₀, he₂, hm₀, hlow⟩ : ∃ i₀ i₂ : ℤ, Even i₀ ∧ Even i₂ ∧
      (i₀ = 0 ∧ i₂ = 2 ∨ i₀ = 2 ∧ i₂ = 0) ∧ level K (t i₀) < level K (t i₂) := by
    rcases (h.level_ne_of_sub (i := 0) (j := 2) (by omega)).lt_or_gt with hh | hh
    exacts [⟨0, 2, by decide, by decide, .inl ⟨rfl, rfl⟩, hh⟩,
      ⟨2, 0, by decide, by decide, .inr ⟨rfl, rfl⟩, hh⟩]
  obtain ⟨i₁, i₃, ho₁, ho₃, hm₁, hhigh⟩ : ∃ i₁ i₃ : ℤ, ¬ Even i₁ ∧ ¬ Even i₃ ∧
      (i₁ = 1 ∧ i₃ = 3 ∨ i₁ = 3 ∧ i₃ = 1) ∧ level K (t i₁) < level K (t i₃) := by
    rcases (h.level_ne_of_sub (i := 1) (j := 3) (by omega)).lt_or_gt with hh | hh
    exacts [⟨1, 3, by decide, by decide, .inl ⟨rfl, rfl⟩, hh⟩,
      ⟨3, 1, by decide, by decide, .inr ⟨rfl, rfl⟩, hh⟩]
  set h₀ := level K (t i₀)
  set h₂ := level K (t i₂)
  set h₁ := level K (t i₁)
  set h₃ := level K (t i₃)
  have hmid : h₂ < h₁ := (hpk.low i₂ he₂).trans (hpk.high i₁ ho₁)
  have hcrit : ∀ s, deriv (level K) s = 0 →
      level K s = h₀ ∨ level K s = h₂ ∨ level K s = h₁ ∨ level K s = h₃ := fun s hs => by
    obtain ⟨n, rfl⟩ := hpk.exists_eq_of_deriv_eq_zero hs
    rw [h.level_turning_emod n]
    have : n % 4 = i₀ ∨ n % 4 = i₂ ∨ n % 4 = i₁ ∨ n % 4 = i₃ := by
      rcases hm₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rcases this with e | e | e | e <;> simp [e, h₀, h₂, h₁, h₃]
  have hrange : ∀ s, h₀ ≤ level K s ∧ level K s ≤ h₃ := fun s => by
    obtain ⟨i, j, hi, hj⟩ := h.exists_le_level_le s
    constructor
    · rcases hcrit _ (hpk.crit i) with e | e | e | e <;> rw [e] at hi <;> linarith
    · rcases hcrit _ (hpk.crit j) with e | e | e | e <;> rw [e] at hj <;> linarith
  -- below everything
  set r₀ := h₀ - 1
  have hreg₀ : Regular K r₀ := fun s _ e => by linarith [(hrange s).1, e]
  have hL₀ : IsLine K t r₀ [] := ⟨List.Pairwise.nil, fun i => iff_of_false (List.not_mem_nil)
    fun ⟨_, s, _, hs⟩ => by linarith [(hrange s).1]⟩
  obtain ⟨r₁, hr₁, hreg₁, hgap₁⟩ := h.exists_gap hlow
  have hb₀ : IsTurningBand K t i₀ r₀ r₁ := ⟨⟨by linarith, hr₁.1⟩, fun s hs hI => by
    refine le_antisymm (not_lt.1 fun hgt => hgap₁ s hs ⟨hgt, hI.2⟩) (hrange s).1⟩
  obtain ⟨l₀, m₀, a, a₂, hsplit, hL₁, hflip, htr₁⟩ := h.exists_cup hb₀ he₀ hreg₀ hreg₁ hL₀
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hsplit.symm
  -- two strands and the second minimum
  obtain ⟨w₁, q₁, r₂, L₁, X₁, hq₁, hb₂, hq₁reg, hreg₂, hr₂, hgap₂, hL₁', hends₁, htrw₁, hX₁⟩ :=
    h.exists_braid_band hreg₁ hr₁.2 (fun s hs hI => by
      rcases hcrit s hs with e | e | e | e <;> rw [e] at hI <;>
        linarith [hI.1, hI.2, hr₁.1]) hmid hL₁ rfl
  obtain ⟨l, m, b, b₂, rfl, hL₂, hflip₂, htr₂⟩ := h.exists_cup hb₂ he₂ hq₁reg hreg₂ hL₁'
  -- four strands and the first maximum
  have hlen₂ : (l ++ b :: b₂ :: m).length = 4 := by
    have := congrArg List.length hends₁
    simp [ends] at this ⊢
    omega
  obtain ⟨w₂, q₂, r₃, L₂, X₂, hq₂, hb₁, hq₂reg, hreg₃, hr₃, hgap₃, hL₂', hends₂, htrw₂, hX₂⟩ :=
    h.exists_braid_band hreg₂ hr₂ (fun s hs hI => by
      rcases hcrit s hs with e | e | e | e <;> rw [e] at hI <;>
        linarith [hI.1, hI.2, hb₂.1.2]) hhigh hL₂ hlen₂
  obtain ⟨l', m', a', a₂', rfl, hL₃, hflip₃, htr₃⟩ := h.exists_cap hb₁ ho₁ hq₂reg hreg₃ hL₂'
  -- two strands and the last maximum
  have hlen₃ : (l' ++ m').length = 2 := by
    have := congrArg List.length hends₂
    simp [ends] at this hlen₂ ⊢
    omega
  obtain ⟨w₃, q₃, r₄, L₃, X₃, hq₃, hb₃, hq₃reg, hreg₄, -, -, hL₃', hends₃, htrw₃, hX₃⟩ :=
    h.exists_braid_band (b := h₃ + 1) hreg₃ hr₃ (fun s hs hI => by
      rcases hcrit s hs with e | e | e | e <;> rw [e] at hI <;>
        linarith [hI.1, hI.2, hb₁.1.2]) (by linarith) hL₃ hlen₃
  obtain ⟨l'', m'', b', b₂', rfl, -, hflip₄, htr₄⟩ := h.exists_cap hb₃ ho₃ hq₃reg hreg₄ hL₃'
  obtain ⟨rfl, rfl⟩ : l'' = [] ∧ m'' = [] := by
    have := congrArg List.length hends₃
    simp [ends] at this hlen₃
    exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
  simp only [ends, List.map_append, List.map_cons, List.map_nil, List.nil_append, hflip, hflip₂,
    hflip₃, hflip₄] at hends₁ hends₂ hends₃ htrw₁ htrw₂ htrw₃ htr₁ htr₂ htr₃ htr₄
  refine ⟨endAt a, endAt b, endAt a', endAt b', ends l, ends m, ends l', ends m', w₁, w₃, w₂,
    hends₁.symm, hends₂.symm, hends₃.symm, ?_⟩
  have htr := (Traced.cons htr₁ (.nil _)).append (htrw₁.append ((Traced.cons htr₂ (.nil _)).append
    (htrw₂.append ((Traced.cons htr₃ (.nil _)).append (htrw₃.append (Traced.cons htr₄ (.nil _)))))))
  simp only [List.nil_append, List.append_nil, points, List.map_nil] at htr
  have hp : IsPath (Coupon := NoCoupon Unit) [] ([⟨[], .cup (endAt a), []⟩] ++
      (braidSlices [endAt a, (endAt a).flip] w₁ ++ ([⟨ends l, .cup (endAt b), ends m⟩] ++
      (braidSlices (ends l ++ endAt b :: (endAt b).flip :: ends m) w₂ ++
      ([⟨ends l', .cap (endAt a'), ends m'⟩] ++ (braidSlices (ends l' ++ ends m') w₃ ++
      [⟨[], .cap (endAt b'), []⟩])))))) [] :=
    (isPath_cupSlice [] [] _).append ((hends₁.symm ▸ isPath_braidSlices _ w₁).append
      ((isPath_cupSlice _ _ _).append ((hends₂.symm ▸ isPath_braidSlices _ w₂).append
      ((isPath_capSlice _ _ _).append ((hends₃.symm ▸ isPath_braidSlices _ w₃).append
      (isPath_capSlice [] [] _))))))
  set d : SlicedTangle Unit (NoCoupon Unit) [] [] := ⟨_, hp⟩
  have hcov : Covers K (X₁ ++ (X₂ ++ X₃)) r₀ r₄ := by
    have c₀ := h.covers_band hb₀
    have c₂ := h.covers_band hb₂
    have c₁ := h.covers_band hb₁
    have c₃ := h.covers_band hb₃
    have o₀ := hb₀.1.1.trans hb₀.1.2
    have o₂ := hb₂.1.1.trans hb₂.1.2
    have o₁ := hb₁.1.1.trans hb₁.1.2
    have o₃ := hb₃.1.1.trans hb₃.1.2
    have := c₀.append (hX₁.append (c₂.append (hX₂.append (c₁.append (hX₃.append c₃ hq₃ o₃.le hq₃reg)
      o₁.le (hq₃.trans o₃.le) hreg₃) hq₂ (o₁.le.trans (hq₃.trans o₃.le)) hq₂reg) o₂.le
      (hq₂.trans (o₁.le.trans (hq₃.trans o₃.le))) hreg₂) hq₁
      (o₂.le.trans (hq₂.trans (o₁.le.trans (hq₃.trans o₃.le)))) hq₁reg) o₀.le
      (hq₁.trans (o₂.le.trans (hq₂.trans (o₁.le.trans (hq₃.trans o₃.le))))) hreg₁
    simpa using this
  obtain ⟨s₀, hs₀⟩ := h.exists_isCrossed hu
  have hproj : d.linkDiagram.IsProjectionOf K.1 := by
    refine Traced.isProjectionOf d htr h.generic.immersed ?_ (fun i u hd => ?_) fun i =>
      ⟨s₀, (isDoublePoint_iff i s₀).2 hs₀⟩
    · refine List.Nodup.of_map Prod.snd ?_
      rw [List.map_map]
      exact hcov.nodup
    · rw [K.curve_apply]
      exact hcov.cover u ((isDoublePoint_iff i u).1 hd)
        ⟨(sub_lt_self _ one_pos).trans_le (hrange u).1, (hrange u).2.trans_lt hb₃.1.2⟩
  obtain ⟨v, hv, hvd⟩ := exists_hasValue_linkDiagram d
  exact Knot.hasWord_of_hasValue hproj.represents hv hvd

end IsSlicedPosition

end Canon.BridgePlat

end
