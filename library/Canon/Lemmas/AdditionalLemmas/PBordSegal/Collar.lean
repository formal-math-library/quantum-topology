import Canon.Lemmas.AdditionalLemmas.PBordSegal.Straighten

/-!
# Collars after the first of several intervals

In the gap after the first of several fixed intervals one chooses a collar. A box coordinate moves
to stairs whose steps are the intervals, the first one being prolonged by the collar.

## Main definitions

* `AdditionalLemmas.PBordSegal.IsCollar J z₀ z₁`: `[z₀, z₁]` is a collar after the first interval of `J`.
* `AdditionalLemmas.PBordSegal.climb`: the stairs.

## Main results

* `AdditionalLemmas.PBordSegal.isMove_climb`: the move to the stairs.
-/

open HigherBord Set

noncomputable section

namespace AdditionalLemmas.PBordSegal

variable {k l : ℕ}

/-- The only point of the extended `0`-simplex. -/
abbrev pt : ExtSimplex 0 := ExtSimplex.vertex 0

/-- Intervals that do not depend on the parameter. -/
abbrev still (J : IntSimplex k 0) (l : ℕ) : IntSimplex k l := J.spatial fun _ => 0

variable (J : IntSimplex k 0) (c : Fin (k + 1)) (s : ExtSimplex l)

/-- The beginnings of the fixed intervals. -/
theorem still_a : (still J l).a c s = J.a c pt :=
  congrArg (J.a c) (Subsingleton.elim _ _)

/-- The ends of the fixed intervals. -/
theorem still_b : (still J l).b c s = J.b c pt :=
  congrArg (J.b c) (Subsingleton.elim _ _)

/-- The points of the fixed intervals. -/
theorem mem_cuts_still {x : ℝ} : x ∈ cuts (still J l) s ↔ ∃ c, x ∈ Icc (J.a c pt) (J.b c pt) := by
  simp only [cuts, mem_iUnion, still_a, still_b]

/-- The height of a step of the stairs, in the interior of the interval. -/
def stepHeight : ℝ := dividingPoint J (c + 1) (k + 2) c pt

/-- The heights lie in the interiors of the intervals. -/
theorem stepHeight_mem : stepHeight J c ∈ Ioo (J.a c pt) (J.b c pt) :=
  dividingPoint_mem J (by omega) (by omega) c pt

/-- The interval `[z₀, z₁]` lies in the gap after the first interval. -/
def IsCollar (z₀ z₁ : ℝ) : Prop :=
  J.b 0 pt < z₀ ∧ z₀ < z₁ ∧ ∀ c, c ≠ 0 → z₁ < J.a c pt

variable {J c s} {z₀ z₁ : ℝ}

/-- There is a collar after the first of several separated intervals. -/
theorem exists_isCollar (hJ : IsSeparated J) : ∃ z₀ z₁, IsCollar J z₀ z₁ := by
  obtain ⟨z, hz, hz'⟩ : ∃ z, J.b 0 pt < z ∧ ∀ c, c ≠ 0 → z < J.a c pt := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact ⟨J.b 0 pt + 1, lt_add_one _, fun c hc => absurd (Fin.ext (by omega)) hc⟩
    · obtain ⟨z, hz, hz'⟩ := exists_between (hJ 0 ⟨1, by omega⟩ (Nat.zero_lt_one) pt)
      exact ⟨z, hz, fun c hc => hz'.trans_le (J.a_mono _ _
        (Nat.one_le_iff_ne_zero.2 fun h => hc (Fin.ext h)) _)⟩
  obtain ⟨z₀, h, h'⟩ := exists_between hz
  exact ⟨z₀, z, h, h', hz'⟩

/-- The intervals `J`, the first one being replaced by `[x, z₁]`, where `[z₀, z₁]` is a collar. -/
def replaceFirst (hz : IsCollar J z₀ z₁) {x : ℝ} (hx : x < z₁) : IntSimplex k 0 where
  a c _ := if c = 0 then x else J.a c pt
  b c _ := if c = 0 then z₁ else J.b c pt
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt c _ := by
    split_ifs
    exacts [hx, J.lt c pt]
  a_mono c c' h _ := by
    split_ifs with h₁ h₂ h₂
    exacts [le_rfl, (hx.trans (hz.2.2 c' h₂)).le, absurd (le_antisymm (h₂ ▸ h) (Fin.zero_le c)) h₁,
      J.a_mono c c' h pt]
  b_mono c c' h _ := by
    split_ifs with h₁ h₂ h₂
    exacts [le_rfl, ((hz.2.2 c' h₂).trans (J.lt c' pt)).le,
      absurd (le_antisymm (h₂ ▸ h) (Fin.zero_le c)) h₁, J.b_mono c c' h pt]

/-- The end of a collar lies after the beginning of the first interval. -/
theorem IsCollar.lt (hz : IsCollar J z₀ z₁) : J.a 0 pt < z₁ :=
  (J.lt 0 pt).trans (hz.1.trans hz.2.1)

/-- The beginning of a collar lies after the beginning of the first interval. -/
theorem IsCollar.lt_left (hz : IsCollar J z₀ z₁) : J.a 0 pt < z₀ :=
  (J.lt 0 pt).trans hz.1

/-- A collar lies before the end of the last of several intervals. -/
theorem IsCollar.lt_right (hz : IsCollar J z₀ z₁) (hk : k ≠ 0) : z₁ < J.b (Fin.last k) pt :=
  (hz.2.2 _ fun h => hk (congrArg Fin.val h)).trans (J.lt _ pt)

/-- The stairs with the steps `J`, the first one being prolonged by the collar. -/
def climb (hz : IsCollar J z₀ z₁) : ℝ → ℝ :=
  stairs ((replaceFirst hz hz.lt).a · pt) ((replaceFirst hz hz.lt).b · pt) (stepHeight J)

section

variable (hJ : IsSeparated J) (hz : IsCollar J z₀ z₁)

include hJ in
/-- The steps are separated. -/
theorem isSeparated_replaceFirst {x : ℝ} (hx : x < z₁) : IsSeparated (replaceFirst hz hx) :=
  fun c c' h _ => by
    have hc' : c' ≠ 0 := fun h' => h.not_ge (h' ▸ Fin.zero_le c)
    change (if c = 0 then z₁ else J.b c pt) < if c' = 0 then x else J.a c' pt
    rw [if_neg hc']
    split_ifs
    exacts [hz.2.2 c' hc', hJ c c' h pt]

/-- The prolonged intervals contain all that lies in `J` or, behind its beginning, before the end of
the collar. -/
theorem mem_replaceFirst {x y : ℝ} (hx : J.a c pt ≤ x) (hy : y ≤ J.b c pt ∨ c = 0 ∧ y ≤ z₁) :
    (replaceFirst hz hz.lt).a c pt ≤ x ∧ y ≤ (replaceFirst hz hz.lt).b c pt := by
  change (if c = 0 then J.a 0 pt else J.a c pt) ≤ x ∧ y ≤ if c = 0 then z₁ else J.b c pt
  split_ifs with hc
  · subst hc
    exact ⟨hx, hy.elim (fun h => h.trans (hz.1.trans hz.2.1).le) fun h => h.2⟩
  · exact ⟨hx, hy.resolve_right fun h => hc h.1⟩

include hJ in
/-- The values of the stairs on the prolonged intervals. -/
theorem climb_eq {x : ℝ} (h : J.a c pt ≤ x) (h' : x ≤ J.b c pt ∨ c = 0 ∧ x ≤ z₁) :
    climb hz x = stepHeight J c :=
  stairs_eq (fun c => ((replaceFirst hz hz.lt).lt c pt).le)
    (fun c => isSeparated_replaceFirst hJ hz hz.lt _ _ c.castSucc_lt_succ pt)
    (mem_replaceFirst hz h h')

include hJ in
/-- **The move to the stairs.** The new intervals `K` lie in `J`; once the move has arrived, the
first one may reach to the end of the collar. -/
theorem isMove_climb {t : ExtSimplex l → ℝ} (ht : ExtSimplex.IsSmooth t)
    (ht₀ : ∀ s, t s ∈ Icc 0 1) {K : IntSimplex k l} (ha : ∀ s c, J.a c pt ≤ K.a c s)
    (hb : ∀ s c, K.b c s ≤ J.b c pt ∨ t s = 1 ∧ c = 0 ∧ K.b c s ≤ z₁) :
    IsMove (still J l) K fun x s => (1 - t s) * x + t s * climb hz x := by
  have h := isMove_stairs (I := still J l) (K := K) (K' := still (replaceFirst hz hz.lt) l)
    (p := fun c _ => stepHeight J c) ht (fun c => ExtSimplex.isSmooth_const _) ht₀
    ((isSeparated_replaceFirst hJ hz hz.lt).spatial _)
    (fun c s => by rw [still_a, still_b]; exact stepHeight_mem J c)
    (fun s c c' h => dividingPoint_lt J (Nat.succ_lt_succ h) (by omega) h.le pt)
    (fun s hs c => by
      rw [still_a, still_b]
      exact ⟨ha s c, (hb s c).resolve_right fun h => hs h.1⟩)
    (fun s _ c => by
      rw [still_a, still_b]
      exact mem_replaceFirst hz (ha s c) ((hb s c).imp_right fun h => h.2))
  simp only [still_a, still_b] at h
  exact h

end

end AdditionalLemmas.PBordSegal
