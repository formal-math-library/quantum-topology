/-
The tube of a component of the exterior of a plat.
-/
import Canon.Lemmas.Braid.PlatExterior.Chain
import Canon.Lemmas.Braid.PlatExterior.TubePieces

/-!
# The tube of an open component

The boundary of the exterior of a plat has one cylinder over every open component.  It is followed
from the free top end `a` by `chainMap w a v t`, the vector `v` of length `1 / 8` running over the
circle and `t` from `-1` to `chainLength m (wordPerm w) a + 1`; the middle level is met at the
integers from `0` to `chainLength m (wordPerm w) a`.

## Main definitions

* `Braid.PlatExterior.wordPerm`, `Braid.PlatExterior.holeSign`: how a word moves the holes.
* `Braid.PlatExterior.chainMap`: the cylinder.

## Main results

* `Braid.PlatExterior.continuous_chainMap`, `Braid.PlatExterior.chainMap_inj`,
  `Braid.PlatExterior.exists_chainMap_eq_topPoint`,
  `Braid.PlatExterior.exists_chainMap_eq_bottomPoint`: the cylinders are embedded and disjoint,
  and they use all the tubes of the exterior.
-/

noncomputable section

open Set
open scoped ComplexConjugate

namespace Braid

namespace PlatExterior

/-- The bottom place of every top place of a word. -/
abbrev wordPerm {n : ℕ} (w : List (Fin (n - 1) × Bool)) : Equiv.Perm ℕ :=
  hurwitzPerm (w.map fun a => (a.1.val, a.2))

/-- The sign `1` or `-1` with which the map of a word turns the hole at `x`. -/
def holeSign {n : ℕ} (w : List (Fin (n - 1) × Bool)) (x : ℕ) : ℂ :=
  8 * (twistHomeo w ((x : ℂ) + 1 / 8) - (wordPerm w x : ℂ))

/-- The sign of a hole is `1` or `-1`, and near the hole the word acts by it as a translation
and a turn. -/
theorem holeSign_spec {n : ℕ} (w : List (Fin (n - 1) × Bool)) {x : ℕ} (hx : x < n) :
    (holeSign w x = 1 ∨ holeSign w x = -1) ∧ ∀ u : ℂ, ‖u‖ ≤ 1 / 8 →
      twistHomeo w ((x : ℂ) + u) = (wordPerm w x : ℂ) + holeSign w x * u := by
  obtain ⟨ε, hε, h⟩ := (twist_mem_slice_iff w).2 ⟨x, hx⟩
  have h0 : holeSign w x = ε := by
    have h1 : twistHomeo w ((x : ℂ) + 1 / 8) = (wordPerm w x : ℂ) + ε * (1 / 8) := by
      simpa using h ((x : ℂ) + 1 / 8) (by simp)
    rw [holeSign, h1]
    ring
  refine ⟨h0 ▸ hε, fun u hu => ?_⟩
  rw [h0]
  simpa using h ((x : ℂ) + u) (by simpa using hu)

variable {m r a b q : ℕ} {z : ℕ → Multiplicative (ℕ →₀ ℤ)} {u v v' : ℂ} {s t t' : ℝ}
  (w : List (Fin (m + 2 * r - 1) × Bool))

/-- A point of a half tube above the middle level. -/
def topPoint (P : ℕ) (u : ℂ) (s : ℝ) : ℂ × ℝ :=
  (twistHomeo w (arc m P u s).1, (arc m P u s).2)

/-- A point of a half tube below the middle level. -/
def bottomPoint (m P : ℕ) (u : ℂ) (s : ℝ) : ℂ × ℝ :=
  ((arc m P u s).1, -(arc m P u s).2)

/-- The sign gathered up to the crossing `q` of the component of `a`. -/
def chainSign (a : ℕ) : ℕ → ℂ
  | 0 => 1
  | q + 1 => if Even q then holeSign w (chainPlace m (wordPerm w) a (q + 1)) *
      holeSign w (chainPlace m (wordPerm w) a q) * chainSign a q else chainSign a q

/-- The vector over the crossing `q` that comes from `v` at the free top end `a`. -/
def chainVec (a q : ℕ) (v : ℂ) : ℂ :=
  chainSign w a q * if Even q then v else -conj v

/-- The crossing `q` of the cylinder with the middle level. -/
def levelPoint (a q : ℕ) (v : ℂ) : ℂ × ℝ :=
  ((wordPerm w (chainPlace m (wordPerm w) a q) : ℂ) +
    holeSign w (chainPlace m (wordPerm w) a q) * chainVec w a q v, 0)

/-- The half tube that follows the crossing `q`. -/
def chainPiece (a q : ℕ) (v : ℂ) (s : ℝ) : ℂ × ℝ :=
  if Even q then bottomPoint m (wordPerm w (chainPlace m (wordPerm w) a q))
    (holeSign w (chainPlace m (wordPerm w) a q) * chainVec w a q v) s
  else topPoint w (chainPlace m (wordPerm w) a q) (chainVec w a q v) s

/-- The first `j` half tubes after the one at the free top end. -/
def chainGlue (a : ℕ) : ℕ → ℂ → ℝ → ℂ × ℝ
  | 0, v, t => topPoint w a v (-t)
  | j + 1, v, t => if t ≤ j then chainGlue a j v t else chainPiece w a j v (t - j)

/-- The cylinder of the component of the free top end `a`. -/
def chainMap (a : ℕ) (v : ℂ) (t : ℝ) : ℂ × ℝ :=
  chainGlue w a (chainLength m (wordPerm w) a + 1) v t

variable {w} (h : IsPlatLabelling m r (wordPerm w) z) (ha : a < m)

include h ha

/-- The signs along a chain are `1` or `-1`. -/
theorem chainSign_eq : ∀ q, chainSign w a q = 1 ∨ chainSign w a q = -1
  | 0 => Or.inl rfl
  | q + 1 => by
    rw [chainSign]
    split_ifs
    · rcases (holeSign_spec w (h.chainPlace_lt ha (q + 1))).1 with e | e <;>
        rcases (holeSign_spec w (h.chainPlace_lt ha q)).1 with e' | e' <;>
        rcases chainSign_eq q with e'' | e'' <;> rw [e, e', e''] <;> simp
    · exact chainSign_eq q

/-- The vectors along a chain keep the length `1/8`. -/
theorem norm_chainVec (q : ℕ) (hv : ‖v‖ = 1 / 8) :
    ‖chainVec w a q v‖ = 1 / 8 ∧
      ‖holeSign w (chainPlace m (wordPerm w) a q) * chainVec w a q v‖ = 1 / 8 := by
  have h1 : ‖chainVec w a q v‖ = 1 / 8 := by
    rw [chainVec, norm_mul]
    rcases chainSign_eq h ha q with e | e <;> split_ifs <;> simp [e, hv]
  refine ⟨h1, ?_⟩
  rcases (holeSign_spec w (h.chainPlace_lt ha q)).1 with e | e <;> simp [e, h1]

/-- The vector after a step of the chain is given by the signs and a reflection. -/
theorem chainVec_succ (q : ℕ) :
    chainVec w a (q + 1) v = if Even q then holeSign w (chainPlace m (wordPerm w) a (q + 1)) *
        -conj (holeSign w (chainPlace m (wordPerm w) a q) * chainVec w a q v)
      else -conj (chainVec w a q v) := by
  simp only [chainVec, chainSign]
  by_cases hq : Even q <;> rcases chainSign_eq h ha q with e | e
  all_goals simp only [hq, Nat.even_add_one, not_true, not_false_eq_true, if_true, if_false, e]
  iterate 2
    rcases (holeSign_spec w (h.chainPlace_lt ha q)).1 with e' | e' <;> simp [e']
  all_goals simp

/-- Every short vector occurs at every step of a chain. -/
theorem exists_chainVec_eq (q : ℕ) (hu : ‖u‖ = 1 / 8) :
    ∃ v, ‖v‖ = 1 / 8 ∧ chainVec w a q v = u := by
  refine ⟨if Even q then chainSign w a q * u else -conj (chainSign w a q * u), ?_, ?_⟩
  · rcases chainSign_eq h ha q with e | e <;> split_ifs <;> simp [e, hu]
  · simp only [chainVec]
    rcases chainSign_eq h ha q with e | e <;> split_ifs <;> simp [e]

/-- At each step the vector determines the starting vector. -/
theorem chainVec_injective (q : ℕ) : Function.Injective (chainVec w a q) := fun v v' e => by
  simp only [chainVec] at e
  rcases chainSign_eq h ha q with e' | e' <;> split_ifs at e <;>
    simpa [e', (starRingEnd ℂ).injective.eq_iff] using e

omit h in
/-- The cylinder starts in the middle level at the crossing `0`. -/
theorem topPoint_zero (hv : ‖v‖ = 1 / 8) : topPoint w a v 0 = levelPoint w a 0 v := by
  rw [topPoint, arc_zero, levelPoint]
  simp [chainVec, chainSign, chainPlace,
    (holeSign_spec w (show a < m + 2 * r by omega)).2 v hv.le]

/-- A piece of the chain starts on the middle level at its own step. -/
theorem chainPiece_zero (hv : ‖v‖ = 1 / 8) (q : ℕ) :
    chainPiece w a q v 0 = levelPoint w a q v := by
  rw [chainPiece, levelPoint]
  split_ifs
  · rw [bottomPoint, arc_zero, neg_zero]
  · rw [topPoint, arc_zero,
      (holeSign_spec w (h.chainPlace_lt ha q)).2 _ (norm_chainVec h ha q hv).1.le]

/-- A piece of the chain ends on the middle level at the next step. -/
theorem chainPiece_one (hv : ‖v‖ = 1 / 8) (hq : q < chainLength m (wordPerm w) a) :
    chainPiece w a q v 1 = levelPoint w a (q + 1) v := by
  obtain ⟨he, ho⟩ := h.le_of_lt_chainLength ha hq
  rw [chainPiece, levelPoint]
  by_cases hq' : Even q
  · have hP : chainPlace m (wordPerm w) a (q + 1) =
        (wordPerm w).symm (pairPartner m (wordPerm w (chainPlace m (wordPerm w) a q))) := by
      rw [chainPlace, if_pos hq', bottomPartner]
    rw [if_pos hq', bottomPoint, arc_one (he hq'), neg_zero, chainVec_succ h ha q, if_pos hq']
    refine Prod.ext ?_ rfl
    show _ + _ = _
    rw [← mul_assoc]
    rcases (holeSign_spec w (h.chainPlace_lt ha (q + 1))).1 with e | e <;> rw [e] <;>
      simp [hP]
  · have hP : chainPlace m (wordPerm w) a (q + 1) =
        pairPartner m (chainPlace m (wordPerm w) a q) := by rw [chainPlace, if_neg hq']
    rw [if_neg hq', topPoint, arc_one (ho hq'), chainVec_succ h ha q, if_neg hq', hP,
      (holeSign_spec w (hP ▸ h.chainPlace_lt ha (q + 1))).2]
    rw [norm_neg_conj, (norm_chainVec h ha q hv).1]

/-- The glued half tubes end in the middle level and are continuous. -/
theorem continuous_chainGlue :
    ∀ j ≤ chainLength m (wordPerm w) a + 1,
      Continuous (fun p : Metric.sphere (0 : ℂ) (1 / 8) × ℝ => chainGlue w a j p.1 p.2) ∧
      (j ≤ chainLength m (wordPerm w) a →
        ∀ v : ℂ, ‖v‖ = 1 / 8 → chainGlue w a j v j = levelPoint w a j v) := by
  have harc : ∀ P : ℕ, Continuous fun p : ℂ × ℝ => arc m P p.1 p.2 := continuous_arc m
  intro j
  induction j with
  | zero =>
    refine fun _ => ⟨?_, fun _ v hv => ?_⟩
    · have : Continuous fun p : ℂ × ℝ => topPoint w a p.1 (-p.2) := by
        unfold topPoint
        have h1 := (harc a).comp (f := fun p : ℂ × ℝ => (p.1, -p.2)) (by fun_prop)
        exact ((twistHomeo w).continuous.comp (continuous_fst.comp h1)).prodMk
          (continuous_snd.comp h1)
      exact this.comp (f := fun p : Metric.sphere (0 : ℂ) (1 / 8) × ℝ => ((p.1 : ℂ), p.2))
        (by fun_prop)
    · simp [chainGlue, topPoint_zero ha hv]
  | succ j ih =>
    intro hj
    obtain ⟨hc, hlev⟩ := ih (by omega)
    refine ⟨?_, fun hj' v hv => ?_⟩
    · have hp : Continuous fun p : Metric.sphere (0 : ℂ) (1 / 8) × ℝ =>
          chainPiece w a j p.1 (p.2 - j) := by
        unfold chainPiece
        have hvec : Continuous (chainVec w a j) := by
          unfold chainVec
          split_ifs <;> fun_prop
        split_ifs
        · have h1 := (harc (wordPerm w (chainPlace m (wordPerm w) a j))).comp
            (f := fun p : Metric.sphere (0 : ℂ) (1 / 8) × ℝ =>
              (holeSign w (chainPlace m (wordPerm w) a j) * chainVec w a j p.1, p.2 - j))
            (by fun_prop)
          exact (continuous_fst.comp h1).prodMk (continuous_snd.comp h1).neg
        · have h1 := (harc (chainPlace m (wordPerm w) a j)).comp
            (f := fun p : Metric.sphere (0 : ℂ) (1 / 8) × ℝ =>
              (chainVec w a j p.1, p.2 - j)) (by fun_prop)
          exact ((twistHomeo w).continuous.comp (continuous_fst.comp h1)).prodMk
            (continuous_snd.comp h1)
      refine Continuous.if_le hc hp continuous_snd continuous_const fun p hpj => ?_
      rw [hpj, sub_self, chainPiece_zero h ha (mem_sphere_zero_iff_norm.1 p.1.2),
        hlev (by omega) _ (mem_sphere_zero_iff_norm.1 p.1.2)]
    · rw [chainGlue, if_neg (by push_cast; linarith), Nat.cast_add_one, add_sub_cancel_left,
        chainPiece_one h ha hv (by omega)]

/-- The cylinder of an open component is continuous. -/
theorem continuous_chainMap :
    Continuous fun p : Metric.sphere (0 : ℂ) (1 / 8) × ℝ => chainMap w a p.1 p.2 :=
  (continuous_chainGlue h ha _ le_rfl).1

omit h ha in
/-- At non-positive parameters the cylinder follows the free top end. -/
theorem chainMap_of_nonpos (ht : t ≤ 0) (v : ℂ) : chainMap w a v t = topPoint w a v (-t) := by
  suffices ∀ j, chainGlue w a j v t = topPoint w a v (-t) from this _
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [chainGlue, if_pos (ht.trans (Nat.cast_nonneg j)), ih]

/-- On each unit interval the cylinder is the piece of that step. -/
theorem chainMap_eq_piece (hv : ‖v‖ = 1 / 8) (hq : q ≤ chainLength m (wordPerm w) a)
    (hs : s ∈ Icc (0 : ℝ) 1) : chainMap w a v (q + s) = chainPiece w a q v s := by
  suffices ∀ d, q + 1 + d ≤ chainLength m (wordPerm w) a + 1 →
      chainGlue w a (q + 1 + d) v (q + s) = chainPiece w a q v s by
    have := this (chainLength m (wordPerm w) a - q) (by omega)
    rwa [show q + 1 + (chainLength m (wordPerm w) a - q) =
      chainLength m (wordPerm w) a + 1 by omega] at this
  intro d
  induction d with
  | zero =>
    intro _
    rw [Nat.add_zero, chainGlue]
    split_ifs with h0
    · obtain rfl : s = 0 := le_antisymm (by linarith) hs.1
      rw [add_zero, chainPiece_zero h ha hv,
        (continuous_chainGlue h ha q (by omega)).2 hq v hv]
    · rw [add_sub_cancel_left]
  | succ d ih =>
    intro hd
    rw [← Nat.add_assoc, chainGlue, if_pos ?_, ih (by omega)]
    push_cast
    linarith [hs.2, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- A point of the cylinder is on the middle level, on a half tube above it or on one below it. -/
theorem chainMap_cases (hv : ‖v‖ = 1 / 8)
    (ht : t ∈ Icc (-1 : ℝ) ((chainLength m (wordPerm w) a : ℝ) + 1)) :
    (∃ q ≤ chainLength m (wordPerm w) a, t = q ∧ chainMap w a v t = levelPoint w a q v) ∨
      (0 < (chainMap w a v t).2 ∧ ∃ q s, s ∈ Icc (0 : ℝ) 1 ∧
        (q = 0 ∧ t = -s ∨ ¬ Even q ∧ q < chainLength m (wordPerm w) a ∧ t = q + s) ∧
        chainMap w a v t = topPoint w (chainPlace m (wordPerm w) a q) (chainVec w a q v) s) ∨
      ((chainMap w a v t).2 < 0 ∧ ∃ q s, s ∈ Icc (0 : ℝ) 1 ∧ Even q ∧
        q ≤ chainLength m (wordPerm w) a ∧ t = q + s ∧
        chainMap w a v t = bottomPoint m (wordPerm w (chainPlace m (wordPerm w) a q))
          (holeSign w (chainPlace m (wordPerm w) a q) * chainVec w a q v) s) := by
  rcases lt_or_ge t 0 with ht0 | ht0
  · have hs : -t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.1]⟩
    obtain ⟨h0, -, h1, -⟩ := arc_snd_bounds (m := m) (P := a) hv hs
    have he := chainMap_of_nonpos (w := w) (a := a) ht0.le v
    refine Or.inr (Or.inl ⟨?_, 0, -t, hs, Or.inl ⟨rfl, by ring⟩, ?_⟩)
    · rw [he]
      exact lt_of_le_of_ne h0 fun e => (h1 e.symm).elim (by intro g; linarith) (by omega)
    · simp [he, chainPlace, chainVec, chainSign]
  obtain ⟨q, s, hq, hs, rfl, hend⟩ : ∃ (q : ℕ) (s : ℝ), q ≤ chainLength m (wordPerm w) a ∧
      s ∈ Icc (0 : ℝ) 1 ∧ t = q + s ∧ (s = 1 → q = chainLength m (wordPerm w) a) := by
    have h1 := Nat.floor_le ht0
    have h2 := Nat.lt_floor_add_one t
    by_cases hN : ⌊t⌋₊ ≤ chainLength m (wordPerm w) a
    · exact ⟨⌊t⌋₊, t - ⌊t⌋₊, hN, ⟨by linarith, by linarith⟩, by ring, fun e => absurd e
        (by linarith)⟩
    · refine ⟨_, 1, le_rfl, ⟨zero_le_one, le_rfl⟩, le_antisymm ht.2 ?_, fun _ => rfl⟩
      have := Nat.cast_le (α := ℝ).2 (show chainLength m (wordPerm w) a + 1 ≤ ⌊t⌋₊ by omega)
      push_cast at this
      linarith
  have he := chainMap_eq_piece h ha hv hq hs
  by_cases hs0 : s = 0
  · subst hs0
    exact Or.inl ⟨q, hq, add_zero _, he.trans (chainPiece_zero h ha hv q)⟩
  obtain ⟨hn, hn'⟩ := norm_chainVec h ha q hv
  refine Or.inr ?_
  rw [chainPiece] at he
  split_ifs at he with hq'
  · refine Or.inr ⟨?_, q, s, hs, hq', hq, rfl, he⟩
    rw [he, bottomPoint, neg_lt_zero]
    obtain ⟨h0, -, h1, -⟩ :=
      arc_snd_bounds (m := m) (P := wordPerm w (chainPlace m (wordPerm w) a q)) hn' hs
    refine lt_of_le_of_ne h0 fun e => ?_
    rcases h1 e.symm with g | ⟨g, g'⟩
    · exact hs0 g
    · rw [hend g', h.perm_chainPlace_chainLength ha] at g
      omega
  · have hqN : q < chainLength m (wordPerm w) a :=
      lt_of_le_of_ne hq fun e => hq' (e ▸ (h.even_chainLength ha).1)
    refine Or.inl ⟨?_, q, s, hs, Or.inr ⟨hq', hqN, rfl⟩, he⟩
    rw [he, topPoint]
    obtain ⟨h0, -, h1, -⟩ :=
      arc_snd_bounds (m := m) (P := chainPlace m (wordPerm w) a q) hn hs
    refine lt_of_le_of_ne h0 fun e => ?_
    rcases h1 e.symm with g | ⟨-, g'⟩
    · exact hs0 g
    · have := hend g'
      omega

omit h in
/-- The cylinder at the free top end. -/
theorem chainMap_neg_one (v : ℂ) : chainMap w a v (-1) = (twistHomeo w ((a : ℂ) + v), 2) := by
  rw [chainMap_of_nonpos (by norm_num), topPoint, arc_of_lt ha]
  norm_num

/-- The cylinder at the free bottom end. -/
theorem chainMap_end (hv : ‖v‖ = 1 / 8) :
    chainMap w a v ((chainLength m (wordPerm w) a : ℝ) + 1) =
      ((a : ℂ) + holeSign w (chainPlace m (wordPerm w) a (chainLength m (wordPerm w) a)) *
        chainSign w a (chainLength m (wordPerm w) a) * v, -2) := by
  rw [chainMap_eq_piece h ha hv le_rfl ⟨zero_le_one, le_rfl⟩, chainPiece,
    if_pos (h.even_chainLength ha).1, bottomPoint, h.perm_chainPlace_chainLength ha,
    arc_of_lt ha, chainVec, if_pos (h.even_chainLength ha).1]
  norm_num [mul_assoc]

/-- Only the free ends of the cylinder reach the levels `2` and `-2`. -/
theorem chainMap_snd (hv : ‖v‖ = 1 / 8)
    (ht : t ∈ Icc (-1 : ℝ) ((chainLength m (wordPerm w) a : ℝ) + 1)) :
    ((chainMap w a v t).2 = 2 → t = -1) ∧
      ((chainMap w a v t).2 = -2 → t = (chainLength m (wordPerm w) a : ℝ) + 1) := by
  rcases chainMap_cases h ha hv ht with ⟨q, -, -, e⟩ | ⟨hpos, q, s, hs, hq, e⟩ |
    ⟨hneg, q, s, hs, hq', hq, rfl, e⟩
  · rw [e, levelPoint]
    exact ⟨fun g => by norm_num at g, fun g => by norm_num at g⟩
  · refine ⟨fun g => ?_, fun g => by linarith⟩
    rw [e, topPoint] at g
    obtain ⟨hP, rfl⟩ := (arc_snd_bounds (norm_chainVec h ha q hv).1 hs).2.2.2 g
    rcases hq with ⟨-, rfl⟩ | ⟨hq', hqN, -⟩
    · norm_num
    · exact absurd hP (not_lt.2 ((h.le_of_lt_chainLength ha hqN).2 hq'))
  · refine ⟨fun g => by linarith, fun g => ?_⟩
    rw [e, bottomPoint, neg_inj] at g
    obtain ⟨hP, rfl⟩ := (arc_snd_bounds (norm_chainVec h ha q hv).2 hs).2.2.2 g
    rcases eq_or_lt_of_le hq with rfl | hqN
    · rfl
    · exact absurd hP (not_lt.2 ((h.le_of_lt_chainLength ha hqN).1 hq'))

/-- The cylinders are embedded and disjoint. -/
theorem chainMap_inj (hb : b < m) (hv : ‖v‖ = 1 / 8) (hv' : ‖v'‖ = 1 / 8)
    (ht : t ∈ Icc (-1 : ℝ) ((chainLength m (wordPerm w) a : ℝ) + 1))
    (ht' : t' ∈ Icc (-1 : ℝ) ((chainLength m (wordPerm w) b : ℝ) + 1))
    (he : chainMap w a v t = chainMap w b v' t') : a = b ∧ v = v' ∧ t = t' := by
  rcases chainMap_cases h ha hv ht with ⟨q, hq, rfl, e⟩ | ⟨hp, q, s, hs, hq, e⟩ |
      ⟨hp, q, s, hs, hev, hq, rfl, e⟩ <;>
    rcases chainMap_cases h hb hv' ht' with ⟨q', hq', rfl, e'⟩ | ⟨hp', q', s', hs', hq', e'⟩ |
      ⟨hp', q', s', hs', hev', hq', rfl, e'⟩
  all_goals rw [e, e'] at he
  · -- both on the middle level
    have hn := (norm_chainVec h ha q hv).2
    have hn' := (norm_chainVec h hb q' hv').2
    have h1 := congrArg (fun p : ℂ × ℝ => p.1) he
    simp only [levelPoint] at h1
    have h2 : wordPerm w (chainPlace m (wordPerm w) a q) =
        wordPerm w (chainPlace m (wordPerm w) b q') := by
      by_contra hne
      have h3 := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.natCast_re] at h3
      have g := abs_le.1 (norm_eighth_bounds hn).1
      have g' := abs_le.1 (norm_eighth_bounds hn').1
      rcases lt_or_gt_of_ne hne with c | c <;>
        linarith [Nat.cast_le (α := ℝ).2 c, Nat.cast_succ (R := ℝ)
          (wordPerm w (chainPlace m (wordPerm w) a q)), Nat.cast_succ (R := ℝ)
          (wordPerm w (chainPlace m (wordPerm w) b q'))]
    obtain ⟨rfl, rfl⟩ := h.chainPlace_inj ha hb hq hq' ((wordPerm w).injective h2)
    refine ⟨rfl, chainVec_injective h ha q ?_, rfl⟩
    rcases (holeSign_spec w (h.chainPlace_lt ha q)).1 with g | g <;> simpa [g] using h1
  · rw [e', ← he, levelPoint] at hp'
    exact absurd hp' (lt_irrefl 0)
  · rw [e', ← he, levelPoint] at hp'
    exact absurd hp' (lt_irrefl 0)
  · rw [e, he, levelPoint] at hp
    exact absurd hp (lt_irrefl 0)
  · -- both above
    simp only [topPoint, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at he
    rcases arc_inj (norm_chainVec h ha q hv).1 (norm_chainVec h hb q' hv').1 hs hs'
      (Prod.ext he.1 he.2) with ⟨hP, hu, rfl⟩ | ⟨hP, hQ, -, -⟩
    · have hq0 : q ≤ chainLength m (wordPerm w) a :=
        hq.elim (fun g => g.1 ▸ Nat.zero_le _) fun g => g.2.1.le
      have hq0' : q' ≤ chainLength m (wordPerm w) b :=
        hq'.elim (fun g => g.1 ▸ Nat.zero_le _) fun g => g.2.1.le
      obtain ⟨rfl, rfl⟩ := h.chainPlace_inj ha hb hq0 hq0' hP
      refine ⟨rfl, chainVec_injective h ha q hu, ?_⟩
      rcases hq with ⟨hz, rfl⟩ | ⟨ho, -, rfl⟩ <;> rcases hq' with ⟨hz', rfl⟩ | ⟨ho', -, rfl⟩
      · rfl
      · exact absurd (hz ▸ Even.zero) ho'
      · exact absurd (hz' ▸ Even.zero) ho
      · rfl
    · rcases hq with ⟨rfl, -⟩ | ⟨ho, hqN, -⟩
      · exact absurd hP (not_le.2 (by simpa [chainPlace] using ha))
      rw [← show chainPlace m (wordPerm w) a (q + 1) =
        pairPartner m (chainPlace m (wordPerm w) a q) by rw [chainPlace, if_neg ho]] at hQ
      have := h.chainPlace_inj hb ha
        (hq'.elim (fun g => g.1 ▸ Nat.zero_le _) fun g => g.2.1.le) (by omega) hQ
      rcases hq' with ⟨rfl, -⟩ | ⟨ho', -⟩
      · omega
      · exact absurd (this.2 ▸ Nat.even_add_one.2 ho) ho'
  · rw [e, he] at hp
    rw [e'] at hp'
    linarith
  · rw [e, he, levelPoint] at hp
    exact absurd hp (lt_irrefl 0)
  · rw [e, he] at hp
    rw [e'] at hp'
    linarith
  · -- both below
    simp only [bottomPoint, Prod.mk.injEq, neg_inj] at he
    rcases arc_inj (norm_chainVec h ha q hv).2 (norm_chainVec h hb q' hv').2 hs hs'
      (Prod.ext he.1 he.2) with ⟨hP, hu, rfl⟩ | ⟨hP, hQ, -, -⟩
    · obtain ⟨rfl, rfl⟩ := h.chainPlace_inj ha hb hq hq' ((wordPerm w).injective hP)
      refine ⟨rfl, chainVec_injective h ha q ?_, rfl⟩
      rcases (holeSign_spec w (h.chainPlace_lt ha q)).1 with g | g <;> simpa [g] using hu
    · have hqN : q < chainLength m (wordPerm w) a := by
        refine lt_of_le_of_ne hq ?_
        rintro rfl
        rw [h.perm_chainPlace_chainLength ha] at hP
        omega
      have hc : chainPlace m (wordPerm w) a (q + 1) = chainPlace m (wordPerm w) b q' := by
        rw [chainPlace, if_pos hev, bottomPartner, ← hQ, Equiv.symm_apply_apply]
      obtain ⟨-, h2⟩ := h.chainPlace_inj ha hb (by omega) hq' hc
      exact absurd (h2 ▸ hev') (Nat.even_add_one.1 · hev)

omit ha in
/-- Every half tube above the middle level belongs to a cylinder. -/
theorem exists_chainMap_eq_topPoint {P : ℕ} (hP : IsOnOpen m (wordPerm w) P) (hu : ‖u‖ = 1 / 8)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ b < m, ∃ v : ℂ, ‖v‖ = 1 / 8 ∧
      ∃ t ∈ Icc (-1 : ℝ) ((chainLength m (wordPerm w) b : ℝ) + 1),
        chainMap w b v t = topPoint w P u s := by
  obtain ⟨b, hb, q, hq, rfl⟩ := h.exists_chainPlace_eq hP
  refine ⟨b, hb, ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · refine ⟨u, hu, -s, ⟨by linarith [hs.2], ?_⟩, ?_⟩
    · linarith [hs.1, (Nat.cast_nonneg _ : (0 : ℝ) ≤ (chainLength m (wordPerm w) b : ℝ))]
    · rw [chainMap_of_nonpos (by linarith [hs.1]), neg_neg, chainPlace]
  by_cases hev : Even q
  · -- read from the other end
    obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
    have hj : ¬ Even j := Nat.even_add_one.1 hev
    obtain ⟨v, hv, hvu⟩ := exists_chainVec_eq h hb j ((norm_neg_conj u).trans hu)
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨v, hv, j + (1 - s), ⟨by linarith [hs'.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)], ?_⟩, ?_⟩
    · have : (j : ℝ) + 1 ≤ chainLength m (wordPerm w) b := by exact_mod_cast hq
      linarith [hs.1]
    rw [chainMap_eq_piece h hb hv (by omega) hs', chainPiece, if_neg hj, hvu, chainPlace,
      if_neg hj, topPoint, topPoint,
      ← arc_pairPartner ((h.le_of_lt_chainLength hb (by omega)).2 hj) (-conj u) (1 - s)]
    simp
  · obtain ⟨v, hv, hvu⟩ := exists_chainVec_eq h hb q hu
    refine ⟨v, hv, q + s, ⟨by linarith [hs.1, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)], ?_⟩, ?_⟩
    · linarith [hs.2, Nat.cast_le (α := ℝ).2 hq]
    rw [chainMap_eq_piece h hb hv hq hs, chainPiece, if_neg hev, hvu]

omit ha in
/-- Every half tube below the middle level belongs to a cylinder. -/
theorem exists_chainMap_eq_bottomPoint {P : ℕ}
    (hP : IsOnOpen m (wordPerm w) ((wordPerm w).symm P)) (hu : ‖u‖ = 1 / 8)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ b < m, ∃ v : ℂ, ‖v‖ = 1 / 8 ∧
      ∃ t ∈ Icc (-1 : ℝ) ((chainLength m (wordPerm w) b : ℝ) + 1),
        chainMap w b v t = bottomPoint m P u s := by
  obtain ⟨b, hb, q, hq, hqP⟩ := h.exists_chainPlace_eq hP
  have hPq : P = wordPerm w (chainPlace m (wordPerm w) b q) := by
    rw [hqP, Equiv.apply_symm_apply]
  refine ⟨b, hb, ?_⟩
  have hsign : ∀ x < m + 2 * r, ∀ y : ℂ,
      ‖holeSign w x * y‖ = ‖y‖ ∧ holeSign w x * (holeSign w x * y) = y := fun x hx y => by
    rcases (holeSign_spec w hx).1 with e | e <;> simp [e]
  by_cases hev : Even q
  · obtain ⟨v, hv, hvu⟩ := exists_chainVec_eq h hb q (u := holeSign w
      (chainPlace m (wordPerm w) b q) * u) ((hsign _ (h.chainPlace_lt hb q) u).1.trans hu)
    refine ⟨v, hv, q + s, ⟨by linarith [hs.1, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)], ?_⟩, ?_⟩
    · linarith [hs.2, Nat.cast_le (α := ℝ).2 hq]
    rw [chainMap_eq_piece h hb hv hq hs, chainPiece, if_pos hev, hvu,
      (hsign _ (h.chainPlace_lt hb q) u).2, ← hPq]
  · -- read from the other end
    obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by rcases q with - | q <;> simp at hev ⊢⟩
    have hj : Even j := by simpa [Nat.even_add_one] using hev
    obtain ⟨v, hv, hvu⟩ := exists_chainVec_eq h hb j
      (u := holeSign w (chainPlace m (wordPerm w) b j) * -conj u)
      ((hsign _ (h.chainPlace_lt hb j) _).1.trans ((norm_neg_conj u).trans hu))
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨v, hv, j + (1 - s), ⟨by linarith [hs'.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)], ?_⟩, ?_⟩
    · have : (j : ℝ) + 1 ≤ chainLength m (wordPerm w) b := by exact_mod_cast hq
      linarith [hs.1]
    have hP' : P = pairPartner m (wordPerm w (chainPlace m (wordPerm w) b j)) := by
      rw [hPq, chainPlace, if_pos hj, bottomPartner, Equiv.apply_symm_apply]
    rw [chainMap_eq_piece h hb hv (by omega) hs', chainPiece, if_pos hj, hvu,
      (hsign _ (h.chainPlace_lt hb j) _).2, hP', bottomPoint, bottomPoint,
      ← arc_pairPartner ((h.le_of_lt_chainLength hb (by omega)).1 hj) (-conj u) (1 - s)]
    simp

end PlatExterior

end Braid
