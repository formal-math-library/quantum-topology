import Canon.Bridge.Proofs.ShadowStateSum.RowData
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.BlockRow

/-!
# Strands and tubes of a picture with directions on each pair

In the picture of a row the directions of the strands may be chosen on each pair. A single side
only sees the directions of its pair, so the tube of a strand is that of the picture with these
directions on all pairs. Tubes along such a picture cross the arch of each pair lengthwise.

## Main definitions

* `Canon.ShadowRow.strandPoint`: a point of the tube of a strand;
* `Canon.ShadowRow.IsPicturedTubes`: tubes along the picture;
* `Canon.ShadowRow.IsPicturedTubes.archSystem`: their arch system.

## Main results

* `Canon.ShadowRow.strandPoint_meet`, `Canon.ShadowRow.strandPoint_eq_archCoord`.
-/

open Set Real Metric Function Topology Filter
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Canon.ShadowRow

open ChainMail CraneYetter Link Link.IsOpenTubeFamily

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type} [DecidableEq σ] {L L' : List (σ × Bool)} {dir : σ → Fin 4 → Bool}

/-- The point of the tube of the `m`-th strand at a side, for directions given on each pair: that
of the picture with the directions of its pair on all pairs. -/
def strandPoint (L L' : List (σ × Bool)) (dir : σ → Fin 4 → Bool) (x : σ × Bool) (m : Fin 4)
    (s : ℝ) (e : ℂ) : E :=
  CraneYetter.strandPoint L L' (dir x.1) x m s e

/-- A point of the tube of a strand in the coordinates of its side. -/
theorem strandPoint_eq (x : σ × Bool) (m : Fin 4) (s : ℝ) (e : ℂ) :
    strandPoint L L' dir x m s e = sideCurve L L' x
      !₂[(strandPlace m).1 + (strandShift (pairDir dir x m) e).1, s,
        (strandPlace m).2 + (strandShift (pairDir dir x m) e).2] :=
  rfl

theorem strandPoint_zero (x : σ × Bool) (m : Fin 4) (s : ℝ) :
    strandPoint L L' dir x m s 0 = sideStrand L L' x m s :=
  CraneYetter.strandPoint_zero x m s

theorem strandPoint_zero_of_le (x : σ × Bool) (m : Fin 4) {h : ℝ} (hh : h ≤ 25) :
    strandPoint L L' dir x m h 0 = rowStrand L L' x m h :=
  CraneYetter.strandPoint_zero_of_le x m hh

omit [DecidableEq σ] in
/-- On the other side of a pair the mirrored strand is run the other way. -/
theorem pairDir_other (x : σ × Bool) (m : Fin 4) :
    pairDir dir (x.1, !x.2) m.rev = !pairDir dir x m :=
  CraneYetter.sideForward_other x m

/-- **The strands in an arch**: a point of a strand is in the window of an arch at one length, in
that arch's column, with the same disc coordinates up to the sense of the arch. -/
theorem strandPoint_eq_archCoord (h : IsPairedRow L L') {x : σ × Bool} {m : Fin 4} {s : ℝ}
    (hs : s ∈ strandSpan L') {e : ℂ} (he : ‖e‖ ≤ 1) {c : σ} {y : ℂ × ℝ} (hy : y ∈ archWindow)
    (eq : strandPoint L L' dir x m s e = archCoord L' (L'.idxOf (c, true)) y) :
    x.1 = c ∧
      3 / 40 * y.1.re = (if x.2 then 1 else -1) *
        ((strandPlace m).1 + (strandShift (pairDir dir x m) e).1) ∧
      -(3 / 40 * y.1.im) = (strandPlace m).2 + (strandShift (pairDir dir x m) e).2 ∧
      s = columnLength L' x ((strandPlace m).2 + (strandShift (pairDir dir x m) e).2) y.2 :=
  CraneYetter.strandPoint_eq_archCoord h hs he hy eq

/-- The point of a strand at the length of an arch point is that point. -/
theorem strandPoint_columnLength (h : IsPairedRow L L') {x : σ × Bool} {m : Fin 4} {e : ℂ}
    (he : ‖e‖ ≤ 1) {y : ℂ × ℝ} (hy : |y.2| ≤ 2)
    (h0 : 3 / 40 * y.1.re = (if x.2 then 1 else -1) *
      ((strandPlace m).1 + (strandShift (pairDir dir x m) e).1))
    (h2 : -(3 / 40 * y.1.im) = (strandPlace m).2 + (strandShift (pairDir dir x m) e).2) :
    columnLength L' x ((strandPlace m).2 + (strandShift (pairDir dir x m) e).2) y.2 ∈
        strandSpan L' ∧
      strandPoint L L' dir x m
        (columnLength L' x ((strandPlace m).2 + (strandShift (pairDir dir x m) e).2) y.2) e =
      archCoord L' (L'.idxOf (x.1, true)) y :=
  CraneYetter.strandPoint_columnLength (dir := dir x.1) h he hy h0 h2

/-- The two sides of a pair carry the same strands over their arch. -/
theorem strandPoint_rev (h : IsPairedRow L L') (c : σ) (m : Fin 4) {s : ℝ}
    (hs : stepStart L'.length < s) (hs' : s < 2 * archHeight L' - stepStart L'.length) (e : ℂ) :
    strandPoint L L' dir (c, false) m.rev (2 * archHeight L' - s) e =
      strandPoint L L' dir (c, true) m s e :=
  h.strandPoint_rev c m hs hs' e

/-- **How the tubes of strands along sides meet**: only in one cross section, at one point. Strands
that meet are on one pair. -/
theorem strandPoint_meet (h : IsPairedRow L L') {x y : σ × Bool} {m m' : Fin 4} {s t : ℝ}
    (hs : s ∈ strandSpan L') (ht : t ∈ strandSpan L') {z z' : ℂ} (hz : ‖z‖ ≤ 3 / 2)
    (hz' : ‖z'‖ ≤ 3 / 2) (e : strandPoint L L' dir x m s z = strandPoint L L' dir y m' t z') :
    z = z' ∧ ∀ w, strandPoint L L' dir x m s w = strandPoint L L' dir y m' t w := by
  obtain ⟨c, b⟩ := x
  obtain ⟨d, b'⟩ := y
  obtain rfl : c = d := by
    rcases sideCurve_meet h.perm h.nodup (h.mem (c, b)) (h.mem (d, b'))
      (strandOffset_mem (dir := dir c) (c, b) m hs hz)
      (strandOffset_mem (dir := dir d) (d, b') m' ht hz') e with ⟨hxy, -⟩ | ⟨hne, hpair, -⟩
    · exact congrArg Prod.fst hxy
    · exact (congrArg Prod.fst (h.eq_other hne hpair)).symm
  exact h.strandPoint_meet (dir := dir c) hs ht hz hz' e

/-- Tubes along the picture of blocks with the given arcs and sides: `ring c` is the component of
the meridian of a pair and `comp` that of a strand. The tubes are rigid: where a component passes
through a point of a core, its cross section at that parameter is that of the piece. -/
structure IsPicturedTubes (L L' : List (σ × Bool)) (dir : σ → Fin 4 → Bool) {ν : Type*}
    (place : ν → ℕ) (B : ν → BlockArcs) (side : ν → Fin 5 → σ × Bool) (K : Link)
    (tube : Fin K.numComponents → ℝ × ℂ → E) (ring : σ → Fin K.numComponents)
    (comp : (σ × Bool) × Fin 4 → Fin K.numComponents) : Prop where
  isOpenTubeFamily : K.IsOpenTubeFamily tube
  injective_ring : Function.Injective ring
  ring_tube : ∀ c (b : Circle) (e : ℂ), ‖e‖ ≤ 1 →
    onSolidTorus (tube (ring c)) (b, e) =
      archCoord L' (L'.idxOf (c, true)) (((1 + e.re / 3 : ℝ) : ℂ) * b, e.im / 3)
  comp_notMem : ∀ z, comp z ∉ range ring
  side_tube : ∀ x m, ∀ s ∈ strandSpan L', ∀ e : ℂ, ‖e‖ ≤ 1 →
    ∃ b : Circle, onSolidTorus (tube (comp (x, m))) (b, e) = strandPoint L L' dir x m s e
  block_tube : ∀ ξ a, ∀ s ∈ Ioo (-1 : ℝ) 2, ∀ e : ℂ, ‖e‖ ≤ 1 →
    ∃ b : Circle,
      onSolidTorus (tube (comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2))) (b, e) =
        blockShift (place ξ) + ribbonTube ((B ξ).arc a) (s, e)
  cover : ∀ j, j ∉ range ring → ∀ (b : Circle) (e : ℂ), ‖e‖ ≤ 1 →
    (∃ x m, comp (x, m) = j ∧
      ∃ s ∈ strandSpan L', onSolidTorus (tube j) (b, e) = strandPoint L L' dir x m s e) ∨
    ∃ ξ a, comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2) = j ∧
      ∃ s ∈ Ioo (-1 : ℝ) 2,
        onSolidTorus (tube j) (b, e) = blockShift (place ξ) + ribbonTube ((B ξ).arc a) (s, e)
  side_rigid : ∀ x m, ∀ s ∈ strandSpan L', ∀ j u, K.curve j u = strandPoint L L' dir x m s 0 →
    ∀ e : ℂ, ‖e‖ ≤ 1 → tube j (u, e) = strandPoint L L' dir x m s e
  block_rigid : ∀ ξ a, ∀ s ∈ Ioo (-1 : ℝ) 2, ∀ j u,
    K.curve j u = blockShift (place ξ) + ribbonTube ((B ξ).arc a) (s, 0) →
    ∀ e : ℂ, ‖e‖ ≤ 1 → tube j (u, e) = blockShift (place ξ) + ribbonTube ((B ξ).arc a) (s, e)

variable {ν : Type*} {place : ν → ℕ} {B : ν → BlockArcs} {side : ν → Fin 5 → σ × Bool} {K : Link}
  {tube : Fin K.numComponents → ℝ × ℂ → E} {ring : σ → Fin K.numComponents}
  {comp : (σ × Bool) × Fin 4 → Fin K.numComponents}

/-- The tubes of strands in the window of an arch. -/
theorem IsPicturedTubes.exists_strand_of_archCoord
    (T : IsPicturedTubes L L' dir place B side K tube ring comp) (h : IsPairedRow L L') {c : σ}
    {y : ℂ × ℝ} (hy : y ∈ archWindow) {j : Fin K.numComponents} (hj : j ∉ range ring)
    {b : Circle} {e : ℂ} (he : ‖e‖ ≤ 1)
    (eq : sphereTube tube j (b, e) = toSphereThree (archCoord L' (L'.idxOf (c, true)) y)) :
    ∃ x m, x.1 = c ∧ comp (x, m) = j ∧
      3 / 40 * y.1.re = (if x.2 then 1 else -1) *
        ((strandPlace m).1 + (strandShift (pairDir dir x m) e).1) ∧
      -(3 / 40 * y.1.im) = (strandPlace m).2 + (strandShift (pairDir dir x m) e).2 := by
  have eq' : onSolidTorus (tube j) (b, e) = archCoord L' (L'.idxOf (c, true)) y :=
    toSphereThree_injective eq
  rcases T.cover j hj b e he with ⟨x, m, hc, s, hs, hp⟩ | ⟨ξ, a, -, s, hs, hp⟩
  · obtain ⟨h1, h2, h3, -⟩ := strandPoint_eq_archCoord h hs he hy (hp.symm.trans eq')
    exact ⟨x, m, h1, hc, h2, h3⟩
  · have hlow := blockPoint_lt (B ξ) a hs he (place ξ)
    rw [← hp, eq'] at hlow
    have hre := abs_le.1 ((Complex.abs_im_le_norm y.1).trans hy.1)
    have hu := abs_le.1 hy.2
    simp [archCoord, joinHeight] at hlow
    linarith [twentyFive_le_stepStart L'.length]

/-- **The arch system of a picture.** -/
def IsPicturedTubes.archSystem (T : IsPicturedTubes L L' dir place B side K tube ring comp)
    (h : IsPairedRow L L') : ArchSystem K σ where
  tube := tube
  ring := ring
  injective_ring := T.injective_ring
  arch c := archCoord L' (L'.idxOf (c, true))
  isOpenEmbedding_arch c := isOpenEmbedding_archCoord L' _
  injOn_arch c c' x hx x' hx' e := by
    have hre := abs_le.1 ((Complex.abs_re_le_norm x.1).trans hx.1)
    have hre' := abs_le.1 ((Complex.abs_re_le_norm x'.1).trans hx'.1)
    have e0 := congrArg (fun a : E => a 0) e
    simp [archCoord] at e0
    have hq : L'.idxOf (c, true) = L'.idxOf (c', true) := by
      rcases lt_trichotomy (L'.idxOf (c, true)) (L'.idxOf (c', true)) with g | g | g
      · have : (L'.idxOf (c, true) : ℝ) + 1 ≤ L'.idxOf (c', true) := by exact_mod_cast g
        linarith
      · exact g
      · have : (L'.idxOf (c', true) : ℝ) + 1 ≤ L'.idxOf (c, true) := by exact_mod_cast g
        linarith
    obtain rfl : c = c' := congrArg Prod.fst ((List.idxOf_inj (h.mem_cap _)).1 hq)
    exact ⟨rfl, (isOpenEmbedding_archCoord L' _).injective e⟩
  ring_tube c b e he := congrArg toSphereThree (T.ring_tube c b e he)
  holes _ := holeSet
  holes_subset _ := holeSet_subset
  mem_strand_iff c y hy := by
    constructor
    · rintro ⟨j, hj, ⟨b, e⟩, he, eq⟩
      obtain ⟨x, m, -, -, h2, h3⟩ := T.exists_strand_of_archCoord h hy hj he.le eq
      have hn : ‖e‖ ^ 2 * tubeRadius ^ 2 < tubeRadius ^ 2 := by
        have := norm_nonneg e
        have : (0 : ℝ) < tubeRadius ^ 2 := by simp [tubeRadius]
        have : ‖e‖ ^ 2 < 1 := by nlinarith [he]
        nlinarith
      rw [← norm_strandShift (pairDir dir x m) e] at hn
      obtain ⟨d, b'⟩ := x
      cases b'
      · simp only [Bool.false_eq_true, if_false] at h2
        refine ⟨m.rev, ?_⟩
        rw [(strandPlace_rev m).1, (strandPlace_rev m).2, h2, h3]
        calc _ = (strandShift (pairDir dir (d, false) m) e).1 ^ 2 +
              (strandShift (pairDir dir (d, false) m) e).2 ^ 2 := by ring
          _ < _ := hn
      · simp only [if_true] at h2
        refine ⟨m, ?_⟩
        rw [h2, h3]
        calc _ = (strandShift (pairDir dir (d, true) m) e).1 ^ 2 +
              (strandShift (pairDir dir (d, true) m) e).2 ^ 2 := by ring
          _ < _ := hn
    · rintro ⟨m, hm⟩
      obtain ⟨e, he, hn⟩ := exists_strandShift (pairDir dir (c, true) m)
        (3 / 40 * y.1.re - (strandPlace m).1) (-(3 / 40 * y.1.im) - (strandPlace m).2)
      have he1 : ‖e‖ < 1 := by
        rw [← hn] at hm
        by_contra hge
        have := one_le_pow₀ (n := 2) (not_lt.1 hge)
        nlinarith [sq_nonneg tubeRadius]
      obtain ⟨hs, hpt⟩ := strandPoint_columnLength (dir := dir) (x := (c, true)) (m := m) h he1.le
        hy.2 (by simp [he]) (by simp [he])
      obtain ⟨b, hb⟩ := T.side_tube (c, true) m _ hs e he1.le
      exact ⟨_, T.comp_notMem _, (b, e), he1, congrArg toSphereThree (hb.trans hpt)⟩
  mem_strandBoundary c y hy j hj b a eq := by
    obtain ⟨x, m, rfl, hc, h2, h3⟩ :=
      T.exists_strand_of_archCoord h hy hj (Circle.norm_coe a).le eq
    refine ⟨?_, fun u hu => ?_⟩
    · have hn := norm_strandShift (pairDir dir x m) (a : ℂ)
      rw [Circle.norm_coe] at hn
      have hc := (strandPlace_circle m).2
      have hx : (3 / 40 * y.1.re) ^ 2 =
          ((strandPlace m).1 + (strandShift (pairDir dir x m) (a : ℂ)).1) ^ 2 := by
        rw [h2]; cases x.2 <;> simp <;> ring
      have hi : (3 / 40 * y.1.im) ^ 2 =
          ((strandPlace m).2 + (strandShift (pairDir dir x m) (a : ℂ)).2) ^ 2 := by
        rw [← h3]; ring
      rw [Complex.norm_def, Real.sqrt_le_left (by norm_num), Complex.normSq_apply]
      rw [tubeRadius] at hn
      nlinarith [sq_nonneg ((strandShift (pairDir dir x m) (a : ℂ)).1 -
        (strandPlace m).1 * (4 / 25)), sq_nonneg ((strandShift (pairDir dir x m) (a : ℂ)).2 -
        (strandPlace m).2 * (4 / 25))]
    · obtain ⟨hs, hpt⟩ := strandPoint_columnLength (dir := dir) (x := x) (m := m) h
        (Circle.norm_coe a).le (y := (y.1, u)) hu h2 h3
      obtain ⟨b', hb'⟩ := T.side_tube x m _ hs a (Circle.norm_coe a).le
      exact ⟨b', hc ▸ congrArg toSphereThree (hb'.trans hpt)⟩

end Canon.ShadowRow

end
