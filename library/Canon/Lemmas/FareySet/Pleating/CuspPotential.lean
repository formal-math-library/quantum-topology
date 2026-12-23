/-
Shear parameters whose holonomy is parabolic at the cusps.
-/
import Canon.Lemmas.FareySet.CornerFan
import Canon.Lemmas.FareySet.LiftedCusp
import Canon.Lemmas.FareySet.Pleating.DevelopedHolonomy

/-!
# Potentials of shear parameters

Going round a cusp from one corner to the next, the chord that a corner cuts out of the link of
the cusp is multiplied by the parameter of the edge between the two corners.  If an invariant
function on the corners is multiplied by the same factors, the chord is unchanged by the elements
that fix the cusp, so their images under the holonomy have a double eigenvalue.

## Main results

* `FareySet.Developing.IsCuspPotential`: the invariant functions.
* `FareySet.Developing.IsCuspPotential.trace_sq_eq_four`: the trace at the cusps.
-/

open Matrix
open scoped MatrixGroups

namespace FareySet

namespace Developing

open IdealTriangulation
open PlanarPolygon (chordAt)

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- A potential of the parameters `x`: an invariant function on the corners without zeros that is
multiplied by the parameter of each edge which is crossed on the way round a cusp. -/
structure IsCuspPotential (T : IdealTriangulation G p cusp ι) (x : ι → ℂ)
    (ψ : C → C → C → ℂ) : Prop where
  /-- The potential does not vanish. -/
  ne_zero : ∀ v a b, IsCorner T.label v a b → ψ v a b ≠ 0
  /-- The potential is invariant. -/
  smul_eq : ∀ (g : G) (v a b : C), IsCorner T.label v a b → ψ (g • v) (g • a) (g • b) = ψ v a b
  /-- The change across an edge. -/
  next_eq : ∀ v a b c i, IsCorner T.label v a b → IsCorner T.label v b c →
    T.label s(v, b) = some i → ψ v b c = x i * ψ v a b

variable {T : IdealTriangulation G p cusp ι}

/-- For a developing family the chord of a corner is multiplied by the parameter of the edge that
leads to the next corner. -/
theorem chordAt_next_eq {x : ι → ℂ} {Z : C → ℂ × ℂ} (hZ : IsDeveloping T x Z) {v a b c : C} {i : ι}
    (h : IsCorner T.label v a b) (h' : IsCorner T.label v b c) (hi : T.label s(v, b) = some i) :
    chordAt (Z v) (Z b) (Z c) = x i * chordAt (Z v) (Z a) (Z b) := by
  obtain ⟨s1, e1, e2, e3⟩ := h
  obtain ⟨s2, e4, e5, e6⟩ := h'
  have hq : T.IsLiftedSquare c v a b := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
    have := hbot a
    have := hbot b
    have := hbot c
    refine ⟨?_, ?_, e6, e1, e2, e5, e4⟩ <;> simp only [hL] at * <;> grind
  have h := hZ.2 _ _ _ _ i hq hi
  have h1 := hZ.1 _ _ e1
  have h2 := hZ.1 _ _ e2
  have h4 := hZ.1 _ _ e4
  have h6 : hdet (Z v) (Z c) ≠ 0 := by
    rw [hdet_swap]
    exact neg_ne_zero.2 (hZ.1 _ _ e6)
  rw [hdet_swap (Z v) (Z c), hdet_swap (Z b) (Z c), hdet_swap (Z v) (Z a)] at h
  rw [chordAt, chordAt]
  field_simp
  linear_combination h

/-- **The chord is invariant** under the elements that fix the cusp. -/
theorem IsCuspPotential.chordAt_smul_eq {x : ι → ℂ} (hx : ∀ i, x i ≠ 0) {ψ : C → C → C → ℂ}
    (hψ : IsCuspPotential T x ψ) {Z : C → ℂ × ℂ} (hZ : IsDeveloping T x Z) {g : G} {v a b : C}
    (hg : g • v = v) (h : IsCorner T.label v a b) :
    chordAt (Z v) (Z (g • a)) (Z (g • b)) = chordAt (Z v) (Z a) (Z b) := by
  have := T.isFareyAction
  have hgc : IsCorner T.label (g • v) (g • a) (g • b) :=
    isCorner_smul T.label_smul g h
  have hψg := hψ.smul_eq g v a b h
  have hne := hψ.ne_zero v a b h
  rw [hg] at hgc hψg
  have hstep : ∀ {a b c : C}, IsCorner T.label v a b → IsCorner T.label v b c →
      chordAt (Z v) (Z b) (Z c) / ψ v b c = chordAt (Z v) (Z a) (Z b) / ψ v a b := by
    intro a b c h h'
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h'.2.1
    rw [chordAt_next_eq hZ h h' hi, hψ.next_eq _ _ _ _ i h h' hi, mul_div_mul_left _ _ (hx i)]
  have hchain := reflTransGen_isCorner T.not_crosses T.finite_crosses T.exists_crosses h hgc
  have key : ∀ q : C × C, Relation.ReflTransGen (CornerAdj T.label v) (a, b) q →
      chordAt (Z v) (Z q.1) (Z q.2) / ψ v q.1 q.2 = chordAt (Z v) (Z a) (Z b) / ψ v a b := by
    intro q hq
    induction hq with
    | refl => rfl
    | @tail q q' _ hadj ih =>
      rw [← ih]
      obtain ⟨a, b⟩ := q
      obtain ⟨a', b'⟩ := q'
      obtain ⟨c1, c2, rfl | rfl⟩ := hadj
      · exact hstep c1 c2
      · exact (hstep c2 c1).symm
  have := key _ hchain
  rwa [hψg, div_left_inj' hne] at this

/-- **The double eigenvalue**: with a potential the image of an element that fixes a cusp has
squared trace four times its determinant. -/
theorem IsCuspPotential.trace_sq_eq {x : ι → ℂ} (hx : ∀ i, x i ≠ 0) {ψ : C → C → C → ℂ}
    (hψ : IsCuspPotential T x ψ) (B : BaseFace T) {g : G} {v : C} (hg : g • v = v) :
    (holonomyMatrix B x g).trace ^ 2 = 4 * (holonomyMatrix B x g).det := by
  obtain ⟨a, b, h⟩ : ∃ a b, IsCorner T.label v a b := by
    obtain ⟨a, b, c, hc, hv⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three v
    rcases hv with rfl | rfl | rfl
    exacts [⟨_, _, hc⟩, ⟨_, _, sbtw_cyclic_left hc.1, hc.2.2.1, hc.2.2.2, hc.2.1⟩,
      ⟨_, _, sbtw_cyclic_right hc.1, hc.2.2.2, hc.2.1, hc.2.2.1⟩]
  have hZ := isDeveloping_vec (B := B) hx
  have hc := hψ.chordAt_smul_eq hx hZ hg h
  obtain ⟨l, hl, ev⟩ := exists_matAct_holonomyMatrix_eq B hx g v
  obtain ⟨m, hm, ea⟩ := exists_matAct_holonomyMatrix_eq B hx g a
  obtain ⟨n, hn, eb⟩ := exists_matAct_holonomyMatrix_eq B hx g b
  rw [hg] at ev
  have hD := det_holonomyMatrix_ne_zero B hx g
  set M := holonomyMatrix B x g
  have dab := hdet_matAct M (vec B x a) (vec B x b)
  have dva := hdet_matAct M (vec B x v) (vec B x a)
  have dvb := hdet_matAct M (vec B x v) (vec B x b)
  have hva : hdet (vec B x v) (vec B x a) ≠ 0 := hZ.1 _ _ h.2.1
  have hab : hdet (vec B x a) (vec B x b) ≠ 0 := hZ.1 _ _ h.2.2.1
  have hvb : hdet (vec B x v) (vec B x b) ≠ 0 := by
    rw [hdet_swap]
    exact neg_ne_zero.2 (hZ.1 _ _ h.2.2.2)
  have hs : ∀ (s t : ℂ) (u w : ℂ × ℂ), hdet (s • u) (t • w) = s * t * hdet u w := fun s t u w => by
    simp only [hdet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [ea, eb, hs] at dab
  rw [ev, ea, hs] at dva
  rw [ev, eb, hs] at dvb
  have hva' : hdet (vec B x v) (vec B x (g • a)) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, eq_comm, mul_eq_zero] at dva
    exact dva.elim hD hva
  have hvb' : hdet (vec B x v) (vec B x (g • b)) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, eq_comm, mul_eq_zero] at dvb
    exact dvb.elim hD hvb
  rw [chordAt, chordAt, div_eq_div_iff (mul_ne_zero hva' hvb') (mul_ne_zero hva hvb)] at hc
  have hl2 : l ^ 2 = M.det := by
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hD hab) hva) hvb) ?_
    linear_combination
      (-l ^ 2 * hdet (vec B x v) (vec B x a) * hdet (vec B x v) (vec B x b)) * dab +
      l ^ 2 * m * n * hc + hdet (vec B x a) (vec B x b) * (l * n *
        hdet (vec B x v) (vec B x (g • b)) * dva + M.det * hdet (vec B x v) (vec B x a) * dvb)
  have hchar : l ^ 2 - M.trace * l + M.det = 0 := by
    simp only [matAct, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ev
    obtain ⟨e1, e2⟩ := ev
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    by_cases h1 : (vec B x v).1 = 0
    · have h2 : (vec B x v).2 ≠ 0 := fun h2 => hva (by simp [hdet, h1, h2])
      refine (mul_eq_zero.1 (?_ : _ * (vec B x v).2 = 0)).resolve_right h2
      linear_combination (M 0 0 - l) * e2 - M 1 0 * e1
    · refine (mul_eq_zero.1 (?_ : _ * (vec B x v).1 = 0)).resolve_right h1
      linear_combination (M 1 1 - l) * e1 - M 0 1 * e2
  have ht : M.trace = 2 * l := by
    refine mul_right_cancel₀ hl ?_
    linear_combination -hl2 - hchar
  rw [ht]
  linear_combination 4 * hl2

end Developing

end FareySet
