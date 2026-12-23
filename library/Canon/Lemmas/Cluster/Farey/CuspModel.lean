/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.Unfolding
import Canon.Lemmas.Cluster.Farey.Variable

/-!
# Cluster variables on the cusps of a Farey set

A cusp model of a chart names the cusps of a lifted triangulation by words.  It carries the
variables of pairs of tagged cusps and the coefficients of quadrilaterals to the Farey set, where
they are invariant under the deck group, satisfy the exchange relation in every quadrilateral and
change by the mutation rule when a neighbouring diagonal is exchanged.

## Main definitions

* `Cluster.Farey.CuspModel`: words for the cusps of a lifted triangulation.
* `Cluster.Farey.CuspModel.clusterVar`, `coefficient`: the variable of a pair of tagged cusps and
  the coefficient of a quadrilateral of tagged cusps.

## Main results

* `Cluster.Farey.CuspModel.clusterVar_smul`, `coefficient_smul`: invariance.
* `Cluster.Farey.CuspModel.clusterVar_mul_clusterVar`, `coefficient_change_next`,
  `coefficient_change_prev`: exchange relation and mutation of coefficients.
* `Cluster.Farey.CuspModel.clusterVar_side`, `coefficient_square`: the values at the edges of the
  lifted triangulation.
-/

namespace Cluster.Farey

open ClusterAlgebra FareySet FareySet.IdealTriangulation

/-- Two vectors dependent on a nonzero one are dependent. -/
theorem det₂_eq_zero_trans {u v w : ℤ × ℤ} (h : det₂ u v = 0) (h' : det₂ u w = 0) (hu : u ≠ 0) :
    det₂ v w = 0 := by
  simp only [det₂] at h h' ⊢
  by_cases h1 : u.1 = 0
  · refine mul_left_cancel₀ (fun h2 : u.2 = 0 => hu (Prod.ext h1 h2)) ?_
    linear_combination v.2 * h' - w.2 * h
  · refine mul_left_cancel₀ h1 ?_
    linear_combination v.1 * h' - w.1 * h

namespace Chart

variable {D L : Type*} [Field L] (H : Chart D L)

/-- A word that fixes the starting and the end cusp of the dart is similar to the empty word. -/
theorem sim_nil_of_actInt (d : D) (z : List Move) (h0 : (actInt z (0, 1)).1 = 0)
    (h1 : (actInt z (1, 0)).2 = 0) : H.Sim d z [] := by
  obtain ⟨n, hn | hn⟩ := H.exists_sim_of_actInt_fst_eq_zero d z h0 <;> rw [flatten_replicate] at hn
  · suffices n = 0 by subst this; exact hn
    obtain ⟨-, ε, hε, -, -, -, hi⟩ := hn
    rw [hi, actInt_wordPow_turn] at h1
    simp only [mul_one, add_zero] at h1
    rcases hε with rfl | rfl <;> simpa using h1
  · suffices n = 0 by subst this; exact hn
    obtain ⟨-, ε, hε, -, -, -, hi⟩ := hn
    rw [hi] at h1
    rcases actInt_wordPow_inverse n (1, 0) with e | e <;> rw [e] at h1 <;>
      rcases hε with rfl | rfl <;> simpa using h1

/-- Two words whose darts have the same ends are similar. -/
theorem sim_of_det₂ (d : D) {w w' : List Move}
    (h0 : det₂ (actInt w (1, 0)) (actInt w' (1, 0)) = 0)
    (h1 : det₂ (actInt w (0, 1)) (actInt w' (0, 1)) = 0) : H.Sim d w' w := by
  set z := wordInv w ++ w' with hz
  have hsim : H.Sim d w' (w ++ z) := by
    simpa [hz] using ((H.sim_append_wordInv d w).append_right w').symm
  obtain ⟨-, ε, hε, -, -, -, hi⟩ := id hsim
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have key : ∀ u, det₂ (actInt w u) (actInt w' u) = ε * det₂ u (actInt z u) := by
    intro u
    rw [hi, actInt_append, ← det₂_actInt w u (actInt z u)]
    simp only [det₂]
    ring
  rw [key, mul_eq_zero, or_iff_right hε0] at h0 h1
  simp only [det₂, one_mul, zero_mul, sub_zero, zero_sub, neg_eq_zero] at h0 h1
  refine hsim.trans ?_
  simpa using Sim.append_left w (H.sim_nil_of_actInt (H.dest d w) z h1 h0)

/-- Naming the same tagged cusp is symmetric. -/
theorem SameTagged.symm {p p' : Tagged} (h : SameTagged p p') : SameTagged p' p :=
  ⟨by rw [det₂_swap, h.1, neg_zero], h.2.symm⟩

/-- Cusps named by the same tagged cusps are at different places together. -/
theorem SameTagged.apart {p p' q : Tagged} (h : SameTagged p p') (hpq : Apart p q) : Apart p' q :=
  fun e => hpq (det₂_eq_zero_trans (u := actInt p'.word (0, 1))
    (by rw [det₂_swap, h.1, neg_zero]) e (actInt_ne_zero _ (by simp)))

/-- Renaming all four cusps does not change the coefficient. -/
theorem Evaluation.coefficient_congr_all {D L P F : Type*} [Field L] {H : Chart D L} [Finite D]
    [CoefficientSemifield P] [Field F] (E : H.Evaluation P F) {d : D}
    {p p' q q' r r' s s' : Tagged} (hp : SameTagged p p') (hq : SameTagged q q')
    (hr : SameTagged r r') (hs : SameTagged s s') (hpq : Apart p q) (hrs : Apart r s)
    (hps : Apart p s) (hqr : Apart q r) :
    E.coefficient d p' q' r' s' = E.coefficient d p q r s := by
  have hp'q := hp.apart hpq
  have hp's := hp.apart hps
  have hr'q := hr.apart hqr.symm
  have hr's := hr.apart hrs
  have e1 : E.coefficient d p' q r' s = E.coefficient d p q r s := by
    rw [← E.coefficient_half_turn d p' q r' s, E.coefficient_congr hr hrs hqr.symm,
      E.coefficient_half_turn d p' q r s, E.coefficient_congr hp hpq hps]
  have hq'r' := hq.apart hr'q.symm
  have hq'p' := hq.apart hp'q.symm
  have e2 : E.coefficient d p' q' r' s' = E.coefficient d p' q r' s := by
    rw [← inv_inj, ← E.coefficient_flip_swap, ← E.coefficient_flip_swap,
      ← E.coefficient_half_turn d q' r' s' p', E.coefficient_congr hs hp's.symm hr's.symm,
      E.coefficient_half_turn d q' r' s p', E.coefficient_congr hq hr'q.symm hp'q.symm]
  rw [e2, e1]

end Chart

/-- Words for the cusps of a lifted triangulation with the map `π` of its corners to the darts of
a chart. -/
structure CuspModel {D L : Type*} [Field L] (H : Chart D L) (G : Type*) {C : Type*} [Group G]
    [CircularOrder C] [MulAction G C] {ι : Type*} (label : Sym2 C → Option ι)
    (π : C × C × C → D) where
  /-- The dart from which the words are read. -/
  base : D
  /-- The word of a cusp. -/
  word : C → List Move
  /-- Cusps are equal exactly when their coordinates are dependent. -/
  det₂_eq_zero_iff : ∀ c c',
    det₂ (actInt (word c) (0, 1)) (actInt (word c') (0, 1)) = 0 ↔ c = c'
  /-- The cyclic order is the negative orientation. -/
  sbtw_iff : ∀ a b c, sbtw a b c ↔
    orientation (actInt (word a) (0, 1)) (actInt (word b) (0, 1)) (actInt (word c) (0, 1)) < 0
  /-- Every corner is reached by a word. -/
  exists_corner_word : ∀ v x y, IsCorner label v x y → ∃ w, H.dest base w = π (v, x, y) ∧
    det₂ (actInt w (1, 0)) (actInt (word v) (0, 1)) = 0 ∧
    det₂ (actInt w (0, 1)) (actInt (word x) (0, 1)) = 0 ∧
    det₂ (actInt w (-1, 1)) (actInt (word y) (0, 1)) = 0
  /-- Deck transformations are words that return to the base dart. -/
  exists_deck_word : ∀ g : G, ∃ γ, H.dest base γ = base ∧ ∀ c,
    det₂ (actInt (γ ++ word c) (0, 1)) (actInt (word (g • c)) (0, 1)) = 0

namespace CuspModel

variable {D L : Type*} [Field L] {H : Chart D L} {G C ι : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {label : Sym2 C → Option ι} {π : C × C × C → D} (M : CuspModel H G label π)

/-- A cusp with a tag, named by its word. -/
def tagged (p : C × Bool) : Tagged where
  word := M.word p.1
  notched := p.2

/-- Different cusps are at different places. -/
theorem apart {p q : C × Bool} (h : p.1 ≠ q.1) : Chart.Apart (M.tagged p) (M.tagged q) :=
  fun e => h ((M.det₂_eq_zero_iff _ _).1 e)

/-- Four cusps in cyclic order cross, whatever their tags. -/
theorem crosses [Finite D] {p q r s : C × Bool} (h1 : sbtw p.1 q.1 r.1)
    (h2 : sbtw r.1 s.1 p.1) :
    H.Crosses M.base (M.tagged p) (M.tagged q) (M.tagged r) (M.tagged s) := by
  obtain ⟨L', hbot, hL⟩ := exists_linearOrder_sbtw p.1
  have := hbot q.1
  have := hbot r.1
  have := hbot s.1
  have h3 : sbtw p.1 q.1 s.1 := by simp only [hL] at *; grind
  have h4 : sbtw q.1 r.1 s.1 := by simp only [hL] at *; grind
  rw [M.sbtw_iff] at h1 h3 h4
  set a := actInt (M.word p.1) (0, 1)
  set b := actInt (M.word q.1) (0, 1)
  set c := actInt (M.word r.1) (0, 1)
  set e := actInt (M.word s.1) (0, 1)
  simp only [orientation] at h1 h3 h4
  have hlen : ∀ u v : C × Bool, H.intLength M.base (M.tagged u) (M.tagged v) =
      H.mult M.base (M.tagged u) * H.mult M.base (M.tagged v) *
        det₂ (actInt (M.word u.1) (0, 1)) (actInt (M.word v.1) (0, 1)) := by
    intro u v
    rw [Chart.intLength, H.intVec_eq, H.intVec_eq]
    simp only [det₂, tagged]
    ring
  have hm := mul_pos (mul_pos (mul_pos (H.mult_pos M.base (M.tagged p))
    (H.mult_pos M.base (M.tagged q))) (H.mult_pos M.base (M.tagged r)))
    (H.mult_pos M.base (M.tagged s))
  have e1 : 0 < det₂ a b * det₂ c e * (det₂ a c * det₂ b e) := by
    have := mul_pos_of_neg_of_neg h1 h4
    rw [det₂_swap a c, det₂_swap b e] at this
    refine pos_of_mul_pos_left (b := det₂ b c ^ 2) ?_ (sq_nonneg _)
    linarith
  have e2 : 0 < det₂ a e * det₂ b c * (det₂ a c * det₂ b e) := by
    have := mul_pos_of_neg_of_neg h1 h3
    rw [det₂_swap a c, det₂_swap a e] at this
    refine pos_of_mul_pos_left (b := det₂ a b ^ 2) ?_ (sq_nonneg _)
    linarith
  constructor <;> simp only [hlen]
  · calc (0 : ℤ) < _ := mul_pos (mul_pos hm hm) e1
      _ = _ := by ring
  · calc (0 : ℤ) < _ := mul_pos (mul_pos hm hm) e2
      _ = _ := by ring

variable [Finite D] {P F : Type*} [CoefficientSemifield P] [Field F] (E : H.Evaluation P F)

/-- The variable of a pair of tagged cusps. -/
noncomputable def clusterVar (p q : C × Bool) : F :=
  E.clusterVar M.base (M.tagged p) (M.tagged q)

/-- The coefficient of a quadrilateral of tagged cusps at its first diagonal. -/
noncomputable def coefficient (p q r s : C × Bool) : P :=
  E.coefficient M.base (M.tagged p) (M.tagged q) (M.tagged r) (M.tagged s)

omit [Finite D] in
/-- The variable is symmetric. -/
theorem clusterVar_comm (p q : C × Bool) : M.clusterVar E q p = M.clusterVar E p q :=
  E.clusterVar_comm _ _ _

omit [Finite D] in
/-- The coefficient does not change under the half turn. -/
theorem coefficient_half_turn (p q r s : C × Bool) :
    M.coefficient E r s p q = M.coefficient E p q r s :=
  E.coefficient_half_turn _ _ _ _ _

omit [Finite D] in
/-- The coefficient at the other diagonal is the inverse. -/
theorem coefficient_flip_swap (p q r s : C × Bool) :
    M.coefficient E q r s p = (M.coefficient E p q r s)⁻¹ :=
  E.coefficient_flip_swap _ _ _ _ _

/-- The exchange relation in a quadrilateral. -/
theorem clusterVar_mul_clusterVar {p q r s : C × Bool} (h1 : sbtw p.1 q.1 r.1)
    (h2 : sbtw r.1 s.1 p.1) :
    M.clusterVar E p r * M.clusterVar E q s =
      (E.coeff (M.coefficient E p q r s) * (M.clusterVar E p q * M.clusterVar E r s) +
        M.clusterVar E p s * M.clusterVar E q r) / E.coeff (M.coefficient E p q r s + 1) :=
  E.clusterVar_mul_clusterVar (M.crosses h1 h2)

/-- The coefficient at `x v` when the cusp `y` of a face `x y v` gives way to `w` by the exchange
of the diagonal `x y`, which comes after `v x` in that face. -/
theorem coefficient_change_next {x w y v : C × Bool} (z : C × Bool) (h1 : sbtw x.1 w.1 y.1)
    (h2 : sbtw y.1 v.1 x.1) :
    M.coefficient E x w v z = M.coefficient E x y v z *
      (M.coefficient E x w y v / (M.coefficient E x w y v + 1)) := by
  have h3 : sbtw y.1 v.1 x.1 ∧ sbtw x.1 w.1 y.1 := ⟨h2, h1⟩
  have key := E.coefficient_flip_right (t := M.tagged z) (M.crosses h3.1 h3.2)
  have hK := M.coefficient_half_turn E x w y v
  rw [← M.coefficient_half_turn E x w v z, ← M.coefficient_half_turn E x y v z, ← hK]
  exact key

/-- The coefficient at `x v` when the cusp `y` of a face `x y v` gives way to `w` by the exchange
of the diagonal `y v`, which comes before `v x` in that face. -/
theorem coefficient_change_prev {x w y v : C × Bool} (z : C × Bool) (h1 : sbtw y.1 w.1 v.1)
    (h2 : sbtw v.1 x.1 y.1) :
    M.coefficient E x w v z = M.coefficient E x y v z * (M.coefficient E y w v x + 1) := by
  have key := E.coefficient_flip_left (t := M.tagged z) (M.crosses h2 h1)
  have hK := M.coefficient_half_turn E y w v x
  rw [← M.coefficient_half_turn E x w v z, ← M.coefficient_half_turn E x y v z, ← hK]
  exact key

omit [Finite D] in
/-- The translate of a named cusp names the translated cusp. -/
theorem exists_translate (g : G) : ∃ γ, H.dest M.base γ = M.base ∧ ∀ p : C × Bool,
    Chart.SameTagged (Chart.translate γ (M.tagged p)) (M.tagged (g • p.1, p.2)) := by
  obtain ⟨γ, hγ, h⟩ := M.exists_deck_word g
  exact ⟨γ, hγ, fun p => ⟨h p.1, rfl⟩⟩

/-- The variable is invariant under deck transformations. -/
theorem clusterVar_smul (g : G) {p q : C × Bool} (h : p.1 ≠ q.1) :
    M.clusterVar E (g • p.1, p.2) (g • q.1, q.2) = M.clusterVar E p q := by
  obtain ⟨γ, hγ, hs⟩ := M.exists_translate g
  have hab : Chart.Apart (Chart.translate γ (M.tagged p)) (Chart.translate γ (M.tagged q)) := by
    intro e
    apply M.apart h
    simpa [Chart.translate, actInt_append, det₂_actInt] using e
  have hab' : Chart.Apart (Chart.translate γ (M.tagged q)) (M.tagged (g • p.1, p.2)) :=
    fun e => h (MulAction.injective g ((M.det₂_eq_zero_iff _ _).1
      (det₂_eq_zero_trans (hs q).1 e (actInt_ne_zero _ (by simp)))).symm)
  rw [clusterVar, clusterVar, ← E.clusterVar_translate hγ (M.apart h),
    ← E.clusterVar_congr (hs p) hab, E.clusterVar_comm, E.clusterVar_comm _ (Chart.translate γ _),
    E.clusterVar_congr (hs q) hab']

/-- The coefficient is invariant under deck transformations. -/
theorem coefficient_smul (g : G) {p q r s : C × Bool} (hpq : p.1 ≠ q.1) (hrs : r.1 ≠ s.1)
    (hps : p.1 ≠ s.1) (hqr : q.1 ≠ r.1) :
    M.coefficient E (g • p.1, p.2) (g • q.1, q.2) (g • r.1, r.2) (g • s.1, s.2) =
      M.coefficient E p q r s := by
  obtain ⟨γ, hγ, h⟩ := M.exists_translate g
  have key : ∀ {u v : C × Bool}, u.1 ≠ v.1 →
      Chart.Apart (Chart.translate γ (M.tagged u)) (Chart.translate γ (M.tagged v)) := by
    intro u v huv e
    apply M.apart huv
    simpa [Chart.translate, actInt_append, det₂_actInt] using e
  rw [coefficient, coefficient, E.coefficient_congr_all (h p) (h q) (h r) (h s) (key hpq) (key hrs)
    (key hps) (key hqr), E.coefficient_translate hγ (M.apart hpq) (M.apart hrs) (M.apart hps)
    (M.apart hqr)]

/-- The variable at a lifted edge is that of the edge. -/
theorem clusterVar_side {v x y : C} (h : IsCorner label v x y) :
    M.clusterVar E (v, false) (x, false) = E.normalized (H.x (π (v, x, y))) := by
  obtain ⟨w, hw, h0, h1, -⟩ := M.exists_corner_word v x y h
  obtain ⟨⟨m, hm, hlen⟩, -⟩ := H.exists_length_side M.base w
  have hvx : Chart.Apart ⟨w ++ [.glue], false⟩ ⟨w, false⟩ := by
    simp only [Chart.Apart, actInt_append, det₂_actInt]
    simp [actInt, det₂]
  have hv : Chart.SameTagged ⟨w ++ [.glue], false⟩ (M.tagged (v, false)) := by
    refine ⟨?_, rfl⟩
    have := actInt_linear w (-1) 0 (1, 0) (1, 0)
    simp only [tagged, actInt_append]
    simp [actInt] at this ⊢
    rw [this]
    simp only [det₂] at h0 ⊢
    linear_combination -h0
  have hx : Chart.SameTagged ⟨w, false⟩ (M.tagged (x, false)) := ⟨h1, rfl⟩
  rw [clusterVar, E.clusterVar_comm, E.clusterVar_congr hx (hv.apart hvx).symm, E.clusterVar_comm,
    E.clusterVar_congr hv hvx, Chart.Evaluation.clusterVar, hlen,
    E.normalized_mul (H.mono_le hm) (H.x_mem _), E.normalized_mono hm, one_mul, hw]

/-- The coefficient of a lifted square is that of its diagonal. -/
theorem coefficient_square {v x y z : C} (h : IsCorner label v x y) (h' : IsCorner label x v z) :
    M.coefficient E (x, false) (y, false) (v, false) (z, false) =
      E.toP (H.y (π (v, x, y))) := by
  obtain ⟨w, hw, h0, h1, h2⟩ := M.exists_corner_word v x y h
  obtain ⟨w', -, k0, k1, k2⟩ := M.exists_corner_word x v z h'
  -- the word of the corner across the side
  have hstart : det₂ (actInt (w ++ [.glue]) (1, 0)) (actInt w' (1, 0)) = 0 := by
    rw [actInt_append, show actInt [Move.glue] (1, 0) = ((0 : ℤ), (1 : ℤ)) by simp [actInt]]
    exact det₂_eq_zero_trans (u := actInt (M.word x) (0, 1)) (by rw [det₂_swap, h1, neg_zero])
      (by rw [det₂_swap, k0, neg_zero]) (actInt_ne_zero _ (by simp))
  have hneg : det₂ (actInt (w ++ [.glue]) (0, 1)) (actInt (M.word v) (0, 1)) = 0 := by
    have := actInt_linear w (-1) 0 (1, 0) (1, 0)
    simp only [actInt_append]
    simp [actInt] at this ⊢
    rw [this]
    simp only [det₂] at h0 ⊢
    linear_combination -h0
  have hend : det₂ (actInt (w ++ [.glue]) (0, 1)) (actInt w' (0, 1)) = 0 :=
    det₂_eq_zero_trans (u := actInt (M.word v) (0, 1)) (by rw [det₂_swap, hneg, neg_zero])
      (by rw [det₂_swap, k1, neg_zero]) (actInt_ne_zero _ (by simp))
  obtain ⟨-, ε, hε, -, -, -, hsim⟩ := H.sim_of_det₂ M.base hstart hend
  have hx : Chart.SameTagged ⟨w, false⟩ (M.tagged (x, false)) := ⟨h1, rfl⟩
  have hv : Chart.SameTagged ⟨w ++ [.glue], false⟩ (M.tagged (v, false)) := ⟨hneg, rfl⟩
  have hy : Chart.SameTagged ⟨w ++ [.rot], false⟩ (M.tagged (y, false)) :=
    ⟨by simpa [tagged, actInt_append, actInt] using h2, rfl⟩
  have hz : Chart.SameTagged ⟨w ++ [.glue, .rot], false⟩ (M.tagged (z, false)) := by
    refine ⟨?_, rfl⟩
    rw [hsim] at k2
    simp only [tagged, actInt_append, det₂] at k2 ⊢
    simp only [actInt] at k2 ⊢
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
    refine mul_left_cancel₀ hε0 ?_
    simpa [mul_sub, mul_assoc] using k2
  -- the four lengths
  set e := H.dest M.base w with he
  have hlen : ∀ u u' : List Move,
      det₂ (actInt u (0, 1)) (actInt u' (0, 1)) = 1 →
        H.length M.base ⟨w ++ u, false⟩ ⟨w ++ u', false⟩ =
          H.x e * H.weight M.base w * det₂ (H.act e u (0, 1)) (H.act e u' (0, 1)) := by
    intro u u' hd
    have hi : H.intLength M.base ⟨w ++ u, false⟩ ⟨w ++ u', false⟩ = 1 := by
      simp [Chart.intLength, Chart.intVec, Chart.mult, actInt_append, det₂_actInt, hd]
    have hb := H.x_ne_zero M.base
    rw [Chart.length, hi, Chart.signedLength, H.vec_eq, H.vec_eq]
    simp only [Chart.endVec, Bool.false_eq_true, if_false]
    rw [H.act_append, H.act_append, H.det₂_act, ← he]
    simp
    field_simp
  have ap : ∀ u u' : List Move, det₂ (actInt u (0, 1)) (actInt u' (0, 1)) ≠ 0 →
      Chart.Apart ⟨w ++ u, false⟩ ⟨w ++ u', false⟩ := fun u u' hd => by
    simpa [Chart.Apart, actInt_append, det₂_actInt] using hd
  rw [coefficient, E.coefficient_congr_all hx hy hv hz
    (by simpa using ap [] [.rot] (by simp [actInt, det₂]))
    (ap [.glue] [.glue, .rot] (by simp [actInt, det₂]))
    (by simpa using ap [] [.glue, .rot] (by simp [actInt, det₂]))
    (ap [.rot] [.glue] (by simp [actInt, det₂]))]
  have e1 := hlen [] [.rot] (by simp [actInt, det₂])
  have e2 := hlen [.glue] [.glue, .rot] (by simp [actInt, det₂])
  have e3 := hlen [] [.glue, .rot] (by simp [actInt, det₂])
  have e4 := hlen [.rot] [.glue] (by simp [actInt, det₂])
  simp only [List.append_nil] at e1 e3
  simp only [Chart.Evaluation.coefficient, e1, e2, e3, e4]
  set W := H.x e * H.weight M.base w with hW
  have hWm : W ∈ H.pos := H.pos.mul_mem (H.x_mem _) (H.mono_le (H.weight_mem _ _))
  have hA := H.cornerA_mem e
  have hB := H.cornerB_mem e
  have hA' := H.cornerA_mem (H.glue e)
  have hB' := H.cornerB_mem (H.glue e)
  have hy' := H.mono_le (H.y_mem e)
  have hdiv : ∀ a b : D, E.toP (H.x a / H.x b) = 1 := fun a b => by
    have := E.toP_mul (H.x_div_x_mem a b).1 (H.x_mem b)
    rwa [div_mul_cancel₀ _ (H.x_ne_zero b), E.toP_x, E.toP_x, mul_one, eq_comm] at this
  simp only [Chart.act, det₂]
  simp only [zero_mul, one_mul, mul_one, mul_zero, zero_add, sub_zero,
    neg_zero, neg_neg, neg_mul, mul_neg, sub_neg_eq_add]
  rw [E.toP_mul hWm hA.1, E.toP_mul hWm (H.pos.mul_mem hy' hA'.1), E.toP_mul hy' hA'.1,
    E.toP_mul hWm hB'.1, E.toP_mul hWm hB.1, show E.toP (H.cornerA e) = 1 from hdiv _ _,
    show E.toP (H.cornerA (H.glue e)) = 1 from hdiv _ _,
    show E.toP (H.cornerB (H.glue e)) = 1 from hdiv _ _,
    show E.toP (H.cornerB e) = 1 from hdiv _ _, ← hw]
  simp only [mul_one]
  rw [div_eq_iff_eq_mul]
  ac_rfl

end CuspModel

end Cluster.Farey
