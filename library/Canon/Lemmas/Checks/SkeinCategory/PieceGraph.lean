/-
Ribbon graphs put together from pieces of ribbons joined end to end.
-/
import Canon.Lemmas.RibbonGraph.Assembly

/-!
# The ribbon graph of pieces joined end to end

Pieces of ribbons, some of whose bases are joined in pairs, form a ribbon graph: its ribbons are
the chains of pieces. `RibbonGraphB.Assembly` has this for pieces that lie in the cube. Here the
pieces lie nowhere, so that the ribbon graph is available for pieces over any surface.

## Main definitions

* `Checks.SkeinCategory.PieceGraph`: directed and coloured pieces of ribbons, joined end to end and
  attached to coupons.
* `Checks.SkeinCategory.PieceGraph.graph`: the ribbon graph that they form.
* `Checks.SkeinCategory.PieceGraph.colouring`: its colouring.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

namespace Checks.SkeinCategory

open RibbonGraphB RibbonGraphB.Chain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Coupons `c : K` and pieces of ribbons `p : P`. The pieces are directed and coloured. Some of
their bases are joined in pairs by the matching `J`, with the same colour and direction on both
sides; other bases are attached to the coupons, and the remaining ones are free. -/
structure PieceGraph (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (P K : Type) where
  /-- The matching of the joined bases. -/
  J : Matching P
  /-- The directions of the pieces. -/
  dir : P → Bool
  /-- The colours of the pieces. -/
  col : P → C
  /-- The bases attached to the bottom or top base of a coupon, in order. -/
  legs : K → Bool → List (P × Bool)
  /-- The colours of the coupons. -/
  arrow : K → Arrow C
  legs_nodup : ∀ c top, (legs c top).Nodup
  legs_disjoint : ∀ c top c' top', (c, top) ≠ (c', top') → (legs c top).Disjoint (legs c' top')
  legs_unmatched : ∀ c top, ∀ z ∈ legs c top, J.mate z = z
  mate_col : ∀ z, col (J.mate z).1 = col z.1
  mate_dir : ∀ z, J.mate z ≠ z →
    (dir (J.mate z).1 == !(J.mate z).2) = (dir z.1 == z.2)
  arrow_left : ∀ c, (arrow c).left = tensorList ((legs c false).map (pieceColour dir col true))
  arrow_right : ∀ c, (arrow c).right = tensorList ((legs c true).map (pieceColour dir col false))

namespace PieceGraph

variable {P K : Type} [Finite P] (T : PieceGraph C P K)

/-! ### The chains -/

/-- Whether a piece is run through in its direction when it is traversed from the base
`x.2`. -/
def fwd (x : P × Bool) : Bool :=
  T.dir x.1 == !x.2

/-- All pieces of a chain have the colour of the first one. -/
theorem col_piece (R : T.J.Chain) (j : ℕ) :
    T.col (T.J.piece R j).1 = T.col (T.J.start R).1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [T.J.piece_succ, T.mate_col]
    exact ih

/-- A chain runs through all its pieces in their directions, or through all of them against their
directions. -/
theorem fwd_piece (R : T.J.Chain) {j : ℕ} (hj : j < T.J.len R) :
    T.fwd (T.J.piece R j) = T.fwd (T.J.start R) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := T.J.mate_turn_piece_ne (R := R) (j := j) (Or.inl hj)
    have h2 := T.mate_dir _ h1
    rw [T.J.piece_succ, ← ih (by omega)]
    unfold fwd
    rw [h2]
    simp [turn]

/-- The chains of pieces, numbered. -/
noncomputable def chain (r : Fin (Nat.card T.J.Chain)) : T.J.Chain :=
  (Finite.equivFin _).symm r

/-- The number of a chain. -/
noncomputable def idx (R : T.J.Chain) : Fin (Nat.card T.J.Chain) :=
  Finite.equivFin _ R

/-- The chain with the number of `R` is `R`. -/
@[simp]
theorem chain_idx (R : T.J.Chain) : T.chain (T.idx R) = R :=
  Equiv.symm_apply_apply _ _

/-- The number of the `r`-th chain is `r`. -/
@[simp]
theorem idx_chain (r : Fin (Nat.card T.J.Chain)) : T.idx (T.chain r) = r :=
  Equiv.apply_symm_apply _ _

open Classical in
/-- The base of a ribbon at an unmatched base of a piece: the bottom base if the piece is the
first one of its chain, traversed from that base, and the top base otherwise. -/
noncomputable def endMap (z : P × Bool) : Fin (Nat.card T.J.Chain) × Bool :=
  (T.idx (T.J.chainOf z), decide (z ≠ T.J.piece (T.J.chainOf z) 0))

open Classical in
/-- An unmatched base is the beginning or the end of its chain, and it becomes the bottom or the top
base of the ribbon accordingly. -/
theorem endMap_cases {z : P × Bool} (hz : T.J.mate z = z) :
    (z = T.J.piece (T.J.chainOf z) 0 ∧ T.endMap z = (T.idx (T.J.chainOf z), false)) ∨
      (z = turn (T.J.piece (T.J.chainOf z) (T.J.len (T.J.chainOf z) - 1)) ∧
        T.endMap z = (T.idx (T.J.chainOf z), true)) := by
  rcases T.J.eq_piece_of_mate_eq hz with h | h
  · refine Or.inl ⟨h, ?_⟩
    unfold endMap
    rw [decide_eq_false (not_not.2 h)]
  · refine Or.inr ⟨h, ?_⟩
    have hne : z ≠ T.J.piece (T.J.chainOf z) 0 := fun h0 =>
      T.J.turn_piece_last_ne_piece_zero (T.J.chainOf z) (h.symm.trans h0)
    unfold endMap
    rw [decide_eq_true hne]

/-- Different unmatched bases of pieces become different bases of ribbons. -/
theorem endMap_inj {z z' : P × Bool} (hz : T.J.mate z = z) (hz' : T.J.mate z' = z')
    (h : T.endMap z = T.endMap z') : z = z' := by
  have hR : T.J.chainOf z = T.J.chainOf z' :=
    (Finite.equivFin _).injective (congrArg Prod.fst h)
  rcases T.endMap_cases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases T.endMap_cases hz' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact h1.trans ((by rw [hR] : T.J.piece (T.J.chainOf z) 0 = _).trans h1'.symm)
  · have := congrArg Prod.snd (h2.symm.trans (h.trans h2'))
    simp at this
  · have := congrArg Prod.snd (h2.symm.trans (h.trans h2'))
    simp at this
  · exact h1.trans ((by rw [hR] : turn (T.J.piece (T.J.chainOf z) _) = _).trans h1'.symm)

/-- If a point of the `j`-th piece of a chain is an unmatched base of that piece, it is the
corresponding base of the ribbon. -/
theorem endMap_of_param (r : Fin (Nat.card T.J.Chain)) {j : ℕ} (hj : j < T.J.len (T.chain r))
    {u : ℝ} {e' : Bool}
    (hz : T.J.mate ((T.J.piece (T.chain r) j).1, e') = ((T.J.piece (T.chain r) j).1, e'))
    (hw : (if (T.J.piece (T.chain r) j).2 then 1 - u else u) = level e') :
    ∃ e, T.endMap ((T.J.piece (T.chain r) j).1, e') = (r, e) ∧
      (j + u) / (T.J.len (T.chain r) : ℝ) = level e := by
  have hc : T.J.chainOf ((T.J.piece (T.chain r) j).1, e') = T.chain r := by
    rcases eq_or_eq_turn_of_fst_eq (x := ((T.J.piece (T.chain r) j).1, e'))
      (y := T.J.piece (T.chain r) j) rfl with h | h
    · rw [h, T.J.chainOf_piece]
    · rw [h, T.J.chainOf_turn, T.J.chainOf_piece]
  have hLpos := T.J.len_pos (T.chain r)
  have hLr : (0 : ℝ) < (T.J.len (T.chain r) : ℝ) := by exact_mod_cast hLpos
  rcases T.endMap_cases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hc] at h1 h2
    rw [T.idx_chain] at h2
    refine ⟨false, h2, ?_⟩
    have hfst : (T.J.piece (T.chain r) j).1 = (T.J.piece (T.chain r) 0).1 := by
      have := congrArg Prod.fst h1
      exact this
    have hj0 : j = 0 := T.J.piece_fst_injective _ hj hLpos hfst
    subst hj0
    have he : e' = (T.J.piece (T.chain r) 0).2 := congrArg Prod.snd h1
    rcases eq_zero_or_one_of_eq_level hw with ⟨-, hu0⟩ | ⟨he', -⟩
    · rw [hu0]
      simp [level]
    · exfalso
      rw [he] at he'
      cases h : (T.J.piece (T.chain r) 0).2 <;> simp [h] at he'
  · rw [hc] at h1 h2
    rw [T.idx_chain] at h2
    refine ⟨true, h2, ?_⟩
    have hfst : (T.J.piece (T.chain r) j).1 =
        (T.J.piece (T.chain r) (T.J.len (T.chain r) - 1)).1 := by
      have := congrArg Prod.fst h1
      exact this
    have hj1 : j = T.J.len (T.chain r) - 1 :=
      T.J.piece_fst_injective _ hj (by omega) hfst
    have he : e' = !(T.J.piece (T.chain r) (T.J.len (T.chain r) - 1)).2 := congrArg Prod.snd h1
    rcases eq_zero_or_one_of_eq_level hw with ⟨he', -⟩ | ⟨-, hu1⟩
    · exfalso
      rw [hj1, he] at he'
      cases h : (T.J.piece (T.chain r) (T.J.len (T.chain r) - 1)).2 <;> simp [h] at he'
    · rw [hu1, hj1, Nat.cast_sub hLpos]
      simp only [Nat.cast_one, sub_add_cancel, level, if_true]
      exact div_self hLr.ne'

/-- The parameter on a piece that corresponds, near an unmatched base `z` of the piece, to the
parameter `s` of the ribbon. -/
noncomputable def endPar (z : P × Bool) (s : ℝ) : ℝ :=
  fromEnd z.2 ((T.J.len (T.J.chainOf z) : ℝ) * toEnd (T.endMap z).2 s)

/-- At the base of the ribbon, the parameter on the piece is that of the base `z`. -/
theorem endPar_level (z : P × Bool) : T.endPar z (level (T.endMap z).2) = level z.2 := by
  rw [endPar, toEnd_level, mul_zero, fromEnd_zero]

/-- The derivative of the parameter on the piece is the number of pieces of the chain, up to a sign
that depends on the two bases. -/
theorem hasDerivAt_endPar (z : P × Bool) (s : ℝ) :
    HasDerivAt (T.endPar z)
      (outward z.2 * ((T.J.len (T.J.chainOf z) : ℝ) * outward (T.endMap z).2)) s := by
  have h1 := HasDerivAt.const_mul (T.J.len (T.J.chainOf z) : ℝ)
    (hasDerivAt_toEnd (T.endMap z).2 s)
  have h2 := (hasDerivAt_fromEnd z.2 ((T.J.len (T.J.chainOf z) : ℝ) * toEnd (T.endMap z).2 s))
  have h3 : HasDerivAt (T.endPar z)
      (((T.J.len (T.J.chainOf z) : ℝ) * outward (T.endMap z).2) • outward z.2) s :=
    h2.scomp s h1
  rw [smul_eq_mul, mul_comm] at h3
  exact h3

/-- The parameter on the piece is a continuous function of the parameter of the ribbon. -/
theorem continuous_endPar (z : P × Bool) : Continuous (T.endPar z) :=
  (continuous_fromEnd z.2).comp (continuous_const.mul (continuous_toEnd _))

/-- For parameters of the ribbon in `[0, 1]` near its base, the parameter on the piece lies in
`[0, 1]` too. -/
theorem eventually_endPar_mem (z : P × Bool) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level (T.endMap z).2), T.endPar z s ∈ Icc (0 : ℝ) 1 := by
  have hLpos := T.J.len_pos (T.J.chainOf z)
  have hLr : (0 : ℝ) < (T.J.len (T.J.chainOf z) : ℝ) := by exact_mod_cast hLpos
  have hc : Continuous fun s : ℝ => (T.J.len (T.J.chainOf z) : ℝ) * toEnd (T.endMap z).2 s :=
    continuous_const.mul (continuous_toEnd _)
  have h0 : (-1 : ℝ) < (T.J.len (T.J.chainOf z) : ℝ) * toEnd (T.endMap z).2
      (level (T.endMap z).2) := by
    rw [toEnd_level, mul_zero]
    norm_num
  have h1 : ∀ᶠ s in 𝓝 (level (T.endMap z).2),
      (-1 : ℝ) < (T.J.len (T.J.chainOf z) : ℝ) * toEnd (T.endMap z).2 s :=
    hc.continuousAt.eventually (lt_mem_nhds h0)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs'
  apply fromEnd_mem
  refine ⟨hs.le, ?_⟩
  have := (toEnd_mem (e := (T.endMap z).2) hs').2
  exact mul_nonpos_of_nonneg_of_nonpos hLr.le this

/-- Near an unmatched base of a piece, the curve of the chain is the curve of the piece. -/
theorem merged_eventually_eq_endPar {E : Type*} {γ : P → ℝ → E} (hγ : T.J.Fits γ)
    {z : P × Bool} (hz : T.J.mate z = z) :
    ∀ᶠ s in 𝓝 (level (T.endMap z).2),
      T.J.merged γ (T.J.chainOf z) s = γ z.1 (T.endPar z s) := by
  have hLpos := T.J.len_pos (T.J.chainOf z)
  have hLr : (0 : ℝ) < (T.J.len (T.J.chainOf z) : ℝ) := by exact_mod_cast hLpos
  unfold endPar
  rcases T.endMap_cases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    have h3 := hγ.merged_eventually_eq_piece (T.J.chainOf z) hLpos (u := 0)
      ⟨le_rfl, zero_le_one⟩
    have e0 : (((0 : ℕ) : ℝ) + 0) / (T.J.len (T.J.chainOf z) : ℝ) = level false := by
      simp [level]
    rw [e0] at h3
    filter_upwards [h3] with s hs
    rw [hs, ← h1, trav_eq_fromEnd]
    congr 2
    simp [toEnd, level, outward]
  · rw [h2]
    have h3 := hγ.merged_eventually_eq_piece (T.J.chainOf z)
      (j := T.J.len (T.J.chainOf z) - 1) (by omega) (u := 1) ⟨zero_le_one, le_rfl⟩
    have e0 : (((T.J.len (T.J.chainOf z) - 1 : ℕ) : ℝ) + 1) / (T.J.len (T.J.chainOf z) : ℝ) =
        level true := by
      rw [Nat.cast_sub hLpos]
      simp only [Nat.cast_one, sub_add_cancel, level, if_true]
      exact div_self hLr.ne'
    rw [e0] at h3
    have h1' : T.J.piece (T.J.chainOf z) (T.J.len (T.J.chainOf z) - 1) = turn z := by
      have := congrArg turn h1
      rw [turn_turn] at this
      exact this.symm
    filter_upwards [h3] with s hs
    rw [hs, h1', trav_turn, trav_eq_fromEnd]
    congr 2
    rw [Nat.cast_sub hLpos]
    simp only [toEnd, level, outward, if_true, Nat.cast_one]
    ring

/-- The base of a piece of a chain that is joined to another piece: the other piece is the
neighbour in the chain, and the two bases are at the same time of the chain, or at the times
`0` and `1` of a cycle. -/
theorem exists_piece_of_mate (R : T.J.Chain) {j : ℕ} (hj : j < T.J.len R) {u : ℝ} {e : Bool}
    (hw : (if (T.J.piece R j).2 then 1 - u else u) = level e) {z' : P × Bool}
    (hm : T.J.mate ((T.J.piece R j).1, e) = z') (hne : ((T.J.piece R j).1, e) ≠ z') :
    ∃ i < T.J.len R, ∃ v : ℝ, (T.J.piece R i).1 = z'.1 ∧
      (if (T.J.piece R i).2 then 1 - v else v) = level z'.2 ∧
      ((j + u) / (T.J.len R : ℝ) = (i + v) / (T.J.len R : ℝ) ∨
        (¬T.J.IsPath R ∧ |(j + u) / (T.J.len R : ℝ) - (i + v) / (T.J.len R : ℝ)| = 1)) := by
  have hLpos := T.J.len_pos R
  have hLr : (0 : ℝ) < (T.J.len R : ℝ) := by exact_mod_cast hLpos
  have hlev : ∀ b : Bool, (if b then (1 : ℝ) - 0 else 0) = level b := by
    intro b; cases b <;> simp [level]
  have hlev' : ∀ b : Bool, (if b then (1 : ℝ) - 1 else 1) = level (!b) := by
    intro b; cases b <;> simp [level]
  rcases eq_zero_or_one_of_eq_level hw with ⟨he, hu0⟩ | ⟨he, hu1⟩
  · have hx : ((T.J.piece R j).1, e) = T.J.piece R j := by rw [he]
    rw [hx] at hm hne
    rcases T.J.mate_piece_eq (by rw [hm]; exact hne.symm) with ⟨hj1, h⟩ | ⟨hpath, hj0, h⟩
    · rw [hm] at h
      refine ⟨j - 1, by omega, 1, by rw [h]; rfl, by rw [h]; exact hlev' _, Or.inl ?_⟩
      rw [hu0, Nat.cast_sub hj1]
      simp
    · subst hj0
      rw [hm] at h
      refine ⟨T.J.len R - 1, by omega, 1, by rw [h]; rfl, by rw [h]; exact hlev' _,
        Or.inr ⟨hpath, ?_⟩⟩
      rw [hu0, Nat.cast_sub hLpos]
      simp only [Nat.cast_zero, add_zero, zero_div, Nat.cast_one, sub_add_cancel, zero_sub,
        abs_neg]
      rw [div_self hLr.ne', abs_one]
  · have hx : ((T.J.piece R j).1, e) = turn (T.J.piece R j) := by rw [he]; rfl
    rw [hx] at hm hne
    rcases T.J.mate_turn_piece_eq hj (by rw [hm]; exact hne.symm) with ⟨hj1, h⟩ | ⟨hpath, hj1, h⟩
    · rw [hm] at h
      refine ⟨j + 1, hj1, 0, by rw [h], by rw [h]; exact hlev _, Or.inl ?_⟩
      rw [hu1]
      push_cast
      ring
    · rw [hm] at h
      refine ⟨0, hLpos, 0, by rw [h], by rw [h]; exact hlev _, Or.inr ⟨hpath, ?_⟩⟩
      rw [hu1]
      have : (j : ℝ) + 1 = (T.J.len R : ℝ) := by exact_mod_cast hj1
      rw [this, div_self hLr.ne']
      simp

/-- The colour of a ribbon: the colour of the pieces of its chain. -/
noncomputable def ribbonCol (r : Fin (Nat.card T.J.Chain)) : C :=
  T.col (T.J.start (T.chain r)).1

/-- The ribbon that contains a piece has the colour of the piece. -/
theorem ribbonCol_endMap (z : P × Bool) : T.ribbonCol (T.endMap z).1 = T.col z.1 := by
  have hc : T.chain (T.endMap z).1 = T.J.chainOf z := T.chain_idx _
  unfold ribbonCol
  rw [hc]
  obtain ⟨j, -, h | h⟩ := T.J.exists_piece z
  · have h1 : z.1 = (T.J.piece (T.J.chainOf z) j).1 := congrArg Prod.fst h
    rw [h1, T.col_piece]
  · have h1 : z.1 = (T.J.piece (T.J.chainOf z) j).1 := by
      have := congrArg Prod.fst h
      exact this
    rw [h1, T.col_piece]

/-! ### The ribbon graph of the chains -/

variable [Finite K]

open Classical in
/-- The ribbon graph formed by the chains of pieces and the coupons. -/
noncomputable abbrev graph : RibbonGraphB where
  ribbons := Nat.card T.J.Chain
  coupons := Nat.card K
  dir r := T.fwd (T.J.start (T.chain r))
  annular r := decide (¬T.J.IsPath (T.chain r))
  legs c top := (T.legs ((Finite.equivFin K).symm c) top).map T.endMap
  legs_nodup c top := (T.legs_nodup _ _).map_on fun z hz z' hz' h =>
    T.endMap_inj (T.legs_unmatched _ _ z hz) (T.legs_unmatched _ _ z' hz') h
  legs_disjoint c top c' top' hne := by
    intro b hb hb'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
    obtain ⟨z', hz', hzz⟩ := List.mem_map.1 hb'
    have := T.endMap_inj (T.legs_unmatched _ _ z' hz') (T.legs_unmatched _ _ z hz) hzz
    subst this
    refine T.legs_disjoint ((Finite.equivFin K).symm c) top ((Finite.equivFin K).symm c') top'
      ?_ hz hz'
    intro h
    apply hne
    rw [(Finite.equivFin K).symm.injective (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  annular_not_leg r e c top hr hmem := by
    obtain ⟨z, hz, hzr⟩ := List.mem_map.1 hmem
    have hpath := T.J.isPath_of_mate_eq (T.legs_unmatched _ _ z hz)
    have hr' : T.idx (T.J.chainOf z) = r := congrArg Prod.fst hzr
    rw [← hr', T.chain_idx] at hr
    simp [hpath] at hr

/-- A ribbon is an annulus exactly when its chain is a cycle. -/
theorem annular_iff (r : Fin (Nat.card T.J.Chain)) :
    T.graph.annular r = true ↔ ¬T.J.IsPath (T.chain r) := by
  simp

/-- A base of a piece that is joined to nothing: not to another piece and not to a coupon. -/
def OuterFree (z : P × Bool) : Prop :=
  T.J.mate z = z ∧ ∀ c top, z ∉ T.legs c top

/-- A base of a piece that is joined to nothing becomes a free base of the ribbon graph. -/
theorem isFree_endMap {z : P × Bool} (hz : T.OuterFree z) : T.graph.IsFree (T.endMap z) := by
  refine ⟨?_, fun c top hmem => ?_⟩
  · have hpath := T.J.isPath_of_mate_eq hz.1
    have h1 : ¬(T.graph.annular (T.idx (T.J.chainOf z)) = true) := by
      rw [T.annular_iff, T.chain_idx]
      exact not_not.2 hpath
    show T.graph.annular (T.idx (T.J.chainOf z)) = false
    simpa using h1
  · obtain ⟨z', hz', hzz⟩ := List.mem_map.1 hmem
    have := T.endMap_inj (T.legs_unmatched _ _ z' hz') hz.1 hzz
    subst this
    exact hz.2 _ _ hz'

/-- Every free base of the ribbon graph comes from a base of a piece that is joined to nothing. -/
theorem exists_outerFree_of_isFree {b : Fin (Nat.card T.J.Chain) × Bool}
    (hb : T.graph.IsFree b) : ∃ z, T.OuterFree z ∧ T.endMap z = b := by
  obtain ⟨r, e⟩ := b
  have hpath : T.J.IsPath (T.chain r) := by
    by_contra h
    have h1 := (T.annular_iff r).2 h
    have h2 : T.graph.annular r = false := hb.1
    rw [h2] at h1
    exact Bool.false_ne_true h1
  have key : ∃ z, T.J.mate z = z ∧ T.endMap z = (r, e) := by
    cases e
    · have hm : T.J.mate (T.J.piece (T.chain r) 0) = T.J.piece (T.chain r) 0 := hpath
      refine ⟨T.J.piece (T.chain r) 0, hm, ?_⟩
      have hc : T.J.chainOf (T.J.piece (T.chain r) 0) = T.chain r := T.J.chainOf_piece _ _
      rcases T.endMap_cases hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [h2, hc, T.idx_chain]
      · rw [hc] at h1
        exact absurd h1.symm (T.J.turn_piece_last_ne_piece_zero _)
    · have hm := T.J.mate_turn_piece_last hpath
      refine ⟨turn (T.J.piece (T.chain r) (T.J.len (T.chain r) - 1)), hm, ?_⟩
      have hc : T.J.chainOf (turn (T.J.piece (T.chain r) (T.J.len (T.chain r) - 1))) =
          T.chain r := by
        rw [T.J.chainOf_turn, T.J.chainOf_piece]
      rcases T.endMap_cases hm with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [hc] at h1
        exact absurd h1 (T.J.turn_piece_last_ne_piece_zero _)
      · rw [h2, hc, T.idx_chain]
  obtain ⟨z, hz, hze⟩ := key
  refine ⟨z, ⟨hz, fun c top hmem => ?_⟩, hze⟩
  apply hb.2 (Finite.equivFin K c) top
  rw [← hze]
  have h1 : (Finite.equivFin K).symm (Finite.equivFin K c) = c := Equiv.symm_apply_apply _ _
  have h2 : T.endMap z ∈
      (T.legs ((Finite.equivFin K).symm (Finite.equivFin K c)) top).map T.endMap := by
    rw [h1]
    exact List.mem_map_of_mem hmem
  exact h2

/-- At an unmatched base the ribbon is directed upwards exactly when the piece is. -/
theorem upward_endMap {z : P × Bool} (hz : T.J.mate z = z) (below : Bool) :
    T.graph.upward (T.endMap z) below = ((z.2 == T.dir z.1) == below) := by
  have hLpos := T.J.len_pos (T.J.chainOf z)
  unfold RibbonGraphB.upward
  rcases T.endMap_cases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    simp only
    rw [T.chain_idx]
    have h3 : T.fwd (T.J.start (T.J.chainOf z)) = (T.dir z.1 == !z.2) := by
      conv_rhs => rw [h1]
      rfl
    rw [h3]
    cases z.2 <;> cases T.dir z.1 <;> rfl
  · rw [h2]
    simp only
    rw [T.chain_idx, ← T.fwd_piece (T.J.chainOf z) (j := T.J.len (T.J.chainOf z) - 1) (by omega)]
    have h3 : T.fwd (T.J.piece (T.J.chainOf z) (T.J.len (T.J.chainOf z) - 1)) =
        (T.dir z.1 == z.2) := by
      conv_rhs => rw [h1]
      simp [fwd, turn]
    rw [h3]
    cases z.2 <;> cases T.dir z.1 <;> rfl

/-- At an unmatched base the ribbon contributes the same object to a coupon as the piece. -/
theorem legColour_endMap {z : P × Bool} (hz : T.J.mate z = z) (below : Bool) :
    T.graph.legColour T.ribbonCol below (T.endMap z) = pieceColour T.dir T.col below z := by
  unfold RibbonGraphB.legColour pieceColour
  rw [T.upward_endMap hz, T.ribbonCol_endMap]

/-- The bottom base of a coupon carries the source of the colour of the coupon. -/
theorem baseColour_false (c : Fin (Nat.card K)) :
    T.graph.baseColour T.ribbonCol c false = (T.arrow ((Finite.equivFin K).symm c)).left := by
  rw [T.arrow_left]
  unfold RibbonGraphB.baseColour
  show tensorList (((T.legs ((Finite.equivFin K).symm c) false).map T.endMap).map _) = _
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro z hz
  exact T.legColour_endMap (T.legs_unmatched _ _ z hz) _

/-- The top base of a coupon carries the target of the colour of the coupon. -/
theorem baseColour_true (c : Fin (Nat.card K)) :
    T.graph.baseColour T.ribbonCol c true = (T.arrow ((Finite.equivFin K).symm c)).right := by
  rw [T.arrow_right]
  unfold RibbonGraphB.baseColour
  show tensorList (((T.legs ((Finite.equivFin K).symm c) true).map T.endMap).map _) = _
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro z hz
  exact T.legColour_endMap (T.legs_unmatched _ _ z hz) _

/-- The colouring of the ribbon graph formed by the chains of pieces and the coupons. -/
noncomputable def colouring : T.graph.Colouring C where
  ribbon := T.ribbonCol
  coupon c := eqToHom (T.baseColour_false c) ≫ (T.arrow ((Finite.equivFin K).symm c)).hom ≫
    eqToHom (T.baseColour_true c).symm

/-- The coupons keep their colours. -/
theorem mk_colouring_coupon (c : Fin (Nat.card K)) :
    Arrow.mk (T.colouring.coupon c) = T.arrow ((Finite.equivFin K).symm c) :=
  Assembly.arrow_mk_eqToHom _ _ _

end PieceGraph

end Checks.SkeinCategory
