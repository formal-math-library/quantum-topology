/-
A face inside three arcs of a drawing.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.RegionPoints
import Canon.Lemmas.Diagram.Raw.Drawing.Jump
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Jordan.Theta

/-!
# The face inside a triangle of arcs

Three arcs of a drawing join three crossings cyclically inside a compact set that does not
separate the plane, and from every other point of the drawing one gets, along a connected set that
misses the three arcs, out of the interior of the set.  Then the three arcs bound a region of
their own: three of their six darts follow one another round it, and no other dart and no free
curve lies next to it.

## Main definitions and results

* `Diagram.RawPD.ComplexDrawing.arcPoint`, `edgeSet`: the arc of a dart, run through from it.
* `Diagram.RawPD.ComplexDrawing.eq_or_eq_edge`: two arcs with a common inner point are one.
* `Diagram.RawPD.ComplexDrawing.PartData.exists_innerFace`: the face.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD

namespace ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k)

/-- The point at the distance `θ` along the arc of a dart. -/
def arcPoint (d : P.Dart) (θ : ℝ) : ℂ := A.curve (A.comp d) (A.par d + o.sgn d * θ)

/-- The arc of a dart with both its ends. -/
def edgeSet (d : P.Dart) : Set ℂ := A.arcPoint d '' Icc 0 (A.len d)

theorem continuous_arcPoint (d : P.Dart) : Continuous (A.arcPoint d) :=
  (A.continuous_curve _).comp (by fun_prop)

theorem arcPoint_zero (d : P.Dart) : A.arcPoint d 0 = A.point d := by simp [arcPoint, point]

theorem arcPoint_edge (d : P.Dart) (θ : ℝ) :
    A.arcPoint (P.edge d) (A.len d - θ) = A.arcPoint d θ :=
  (A.curve_eq_of_sameParam (A.sameParam_arc d θ)).symm

theorem arcPoint_len (d : P.Dart) : A.arcPoint d (A.len d) = A.point (P.edge d) := by
  rw [← A.arcPoint_edge, sub_self, arcPoint_zero]

variable {A}

/-- **Two arcs with a common inner point are one arc.** -/
theorem eq_or_eq_edge {d e : P.Dart} {θ θ' : ℝ} (hθ : θ ∈ Ioo 0 (A.len d))
    (hθ' : θ' ∈ Icc 0 (A.len e)) (h : A.arcPoint e θ' = A.arcPoint d θ) :
    (e = d ∧ θ' = θ) ∨ (e = P.edge d ∧ θ' = A.len d - θ) := by
  have key : ∀ {a b : P.Dart} {s t : ℝ}, o.out a = true → o.out b = true →
      t ∈ Ioo 0 (A.len a) → s ∈ Icc 0 (A.len b) → A.arcPoint b s = A.arcPoint a t →
      b = a ∧ s = t := by
    intro a b s t ha hb ht hs hst
    simp only [arcPoint, o.sgn_of_out ha, o.sgn_of_out hb, one_mul] at hst
    rw [len, if_pos ha] at ht
    rw [len, if_pos hb] at hs
    obtain ⟨rfl, e'⟩ := eq_of_curve_eq_of_mem (A := A) ha hb (t₀ := A.par a + t)
      (s := A.par b + s) ⟨lt_add_of_pos_right _ ht.1, add_lt_add_of_le_of_lt le_rfl ht.2⟩
      ⟨le_add_of_nonneg_right hs.1, add_le_add le_rfl hs.2⟩ hst
    exact ⟨rfl, by linarith⟩
  have he : ∀ {a : P.Dart} {t : ℝ}, t ∈ Icc 0 (A.len a) →
      A.len a - t ∈ Icc 0 (A.len (P.edge a)) := fun {a t} ht => by
    rw [A.len_edge]; constructor <;> linarith [ht.1, ht.2]
  by_cases hd : o.out d = true <;> by_cases heo : o.out e = true
  · exact .inl (key hd heo hθ hθ' h)
  · obtain ⟨h₁, h₂⟩ := key hd (out_edge_of_not_out heo) hθ (he hθ')
      ((A.arcPoint_edge e θ').trans h)
    refine .inr ⟨by rw [← h₁, P.edge_edge], ?_⟩
    rw [← h₁, A.len_edge]; exact eq_sub_iff_add_eq'.2 (eq_sub_iff_add_eq.1 h₂.symm)
  · obtain ⟨h₁, h₂⟩ := key (out_edge_of_not_out hd) heo
      (t := A.len d - θ) (by rw [A.len_edge]; constructor <;> linarith [hθ.1, hθ.2]) hθ'
      (h.trans (A.arcPoint_edge d θ).symm)
    exact .inr ⟨h₁, h₂⟩
  · obtain ⟨h₁, h₂⟩ := key (out_edge_of_not_out hd) (out_edge_of_not_out heo)
      (t := A.len d - θ) (by rw [A.len_edge]; constructor <;> linarith [hθ.1, hθ.2]) (he hθ')
      ((A.arcPoint_edge e θ').trans (h.trans (A.arcPoint_edge d θ).symm))
    obtain rfl : e = d := by rw [← P.edge_edge e, h₁, P.edge_edge]
    exact .inl ⟨rfl, by linarith⟩

/-- An arc between two crossings is an arc of the plane. -/
theorem isArc_edgeSet {d : P.Dart} (hd : (P.edge d).1 ≠ d.1) :
    Jordan.IsArc (A.edgeSet d) (A.point d) (A.point (P.edge d)) := by
  have hinj : InjOn (A.arcPoint d) (Icc 0 (A.len d)) := by
    intro s hs t ht hst
    have key : ∀ {s t}, s ∈ Ioo 0 (A.len d) → t ∈ Icc 0 (A.len d) →
        A.arcPoint d t = A.arcPoint d s → t = s := fun {s t} hs ht h => by
      rcases eq_or_eq_edge hs ht h with ⟨-, e⟩ | ⟨e, -⟩
      · exact e
      · exact absurd (congrArg Prod.fst e).symm hd
    by_cases hs' : s ∈ Ioo 0 (A.len d)
    · exact (key hs' ht hst.symm).symm
    by_cases ht' : t ∈ Ioo 0 (A.len d)
    · exact key ht' hs hst
    rcases hs.1.eq_or_lt with rfl | h₁
    · rcases ht.1.eq_or_lt with rfl | h₂
      · rfl
      · obtain rfl : t = A.len d := ht.2.eq_or_lt.resolve_right fun h => ht' ⟨h₂, h⟩
        rw [A.arcPoint_zero, A.arcPoint_len] at hst
        exact absurd (fst_eq_of_point_eq hst.symm) hd
    · obtain rfl : s = A.len d := hs.2.eq_or_lt.resolve_right fun h => hs' ⟨h₁, h⟩
      rcases ht.1.eq_or_lt with rfl | h₂
      · rw [A.arcPoint_zero, A.arcPoint_len] at hst
        exact absurd (fst_eq_of_point_eq hst) hd
      · exact (ht.2.eq_or_lt.resolve_right fun h => ht' ⟨h₂, h⟩).symm
  rw [← A.arcPoint_zero, ← A.arcPoint_len]
  exact Jordan.IsArc.of_Icc (A.len_pos d) (A.continuous_arcPoint d).continuousOn hinj

theorem edgeSet_subset_pieceSet {ι : Type*} {π : P.Crossing → ι} (hπ : P.IsPieceMap π)
    (d : P.Dart) : A.edgeSet d ⊆ A.pieceSet π (π d.1) := by
  rintro _ ⟨θ, hθ, rfl⟩
  exact curve_mem_pieceSet hπ d hθ

namespace PartData

variable {ι : Type} [DecidableEq ι] [Finite ι] {L : ℕ} (M : A.PartData ι L)

omit [Finite ι] in
/-- A point in the inside of a curve that lies in one piece, the drawing staying off the inside,
is in the region next to some dart of the piece. -/
private theorem exists_sideValue_eq {i : ι} {T : Set ℂ} (hT : Jordan.IsJordanCurve T)
    (hsub : T ⊆ M.partSet (.inl i))
    (hoff : ∀ p, Disjoint (Jordan.inside T) (M.partSet p)) {q : ℂ} (hq : q ∈ Jordan.inside T) :
    ∃ d, (fun p => M.partWinding p q) = M.sideValue d := by
  obtain ⟨c₀, rfl⟩ := M.piece_surjective i
  obtain ⟨γ, hγ, hinj, rfl⟩ := hT
  obtain ⟨d, hd, hw⟩ := exists_rightWinding_eq M.isPieceMap c₀ (y := q)
    fun h => (hoff (.inl (M.piece c₀))).le_bot ⟨hq, h⟩
  refine ⟨d, funext fun p => ?_⟩
  unfold sideValue PlaneMap.nestedValue
  rw [hd]
  by_cases hp : p = .inl (M.piece c₀)
  · subst hp
    rw [Function.update_self]
    exact hw
  rw [Function.update_of_ne hp]
  obtain ⟨x, hx⟩ : (range γ).Nonempty := range_nonempty γ
  refine Eq.trans ?_ (M.isPieceFamily.eq_of_mem_of_ne hp (hsub hx) (M.partPoint_mem _))
  refine M.isPieceFamily.eq_of_isPreconnected p _
    (Jordan.isConnected_inside_range hγ hinj).isPreconnected.closure ?_ q (subset_closure hq) x ?_
  · refine disjoint_left.2 fun y hy hyp => ?_
    by_cases hy' : y ∈ Jordan.inside (range γ)
    · exact (hoff p).le_bot ⟨hy', hyp⟩
    · exact (M.isPieceFamily.disjoint p _ hp).le_bot ⟨hyp, hsub <| by
        have : y ∈ frontier (Jordan.inside (range γ)) := ⟨hy, fun h => hy' (interior_subset h)⟩
        rwa [Jordan.frontier_inside_range hγ hinj] at this⟩
  · exact frontier_subset_closure ((Jordan.frontier_inside_range hγ hinj).symm ▸ hx)

/-- **The face inside three arcs.** -/
theorem exists_innerFace {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected Kᶜ)
    (d : Fin 3 → P.Dart) (hinj : Function.Injective fun j => (d j).1)
    (hcyc : ∀ j, (P.edge (d j)).1 = (d (j + 1)).1) (hsub : ∀ j, A.edgeSet (d j) ⊆ K)
    (hesc : ∀ p, ∀ x ∈ M.partSet p, (∀ j, x ∉ A.edgeSet (d j)) →
      ∃ C, IsPreconnected C ∧ x ∈ C ∧ (∀ j, Disjoint C (A.edgeSet (d j))) ∧ ¬C ⊆ interior K) :
    ∃ (v : ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) (s : Fin 3 → P.Dart), v ≠ 0 ∧
      Function.Injective (fun j => (s j).1) ∧ (∀ j, P.rot (P.edge (s j)) = s (j + 1)) ∧
      (∀ j, ∃ l, s j = d l ∨ s j = P.edge (d l)) ∧
      (∀ x, M.sideValue x = v ↔ ∃ j, x = s j) ∧
      (∀ x l l', (x = d l ∨ x = P.edge (d l)) →
        (P.rot (P.edge x) = d l' ∨ P.rot (P.edge x) = P.edge (d l')) → M.sideValue x = v) ∧
      ∀ l, M.innerValue l ≠ v ∧ M.outerValue l ≠ v := by
  classical
  have hfin : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
  have hloop : ∀ j, (P.edge (d j)).1 ≠ (d j).1 := fun j h => by
    rw [hcyc] at h
    exact (by decide : ∀ a : Fin 3, a + 1 ≠ a) j (hinj h)
  -- two of the arcs meet only in their common end
  have hmeet : ∀ j l, j ≠ l → A.edgeSet (d j) ∩ A.edgeSet (d l) ⊆
      {A.point (d j), A.point (P.edge (d j))} ∩ {A.point (d l), A.point (P.edge (d l))} := by
    intro j l hjl x hx
    suffices key : ∀ j l, j ≠ l → x ∈ A.edgeSet (d j) → x ∈ A.edgeSet (d l) →
        x = A.point (d j) ∨ x = A.point (P.edge (d j)) by
      exact ⟨key j l hjl hx.1 hx.2, key l j hjl.symm hx.2 hx.1⟩
    rintro j l hjl ⟨θ, hθ, rfl⟩ ⟨θ', hθ', he⟩
    rcases hθ.1.eq_or_lt with rfl | h₁
    · exact .inl (A.arcPoint_zero _)
    rcases hθ.2.eq_or_lt with rfl | h₂
    · exact .inr (A.arcPoint_len _)
    rcases eq_or_eq_edge ⟨h₁, h₂⟩ hθ' he with ⟨e, -⟩ | ⟨e, -⟩
    · exact absurd (hinj (congrArg Prod.fst e)).symm hjl
    · have e₁ : l = j + 1 := hinj ((congrArg Prod.fst e).trans (hcyc j))
      have e₂ : j = l + 1 := hinj (show (d j).1 = (d (l + 1)).1 by rw [← hcyc l, e, P.edge_edge])
      exact absurd e₂ ((by decide : ∀ a b : Fin 3, b = a + 1 → a ≠ b + 1) j l e₁)
  have hpt : ∀ a b : P.Dart, a.1 = b.1 → A.point a = A.point b := fun a b h =>
    (A.point_eq a.1 a.2).trans (h ▸ (A.point_eq b.1 b.2).symm)
  set E : Fin 3 → Set ℂ := fun j => A.edgeSet (d j)
  set Q : Fin 3 → ℂ := fun j => A.point (d j)
  have harc : ∀ j, Jordan.IsArc (E j) (Q j) (Q (j + 1)) := fun j =>
    by
      have h := isArc_edgeSet (A := A) (hloop j)
      rw [hpt _ _ (hcyc j)] at h
      exact h
  have hQ : ∀ j, A.point (P.edge (d j)) = Q (j + 1) := fun j => hpt _ _ (hcyc j)
  have hQi : Function.Injective Q := fun a b h => hinj (fst_eq_of_point_eq (A := A) h)
  have hone : ∀ j l, j ≠ l → E j ∩ E l ⊆ {Q j, Q (j + 1)} ∩ {Q l, Q (l + 1)} := fun j l h => by
    rw [← hQ, ← hQ]; exact hmeet j l h
  have h01 : E 0 ∩ E 1 = {Q 1} := by
    refine subset_antisymm (fun x hx => ?_)
      (singleton_subset_iff.2 ⟨(harc 0).right_mem, (harc 1).left_mem⟩)
    obtain ⟨h₁, h₂⟩ := hone 0 1 (by decide) hx
    rcases h₁ with rfl | rfl
    · rcases h₂ with h | h
      exacts [absurd (hQi h) (by decide), absurd (hQi h) (by decide)]
    · rfl
  have h012 : (E 0 ∪ E 1) ∩ E 2 = {Q 0, Q 2} := by
    refine subset_antisymm ?_ ?_
    · rintro x ⟨hx | hx, hx'⟩
      · exact Or.symm (hone 2 0 (by decide) ⟨hx', hx⟩).1
      · exact Or.symm (hone 2 1 (by decide) ⟨hx', hx⟩).1
    · rintro x (rfl | rfl)
      exacts [⟨.inl (harc 0).left_mem, (harc 2).right_mem⟩,
        ⟨.inr (harc 1).right_mem, (harc 2).left_mem⟩]
  set T := E 0 ∪ E 1 ∪ E 2
  have hT : Jordan.IsJordanCurve T :=
    ((harc 0).union (harc 1) h01).isJordanCurve_union (harc 2) h012
  have hmemT : ∀ {x}, x ∈ T ↔ ∃ j, x ∈ E j := fun {x} => by
    simp [T, Fin.exists_fin_succ, or_assoc]
  obtain ⟨γ, hγ, hγinj, hγT⟩ := hT
  have hTc : IsCompact T := hγT ▸ isCompact_range hγ
  -- the inside lies in the interior of the set and misses the drawing
  have hin : Jordan.inside T ⊆ interior K := by
    refine interior_maximal (fun x hx => ?_) (Jordan.isOpen_inside hTc.isClosed)
    by_contra hxK
    refine NormedSpace.unbounded_univ ℝ ℂ ?_
    rw [← union_compl_self K]
    exact hK.isBounded.union (hx.2.subset (hKc.subset_connectedComponentIn hxK
      fun y hy hyT => hy (let ⟨j, hj⟩ := hmemT.1 hyT; hsub j hj)))
  have hoff : ∀ p, Disjoint (Jordan.inside T) (M.partSet p) := fun p =>
    disjoint_left.2 fun x hx hxp => by
      obtain ⟨C, hC, hxC, hdis, hout⟩ := hesc p x hxp fun j hj => hx.1 (hmemT.2 ⟨j, hj⟩)
      exact hout ((hC.subset_connectedComponentIn hxC (F := Tᶜ) fun y hy hyT =>
        let ⟨j, hj⟩ := hmemT.1 hyT; (hdis j).le_bot ⟨hy, hj⟩).trans
          ((Jordan.connectedComponentIn_subset_inside hx).trans hin))
  have hclo : ∀ {x}, x ∈ closure (Jordan.inside T) → ∀ {p}, x ∈ M.partSet p → x ∈ T :=
    fun {x} hx {p} hp => Jordan.frontier_inside_subset hTc.isClosed
      ⟨hx, fun h => (hoff p).le_bot ⟨interior_subset h, hp⟩⟩
  have hpiece : ∀ j, M.piece (d j).1 = M.piece (d 0).1 := by
    have step : ∀ j, M.piece (d (j + 1)).1 = M.piece (d j).1 := fun j => by
      rw [← hcyc]; exact M.isPieceMap.edge (d j)
    intro j; fin_cases j
    exacts [rfl, step 0, (step 1).trans (step 0)]
  have hTpart : T ⊆ M.partSet (.inl (M.piece (d 0).1)) := fun x hx => by
    obtain ⟨j, hj⟩ := hmemT.1 hx
    exact hpiece j ▸ edgeSet_subset_pieceSet M.isPieceMap (d j) hj
  obtain ⟨q, hq⟩ : (Jordan.inside T).Nonempty :=
    hγT ▸ (Jordan.isConnected_inside_range hγ hγinj).nonempty
  set v : ι ⊕ Fin L → (P.Dart → ℤ) → ℤ := fun p => M.partWinding p q
  -- what has the value of the inside is in the inside
  have hval : ∀ {y}, (∀ p, y ∉ M.partSet p) → (fun p => M.partWinding p y) = v →
      y ∈ Jordan.inside T := fun {y} hy hyv => by
    have h := M.mem_connectedComponentIn_of_partWinding_eq (fun p h => (hoff p).le_bot ⟨hq, h⟩) hy
      fun p => (congrFun hyv p).symm
    exact Jordan.connectedComponentIn_subset_inside hq
      (connectedComponentIn_mono q (compl_subset_compl.2 fun x hx =>
        mem_iUnion.2 ⟨_, hTpart hx⟩) h)
  have hside : ∀ x, M.sideValue x = v → ∃ l, x = d l ∨ x = P.edge (d l) := by
    intro x hx
    have hθ : A.len x / 2 ∈ Ioo 0 (A.len x) :=
      ⟨div_pos (A.len_pos x) zero_lt_two, half_lt_self (A.len_pos x)⟩
    set u : ℂ := o.sgn x * A.velocity (A.comp x) (A.par x + o.sgn x * (A.len x / 2))
    have hu : u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 fun h0 => by
      rcases o.sgn_eq_or x with h | h <;> rw [h] at h0 <;> norm_num at h0) (A.velocity_ne_zero _ _)
    have hw : cross u (-(u * Complex.I)) < 0 := by
      rw [cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one, neg_lt_zero]
      exact Complex.normSq_pos.2 hu
    have hev := M.eventually_partWinding_eq_sideValue hθ hw
    have hlim : Tendsto (fun ε : ℝ => A.arcPoint x (A.len x / 2) + ε * (-(u * Complex.I)))
        (𝓝[>] 0) (𝓝 (A.arcPoint x (A.len x / 2))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    have hclx : A.arcPoint x (A.len x / 2) ∈ closure (Jordan.inside T) :=
      mem_closure_of_tendsto hlim (hev.mono fun ε h => hval h.1 ((funext h.2).trans hx))
    obtain ⟨j, θ', hθ', he⟩ := hmemT.1 (hclo hclx
      (p := .inl (M.piece x.1)) (curve_mem_pieceSet M.isPieceMap x (Ioo_subset_Icc_self hθ)))
    rcases eq_or_eq_edge hθ hθ' he with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨j, .inl e.symm⟩
    · exact ⟨j, .inr (by rw [e, P.edge_edge])⟩
  -- at each crossing one dart looks into the inside
  set f : P.Dart → P.Dart := fun x => P.rot (P.edge x)
  have hf : ∀ {x}, M.sideValue x = v → M.sideValue (f x) = v := fun {x} hx =>
    (M.sideValue_rot_edge x).trans hx
  have hrot : ∀ x : P.Dart, P.rot x ≠ x ∧ P.rot (P.rot x) ≠ x ∧ (P.rot x).1 = x.1 := fun x =>
    ⟨fun h => (by decide : ∀ a : ZMod 4, a + 1 ≠ a) x.2 (congrArg Prod.snd h),
      fun h => (by decide : ∀ a : ZMod 4, a + 1 + 1 ≠ a) x.2 (congrArg Prod.snd h), rfl⟩
  have hsideE : ∀ {x}, (∃ l, x = d l ∨ x = P.edge (d l)) →
      ∃ l, P.edge x = d l ∨ P.edge x = P.edge (d l) := fun {x} ⟨l, hl⟩ =>
    hl.elim (fun e => ⟨l, .inr (by rw [e])⟩) fun e => ⟨l, .inl (by rw [e, P.edge_edge])⟩
  have hex : ∀ {w}, (∃ l, w = d l ∨ w = P.edge (d l)) → ∃ a, w.1 = (d a).1 := by
    rintro w ⟨l, rfl | rfl⟩
    exacts [⟨l, rfl⟩, ⟨l + 1, hcyc l⟩]
  -- two darts of the sides at one crossing
  have htwo : ∀ {x y z : P.Dart}, (∃ l, x = d l ∨ x = P.edge (d l)) →
      (∃ l, y = d l ∨ y = P.edge (d l)) → (∃ l, z = d l ∨ z = P.edge (d l)) →
      x.1 = y.1 → x.1 = z.1 → x ≠ y → z ≠ y → x = z := by
    rintro x y z ⟨i, hx⟩ ⟨j, hy⟩ ⟨l, hz⟩ hxy hxz hne hne'
    have hat : ∀ (w : P.Dart) (i : Fin 3), (w = d i ∨ w = P.edge (d i)) →
        ∃ m, w.1 = (d m).1 ∧ (w = d m ∨ w = P.edge (d (m + 2))) := by
      rintro w i (rfl | rfl)
      · exact ⟨i, rfl, .inl rfl⟩
      · exact ⟨i + 1, hcyc i, .inr (by rw [(by decide : ∀ a : Fin 3, a + 1 + 2 = a) i])⟩
    obtain ⟨a, ha, hx⟩ := hat x i hx
    obtain ⟨b, hb, hy⟩ := hat y j hy
    obtain ⟨c, hc, hz⟩ := hat z l hz
    obtain rfl : a = b := hinj (ha.symm.trans (hxy.trans hb))
    obtain rfl : a = c := hinj (ha.symm.trans (hxz.trans hc))
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      first | rfl | exact absurd rfl hne | exact absurd rfl hne'
  have hback : ∀ {b}, M.sideValue b = v → ∃ c, M.sideValue c = v ∧ f c = b := by
    have hbij : Function.Bijective fun x : {x // M.sideValue x = v} =>
        (⟨f x.1, hf x.2⟩ : {x // M.sideValue x = v}) :=
      Finite.injective_iff_bijective.1 fun x y h => Subtype.ext (P.edgePerm.injective
        (P.rotPerm.injective (congrArg Subtype.val h)))
    intro b hb
    obtain ⟨c, hc⟩ := hbij.2 ⟨b, hb⟩
    exact ⟨c.1, c.2, congrArg Subtype.val hc⟩
  have huniq : ∀ {a b}, M.sideValue a = v → M.sideValue b = v → a.1 = b.1 → a = b := by
    intro a b ha hb hab
    by_contra hne
    have next' : ∀ {a b}, M.sideValue a = v → M.sideValue b = v → a.1 = b.1 → a ≠ b →
        P.rot a = b := by
      intro a b ha hb hab hne
      obtain ⟨c, hc, rfl⟩ := hback hb
      have : a = P.edge c := htwo (hside a ha) (hside _ hb) (hsideE (hside c hc)) hab
        (hab.trans (hrot _).2.2) hne (hrot _).1.symm
      rw [this]
    have h₁ := next' ha hb hab hne
    have h₂ := next' hb ha hab.symm (Ne.symm hne)
    exact (hrot a).2.1 (by rw [h₁, h₂])
  obtain ⟨d₀, hd₀⟩ := M.exists_sideValue_eq ⟨γ, hγ, hγinj, hγT⟩ hTpart hoff hq
  have hd₀ : M.sideValue d₀ = v := hd₀.symm
  -- the successor is at the other end of the side
  have hnext : ∀ {x}, M.sideValue x = v → (f x).1 ≠ x.1 := fun {x} hx => by
    obtain ⟨l, rfl | rfl⟩ := hside x hx
    · exact fun h => hloop l h
    · refine fun h => hloop l ?_
      show (P.edge (d l)).1 = _
      rw [← h]
      show (P.edge (P.edge (d l))).1 = _
      rw [P.edge_edge]
  have hthree : f (f (f d₀)) = d₀ := by
    have h₀ := hnext hd₀
    have h₁ := hnext (hf hd₀)
    have h₂ := hnext (hf (hf hd₀))
    have h₁' : (f (f d₀)).1 ≠ d₀.1 := fun h => by
      -- the sides from the second crossing end at the other two
      have e := huniq (hf (hf hd₀)) hd₀ h
      obtain ⟨l, hl⟩ := hside d₀ hd₀
      obtain ⟨l', hl'⟩ := hside _ (hf hd₀)
      have hends : ∀ (w : P.Dart) (i : Fin 3), (w = d i ∨ w = P.edge (d i)) →
          (w.1 = (d i).1 ∧ (f w).1 = (d (i + 1)).1) ∨
            (w.1 = (d (i + 1)).1 ∧ (f w).1 = (d i).1) := by
        rintro w i (rfl | rfl)
        · exact .inl ⟨rfl, hcyc i⟩
        · exact .inr ⟨hcyc i, by show (P.edge (P.edge (d i))).1 = _; rw [P.edge_edge]⟩
      have hll : l = l' := by
        rcases hends _ l hl with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
          rcases hends _ l' hl' with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;>
            rw [e] at b₂ <;> have u₁ := hinj (a₁.symm.trans b₂) <;>
              have u₂ := hinj (a₂.symm.trans b₁) <;> clear * - u₁ u₂ <;> revert l l' <;> decide
      subst hll
      have key : P.edge d₀ = f d₀ := by
        rcases hl with a | a <;> rcases hl' with b | b
        · exact absurd (congrArg Prod.fst (b.trans a.symm)) h₀
        · rw [a] at b ⊢; exact b.symm
        · rw [a] at b ⊢; rw [P.edge_edge]; exact b.symm
        · exact absurd (congrArg Prod.fst (b.trans a.symm)) h₀
      exact (hrot (P.edge d₀)).1 key.symm
    refine huniq (hf (hf (hf hd₀))) hd₀ ?_
    obtain ⟨a, ha⟩ := hex (hside _ hd₀)
    obtain ⟨b, hb⟩ := hex (hside _ (hf hd₀))
    obtain ⟨c, hc⟩ := hex (hside _ (hf (hf hd₀)))
    obtain ⟨g, hg⟩ := hex (hside _ (hf (hf (hf hd₀))))
    have hag : g = a := by
      by_contra hga
      have hgb : g ≠ b := fun e => by
        have := huniq (hf (hf (hf hd₀))) (hf hd₀) (hg.trans (e ▸ hb.symm))
        exact h₁' (congrArg Prod.fst (P.edgePerm.injective (P.rotPerm.injective this)))
      have hgc : g = c :=
          (by decide : ∀ a b c g : Fin 3, b ≠ a → c ≠ a → c ≠ b → g ≠ a → g ≠ b → g = c)
        a b c g (fun e => h₀ (hb.trans (e ▸ ha.symm))) (fun e => h₁' (hc.trans (e ▸ ha.symm)))
        (fun e => h₁ (hc.trans (e ▸ hb.symm))) hga hgb
      exact h₂ (hg.trans (hgc ▸ hc.symm))
    rw [hg, hag, ha]
  set s : Fin 3 → P.Dart := ![d₀, f d₀, f (f d₀)]
  have hs : ∀ j, f (s j) = s (j + 1) := fun j => by
    fin_cases j
    exacts [rfl, rfl, hthree]
  have hsv : ∀ j, M.sideValue (s j) = v := fun j => by
    fin_cases j
    exacts [hd₀, hf hd₀, hf (hf hd₀)]
  have hsinj : Function.Injective fun j => (s j).1 := fun j l h => by
    by_contra hne
    have hstep : ∀ j, (s (j + 1)).1 ≠ (s j).1 := fun j => hs j ▸ hnext (hsv j)
    rcases hfin j l hne with rfl | rfl
    exacts [hstep j h.symm, hstep l h]
  have hall : ∀ x, M.sideValue x = v → ∃ j, x = s j := fun x hx => by
    choose m hm using fun j => hex (hside _ (hsv j))
    have hmi : Function.Bijective m := Finite.injective_iff_bijective.1 fun j l h =>
      hsinj (show (s j).1 = (s l).1 by rw [hm, hm, h])
    obtain ⟨a, ha⟩ := hex (hside x hx)
    obtain ⟨j, rfl⟩ := hmi.2 a
    exact ⟨j, huniq hx (hsv j) (ha.trans (hm j).symm)⟩
  refine ⟨v, s, fun h0 => ?_, hsinj, hs, fun j => hside _ (hsv j),
    fun x => ⟨hall x, fun ⟨j, hj⟩ => hj ▸ hsv j⟩, fun x l l' hxl hxl' => ?_, fun l => ?_⟩
  · -- the outer region is not inside
    have hfar : ∀ᶠ y in Bornology.cobounded ℂ, y ∉ K ∧ (∀ p, y ∉ M.partSet p) ∧
        (fun p => M.partWinding p y) = 0 :=
      (show ∀ᶠ y in Bornology.cobounded ℂ, y ∉ K from hK.isBounded).and
        ((eventually_all.2 fun p => (M.isPieceFamily.isCompact p).isBounded).and
          ((eventually_all.2 fun p => M.isPieceFamily.eventually_eq_zero p).mono
            fun y hy => funext hy))
    obtain ⟨y, hyK, hy, hy0⟩ := hfar.exists
    exact hyK (interior_subset (hin (hval hy (hy0.trans h0.symm))))
  · -- the other three darts of the sides do not follow one another
    obtain ⟨j, hj⟩ : ∃ j, x.1 = (s j).1 := by
      choose m hm using fun j => hex (hside _ (hsv j))
      have hmi : Function.Bijective m := Finite.injective_iff_bijective.1 fun j l h =>
        hsinj (show (s j).1 = (s l).1 by rw [hm, hm, h])
      obtain ⟨a, ha⟩ := hex ⟨l, hxl⟩
      obtain ⟨j, rfl⟩ := hmi.2 a
      exact ⟨j, ha.trans (hm j).symm⟩
    by_contra hne
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j + 2, ((by decide : ∀ a : Fin 3, a + 2 + 1 = a) j).symm⟩
    have hxs : x ≠ s (i + 1) := fun e => hne (e ▸ hsv _)
    have hx' : x = P.edge (s i) := htwo ⟨l, hxl⟩ (hside _ (hsv _)) (hsideE (hside _ (hsv i)))
      hj (hj.trans (hs i ▸ rfl)) hxs fun e => (hrot (P.edge (s i))).1 ((hs i).trans e.symm)
    have hy : P.rot (P.edge x) = P.rot (s i) := by rw [hx', P.edge_edge]
    have hrs : ∀ i, P.rot (s i) ≠ s i := fun i => (hrot _).1
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 :=
        ⟨i + 2, ((by decide : ∀ a : Fin 3, a + 2 + 1 = a) i).symm⟩
    have h := htwo ⟨l', hxl'⟩ (hside _ (hsv (i' + 1))) (hsideE (hside _ (hsv i')))
      (hy ▸ rfl) ((hy ▸ rfl : (P.rot (P.edge x)).1 = (s (i' + 1)).1).trans (hs i' ▸ rfl))
      (hy ▸ hrs _) fun e => (hrot (P.edge (s i'))).1 ((hs i').trans e.symm)
    rw [hy, show P.rot (s (i' + 1)) = P.rot (P.rot (P.edge (s i'))) from
      congrArg P.rot (hs i').symm] at h
    exact (hrot _).2.1 h
  · -- free curves are not next to the inside
    have key : ∀ w, (∀ δ > 0, ∃ y, dist y (A.curve (M.free l) 0) < δ ∧ (∀ p, y ∉ M.partSet p) ∧
        ∀ p, M.partWinding p y = w p) → w ≠ v := by
      intro w hnear hwv
      have hcl : A.curve (M.free l) 0 ∈ closure (Jordan.inside T) :=
        Metric.mem_closure_iff.2 fun δ hδ => by
          obtain ⟨y, hy, hoffy, hyw⟩ := hnear δ hδ
          exact ⟨y, hval hoffy ((funext hyw).trans hwv), by rwa [dist_comm]⟩
      exact (M.isPieceFamily.disjoint _ (.inr l) Sum.inl_ne_inr).le_bot
        ⟨hTpart (hclo hcl (p := .inr l) (mem_range_self 0)), mem_range_self 0⟩
    exact ⟨key _ fun δ hδ =>
        let ⟨y, h₁, _, h₂, h₃⟩ := M.exists_dist_lt_partWinding_eq_innerValue l 0 hδ;
            ⟨y, h₁, h₂, h₃⟩,
      key _ fun δ hδ =>
        let ⟨y, h₁, _, h₂, h₃⟩ := M.exists_dist_lt_partWinding_eq_outerValue l 0 hδ;
            ⟨y, h₁, h₂, h₃⟩⟩

end PartData

end ComplexDrawing

end Diagram.RawPD

end
