/-
The records of the two frames of a window fit the cut along it.
-/
import Canon.Lemmas.BarNatan.WindowCut

/-!
# The records of two frames with a window

The records with the regions of two frames with a window are the arcs and regions outside the
window with the first and with the second crossingless diagram in it.

## Main results

* `BarNatan.WindowCut.exists_fits_first`, `BarNatan.WindowCut.exists_fits_second`.
-/

open Set Diagram Diagram.RawPD Diagram.RawPD.ComplexDrawing

noncomputable section

namespace BarNatan.WindowCut

open OrientedTangleDiagram (dartOf inr_dartOf)

section Record

variable {X : OrientedTangleDiagram []} {F : Knot.Frame X.toCode}

theorem frameRegion_congr {v v'} (hv : v ∈ F.partData.values) (hv' : v' ∈ F.partData.values)
    (h : v = v') : X.frameRegion F hv = X.frameRegion F hv' := by
  subst h; rfl

theorem frameRegion_pair_congr {a b c d} (ha : a ∈ F.partData.values) (hb : b ∈ F.partData.values)
    (hc : c ∈ F.partData.values) (hd : d ∈ F.partData.values) (h : s(a, b) = s(c, d)) :
    s(X.frameRegion F ha, X.frameRegion F hb) = s(X.frameRegion F hc, X.frameRegion F hd) := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [rfl, Sym2.eq_swap]

/-- The region on the left of a free curve of the record of a frame. -/
theorem ofFrame_left (l : Fin X.arcs.loops) (t : ℝ) {v} (hv : v ∈ F.partData.values)
    (h : v = F.partData.rightValue (F.partData.free l) t (-1)) :
    (X.ofFrame F).left l = X.frameRegion F hv := by
  rw [rightValue_free_eq F.partData l t 0 (by norm_num)] at h
  have h1 := h.trans (F.partData.rightValue_free l)
  simp only [OrientedTangleDiagram.ofFrame]
  split_ifs at h1 ⊢
  all_goals exact frameRegion_congr _ _ h1.symm

end Record

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  (W : F.complexDrawing.Window G.complexDrawing)

theorem pairValue_fst_mem (r : Fin (Nat.card (Regions W))) :
    (value W r).1 ∈ F.partData.values :=
  (regions_subset W ((regionEquiv W).symm r).2).1

theorem pairValue_snd_mem (r : Fin (Nat.card (Regions W))) :
    (value W r).2 ∈ G.partData.values :=
  (regions_subset W ((regionEquiv W).symm r).2).2

/-- **The record of the first frame** is the cut with two parallel strands in the window. -/
theorem exists_fits_first :
    ∃ h : (cut W).Fits involutive_first ![0, 1, 0, 2] (X.ofFrame F),
      h.crossing = Equiv.refl _ ∧ h.turn = (fun _ => 0) ∧
      (∀ l, h.loop (Sum.inl l) = ((avoidEquiv W).symm l).1) ∧
      ∀ (c : (cut W).Through involutive_first) (q : Fin 4),
        Quotient.mk _ (Sum.inl q) = c.1 →
          F.partData.free (h.loop (Sum.inr c)) = W.first.comp q := by
  classical
  obtain ⟨E, hE, hEc, hEp⟩ := exists_loopEquiv W.first (dartA X) (isNextA W) W.isCompact.isClosed
    W.port_mem W.port_injective involutive_first F.partData F.exists_free
  let π : Fin (numAvoid W) ⊕ (cut W).Through involutive_first ≃ Fin X.arcs.loops :=
    ((avoidEquiv W).symm.sumCongr (Equiv.refl _)).trans E
  have hid : ∀ {k} (x : ArcEnd (Fin X.numCrossings) (fun _ => 4) k),
      TangleDiagram.relabel (Equiv.refl _) (fun _ => 0) x = x := by
    rintro k (q | ⟨c, p⟩)
    · rfl
    · exact congrArg (fun p : Fin 4 => (Sum.inr ⟨c, p⟩ :
        ArcEnd (Fin X.numCrossings) (fun _ => 4) k)) (add_zero p)
  have hmidA : ∀ q q' : Fin 4, (![0, 1, 0, 2] : Fin 4 → Fin 3) (q - 1) = ![0, 1, 0, 2] (q' - 1) →
      (pairValue F.partData G.partData (W.mid (q - 1))).1 =
        (pairValue F.partData G.partData (W.mid (q' - 1))).1 := by
    have h02 : (pairValue F.partData G.partData (W.mid 0)).1 =
        (pairValue F.partData G.partData (W.mid 2)).1 := by
      obtain ⟨C, hC, hCA, h2, h3⟩ := W.first.middle 0 2 (by decide) (by decide)
      exact F.partData.partWinding_eq_of_isPreconnected hC
        (fun i => disjoint_left.2 fun y hy hy' => hCA hy (F.partData.partSet_subset_support i hy'))
        h2 h3
    intro q q' h
    have key : ∀ a b : Fin 4, (![0, 1, 0, 2] : Fin 4 → Fin 3) a = ![0, 1, 0, 2] b →
        a = b ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by decide
    rcases key _ _ h with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e]
    · rw [e, e', h02]
    · rw [e, e', h02]
  refine ⟨{
    crossing := Equiv.refl _
    turn := fun _ => 0
    pair := fun d d' hd => ?_
    over := fun c => (Bool.xor_false _).symm
    start := fun d => ?_
    val := fun r => X.frameRegion F (pairValue_fst_mem W r)
    val_region := fun d => ?_
    val_port := fun q q' h => frameRegion_congr _ _ (by
      exact (congrArg Prod.fst (value_port W q)).trans
        ((hmidA q q' h).trans (congrArg Prod.fst (value_port W q')).symm))
    val_outer := frameRegion_congr _ _ (by
      show (value W (regionEquiv W ⟨_, zero_mem W⟩)).1 = _
      rw [value, Equiv.symm_apply_apply])
    loop := π
    sides_arc := fun l => ?_
    left_arc := fun l => ?_
    sides_through := fun x c hx => ?_
    left_through := fun x c hx hs => ?_ }, rfl, rfl, fun l => hE _, hEc⟩
  · refine (congrArg (X.ofFrame F).arcs.pair (hid _)).trans (Eq.trans ?_ (hid _).symm)
    have h1 := (marksA W).through_dart d
    refine (inr_dartOf _).symm.trans ?_
    rw [show d' = X.toCode.1.toRaw.edge d from Sum.inr_injective (hd.symm.trans h1)]
    rfl
  · exact congrArg (X.ofFrame F).start (hid _)
  · refine Eq.trans ?_ (congrArg (X.ofFrame F).region (hid _)).symm
    refine frameRegion_congr _ _ ?_
    exact (congrArg Prod.fst (value_region W (Sum.inr d))).trans
      ((marksA W).right_dart F.partData d)
  · refine Eq.trans ?_ (Sym2.map_mk _ _ _).symm
    refine frameRegion_pair_congr _ _ _ _ ?_
    exact ((congrArg (fun j => s(F.partData.innerValue j, F.partData.outerValue j)) (hE _)).trans
      (F.partData.rightValue_free_pair _ 0 one_ne_zero).symm).trans
      (congrArg₂ (fun u v => s(u, v)) (congrArg Prod.fst (value_sideRegion W l _)).symm
        (congrArg Prod.fst (value_sideRegion W l _)).symm)
  · refine ofFrame_left _ 0 _ ?_
    exact (congrArg Prod.fst (value_sideRegion W l (neg_ne_zero.2 one_ne_zero))).trans
      (congrArg (fun j => F.partData.rightValue (F.partData.free j) 0 (-1)) (hE _)).symm
  · obtain ⟨q, rfl⟩ := hEp c x hx
    refine frameRegion_pair_congr _ _ _ _ ?_
    show _ = s((value W (region W (Sum.inl q))).1, (value W (region W (next W (Sum.inl q)))).1)
    rw [value_region, value_region]
    exact (right_pair_free W.first (dartA X) (isNextA W) _ _ _ involutive_first F.partData
      (hEc c q hx).symm).symm
  · obtain ⟨q, rfl⟩ := hEp c x hx
    refine ofFrame_left _ (W.first.par q + dirSgn (W.out q) * (distA W (Sum.inl q) / 2)) _ ?_
    show (value W (region W (next W (Sum.inl q)))).1 = _
    refine Eq.trans ?_ (congrArg (fun i => F.partData.rightValue i _ (-1)) (hEc c q hx)).symm
    refine (congrArg Prod.fst (value_region W _)).trans ?_
    refine ((marksA W).right_arc F.partData (Sum.inl q)).trans ?_
    show F.partData.rightValue (W.first.comp q) _ (-dirSgn (W.out q)) = _
    rw [show W.out q = true from hs]
    norm_num [dirSgn]
    rw [if_pos (show (marksA W).out (Sum.inl q) = true from hs)]
    rfl

/-- The free curves that avoid the window are those of the second frame that avoid it. -/
theorem exists_avoidPartner : ∃ σ : Avoid W ≃
    {j : Fin Y.arcs.loops // ∀ t, G.complexDrawing.curve (G.partData.free j) t ∉ W.set},
      ∀ j, (σ j).1 = partner W j := by
  refine ⟨Equiv.ofBijective (fun j => ⟨partner W j, partner_notMem W j⟩)
    ⟨fun j j' h => partner_injective W (congrArg Subtype.val h), fun j' => ?_⟩, fun _ => rfl⟩
  obtain ⟨j, u, hr, -⟩ := exists_free_of_follows G.partData F.partData W.follows'
    (fun d => ⟨dartB W d, W.point_dart d.1 d.2⟩)
    (fun _ _ => F.exists_sameParam_of_not_isSimple) F.exists_free j'.2
  have hj : ∀ t, F.complexDrawing.curve (F.partData.free j) t ∉ W.set := fun t => by
    obtain ⟨u', hu'⟩ := hr.subset (mem_range_self t)
    exact hu' ▸ j'.2 u'
  exact ⟨⟨j, hj⟩, Subtype.ext (free_eq_of_range_eq G.partData ((range_partner W ⟨j, hj⟩).trans hr))⟩

/-- **The record of the second frame** is the cut with two turning strands in the window. -/
theorem exists_fits_second
    (hover : ∀ c, Y.oddOver (W.crossing c) =
      (X.oddOver c != decide (W.turn c = 1 ∨ W.turn c = 3))) :
    ∃ h : (cut W).Fits involutive_second ![0, 1, 2, 1] (Y.ofFrame G),
      (∀ c, h.crossing c = W.crossing c) ∧ (∀ c, h.turn c = W.turn c) ∧
      (∀ l, h.loop (Sum.inl l) = partner W ((avoidEquiv W).symm l)) ∧
      ∀ (c : (cut W).Through involutive_second) (q : Fin 4),
        Quotient.mk _ (Sum.inl q) = c.1 →
          G.partData.free (h.loop (Sum.inr c)) = W.second.comp q := by
  classical
  obtain ⟨E, hE, hEc, hEp⟩ := exists_loopEquiv W.second (dartB W) (isNextB W) W.isCompact.isClosed
    W.port_mem W.port_injective involutive_second G.partData G.exists_free
  obtain ⟨σ, hσ⟩ := exists_avoidPartner W
  let π : Fin (numAvoid W) ⊕ (cut W).Through involutive_second ≃ Fin Y.arcs.loops :=
    (((avoidEquiv W).symm.trans σ).sumCongr (Equiv.refl _)).trans E
  have hπ : ∀ l, π (Sum.inl l) = partner W ((avoidEquiv W).symm l) := fun l =>
    (hE _).trans (hσ _)
  have hmidB : ∀ q q' : Fin 4, (![0, 1, 2, 1] : Fin 4 → Fin 3) (q - 1) = ![0, 1, 2, 1] (q' - 1) →
      (pairValue F.partData G.partData (W.mid (q - 1))).2 =
        (pairValue F.partData G.partData (W.mid (q' - 1))).2 := by
    have h13 : (pairValue F.partData G.partData (W.mid 1)).2 =
        (pairValue F.partData G.partData (W.mid 3)).2 := by
      obtain ⟨C, hC, hCA, h2, h3⟩ := W.second.middle 1 3 (by decide) (by decide)
      exact G.partData.partWinding_eq_of_isPreconnected hC
        (fun i => disjoint_left.2 fun y hy hy' => hCA hy (G.partData.partSet_subset_support i hy'))
        h2 h3
    intro q q' h
    have key : ∀ a b : Fin 4, (![0, 1, 2, 1] : Fin 4 → Fin 3) a = ![0, 1, 2, 1] b →
        a = b ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by decide
    rcases key _ _ h with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e]
    · rw [e, e', h13]
    · rw [e, e', h13]
  refine ⟨{
    crossing := W.crossing
    turn := fun c => W.turn c
    pair := fun d d' hd => ?_
    over := hover
    start := fun d => W.out_dart d.1 d.2
    val := fun r => Y.frameRegion G (pairValue_snd_mem W r)
    val_region := fun d => ?_
    val_port := fun q q' h => frameRegion_congr _ _ (by
      exact (congrArg Prod.snd (value_port W q)).trans
        ((hmidB q q' h).trans (congrArg Prod.snd (value_port W q')).symm))
    val_outer := frameRegion_congr _ _ (by
      show (value W (regionEquiv W ⟨_, zero_mem W⟩)).2 = _
      rw [value, Equiv.symm_apply_apply])
    loop := π
    sides_arc := fun l => ?_
    left_arc := fun l => ?_
    sides_through := fun x c hx => ?_
    left_through := fun x c hx hs => ?_ }, fun _ => rfl, fun _ => rfl, hπ, hEc⟩
  · have h1 := (marksB W).through_dart (dartB W d)
    have hd1 : ∀ x, (marksB W).dart (dartB W x) = Sum.inr x := fun x =>
      congrArg Sum.inr ((dartB W).symm_apply_apply x)
    have he : dartB W d' = Y.toCode.1.toRaw.edge (dartB W d) :=
      (congrArg (dartB W) (Sum.inr_injective
        (hd.symm.trans ((congrArg (through _ _) (hd1 d)).symm.trans h1)))).trans
        ((dartB W).apply_symm_apply _)
    refine (inr_dartOf _).symm.trans ?_
    exact congrArg (fun e : Y.toCode.1.toRaw.Dart =>
      (Sum.inr ⟨e.1, e.2⟩ : ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0)) he.symm
  · refine frameRegion_congr _ _ ?_
    refine (congrArg Prod.snd (value_region W (Sum.inr d))).trans ?_
    refine Eq.trans ?_ ((marksB W).right_dart G.partData (dartB W d))
    exact congrArg ((marksB W).right G.partData)
      (congrArg Sum.inr ((dartB W).symm_apply_apply d).symm)
  · refine Eq.trans ?_ (Sym2.map_mk _ _ _).symm
    refine frameRegion_pair_congr _ _ _ _ ?_
    exact ((congrArg (fun j => s(G.partData.innerValue j, G.partData.outerValue j)) (hπ l)).trans
      (G.partData.rightValue_free_pair _ 0 one_ne_zero).symm).trans
      (congrArg₂ (fun u v => s(u, v)) (congrArg Prod.snd (value_sideRegion W l _)).symm
        (congrArg Prod.snd (value_sideRegion W l _)).symm)
  · refine ofFrame_left _ 0 _ ?_
    exact (congrArg Prod.snd (value_sideRegion W l (neg_ne_zero.2 one_ne_zero))).trans
      (congrArg (fun j => G.partData.rightValue (G.partData.free j) 0 (-1)) (hπ l)).symm
  · obtain ⟨q, rfl⟩ := hEp c x hx
    refine frameRegion_pair_congr _ _ _ _ ?_
    show _ = s((value W (region W (Sum.inl q))).2, (value W (region W (next W (Sum.inl q)))).2)
    rw [value_region, value_region]
    exact (right_pair_free W.second (dartB W) (isNextB W) _ _ _ involutive_second G.partData
      (hEc c q hx).symm).symm
  · obtain ⟨q, rfl⟩ := hEp c x hx
    refine ofFrame_left _ (W.second.par q + dirSgn (W.out q) * (distB W (Sum.inl q) / 2)) _ ?_
    show (value W (region W (next W (Sum.inl q)))).2 = _
    refine Eq.trans ?_ (congrArg (fun i => G.partData.rightValue i _ (-1)) (hEc c q hx)).symm
    refine (congrArg Prod.snd (value_region W _)).trans ?_
    refine ((marksB W).right_arc G.partData (Sum.inl q)).trans ?_
    show G.partData.rightValue (W.second.comp q) _ (-dirSgn (W.out q)) = _
    rw [show W.out q = true from hs]
    norm_num [dirSgn]
    rw [if_pos (show (marksB W).out (Sum.inl q) = true from hs)]
    rfl

end BarNatan.WindowCut

end
