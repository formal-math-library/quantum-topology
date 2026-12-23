/-
A record cut open along a window of the drawings of two frames.
-/
import Canon.Lemmas.BarNatan.FrameDrawing
import Canon.Lemmas.BarNatan.SaddleCut
import Canon.Lemmas.BarNatan.WindowCurves
import Canon.Lemmas.BarNatan.WindowPair

/-!
# The cut along a window of two frames

Two frames whose drawings have a common window give the arcs and regions outside the window, and
the records of the two frames are the pictures with the two crossingless diagrams in the window.

## Main definitions and results

* `BarNatan.WindowCut.cut`: the saddle cut of a window.
* `BarNatan.WindowCut.next`, `BarNatan.WindowCut.partner`: the next end or dart and the free
  curves of the second frame on those of the first that avoid the window.
-/

open Set Diagram Diagram.RawPD Diagram.RawPD.ComplexDrawing

noncomputable section

namespace BarNatan.WindowCut

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  (W : F.complexDrawing.Window G.complexDrawing)

/-- The ends and darts. -/
abbrev Slot (X : OrientedTangleDiagram []) : Type := Fin 4 ⊕ X.toCode.1.toRaw.Dart

/-- The darts of the first code, by crossing and position. -/
abbrev dartA (X : OrientedTangleDiagram []) :
    X.toCode.1.toRaw.Dart ≃ X.toCode.1.toRaw.Dart :=
  Equiv.refl _

/-- The dart of the second code at a dart of the first. -/
def dartB : X.toCode.1.toRaw.Dart ≃ Y.toCode.1.toRaw.Dart where
  toFun d := (W.crossing d.1, d.2 + W.turn d.1)
  invFun d := (W.crossing.symm d.1, d.2 - W.turn (W.crossing.symm d.1))
  left_inv d := by
    refine Prod.ext (W.crossing.symm_apply_apply d.1) ?_
    show d.2 + W.turn d.1 - W.turn (W.crossing.symm (W.crossing d.1)) = d.2
    rw [W.crossing.symm_apply_apply, add_sub_cancel_right]
  right_inv d := Prod.ext (W.crossing.apply_symm_apply d.1) (sub_add_cancel d.2 _)

theorem involutive_first : Function.Involutive ![(3 : Fin 4), 2, 1, 0] := by
  intro q; revert q; decide

theorem involutive_second : Function.Involutive ![(1 : Fin 4), 0, 3, 2] := by
  intro q; revert q; decide

/-- The first drawing runs from an end or dart to the next one. -/
def NextA (z z' : Slot X) (L : ℝ) : Prop := IsNext W.first (dartA X) z z' L

/-- The second drawing runs from an end or dart to the next one. -/
def NextB (z z' : Slot X) (L : ℝ) : Prop := IsNext W.second (dartB W) z z' L

/-- The two drawings leave a marker in the same direction. -/
theorem markOut_eq (z : Slot X) :
    markOut W.out Y.toCode.2.toRaw (dartB W) z = markOut W.out X.toCode.2.toRaw (dartA X) z := by
  rcases z with q | d
  exacts [rfl, W.out_dart d.1 d.2]

theorem exists_next (z : Slot X) : ∃ z' L L', NextA W z z' L ∧ NextB W z z' L' ∧
    (∀ θ ∈ Ioo 0 L', ∃ θ₀ ∈ Ioo 0 L,
      G.complexDrawing.curve (markComp W.second (dartB W) z) (markPar W.second (dartB W) z +
          dirSgn (markOut W.out X.toCode.2.toRaw (dartA X) z) * θ) =
        F.complexDrawing.curve (markComp W.first (dartA X) z) (markPar W.first (dartA X) z +
          dirSgn (markOut W.out X.toCode.2.toRaw (dartA X) z) * θ₀) ∧
      ∃ c : ℝ, 0 < c ∧ G.complexDrawing.velocity (markComp W.second (dartB W) z)
          (markPar W.second (dartB W) z +
            dirSgn (markOut W.out X.toCode.2.toRaw (dartA X) z) * θ) =
        c * F.complexDrawing.velocity (markComp W.first (dartA X) z) (markPar W.first (dartA X) z +
          dirSgn (markOut W.out X.toCode.2.toRaw (dartA X) z) * θ₀)) ∧
    ∀ θ₀ ∈ Ioo 0 L, ∃ θ ∈ Ioo 0 L',
      F.complexDrawing.curve (markComp W.first (dartA X) z) (markPar W.first (dartA X) z +
          dirSgn (markOut W.out Y.toCode.2.toRaw (dartB W) z) * θ₀) =
        G.complexDrawing.curve (markComp W.second (dartB W) z) (markPar W.second (dartB W) z +
          dirSgn (markOut W.out Y.toCode.2.toRaw (dartB W) z) * θ) := by
  obtain ⟨z', L, hA⟩ := exists_isNext W.first (dartA X) W.port_mem W.port_injective
    (fun i t => F.exists_sameParam_of_not_isSimple) z
  obtain ⟨L', hB, hmid⟩ := exists_isNext_of_follows W.first (dartA X) W.port_mem W.second (dartB W)
    (fun d => W.out_dart d.1 d.2) (fun d => W.point_dart d.1 d.2) (fun d => W.dir_dart d.1 d.2)
    W.follows (fun i t => G.exists_sameParam_of_not_isSimple) hA
  obtain ⟨L'', hA', hmid'⟩ := exists_isNext_of_follows W.second (dartB W) W.port_mem W.first
    (dartA X) (fun d => (W.out_dart d.1 d.2).symm) (fun d => (W.point_dart d.1 d.2).symm)
    (fun d => by
      obtain ⟨r, hr, he⟩ := W.dir_dart d.1 d.2
      refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
      show F.complexDrawing.dir d = _
      rw [show (dartB W) d = (W.crossing d.1, d.2 + W.turn d.1) from rfl, he, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul])
    W.follows' (fun i t => F.exists_sameParam_of_not_isSimple) hB
  obtain ⟨-, rfl⟩ := IsNext.unique W.first (dartA X) W.isCompact.isClosed W.port_mem
    W.port_injective hA hA'
  exact ⟨z', L, L', hA, hB, hmid, fun θ₀ hθ₀ =>
    let ⟨θ, hθ, he, _⟩ := hmid' θ₀ hθ₀
    ⟨θ, hθ, he⟩⟩

/-- The next end or dart. -/
def next (z : Slot X) : Slot X := (exists_next W z).choose

/-- The length of the arc in the first drawing. -/
def distA (z : Slot X) : ℝ := (exists_next W z).choose_spec.choose

/-- The length of the arc in the second drawing. -/
def distB (z : Slot X) : ℝ := (exists_next W z).choose_spec.choose_spec.choose

theorem isNextA (z : Slot X) : IsNext W.first (dartA X) z (next W z) (distA W z) :=
  (exists_next W z).choose_spec.choose_spec.choose_spec.1

theorem isNextB (z : Slot X) : IsNext W.second (dartB W) z (next W z) (distB W z) :=
  (exists_next W z).choose_spec.choose_spec.choose_spec.2.1

/-- The markers of the first drawing. -/
abbrev marksA : Markers F.complexDrawing (next W) (Sum.map ![3, 2, 1, 0] id) :=
  IsNext.markers W.first (dartA X) (isNextA W) W.isCompact.isClosed W.port_mem W.port_injective
    involutive_first

/-- The markers of the second drawing. -/
abbrev marksB : Markers G.complexDrawing (next W) (Sum.map ![1, 0, 3, 2] id) :=
  IsNext.markers W.second (dartB W) (isNextB W) W.isCompact.isClosed W.port_mem W.port_injective
    involutive_second

/-- The pairs of values of the regions. -/
abbrev Regions := pairValues F.partData G.partData W.set W.mid

theorem mid_notMem (q : Fin 4) :
    (∀ i, W.mid q ∉ F.partData.partSet i) ∧ ∀ i, W.mid q ∉ G.partData.partSet i :=
  ⟨fun i hi => notMem_support_of_mem_frontier W.first W.isCompact.isClosed (W.mid_mem q)
      (W.mid_ne q) (F.partData.partSet_subset_support i hi),
    fun i hi => notMem_support_of_mem_frontier W.second W.isCompact.isClosed (W.mid_mem q)
      (W.mid_ne q) (G.partData.partSet_subset_support i hi)⟩

theorem regions_subset : Regions W ⊆ F.partData.values ×ˢ G.partData.values := by
  rintro _ (⟨x, ⟨-, hx, hx'⟩, rfl⟩ | ⟨q, rfl⟩)
  · exact ⟨F.partData.partWinding_mem_values hx, G.partData.partWinding_mem_values hx'⟩
  · exact ⟨F.partData.partWinding_mem_values (mid_notMem W q).1,
      G.partData.partWinding_mem_values (mid_notMem W q).2⟩

instance : Finite (Regions W) :=
  ((F.partData.finite_values.prod G.partData.finite_values).subset (regions_subset W)).to_subtype

/-- The numbers of the regions. -/
def regionEquiv : Regions W ≃ Fin (Nat.card (Regions W)) := Finite.equivFin _

theorem right_mem (z : Slot X) :
    ((marksA W).right F.partData z, (marksB W).right G.partData z) ∈ Regions W := by
  have hB := isNextB W z
  obtain ⟨θ₀, hθ₀, he, c, hc, hv⟩ := (exists_next W z).choose_spec.choose_spec.choose_spec.2.2.1
    (distB W z / 2) ⟨half_pos hB.pos, half_lt_self hB.pos⟩
  set s := dirSgn (markOut W.out X.toCode.2.toRaw (dartA X) z) with hs
  have hs1 : s = 1 ∨ s = -1 := by
    rw [hs]; cases markOut W.out X.toCode.2.toRaw (dartA X) z <;> simp [dirSgn]
  have hsimA := (isNextA W z).isSimple
  have hsimB := hB.isSimple
  rw [markOut_eq] at hsimB
  rw [← hs] at hsimA hsimB
  have key : ∀ {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k} {i : Fin k}
      {t L : ℝ}, 0 < L → (∀ θ ∈ Ioo 0 L, A.IsSimple i (t + s * θ)) → ∃ a b,
        (∀ u ∈ Ioo a b, A.IsSimple i u) ∧ ∀ θ ∈ Ioo 0 L, t + s * θ ∈ Ioo a b := by
    intro P o k A i t L hL hsim
    rcases hs1 with h | h <;> rw [h] at hsim ⊢
    · exact ⟨t, t + L, fun u hu => by
        simpa using hsim (u - t) ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
    · exact ⟨t - L, t, fun u hu => by
        simpa using hsim (t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        fun θ hθ => ⟨by linarith [hθ.2], by linarith [hθ.1]⟩⟩
  obtain ⟨a, b, hab, hmemA⟩ := key (isNextA W z).pos hsimA
  obtain ⟨a', b', hab', hmemB⟩ := key hB.pos hsimB
  have hA : (marksA W).right F.partData z = F.partData.rightValue (markComp W.first (dartA X) z)
      (markPar W.first (dartA X) z + s * θ₀) s :=
    F.partData.rightValue_eq_of_simple hab (hmemA θ₀ hθ₀)
      (hmemA (distA W z / 2) ⟨by linarith [(isNextA W z).pos], by linarith [(isNextA W z).pos]⟩)
      (mul_self_pos.2 (dirSgn_ne_zero _))
  have hB' : (marksB W).right G.partData z = G.partData.rightValue (markComp W.second (dartB W) z)
      (markPar W.second (dartB W) z + s * (distB W z / 2)) s := by
    show G.partData.rightValue _ (_ + dirSgn (markOut W.out Y.toCode.2.toRaw (dartB W) z) * _)
      (dirSgn (markOut W.out Y.toCode.2.toRaw (dartB W) z)) = _
    rw [markOut_eq]
    rfl
  rw [hA, hB']
  exact mem_pairValues F.partData G.partData W.isCompact.isClosed (hsimA θ₀ hθ₀) hab'
    (hmemB _ ⟨by linarith [hB.pos], by linarith [hB.pos]⟩) ((isNextA W z).notMem θ₀ hθ₀) he hc hv
    (dirSgn_ne_zero _)

/-- The region at an end or dart. -/
def region (z : Slot X) : Fin (Nat.card (Regions W)) := regionEquiv W ⟨_, right_mem W z⟩

/-- The values of a region. -/
def value (r : Fin (Nat.card (Regions W))) := ((regionEquiv W).symm r).1

theorem value_region (z : Slot X) :
    value W (region W z) = ((marksA W).right F.partData z, (marksB W).right G.partData z) := by
  rw [value, region, Equiv.symm_apply_apply]

theorem value_injective : Function.Injective (value W) := fun _ _ h =>
  (regionEquiv W).symm.injective (Subtype.ext h)

/-- The values at a point between two ends. -/
theorem value_next_port (q : Fin 4) :
    value W (region W (next W (Sum.inl q))) = pairValue F.partData G.partData (W.mid q) := by
  rw [value_region]
  exact Prod.ext (right_next_port W.first (dartA X) (isNextA W) _ _ _ involutive_first _ q)
    (right_next_port W.second (dartB W) (isNextB W) _ _ _ involutive_second _ q)

theorem value_port (q : Fin 4) :
    value W (region W (Sum.inl q)) = pairValue F.partData G.partData (W.mid (q - 1)) := by
  rw [value_region]
  exact Prod.ext
    (right_port W.first (dartA X) (isNextA W) _ _ _ involutive_first _ q (by revert q; decide))
    (right_port W.second (dartB W) (isNextB W) _ _ _ involutive_second _ q (by revert q; decide))

/-- The free curves of the first drawing that avoid the window. -/
abbrev Avoid : Type :=
  {j : Fin X.arcs.loops // ∀ t, F.complexDrawing.curve (F.partData.free j) t ∉ W.set}

theorem exists_partner (j : Avoid W) : ∃ j' u,
    range (G.complexDrawing.curve (G.partData.free j')) =
        range (F.complexDrawing.curve (F.partData.free j.1)) ∧
      G.complexDrawing.curve (G.partData.free j') u =
          F.complexDrawing.curve (F.partData.free j.1) 0 ∧
      ∃ c : ℝ, 0 < c ∧ G.complexDrawing.velocity (G.partData.free j') u =
        c * F.complexDrawing.velocity (F.partData.free j.1) 0 :=
  exists_free_of_follows F.partData G.partData W.follows
    (fun d' => ⟨(dartB W).symm d', by
      conv_rhs => rw [← (dartB W).apply_symm_apply d']
      exact (W.point_dart _ _).symm⟩)
    (fun _ _ => G.exists_sameParam_of_not_isSimple) G.exists_free j.2

/-- The free curve of the second drawing on a free curve that avoids the window. -/
def partner (j : Avoid W) : Fin Y.arcs.loops := (exists_partner W j).choose

theorem pair_mem (j : Avoid W) {s : ℝ} (hs : s ≠ 0) :
    (F.partData.rightValue (F.partData.free j.1) 0 s,
      G.partData.rightValue (G.partData.free (partner W j)) 0 s) ∈ Regions W := by
  obtain ⟨u, -, he, c, hc, hv⟩ := (exists_partner W j).choose_spec
  rw [rightValue_free_eq G.partData (partner W j) 0 u hs]
  exact mem_pairValues F.partData G.partData W.isCompact.isClosed (F.partData.isSimple_free _ _)
    (a := u - 1) (b := u + 1) (fun u' _ => G.partData.isSimple_free _ u')
    ⟨by linarith, by linarith⟩ (j.2 0) he hc hv hs

/-- The number of free curves that avoid the window. -/
abbrev numAvoid : ℕ := Nat.card (Avoid W)

/-- Their numbers. -/
def avoidEquiv : Avoid W ≃ Fin (numAvoid W) := Finite.equivFin _

/-- The region on the right of a free curve that avoids the window, run through with a sign. -/
def sideRegion (l : Fin (numAvoid W)) {s : ℝ} (hs : s ≠ 0) : Fin (Nat.card (Regions W)) :=
  regionEquiv W ⟨_, pair_mem W ((avoidEquiv W).symm l) hs⟩

theorem value_sideRegion (l : Fin (numAvoid W)) {s : ℝ} (hs : s ≠ 0) :
    value W (sideRegion W l hs) =
      (F.partData.rightValue (F.partData.free ((avoidEquiv W).symm l).1) 0 s,
        G.partData.rightValue (G.partData.free (partner W ((avoidEquiv W).symm l))) 0 s) := by
  rw [value, sideRegion, Equiv.symm_apply_apply]

theorem zero_mem :
    ((0, 0) : (_ × _)) ∈ Regions W := by
  have hfar : ∀ᶠ x in Bornology.cobounded ℂ, x ∉ W.set ∧ ((∀ i, x ∉ F.partData.partSet i) ∧
      ∀ i, x ∉ G.partData.partSet i) ∧ pairValue F.partData G.partData x = 0 :=
    (show ∀ᶠ x in Bornology.cobounded ℂ, x ∉ W.set from W.isCompact.isBounded).and
      (((Filter.eventually_all.2 fun i => (F.partData.isPieceFamily.isCompact i).isBounded).and
        (Filter.eventually_all.2 fun i => (G.partData.isPieceFamily.isCompact i).isBounded)).and
      (((Filter.eventually_all.2 fun i => F.partData.isPieceFamily.eventually_eq_zero i).and
        (Filter.eventually_all.2 fun i => G.partData.isPieceFamily.eventually_eq_zero i)).mono
        fun x hx => Prod.ext (funext hx.1) (funext hx.2)))
  obtain ⟨x, hxK, hoff, hx0⟩ := hfar.exists
  exact .inl ⟨x, ⟨hxK, hoff⟩, hx0⟩

theorem start_inl (q : Fin 4) :
    W.out q = ![!(!W.out 0), !W.out 0, !(!W.out 0), !W.out 0] q := by
  have h1 := W.second.out_pair 0
  have h2 := W.first.out_pair 1
  have h3 := W.first.out_pair 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3
  fin_cases q <;> simp_all

theorem face (z : Slot X) : region W (windowRot (next W z)) = region W z := by
  refine value_injective W ?_
  have hinv : next W (next W z) = z := (marksA W).involutive_arc z
  rcases hn : next W z with q | d
  · conv_rhs => rw [← hinv, hn, value_next_port]
    show value W (region W (Sum.inl (q + 1))) = _
    rw [value_port, add_sub_cancel_right]
  · conv_rhs => rw [← hinv, hn, value_region]
    show value W (region W (Sum.inr (d.1, d.2 + 1))) = _
    rw [value_region]
    refine Prod.ext ?_ ?_
    · show (marksA W).right F.partData ((marksA W).dart (X.toCode.1.toRaw.rot d)) =
        (marksA W).right F.partData (next W ((marksA W).dart d))
      rw [(marksA W).right_dart, (marksA W).left_dart]
      have h := F.partData.sideValue_rot_edge (X.toCode.1.toRaw.edge d)
      rwa [X.toCode.1.toRaw.edge_edge] at h
    · have e1 : (Sum.inr (d.1, d.2 + 1) : Slot X) =
          (marksB W).dart (Y.toCode.1.toRaw.rot (dartB W d)) := by
        refine congrArg Sum.inr ((Equiv.eq_symm_apply _).2 (Prod.ext rfl ?_))
        exact add_right_comm d.2 1 (W.turn d.1)
      have e2 : (Sum.inr d : Slot X) = (marksB W).dart (dartB W d) :=
        congrArg Sum.inr ((dartB W).symm_apply_apply d).symm
      show (marksB W).right G.partData (Sum.inr (d.1, d.2 + 1)) =
        (marksB W).right G.partData (next W (Sum.inr d))
      rw [e1, e2, (marksB W).right_dart, (marksB W).left_dart]
      have h := G.partData.sideValue_rot_edge (Y.toCode.1.toRaw.edge (dartB W d))
      rwa [Y.toCode.1.toRaw.edge_edge] at h

/-- A region off the window is known by its first value. -/
theorem eq_of_fst_eq' {p p' : Fin (Nat.card (Regions W))}
    (hne : ∀ q, value W p ≠ pairValue F.partData G.partData (W.mid q))
    (h : (value W p).1 = (value W p').1) : value W p = value W p' :=
  eq_of_fst_eq F.partData G.partData W.isCompact.isClosed
    (fun q => ⟨W.first.comp q, W.first.par q, W.first.point q⟩) W.frontier_cover
    (fun x hx hne => ⟨notMem_support_of_mem_frontier W.first W.isCompact.isClosed hx hne,
      notMem_support_of_mem_frontier W.second W.isCompact.isClosed hx hne⟩)
    (fun q => ⟨W.mid_mem q, W.mid_ne q⟩) (fun _ => F.exists_partSet)
    (fun x hx hxK => by
      obtain ⟨j, t, rfl⟩ := hx
      obtain ⟨i, ψ, -, -, hψ⟩ := W.follows' j t t le_rfl fun u hu hm => by
        obtain rfl := le_antisymm hu.2 hu.1
        exact hxK (interior_subset hm)
      exact ⟨i, ψ t, (hψ t ⟨le_rfl, le_rfl⟩).1⟩)
    ((regionEquiv W).symm p).2 ((regionEquiv W).symm p').2 hne h

theorem connected (f : Fin (Nat.card (Regions W)) → Bool)
    (hf : ∀ x, f (region W (next W x)) = f (region W x))
    (hl : ∀ l, f (sideRegion W l one_ne_zero) = f (sideRegion W l (neg_ne_zero.2 one_ne_zero)))
    (r r' : Fin (Nat.card (Regions W))) : f r = f r' := by
  classical
  -- all corners have one colour
  set c := f (region W (Sum.inl 0))
  have hcorner : ∀ p, (∃ q, value W p = pairValue F.partData G.partData (W.mid q)) → f p = c := by
    have hstep : ∀ q : Fin 4, f (region W (Sum.inl (q + 1))) = f (region W (Sum.inl q)) :=
        fun q => by
      rw [← hf (Sum.inl q)]
      refine congrArg f (value_injective W ?_)
      rw [value_port, value_next_port, add_sub_cancel_right]
    have hall : ∀ q : Fin 4, f (region W (Sum.inl q)) = c := fun q => by
      fin_cases q
      exacts [rfl, hstep 0, (hstep 1).trans (hstep 0),
        (hstep 2).trans ((hstep 1).trans (hstep 0))]
    rintro p ⟨q, hq⟩
    rw [← hall (q + 1)]
    refine congrArg f (value_injective W ?_)
    rw [value_port, add_sub_cancel_right, hq]
  let f' := fun v => if hv : ∃ p, (value W p).1 = v then f hv.choose else c
  have hff' : ∀ p, f' (value W p).1 = f p := by
    intro p
    have hex : ∃ p', (value W p').1 = (value W p).1 := ⟨p, rfl⟩
    simp only [f', dif_pos hex]
    by_cases h1 : ∃ q, value W p = pairValue F.partData G.partData (W.mid q)
    · by_cases h2 : ∃ q, value W hex.choose = pairValue F.partData G.partData (W.mid q)
      · rw [hcorner _ h2, hcorner _ h1]
      · push Not at h2
        refine congrArg f (value_injective W ?_)
        exact eq_of_fst_eq' W h2 hex.choose_spec
    · push Not at h1
      refine congrArg f (value_injective W ?_)
      exact (eq_of_fst_eq' W h1 hex.choose_spec.symm).symm
  let h : Slot X → Bool := fun z => f' ((marksA W).right F.partData z)
  have hh : ∀ z, h z = f (region W z) := fun z => by
    rw [← hff', value_region]
  have hb : ∀ z, h (Sum.map ![3, 2, 1, 0] id z) = h z := by
    rintro (q | d)
    swap
    · rfl
    refine ((hh _).trans ((hf _).symm.trans (hh _).symm)).trans ?_
    exact congrArg f' ((marksA W).right_arc_seam F.partData (seam_port_ne W.first q))
  have hedge : ∀ d, f' (F.partData.sideValue (X.toCode.1.toRaw.edge d)) =
      f' (F.partData.sideValue d) := fun d => by
    rw [← (marksA W).right_dart, ← (marksA W).right_dart]
    refine ((marksA W).apply_eq_of_rel (f := h) (fun z => by rw [hh, hh, hf]) hb ?_).symm
    exact (marksA W).through_dart d ▸ curveSetoid_through _ _ ((marksA W).seam_dart d)
  have hloop : ∀ j, f' (F.partData.innerValue j) = f' (F.partData.outerValue j) := by
    intro j
    by_cases hj : ∀ t, F.complexDrawing.curve (F.partData.free j) t ∉ W.set
    · have h1 := hl (avoidEquiv W ⟨j, hj⟩)
      rw [← hff', ← hff', value_sideRegion, value_sideRegion, Equiv.symm_apply_apply] at h1
      rcases Sym2.eq_iff.1 (F.partData.rightValue_free_pair j 0 one_ne_zero) with
        ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1, ← e2]; exact h1
      · rw [← e1, ← e2]; exact h1.symm
    · push Not at hj
      obtain ⟨t, ht⟩ := hj
      obtain ⟨q, hq⟩ := exists_port_of_free W.first F.partData ht
      have h1 : h (next W (Sum.inl q)) = h (Sum.inl q) := by rw [hh, hh, hf]
      rcases Sym2.eq_iff.1 (right_pair_free W.first (dartA X) (isNextA W) W.isCompact.isClosed
        W.port_mem W.port_injective involutive_first F.partData hq) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1, ← e2]; exact h1.symm
      · rw [← e1, ← e2]; exact h1
  have key := F.partData.eq_of_colouring f' hedge hloop
  have hconst : ∀ p, f p = f' 0 := fun p => by
    rw [← hff']
    exact key _ (regions_subset W ((regionEquiv W).symm p).2).1
  rw [hconst r, hconst r']

theorem range_partner (j : Avoid W) :
    range (G.complexDrawing.curve (G.partData.free (partner W j))) =
    range (F.complexDrawing.curve (F.partData.free j.1)) :=
  (exists_partner W j).choose_spec.choose_spec.1

theorem partner_notMem (j : Avoid W) (t : ℝ) :
    G.complexDrawing.curve (G.partData.free (partner W j)) t ∉ W.set := by
  obtain ⟨u, hu⟩ := (range_partner W j).subset (mem_range_self t)
  exact hu ▸ j.2 u

theorem partner_injective : Function.Injective (partner W) := fun j j' h => Subtype.ext
  (free_eq_of_range_eq F.partData
    ((range_partner W j).symm.trans ((congrArg (fun i => range (G.complexDrawing.curve
      (G.partData.free i))) h).trans (range_partner W j'))))

/-- A cycle and values on the free curves that avoid the window are the differences of a function
on the regions. -/
def Bounds (z : Slot X → ZMod 2) (m : Fin (numAvoid W) → ZMod 2) : Prop :=
  ∃ f : Fin (Nat.card (Regions W)) → ZMod 2,
    (∀ x, f (region W x) + f (region W (next W x)) = z x) ∧
    ∀ l, f (sideRegion W l one_ne_zero) + f (sideRegion W l (neg_ne_zero.2 one_ne_zero)) = m l

theorem bounds_first {z : Slot X → ZMod 2} (hz : ∀ x, z (next W x) = z x)
    (hsum : ∀ c, ∑ p : ZMod 4, z (Sum.inr (c, p)) = 0)
    (hτ : ∀ q, z (Sum.inl (![3, 2, 1, 0] q)) = z (Sum.inl q)) (m : Fin (numAvoid W) → ZMod 2) :
    Bounds W z m := by
  classical
  obtain ⟨f, hf, hfl⟩ := exists_seam_potential W.first (dartA X) (isNextA W) W.isCompact.isClosed
    W.port_mem W.port_injective involutive_first F.partData F.exists_free F.exists_potential z hz
    hτ hsum (fun j => if hj : ∀ t, F.complexDrawing.curve (F.partData.free j) t ∉ W.set
      then m (avoidEquiv W ⟨j, hj⟩) else 0)
  refine ⟨fun r => f (value W r).1, fun x => ?_, fun l => ?_⟩
  · simp only [value_region]
    exact hf x
  · simp only [value_sideRegion]
    rw [add_eq_add_of_pair_eq f (F.partData.rightValue_free_pair _ 0 one_ne_zero),
      hfl _ ((avoidEquiv W).symm l).2, dif_pos ((avoidEquiv W).symm l).2, Subtype.coe_eta,
      Equiv.apply_symm_apply]

theorem bounds_second {z : Slot X → ZMod 2} (hz : ∀ x, z (next W x) = z x)
    (hsum : ∀ c, ∑ p : ZMod 4, z (Sum.inr (c, p)) = 0)
    (hτ : ∀ q, z (Sum.inl (![1, 0, 3, 2] q)) = z (Sum.inl q)) (m : Fin (numAvoid W) → ZMod 2) :
    Bounds W z m := by
  classical
  have hsum' : ∀ c', ∑ i : ZMod 4, z (Sum.inr ((dartB W).symm (c', i))) = 0 := fun c' =>
    (Fintype.sum_equiv (Equiv.subRight (W.turn (W.crossing.symm c'))) _
      (fun p => z (Sum.inr (W.crossing.symm c', p))) fun i => rfl).trans (hsum _)
  obtain ⟨f, hf, hfl⟩ := exists_seam_potential W.second (dartB W) (isNextB W) W.isCompact.isClosed
    W.port_mem W.port_injective involutive_second G.partData G.exists_free G.exists_potential z hz
    hτ hsum' (fun j' => if hj : ∃ j, partner W j = j' then m (avoidEquiv W hj.choose) else 0)
  refine ⟨fun r => f (value W r).2, fun x => ?_, fun l => ?_⟩
  · simp only [value_region]
    exact hf x
  · simp only [value_sideRegion]
    have hex : ∃ j, partner W j = partner W ((avoidEquiv W).symm l) := ⟨_, rfl⟩
    rw [add_eq_add_of_pair_eq f (G.partData.rightValue_free_pair _ 0 one_ne_zero),
      hfl _ (partner_notMem W _), dif_pos hex, partner_injective W hex.choose_spec,
      Equiv.apply_symm_apply]

/-- There is a cycle through the first end and one of its two neighbours. -/
theorem exists_cycle : ∃ c : Slot X → ZMod 2, (∀ x, c (next W x) = c x) ∧
    (∀ k, ∑ p : ZMod 4, c (Sum.inr (k, p)) = 0) ∧ ∃ q : Fin 4, (q = 1 ∨ q = 3) ∧
      ∀ r, c (Sum.inl r) = if r = 0 ∨ r = q then 1 else 0 := by
  classical
  let b : Slot X → Slot X := Sum.map id X.toCode.1.toRaw.opp
  have hopp : ∀ p : ZMod 4, p + 2 + 2 = p := by decide
  have hb : Function.Involutive b := by
    rintro (q | d)
    exacts [rfl, congrArg Sum.inr (Prod.ext rfl (hopp d.2))]
  have ha := (marksA W).involutive_arc
  have hflip : ∀ y, b y ≠ y → markOut W.out X.toCode.2.toRaw (dartA X) (b y) =
      !markOut W.out X.toCode.2.toRaw (dartA X) y := by
    rintro (q | d) hy
    exacts [absurd rfl hy, X.toCode.2.toRaw.out_opp d]
  have h0 : b (Sum.inl 0) = Sum.inl 0 := rfl
  have hfix := b_through ha hb h0
  obtain ⟨q, hq⟩ : ∃ q, through (next W) b (Sum.inl 0) = Sum.inl q := by
    rcases hx : through (next W) b (Sum.inl 0) with q | d
    · exact ⟨q, rfl⟩
    · rw [hx] at hfix
      exact absurd (congrArg Prod.snd (Sum.inr_injective hfix))
        ((by decide : ∀ p : ZMod 4, p + 2 ≠ p) d.2)
  have hout : W.out q = !W.out 0 := by
    have h1 := through_flip (f := markOut W.out X.toCode.2.toRaw (dartA X))
      (fun y => (marksA W).out_arc y) hflip (Sum.inl 0)
    rwa [hq] at h1
  refine ⟨fun x => if (curveSetoid ha hb).r (Sum.inl 0) x then 1 else 0, fun x => ?_, fun k => ?_,
    q, ?_, fun r => ?_⟩
  · exact if_congr ⟨fun h => (curveSetoid ha hb).trans h (curveSetoid_arc ha hb x),
      fun h => (curveSetoid ha hb).trans h ((curveSetoid ha hb).symm (curveSetoid_arc ha hb x))⟩
      rfl rfl
  · have h2 : ∀ p : ZMod 4, (if (curveSetoid ha hb).r (Sum.inl 0) (Sum.inr (k, p + 2)) then
        (1 : ZMod 2) else 0) =
        if (curveSetoid ha hb).r (Sum.inl 0) (Sum.inr (k, p)) then 1 else 0 :=
      fun p => if_congr
        ⟨fun h => (curveSetoid ha hb).trans h (curveSetoid_seam ha hb (Sum.inr (k, p))),
          fun h => (curveSetoid ha hb).trans h
            ((curveSetoid ha hb).symm (curveSetoid_seam ha hb (Sum.inr (k, p))))⟩ rfl rfl
    have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 0 + 2, 1 + 2} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    beta_reduce
    rw [h2 0, h2 1]
    exact (by decide : ∀ u v : ZMod 2, u + (v + (u + v)) = 0) _ _
  · have h1 := start_inl W q
    rw [hout] at h1
    revert h1
    cases W.out 0 <;> fin_cases q <;> simp
  · refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
    · rcases eq_or_eq_through_of_curveSetoid ha hb h0 (show b (Sum.inl r) = Sum.inl r from rfl) h
        with he | he
      exacts [.inl (Sum.inl_injective he), .inr (Sum.inl_injective (he.trans hq))]
    · rintro (rfl | rfl)
      · exact (curveSetoid ha hb).refl _
      · exact hq ▸ curveSetoid_through ha hb h0

/-- **Every cycle bounds.** -/
theorem potential (z : Slot X → ZMod 2) (hz : ∀ x, z (next W x) = z x)
    (hsum : ∀ c, ∑ p : ZMod 4, z (Sum.inr (c, p)) = 0) (hports : ∑ q, z (Sum.inl q) = 0)
    (m : Fin (numAvoid W) → ZMod 2) : Bounds W z m := by
  rw [Fin.sum_univ_four] at hports
  -- a cycle with one value on the two ends of each arc of one of the drawings
  have easy : ∀ (z : Slot X → ZMod 2), (∀ x, z (next W x) = z x) →
      (∀ c, ∑ p : ZMod 4, z (Sum.inr (c, p)) = 0) →
      z (Sum.inl 0) + z (Sum.inl 1) + z (Sum.inl 2) + z (Sum.inl 3) = 0 →
      (z (Sum.inl 0) = z (Sum.inl 3) ∨ z (Sum.inl 0) = z (Sum.inl 1)) →
      ∀ m, Bounds W z m := by
    intro z hz hsum hports h m
    have key : ∀ u v w x : ZMod 2, u + v + w + x = 0 →
        (u = x → v = w) ∧ (u = v → w = x) := by decide
    obtain ⟨k1, k2⟩ := key _ _ _ _ hports
    rcases h with h | h
    · refine bounds_first W hz hsum (fun q => ?_) m
      fin_cases q
      exacts [h.symm, (k1 h).symm, k1 h, h]
    · refine bounds_second W hz hsum (fun q => ?_) m
      fin_cases q
      exacts [h.symm, h, (k2 h).symm, k2 h]
  by_cases h : z (Sum.inl 0) = z (Sum.inl 3) ∨ z (Sum.inl 0) = z (Sum.inl 1)
  · exact easy z hz hsum hports h m
  push Not at h
  obtain ⟨c, hc, hcsum, q, hq, hcr⟩ := exists_cycle W
  have hcports : c (Sum.inl 0) + c (Sum.inl 1) + c (Sum.inl 2) + c (Sum.inl 3) = 0 ∧
      ((c (Sum.inl 0) = c (Sum.inl 3) ∧ c (Sum.inl 1) = 0) ∨
        (c (Sum.inl 0) = c (Sum.inl 1) ∧ c (Sum.inl 3) = 0)) ∧ c (Sum.inl 0) = 1 := by
    simp only [hcr]
    rcases hq with rfl | rfl <;> decide
  obtain ⟨hc0, hc1, hc2⟩ := hcports
  obtain ⟨f₁, hf₁, hl₁⟩ := easy c hc hcsum hc0 (hc1.imp And.left And.left) 0
  obtain ⟨f₂, hf₂, hl₂⟩ := easy (fun x => z x + c x) (fun x => by rw [hz, hc])
    (fun k => by rw [Finset.sum_add_distrib, hsum, hcsum, add_zero])
    (by linear_combination hports + hc0)
    (by
      have key : ∀ u v : ZMod 2, u ≠ v → u + 1 = v + 0 := by decide
      rcases hc1 with ⟨-, h0⟩ | ⟨-, h0⟩
      · exact .inr (by rw [hc2, h0]; exact key _ _ h.2)
      · exact .inl (by rw [hc2, h0]; exact key _ _ h.1)) m
  refine ⟨fun r => f₁ r + f₂ r, fun x => ?_, fun l => ?_⟩
  · have h1 := hf₂ x
    linear_combination (norm := ring_nf) hf₁ x + h1 + CharTwo.add_self_eq_zero (c x)
  · have h1 := hl₁ l
    simp only [Pi.zero_apply] at h1
    linear_combination h1 + hl₂ l

/-- **The arcs and regions outside the window.** -/
def cut : SaddleCut X where
  enters := !W.out 0
  next := next W
  next_next := (marksA W).involutive_arc
  start := markOut W.out X.toCode.2.toRaw (dartA X)
  start_inl := start_inl W
  start_inr _ := rfl
  start_next x := (marksA W).out_arc x
  loops := numAvoid W
  regions := Nat.card (Regions W)
  region := region W
  outer := regionEquiv W ⟨_, zero_mem W⟩
  sides l := s(sideRegion W l one_ne_zero, sideRegion W l (neg_ne_zero.2 one_ne_zero))
  left l := sideRegion W l (neg_ne_zero.2 one_ne_zero)
  left_mem _ := Sym2.mem_mk_right _ _
  face := face W
  connected f hf hl := connected W f hf fun l => by
    have h := hl l
    rwa [Sym2.map_mk, Sym2.mk_isDiag_iff] at h
  potential := potential W

end BarNatan.WindowCut

end
