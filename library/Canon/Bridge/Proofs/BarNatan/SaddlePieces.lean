import Canon.Bridge.Proofs.BarNatan.BandReading
import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.RenumberedDrawing
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Edges
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage

/-!
# Saddle pieces under other names of the places of their band

A saddle piece is one for every band with the same ends and sides in relabelled codes: the two
arcs over the disc may be named in either order, and each edge from either of its slots.

## Main results

* `Canon.LinkCobordism.IsSaddlePiece.pullback`.
-/

noncomputable section

open Set

namespace Canon

namespace LinkDiagram

variable {D E : LinkDiagram}

/-- Two marked points name one edge or free circle. -/
def SamePlace (D : LinkDiagram) (e x : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    Prop :=
  e = x ∨ ∃ z, x = .inl z ∧ e = .inl (D.edge z)

theorem SamePlace.symm {e x : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (h : D.SamePlace e x) : D.SamePlace x e := by
  rcases h with rfl | ⟨z, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨D.edge z, rfl, congrArg Sum.inl (D.edge_edge z).symm⟩

theorem SamePlace.trans {e x y : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (h : D.SamePlace e x) (h' : D.SamePlace x y) : D.SamePlace e y := by
  rcases h with rfl | ⟨z, rfl, rfl⟩
  · exact h'
  rcases h' with rfl | ⟨w, rfl, hw⟩
  · exact .inr ⟨z, rfl, rfl⟩
  · obtain rfl := Sum.inl_injective hw
    exact .inl (congrArg Sum.inl (D.edge_edge w))

theorem SamePlace.map {e x : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (h : D.SamePlace e x) (M : D.Relabelling E) : E.SamePlace (M.point e) (M.point x) := by
  rcases h with rfl | ⟨z, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_, rfl, congrArg Sum.inl (M.edge_eq z)⟩

theorem Drawing.liesOn_samePlace {L : Link} (V : D.Drawing L)
    {e x : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles} (h : D.SamePlace e x)
    {p : Fin L.numComponents × ℝ} (hp : V.LiesOn e p) : V.LiesOn x p := by
  rcases h with rfl | ⟨z, rfl, rfl⟩
  · exact hp
  · have := V.liesOn_edge hp
    rwa [D.edge_edge] at this

theorem samePlace_iff {e x : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles} :
    D.SamePlace e x ↔ match x with
      | .inl y => D.OnEdge e y
      | .inr k => e = .inr k := by
  rcases x with y | k
  · constructor
    · rintro (rfl | ⟨z, hz, rfl⟩)
      · exact ⟨y, rfl, .inl rfl⟩
      · obtain rfl := Sum.inl_injective hz
        exact ⟨_, rfl, .inr (D.edge_edge y).symm⟩
    · rintro ⟨z, rfl, rfl | rfl⟩
      · exact .inl rfl
      · exact .inr ⟨_, rfl, congrArg Sum.inl (D.edge_edge z).symm⟩
  · exact ⟨fun h => h.elim id fun ⟨_, hz, _⟩ => absurd hz Sum.inr_ne_inl, .inl⟩

namespace SaddleBand

variable (b : D.SaddleBand)

theorem isEndPlace_iff (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    b.IsEndPlace p ↔ D.SamePlace b.ends.1 p ∨ D.SamePlace b.ends.2 p := by
  rw [samePlace_iff, samePlace_iff]
  cases p <;> exact Iff.rfl

theorem isSidePlace_iff (p : (Fin D.numCrossings × Fin 4) ⊕ Fin b.numFreeCircles) :
    b.IsSidePlace p ↔ (D.saddle b).SamePlace b.newEnds.1 p ∨
      (D.saddle b).SamePlace b.newEnds.2 p := by
  refine Iff.trans ?_ (or_congr samePlace_iff.symm samePlace_iff.symm)
  cases p <;> exact Iff.rfl

end SaddleBand

/-- Pairs of places of which the members of either have a fellow in the other are equal pairs. -/
theorem samePlace_pair {a b c d : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (ha : D.SamePlace c a ∨ D.SamePlace d a) (hb : D.SamePlace c b ∨ D.SamePlace d b)
    (hc : D.SamePlace a c ∨ D.SamePlace b c) (hd : D.SamePlace a d ∨ D.SamePlace b d) :
    D.SamePlace c a ∧ D.SamePlace d b ∨ D.SamePlace c b ∧ D.SamePlace d a := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rcases hd with hd | hd
    · exact .inr ⟨hb, hd.symm⟩
    · exact .inl ⟨ha, hd.symm⟩
  · exact .inl ⟨ha, hb⟩
  · exact .inr ⟨hb, ha⟩
  · rcases hc with hc | hc
    · exact .inl ⟨hc.symm, hb⟩
    · exact .inr ⟨hc.symm, ha⟩

namespace Drawing

variable {L : Link} {V : D.Drawing L} {centre : ℝ × ℝ} {radius : ℝ}

/-- The two arcs over a disc may be named in either order and by any names of their places. -/
theorem HasTwoArcsOver.congr {a b c d : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (h : V.HasTwoArcsOver centre radius c d)
    (hs : D.SamePlace c a ∧ D.SamePlace d b ∨ D.SamePlace c b ∧ D.SamePlace d a) :
    V.HasTwoArcsOver centre radius a b := by
  obtain ⟨p, q, hp, hq, hpi, hqi, hpo, hqo, hne, hsub⟩ := h
  rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨p, q, V.liesOn_samePlace h₁ hp, V.liesOn_samePlace h₂ hq, hpi, hqi, hpo, hqo, hne, hsub⟩
  · exact ⟨q, p, V.liesOn_samePlace h₂ hq, V.liesOn_samePlace h₁ hp, hqi, hpi, hqo, hpo,
      hne.symm, hsub.trans (union_comm _ _).subset⟩

/-- The two arcs over a disc of a relabelled code. -/
theorem HasTwoArcsOver.pullback {M : E.Relabelling D}
    {a b : (Fin E.numCrossings × Fin 4) ⊕ Fin E.numFreeCircles}
    (h : V.HasTwoArcsOver centre radius (M.point a) (M.point b)) :
    (V.pullback M).HasTwoArcsOver centre radius a b := by
  obtain ⟨p, q, hp, hq, hrest⟩ := h
  exact ⟨p, q, (V.liesOn_pullback M _ p).2 hp, (V.liesOn_pullback M _ q).2 hq, hrest⟩

variable {K : Link} {U : Set (ℝ × ℝ)}

/-- Where two links agree off a disc over which one has only arcs of one component, a component of
the other with a point over the disc has off it only points of that component. -/
theorem exists_curve_eq_of_mem (hsame : L.image \ cylinderOver (openRoundDisc centre radius) =
      K.image \ cylinderOver (openRoundDisc centre radius))
    {i : Fin L.numComponents}
    (harcs : ∀ y ∈ L.image, y ∈ cylinderOver (roundDisc centre radius) → y ∈ range (L.curve i))
    {l : Fin K.numComponents} {v s : ℝ} (hv : K.shadow l v ∈ openRoundDisc centre radius)
    (hs : K.shadow l s ∉ roundDisc centre radius) : ∃ u, L.curve i u = K.curve l s := by
  have hsub : openRoundDisc centre radius ⊆ roundDisc centre radius := fun y hy => by
    simp only [openRoundDisc, roundDisc, mem_ofPred_eq] at hy ⊢
    exact hy.le
  obtain ⟨j, u, hu⟩ := mem_iUnion.1
    (hsame.superset ⟨mem_iUnion.2 ⟨l, s, rfl⟩, fun h => hs (hsub h)⟩).1
  by_cases hj : j = i
  · subst hj
    exact ⟨u, hu⟩
  exfalso
  set C := cylinderOver (roundDisc centre radius)
  have hC : IsClosed C :=
    (isClosed_le (by fun_prop) continuous_const).preimage (by fun_prop : Continuous fun x :
      EuclideanSpace ℝ (Fin 3) => (x 0, x 1))
  have hrange : ∀ m, IsClosed (range (L.curve m)) := fun m => by
    rw [← (L.periodic m).image_Icc one_pos 0]
    exact (isCompact_Icc.image (L.smooth m).continuous).isClosed
  set B := C ∪ ⋃ m ∈ {m | m ≠ j}, range (L.curve m)
  have hB : IsClosed B := hC.union ((Set.toFinite _).isClosed_biUnion fun m _ => hrange m)
  have hcover : range (K.curve l) ⊆ range (L.curve j) ∪ B := by
    rintro y ⟨w, rfl⟩
    by_cases hy : K.curve l w ∈ C
    · exact .inr (.inl hy)
    · obtain ⟨m, z, hz⟩ := mem_iUnion.1
        (hsame.superset ⟨mem_iUnion.2 ⟨l, w, rfl⟩, fun h => hy (hsub h)⟩).1
      by_cases hm : m = j
      · exact .inl (hm ▸ ⟨z, hz⟩)
      · exact .inr (.inr (mem_iUnion₂.2 ⟨m, hm, z, hz⟩))
  obtain ⟨y, -, ⟨w, hw⟩, hy⟩ := isPreconnected_closed_iff.1
    (isPreconnected_range (K.smooth l).continuous) _ _ (hrange j) hB hcover
    ⟨K.curve l s, ⟨s, rfl⟩, u, hu⟩ ⟨K.curve l v, ⟨v, rfl⟩, .inl (hsub hv)⟩
  rcases hy with hy | hy
  · obtain ⟨z, hz⟩ := harcs y (hw ▸ mem_iUnion.2 ⟨j, w, rfl⟩) hy
    exact hj (L.eq_imp _ _ _ _ (hw.trans hz.symm)).1
  · obtain ⟨m, hm, z, hz⟩ := mem_iUnion₂.1 hy
    exact hm (L.eq_imp _ _ _ _ (hz.trans hw.symm)).1

end Drawing

end LinkDiagram

namespace LinkCobordism

open LinkDiagram

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {D E : LinkDiagram} {a c : ℝ}
  {b : D.SaddleBand} {b' : E.SaddleBand} {V : D.Drawing L} {V' : (D.saddle b).Drawing L'}

/-- A saddle piece for every band with the same ends and sides in relabelled codes. -/
theorem IsSaddlePiece.pullback (h : T.IsSaddlePiece a c b V V') (R : E.Relabelling D)
    (R' : (E.saddle b').Relabelling (D.saddle b))
    (hc : ∀ k : Fin E.numCrossings, (R'.crossing k : Fin D.numCrossings) = R.crossing k)
    (hend : ∀ p, b'.IsEndPlace p ↔ b.IsEndPlace (R.point p))
    (hside : ∀ p, b'.IsSidePlace p ↔ b.IsSidePlace (R'.point p))
    (hk : ∀ k, ¬ b'.IsEndPlace (.inr k) →
      R'.point (b'.point (.inr k)) = b.point (.inr (R.circle k))) :
    T.IsSaddlePiece a c b' (V.pullback R) (V'.pullback R') := by
  obtain ⟨hs, centre, radius, hh, hcr, ⟨hout, -, -, hcirc, himg⟩, harcs, harcs', hcrit⟩ := h
  have hR : ∀ q, ∃ p, R.point p = q := by
    rintro (⟨k, j⟩ | k)
    · exact ⟨.inl (R.crossing.symm k, j),
        congrArg Sum.inl (Prod.ext (R.crossing.apply_symm_apply k) rfl)⟩
    · exact ⟨.inr (R.circle.symm k), congrArg Sum.inr (R.circle.apply_symm_apply k)⟩
  have hR' : ∀ q, ∃ p, R'.point p = q := by
    rintro (⟨k, j⟩ | k)
    · exact ⟨.inl (R'.crossing.symm k, j),
        congrArg Sum.inl (Prod.ext (R'.crossing.apply_symm_apply k) rfl)⟩
    · exact ⟨.inr (R'.circle.symm k), congrArg Sum.inr (R'.circle.apply_symm_apply k)⟩
  refine ⟨hs, centre, radius, hh, fun k => ⟨(hcr (R.crossing k)).1, ?_⟩,
    ⟨fun k _ => ?_, fun k hx => absurd hx (Finset.notMem_empty _),
      fun k hx => absurd hx (Finset.notMem_empty _), fun k => ?_, himg⟩,
    Drawing.HasTwoArcsOver.pullback (harcs.congr (samePlace_pair ?_ ?_ ?_ ?_)),
    Drawing.HasTwoArcsOver.pullback (harcs'.congr (samePlace_pair ?_ ?_ ?_ ?_)), hcrit⟩
  · exact (congrArg (fun j : Fin (D.saddle b).numCrossings =>
      V'.crossingPoint j ∉ roundDisc centre radius) (hc k)).mpr (hcr (R.crossing k)).2
  · obtain ⟨-, h₂, h₃⟩ := hout (R.crossing k) (Finset.notMem_empty _)
    exact ⟨Finset.notMem_empty _, h₂, (congrArg V'.crossingPoint (hc k)).trans h₃⟩
  · obtain ⟨p, p', hp, hp', hU, he⟩ := hcirc (R.circle k)
    by_cases hek : b'.IsEndPlace (.inr k)
    swap
    · refine ⟨p, p', hp, (V'.liesOn_pullback R' _ p').2 ?_, hU, he⟩
      rw [hk k hek]
      exact hp'
    by_cases hsame : (D.saddle b).SamePlace (b.point (.inr (R.circle k)))
        (R'.point (b'.point (.inr k)))
    · exact ⟨p, p', hp, (V'.liesOn_pullback R' _ p').2 (V'.liesOn_samePlace hsame hp'), hU, he⟩
    have hend' : b.IsEndPlace (.inr (R.circle k)) := (hend _).1 hek
    have hP : b.IsSidePlace (R'.point (b'.point (.inr k))) :=
      (hside _).1 (b'.isSidePlace_point hek)
    obtain ⟨P, hPe⟩ : ∃ P, R'.point (b'.point (.inr k)) = P := ⟨_, rfl⟩
    rw [hPe] at hsame
    replace hP := hPe ▸ hP
    have hQ := b.isSidePlace_point hend'
    cases b with
    | betweenEdges => simp [SaddleBand.IsEndPlace, SaddleBand.ends] at hend'
    | onEdge => simp [SaddleBand.IsEndPlace, SaddleBand.ends] at hend'
    | edgeCircle x i =>
      replace hP := (SaddleBand.isSidePlace_iff (.edgeCircle x i) P).1 hP
      replace hQ := (SaddleBand.isSidePlace_iff (.edgeCircle x i) _).1 hQ
      exact absurd ((hQ.elim id id).symm.trans (hP.elim id id)) hsame
    | betweenCircles i j ne =>
      replace hP := (SaddleBand.isSidePlace_iff (.betweenCircles i j ne) P).1 hP
      replace hQ := (SaddleBand.isSidePlace_iff (.betweenCircles i j ne) _).1 hQ
      exact absurd ((hQ.elim id id).symm.trans (hP.elim id id)) hsame
    | onCircle i =>
      obtain rfl : i = R.circle k := by
        simpa [SaddleBand.IsEndPlace, SaddleBand.ends] using hend'
      obtain ⟨p₀, q₀, hp₀, hq₀, -, -, -, -, -, hX⟩ := harcs
      obtain ⟨p₁, q₁, hp₁, hq₁, hp₁i, hq₁i, hp₁o, hq₁o, -, -⟩ := harcs'
      have hi : ∀ y ∈ L.image, y ∈ cylinderOver (roundDisc centre radius) →
          y ∈ range (L.curve (V.freeCircle (R.circle k)).1) := by
        intro y hy hyC
        have : ∀ w : Fin L.numComponents × ℝ, w.1 = (V.freeCircle (R.circle k)).1 →
            y ∈ connectedComponentIn (L.image ∩ cylinderOver (roundDisc centre radius))
              (L.curve w.1 w.2) → y ∈ range (L.curve (V.freeCircle (R.circle k)).1) := by
          intro w hw hyw
          obtain ⟨j, hj⟩ := L.exists_subset_range isPreconnected_connectedComponentIn ⟨y, hyw⟩
            ((connectedComponentIn_subset _ _).trans inter_subset_left)
          obtain ⟨z, hz⟩ := hj (mem_connectedComponentIn
            (connectedComponentIn_nonempty_iff.1 ⟨y, hyw⟩))
          obtain rfl : j = w.1 := (L.eq_imp _ _ _ _ hz).1
          exact hw ▸ hj hyw
        rcases hX ⟨hy, hyC⟩ with h' | h'
        exacts [this p₀ hp₀ h', this q₀ hq₀ h']
      have hfin : ∀ {w : Fin L'.numComponents × ℝ} {l}, V'.LiesOn (.inr l) w →
          L'.shadow w.1 w.2 ∈ openRoundDisc centre radius →
          (∃ s, L'.shadow w.1 s ∉ roundDisc centre radius) → ∃ p p', V.LiesOn
              (.inr (R.circle k)) p ∧
            V'.LiesOn (.inr l) p' ∧ L.shadow p.1 p.2 ∉ openRoundDisc centre radius ∧
              L.curve p.1 p.2 = L'.curve p'.1 p'.2 := by
        rintro w l hw hwi ⟨s, hs⟩
        obtain ⟨u, hu⟩ := Drawing.exists_curve_eq_of_mem himg hi hwi hs
        refine ⟨((V.freeCircle (R.circle k)).1, u), (w.1, s), rfl, hw, fun h' => hs ?_, hu⟩
        rw [Link.shadow, ← hu]
        show L.shadow (V.freeCircle (R.circle k)).1 u ∈ roundDisc centre radius
        simp only [openRoundDisc, roundDisc, mem_ofPred_eq] at h' ⊢
        exact h'.le
      replace hP := (SaddleBand.isSidePlace_iff (.onCircle (R.circle k)) P).1 hP
      have key : ∃ p p', V.LiesOn (.inr (R.circle k)) p ∧ V'.LiesOn P p' ∧
          L.shadow p.1 p.2 ∉ openRoundDisc centre radius ∧
            L.curve p.1 p.2 = L'.curve p'.1 p'.2 := by
        rcases hP with h' | h'
        · obtain ⟨a₁, a₂, h₁, h₂, h₃, h₄⟩ := hfin hp₁ hp₁i hp₁o
          exact ⟨a₁, a₂, h₁, V'.liesOn_samePlace h' h₂, h₃, h₄⟩
        · obtain ⟨a₁, a₂, h₁, h₂, h₃, h₄⟩ := hfin hq₁ hq₁i hq₁o
          exact ⟨a₁, a₂, h₁, V'.liesOn_samePlace h' h₂, h₃, h₄⟩
      obtain ⟨a₁, a₂, h₁, h₂, h₃, h₄⟩ := key
      exact ⟨a₁, a₂, h₁, (V'.liesOn_pullback R' _ a₂).2 (hPe ▸ h₂), h₃, h₄⟩
  · exact (b.isEndPlace_iff _).1 ((hend _).1 ((b'.isEndPlace_iff _).2 (.inl (.inl rfl))))
  · exact (b.isEndPlace_iff _).1 ((hend _).1 ((b'.isEndPlace_iff _).2 (.inr (.inl rfl))))
  · obtain ⟨p, hp⟩ := hR b.ends.1
    rw [← hp]
    exact ((b'.isEndPlace_iff p).1 ((hend p).2 (hp ▸ (b.isEndPlace_iff _).2 (.inl (.inl rfl))))).imp
      (fun h' => h'.map R) fun h' => h'.map R
  · obtain ⟨p, hp⟩ := hR b.ends.2
    rw [← hp]
    exact ((b'.isEndPlace_iff p).1 ((hend p).2 (hp ▸ (b.isEndPlace_iff _).2 (.inr (.inl rfl))))).imp
      (fun h' => h'.map R) fun h' => h'.map R
  · exact (b.isSidePlace_iff _).1 ((hside _).1 ((b'.isSidePlace_iff _).2 (.inl (.inl rfl))))
  · exact (b.isSidePlace_iff _).1 ((hside _).1 ((b'.isSidePlace_iff _).2 (.inr (.inl rfl))))
  · obtain ⟨p, hp⟩ := hR' b.newEnds.1
    rw [← hp]
    exact ((b'.isSidePlace_iff p).1 ((hside p).2
      (hp ▸ (b.isSidePlace_iff _).2 (.inl (.inl rfl))))).imp (fun h' => h'.map R') fun
          h' => h'.map R'
  · obtain ⟨p, hp⟩ := hR' b.newEnds.2
    rw [← hp]
    exact ((b'.isSidePlace_iff p).1 ((hside p).2
      (hp ▸ (b.isSidePlace_iff _).2 (.inr (.inl rfl))))).imp (fun h' => h'.map R') fun
          h' => h'.map R'

end LinkCobordism

end Canon

end
