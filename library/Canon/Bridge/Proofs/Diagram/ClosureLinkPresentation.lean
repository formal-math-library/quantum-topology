import Canon.Bridge.Proofs.Diagram.SlicedClosureColours

/-!
# The closure of a bottom tangle word as a framed link drawn by sliced diagrams

A framed link in the 3-sphere that is the closure of a bottom tangle word is isotopic to the image
of a framed link in space that the closure of the bottom tangle diagram of the word draws. With
integers added to the framings, the closure with as many curls draws the link.

## Main results

* `Diagram.Sliced.IsBottomTangle.exists_representsFramed_of_isMarking`: a link whose plane diagram
  is marked by the code of the closed word is drawn by the closure with curls.
* `Diagram.Sliced.IsClosureLink.exists_framedClosure`: the same for a closure in the 3-sphere.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon Canon.SlicedTangle Canon.BottomTangleDiagram

namespace Diagram.Sliced

variable {T : List (List Elementary)} {n : ℕ}

/-- The arcs without curls have no labels of crossings. -/
theorem filterMap_crossingLabels_colouredArcs {κ : Type} : ∀ {n : ℕ} (c : Fin n → κ),
    (colouredArcs c 0).filterMap Slice.crossingLabels = []
  | 0, _ => rfl
  | _ + 1, c => by
    rw [colouredArcs, List.filterMap_append, List.filterMap_map]
    refine List.append_eq_nil_iff.2 ⟨by simp [colouredArc, Slice.crossingLabels], ?_⟩
    refine (List.filterMap_congr fun x _ => ?_).trans
      (filterMap_crossingLabels_colouredArcs fun i => c i.succ)
    obtain ⟨l, x, r⟩ := x
    cases x <;> rfl

/-- The colours unchanged, a slice is unchanged. -/
theorem colourStrands_id {κ : Type} (x : Slice κ (NoCoupon κ)) :
    (x.colourStrands _root_.id : Slice κ (NoCoupon κ)) = x := by
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [Slice.colourStrands, Generator.colourStrands]

/-- Two diagrams with matched crossings and arcs and as many components have as many free
circles. -/
theorem numFreeCircles_eq_of_crossingEquiv {D₁ D₂ : LinkDiagram}
    (E : Fin D₁.numCrossings ≃ Fin D₂.numCrossings)
    (hE : ∀ x, Prod.map E id (D₁.edge x) = D₂.edge (Prod.map E id x))
    (hn : D₁.numComponents = D₂.numComponents) : D₁.numFreeCircles = D₂.numFreeCircles := by
  have h : ({ D₁ with numFreeCircles := D₂.numFreeCircles } : UnorientedDiagram).numComponents =
      D₂.numComponents :=
    UnorientedDiagram.IsIso.numComponents_eq
      ⟨rfl, E, fun _ => false, fun x => by
        simp only [Bool.false_eq_true, if_false, add_zero]
        exact hE x⟩
  exact Nat.add_left_cancel (hn.trans h.symm)

/-- The framing number of a component is the diagonal entry of the linking matrix. -/
theorem framingNumber_eq_linkingMatrix (G : SpatialFramedLink) (i : Fin G.numComponents) :
    G.framingNumber i = G.linkingMatrix i i := by
  rw [SpatialFramedLink.linkingMatrix, dif_pos rfl]

/-- Integers added to the framings are added on the diagonal of the linking matrix. -/
theorem linkingMatrix_submatrix_of_framingNumber_add {G : SpatialFramedLink}
    {τ : Fin n ≃ Fin G.numComponents} {φ : Fin G.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (G.toLink.curve i) (φ i)} {f : Fin n → ℤ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hfr : ∀ i, (⟨G.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (τ i) =
      G.framingNumber (τ i) + f i)
    (hM : ∀ i j, G.linkingMatrix (τ j) (τ i) = M i j) :
    (⟨G.toLink, φ, hφ⟩ : SpatialFramedLink).linkingMatrix.submatrix τ τ =
      M + Matrix.diagonal f := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.add_apply, ← hM, G.isSymm_linkingMatrix.apply (τ i) (τ j)]
  rcases eq_or_ne i j with rfl | h
  · rw [Matrix.diagonal_apply_eq, ← framingNumber_eq_linkingMatrix,
      ← framingNumber_eq_linkingMatrix]
    exact hfr i
  · rw [Matrix.diagonal_apply_ne _ h, add_zero, SpatialFramedLink.linkingMatrix,
      SpatialFramedLink.linkingMatrix, dif_neg (τ.injective.ne h), dif_neg (τ.injective.ne h)]

/-- A link in space whose plane diagram is marked by the code of the closed word, each curve being
a component in its direction, is drawn by the closure of the bottom tangle diagram with any curls.
Its linking matrix is that of the word with the curls added on the diagonal. -/
theorem IsBottomTangle.exists_representsFramed_of_isMarking (hT : IsBottomTangle T n)
    {o : (toPD (closure T n)).Orientation} {D : PlaneDiagram n}
    {comp : (toPD (closure T n)).Dart → Fin n} {par : (toPD (closure T n)).Dart → ℝ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hm : (toPD (closure T n)).IsMarking o D comp par) (hD : D.IsProjectionOf L)
    (hcomp : ∀ d (i : Fin n), o.out d = true → closureDartEnd T n d ∈ bottomPath T i →
      comp d = i)
    (ho : ∀ d, o.out d = true → ∃ i : Fin n, closureDartEnd T n d ∈ bottomPath T i)
    (f : Fin n → ℤ) :
    ∃ (φ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
      (hφ : ∀ i, IsFraming (L.toPeriodOne.curve i) (φ i)),
      (hT.toDiagram.framedClosure f).linkDiagram.toUnorientedDiagram.RepresentsFramed
          ⟨L.toPeriodOne, φ, hφ⟩ ∧
        (⟨L.toPeriodOne, φ, hφ⟩ : SpatialFramedLink).linkingMatrix =
          bottomLinkingMatrix T n + Matrix.diagonal f := by
  obtain ⟨v, hv, hrec, hlk, e, hpos, hedge, hlab⟩ := hT.exists_colouring_crossingEquiv o ho comp
    (fun c a b h => (hm.eq_of_isOver_eq c a b h).1) hcomp
  let d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] [] :=
    ⟨_, (isPath_colouredArcs _root_.id (0 : Fin n → ℤ)).append hv⟩
  have hd : (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []) =
      hT.toDiagram.framedClosure 0 := by
    refine SlicedTangle.ext ?_
    show (colouredArcs _root_.id 0 ++ v).map _ = _
    rw [List.map_append, colourStrands_colouredArcs, hrec]
    exact congrArg (· ++ _) (colouredArcs_unit 0)
  have hlen : ∀ c : Fin d.linkDiagram.numCrossings, c.1 < d.crossingLabels.length := fun c => by
    rw [d.length_crossingLabels]
    exact c.2
  obtain ⟨e₀, he₀, hpos₀, hedge₀⟩ : ∃ e₀ : Fin d.linkDiagram.numCrossings ≃
      Fin (hT.toDiagram.framedClosure 0).linkDiagram.numCrossings,
      (∀ c, (e₀ c).1 = c.1) ∧
      (∀ c, (hT.toDiagram.framedClosure 0).linkDiagram.isPositive (e₀ c) =
        d.linkDiagram.isPositive c) ∧
      ∀ x, Prod.map e₀ id (d.linkDiagram.edge x) =
        (hT.toDiagram.framedClosure 0).linkDiagram.edge (Prod.map e₀ id x) := by
    rw [← hd, colourStrands_eq_redirect]
    obtain ⟨E, hE, -, hsign, hedge⟩ := linkDiagram_redirect (fun _ => ()) (fun _ => false) d
      (fun c => (d.crossingLabels[c.1]'(hlen c)).1) (fun c => (d.crossingLabels[c.1]'(hlen c)).2)
      fun c => List.getElem?_eq_getElem (hlen c)
    exact ⟨E, hE, fun c => by simpa using hsign c,
      fun x => by simpa [Prod.map] using (hedge x).symm⟩
  let E : Fin (toPD (closure T n)).numCrossings ≃ Fin d.linkDiagram.numCrossings :=
    (e₀.trans e).symm
  have hEpos : ∀ c, d.linkDiagram.isPositive (E c) = (toPD (closure T n)).isPositiveAt o c :=
    fun c => by
      obtain ⟨c, rfl⟩ := (e₀.trans e).surjective c
      simp only [E, Equiv.symm_apply_apply]
      exact (hpos₀ c).symm.trans (hpos (e₀ c)).symm
  have hEedge : ∀ x, Prod.map E id (((toPD (closure T n)).toLinkDiagram o).edge x) =
      d.linkDiagram.edge (Prod.map E id x) := fun x => by
    obtain ⟨y, rfl⟩ : ∃ y, Prod.map (e₀.trans e) id y = x :=
      ⟨(E x.1, x.2), Prod.ext (by simp [E]) rfl⟩
    have h : Prod.map (e₀.trans e) id (d.linkDiagram.edge y) =
        ((toPD (closure T n)).toLinkDiagram o).edge (Prod.map (e₀.trans e) id y) :=
      (congrArg (Prod.map e id) (hedge₀ y)).trans (hedge _)
    refine (congrArg (Prod.map E id) h.symm).trans ?_
    simp [Prod.map, E]
  have hG := hD.isGeneric_toPeriodOne
  have hfree : (toPD (closure T n)).loops = d.linkDiagram.numFreeCircles := by
    obtain ⟨V, -⟩ := hm.exists_visits_toLinkDiagram hD
    exact numFreeCircles_eq_of_crossingEquiv E hEedge
      ((LinkDiagram.IsProjectionOf.numComponents_eq ⟨V.generic, V.strand, V.isProjectionVia⟩).trans
        (hT.toDiagram.isComponentLabelled_colouredArcs hrec 0 d.isPath).1.symm)
  have hnum : IsNumberedDiagram (F := L.toPeriodOne.blackboard hG.immersed) d := by
    refine hm.isNumberedDiagram hD E hfree hEpos hEedge (fun c => ?_) fun i => ?_
    · obtain ⟨c, rfl⟩ := (e₀.trans e).surjective c
      simp only [E, Equiv.symm_apply_apply]
      have hc : d.crossingLabels = v.filterMap Slice.crossingLabels := by
        show (colouredArcs _root_.id (0 : Fin n → ℤ) ++ v).filterMap _ = _
        rw [List.filterMap_append, filterMap_crossingLabels_colouredArcs, List.nil_append]
      rw [hc, ← he₀, hlab (e₀ c)]
      refine congrArg some (Prod.ext ?_ ?_)
      all_goals refine (hm.eq_of_isOver_eq _ _ _ ?_).1
      · refine (PD.isOver_slotDart _ o _).trans ?_
        rw [PD.isOver_eq]
        exact (by decide : ∀ b : Bool, decide ((1 : Fin 4) = 1 ∨ (1 : Fin 4) = 3) =
          (decide ((if b then (1 : ZMod 4) else 0) = 1 ∨ (if b then (1 : ZMod 4) else 0) = 3)
            == b)) _
      · refine (PD.isOver_slotDart _ o _).trans ?_
        rw [PD.isOver_eq]
        exact (by decide : ∀ b : Bool, decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) =
          (decide ((if b then (0 : ZMod 4) else 1) = 1 ∨ (if b then (0 : ZMod 4) else 1) = 3)
            == b)) _
    · obtain ⟨x, hx, h⟩ := exists_mem_colouredArcs (_root_.id : Fin n → Fin n) 0 i
      exact ⟨x, List.mem_append_left _ hx, h⟩
  obtain ⟨φ, hφ, hfr, hrep⟩ := hT.toDiagram.exists_representsFramed_framedClosure hv hrec
    (G := L.toPeriodOne.blackboard hG.immersed) (τ := Equiv.refl _) hnum
    (show d.slices = _ by
      show colouredArcs _root_.id 0 ++ v = colouredArcs _root_.id 0 ++ _
      refine congrArg (colouredArcs _root_.id 0 ++ ·) (Eq.symm ?_)
      exact (List.map_congr_left (g := id) fun x _ => colourStrands_id x).trans (List.map_id v))
    f
  refine ⟨φ, hφ, .of_linkDiagram hrep (UnorientedDiagram.isIso_refl _), ?_⟩
  refine linkingMatrix_submatrix_of_framingNumber_add (G := L.toPeriodOne.blackboard hG.immersed)
    (τ := Equiv.refl _) hfr fun i j => ?_
  have h : ∀ a b : Fin n, labelCrossings (colouredArcs _root_.id 0 ++ v) (a, b) =
      bottomLinkingMatrix T n a b := fun a b => by
    rw [labelCrossings_append, labelCrossings_colouredArcs, zero_add, hlk]
  exact (hnum.labelCrossings_eq i j).symm.trans (h i j)

/-- The closure of a bottom tangle word in the 3-sphere, integers added to its framings, is
isotopic to the image of a framed link in space that the closure with these curls of the bottom
tangle diagram of the word draws. Its linking matrix is that of the word with the integers added
on the diagonal. -/
theorem IsClosureLink.exists_framedClosure
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsClosureLink T n K) (f : Fin n → ℤ) :
    ∃ (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F : SpatialFramedLink)
      (e : Fin n ≃ Fin F.numComponents),
      Knot.IntFramedLink.IsotopicB
          { toLink := K.toLink, framing := fun i => K.framing i + f i } L.toSphere ∧
        L.toLink = Knot.Link.ofPeriodOne F.toLink e ∧
        (∀ i, L.framing i = F.framingNumber (e i)) ∧
        (h.1.toDiagram.framedClosure f).linkDiagram.toUnorientedDiagram.RepresentsFramed F ∧
        F.linkingMatrix.submatrix e e = bottomLinkingMatrix T n + Matrix.diagonal f := by
  obtain ⟨hfr, o, D, comp, par, L', hm, hD, hiso, hd⟩ := h.2
  obtain ⟨L'', hiso', hD'⟩ := hD
  obtain ⟨φ, hφ, hrep, hlk⟩ := h.1.exists_representsFramed_of_isMarking hm hD'
    (fun d i _ hi => (hd d).1 i (Or.inl hi)) (fun d hout => (hd d).2.1 hout) f
  refine ⟨⟨L'', fun i => K.framing i + f i⟩, ⟨L''.toPeriodOne, φ, hφ⟩, Equiv.refl _, ?_,
    (Knot.Link.ofPeriodOne_toPeriodOne L'').symm, fun i => ?_, hrep, ?_⟩
  · refine ⟨Equiv.refl _, fun _ => false, ?_, fun j => rfl⟩
    exact hiso.trans (Knot.Link.IsotopicB.toSphere hiso')
  · have hi : (⟨L''.toPeriodOne, φ, hφ⟩ : SpatialFramedLink).framingNumber i =
        bottomLinkingMatrix T n i i + f i := by
      have h₁ := congrFun (congrFun hlk i) i
      rw [Matrix.add_apply, Matrix.diagonal_apply_eq] at h₁
      exact (framingNumber_eq_linkingMatrix ⟨L''.toPeriodOne, φ, hφ⟩ i).trans h₁
    show K.framing i + f i = _
    rw [hfr i]
    exact hi.symm
  · exact hlk

end Diagram.Sliced

end
