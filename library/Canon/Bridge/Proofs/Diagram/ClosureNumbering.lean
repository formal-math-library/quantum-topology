import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.BottomTanglePresentation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram

/-!
# Numbered closures of bottom tangles from markings

A marking of the plane diagram of a link by a code makes every coloured sliced diagram with that
code and with the colours of the marking a numbered diagram of the link with its blackboard
framing.  When the closure without curls of a bottom tangle coloured by its arcs is a numbered
diagram, the closure with curls draws the same link, the framing of the component of each arc
raised by its curls.

## Main results

* `Diagram.PD.IsMarking.isNumberedDiagram`
* `Canon.BottomTangleDiagram.exists_representsFramed_framedClosure`
-/

noncomputable section

open scoped Manifold ContDiff
open Canon Canon.SlicedTangle

namespace Diagram.PD

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ}

/-- A sliced diagram with the code of a marked one and the colours of the marking at the crossings
is a numbered diagram of the link with its blackboard framing. -/
theorem IsMarking.isNumberedDiagram (hm : P.IsMarking o D comp par) (hD : D.IsProjectionOf L)
    {d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []}
    (E : Fin P.numCrossings ≃ Fin d.linkDiagram.numCrossings)
    (hfree : P.loops = d.linkDiagram.numFreeCircles)
    (hpos : ∀ c, d.linkDiagram.isPositive (E c) = P.isPositiveAt o c)
    (hedge : ∀ x, Prod.map E id ((P.toLinkDiagram o).edge x) =
      d.linkDiagram.edge (Prod.map E id x))
    (hlab : ∀ c, d.crossingLabels[(E c).1]? = some (comp (c, if P.oddOver c then 1 else 0),
      comp (c, if P.oddOver c then 0 else 1)))
    (hocc : ∀ i, ∃ x ∈ d.slices, ∃ a ∈ x.src ++ x.tgt, a.1 = i) :
    IsNumberedDiagram (F := L.toPeriodOne.blackboard hD.isGeneric_toPeriodOne.immersed) d := by
  obtain ⟨V, hV⟩ := hm.exists_visits_toLinkDiagram hD
  let V' := V.renumber E hfree hpos hedge
  refine ⟨L.toPeriodOne, V'.generic, V'.strand, Equiv.refl _, V'.isProjectionVia,
    SpatialFramedLink.isIsotopicVia_refl _, fun c => ?_, hocc⟩
  obtain ⟨c, rfl⟩ := E.surjective c
  refine (hlab c).trans ?_
  have h1 : P.isOver (c, if P.oddOver c then 1 else 0) = true := by
    rw [P.isOver_eq]; cases P.oddOver c <;> decide
  have h2 : P.isOver (c, if P.oddOver c then 0 else 1) = false := by
    rw [P.isOver_eq]; cases P.oddOver c <;> decide
  rw [← hV, ← hV, h1, h2]
  refine congrArg some (congrArg (fun c' => ((V.strand (c', true)).1, (V.strand (c', false)).1)) ?_)
  exact (E.symm_apply_apply c).symm

end Diagram.PD

namespace Canon.BottomTangleDiagram

variable {n : ℕ} (T : BottomTangleDiagram n)

/-- Any colouring of a bottom tangle by its arcs labels the closure with any curls by the
components. -/
theorem isComponentLabelled_colouredArcs {v : List (Slice (Fin n) (NoCoupon (Fin n)))}
    (hrec : v.map (Slice.colourStrands fun _ => ()) = T.diagram.slices) (f : Fin n → ℤ)
    (h : IsPath [] (colouredArcs (_root_.id : Fin n → Fin n) f ++ v) []) :
    IsComponentLabelled (⟨_, h⟩ : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []) := by
  obtain ⟨u, hu, hurec, hlab⟩ := T.exists_componentColouring
  have hu' := (isPath_colouredArcs _root_.id f).append hu
  let d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] [] := ⟨_, h⟩
  let d' : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] [] := ⟨_, hu'⟩
  have hcol : (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []) =
      d'.colourStrands fun _ => () := by
    refine SlicedTangle.ext ?_
    show (colouredArcs _root_.id f ++ v).map _ = (colouredArcs _root_.id f ++ u).map _
    rw [List.map_append, List.map_append, hrec, hurec]
  have h₁ := linkDiagram_colourStrands_isIso (fun _ => ()) d
  rw [hcol] at h₁
  refine ⟨?_, fun i => ?_⟩
  · exact (h₁.trans
      (linkDiagram_colourStrands_isIso (fun _ => ()) d').symm).toUnoriented.numComponents_eq.trans
      (hlab f hu').1
  · obtain ⟨x, hx, a, ha, rfl⟩ := exists_mem_colouredArcs _root_.id f i
    exact ⟨x, List.mem_append_left _ hx, a, ha, rfl⟩

/-- If the closure without curls, coloured by the arcs, is a numbered diagram, the closure with
curls draws the same oriented link, the framing number of the component of each arc raised by its
curls. -/
theorem exists_representsFramed_framedClosure {v : List (Slice (Fin n) (NoCoupon (Fin n)))}
    (hv : IsPath (pairEnds _root_.id) v [])
    (hrec : v.map (Slice.colourStrands fun _ => ()) = T.diagram.slices)
    {G : SpatialFramedLink} {τ : Fin n ≃ Fin G.numComponents}
    {d₀ : SlicedTangle (Fin G.numComponents) (NoCoupon (Fin G.numComponents)) [] []}
    (hd₀ : d₀.IsNumberedDiagram)
    (hs₀ : d₀.slices = colouredArcs τ 0 ++ v.map (Slice.colourStrands τ)) (f : Fin n → ℤ) :
    ∃ (φ : Fin G.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hφ : ∀ i, IsFraming (G.toLink.curve i) (φ i)),
      (∀ i, (⟨G.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (τ i) =
        G.framingNumber (τ i) + f i) ∧
      (T.framedClosure f).linkDiagram.RepresentsFramed ⟨G.toLink, φ, hφ⟩ := by
  obtain ⟨φ, hφ, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply G.toLink
    fun j => G.framingNumber j + f (τ.symm j)
  refine ⟨φ, hφ, fun i => (hn _).trans (by rw [τ.symm_apply_apply]), ?_⟩
  obtain ⟨N, M, -, hM⟩ := LinkDiagram.IsPlanar.exists_represents
    (SlicedTangle.isPlanar_linkDiagram (T.framedClosure f))
  let d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] [] :=
    ⟨_, (isPath_colouredArcs _root_.id f).append hv⟩
  have hd : (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []) =
      T.framedClosure f := by
    refine SlicedTangle.ext ?_
    show (colouredArcs _root_.id f ++ v).map _ = _
    rw [List.map_append, colourStrands_colouredArcs, hrec]
    exact congrArg (· ++ _) (colouredArcs_unit f)
  have hMF : d.linkDiagram.RepresentsFramed (M.blackboard hM.1.immersed) := by
    have h := linkDiagram_colourStrands_isIso (fun _ => ()) d
    rw [hd] at h
    exact LinkDiagram.RepresentsFramed.of_isIso ⟨M, hM, SpatialFramedLink.isIsotopic_refl _⟩ h.symm
  obtain ⟨σ, hσ⟩ := (T.isComponentLabelled_colouredArcs hrec f d.isPath).exists_isNumberedDiagram
    hMF
  have hs : (d.colourStrands σ : SlicedTangle _ (NoCoupon _) [] []).slices =
      colouredArcs σ f ++ v.map (Slice.colourStrands σ) := by
    show (colouredArcs _root_.id f ++ v).map _ = _
    rw [List.map_append, colourStrands_colouredArcs, Function.comp_id]
  have hpath : IsPath (pairEnds τ)
      (v.map (Slice.colourStrands (Coupon := NoCoupon (Fin G.numComponents)) τ)) [] := by
    have h := hv.colourStrands (Coupon := NoCoupon (Fin G.numComponents)) τ
    rwa [map_pairEnds] at h
  have hplain : PlainIsotopic [] []
      ((d.colourStrands σ : SlicedTangle _ (NoCoupon _) [] []).slices.map
        (Slice.colourStrands (σ.symm.trans τ))) d₀.slices := by
    rw [hs, hs₀, List.map_append, colourStrands_colouredArcs, List.map_map]
    refine PlainIsotopic.trans ?_ ((plainIsotopic_colouredArcs _ f).append (.refl hpath))
    have e₁ : colouredArcs (σ.symm.trans τ ∘ σ) f = colouredArcs τ f :=
      congrArg (colouredArcs · f) (funext fun i => by simp)
    have e₂ : v.map (Slice.colourStrands (σ.symm.trans τ) ∘ Slice.colourStrands σ) =
        v.map (Slice.colourStrands τ) :=
      List.map_congr_left fun x _ => (Slice.colourStrands_colourStrands _ _ x).trans
        (congrArg (fun c => x.colourStrands c) (funext fun i => by simp))
    rw [e₁, e₂]
    exact .refl ((isPath_colouredArcs τ f).append hpath)
  obtain ⟨e, ψ, c, hc, he⟩ := hσ.isIsotopicMatching_of_plainIsotopic hd₀ _ hplain
  have hiso : (M.blackboard hM.1.immersed).IsIsotopicVia ⟨G.toLink, φ, hφ⟩ e := by
    refine SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
      (G := ⟨G.toLink, φ, hφ⟩) e ψ c hc fun j => ?_
    obtain ⟨i, rfl⟩ := σ.surjective j
    have hj : e (σ i) = τ i := by simpa using he (σ i)
    refine (congrArg _ hj).trans ((hn _).trans ?_)
    rw [τ.symm_apply_apply, ← hσ.selfWrithe_eq, ← hd₀.selfWrithe_eq, hs, hs₀, selfWrithe_append,
      selfWrithe_append, selfWrithe_colouredArcs, selfWrithe_colouredArcs,
      selfWrithe_colourStrands σ.injective, selfWrithe_colourStrands τ.injective]
    simp [EmbeddingLike.apply_eq_iff_eq, add_comm]
  exact LinkDiagram.RepresentsFramed.of_isIsotopic ⟨M, hM, SpatialFramedLink.isIsotopic_refl _⟩
    hiso.isIsotopic

end Canon.BottomTangleDiagram
