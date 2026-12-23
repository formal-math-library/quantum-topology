/-
A band in a window read on a relabelled diagram.
-/
import Canon.Bridge.Proofs.Knot.Movie.RestingEdges
import Canon.Bridge.Proofs.LevineZemke.SaddlePlaces
import Canon.Knot.BallSurface.Proofs.Khovanov.BandNaturality
import Canon.Knot.BallSurface.Proofs.Khovanov.Steps
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowStrands
import Canon.Lemmas.Knot.Cobordism.Opposite

/-!
# A band in a window read on a relabelled diagram

Let a diagram be relabelled to the code of a frame, and let two of its edges be those on which
the middles of the two strands in a placed window lie.  Then the band in the window is a saddle
step to a frame whose code is relabelled to the saddle of the diagram along these edges, a formal
value of the step acts as the saddle of the diagram does, and the other edges keep their points.
So saddles in one window after another are computed on the diagram alone.

## Main results

* `FarFloer.HaydenSundberg.exists_saddle_reading_of_step`.
-/

noncomputable section

open CategoryTheory
open Canon.BarNatan (toKobUpToSign)
open Canon (LinkDiagram VirtualTangleDiagram)
open Canon.LinkHomology
open Canon.LinkCobordism (drawnBracket)
open Diagram Filter Set
open scoped Manifold Topology

attribute [local instance] Mat_.linear
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace FarFloer.HaydenSundberg

variable {X : Σ P : PD, P.Orientation} {F : Knot.Frame X} {c z : ℝ}
    {e : (EuclideanSpace ℝ (Fin 2)) ≃ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}

variable (hL : IsBandWindow L c) (hF : ∀ i t, F.link i t = windowPlacement e z (L i t))

include hL hF in
/-- The frame draws no crossing in the middle of the window. -/
theorem crossingPoint_notMem_bandPlaces (k : Fin X.1.numCrossings) :
    F.toDrawing.crossingPoint k ∉ bandPlaces e c := by
  rintro ⟨h0, h1⟩
  set p := fun b => F.link.toPeriodOne.curve (F.toDrawing.strand (k, b)).1
    (F.toDrawing.strand (k, b)).2
  have hp : ∀ b, (p b 0, p b 1) = F.toDrawing.crossingPoint k := fun b => by
    cases b
    · exact (F.toDrawing.meets k).symm
    · rfl
  have hz : ∀ b, ((windowPlacement e z).symm (p b)) 2 = 0 := fun b => by
    have hmem : (windowPlacement e z).symm (p b) ∈ L.carrier := by
      rw [symm_mem_carrier_iff hF, ← F.link.image_toPeriodOne]
      exact mem_iUnion.2 ⟨_, _, rfl⟩
    refine (hL.window _ hmem ?_ ?_).1
    · rw [(symm_windowPlacement_apply (p b)).1, hp b]
      exact h0.trans hL.c_lt.le
    · rw [(symm_windowPlacement_apply (p b)).2, hp b]
      linarith
  have he : p true = p false := by
    refine (windowPlacement e z).symm.injective (eq_of_vertProj_eq ?_ ((hz _).trans (hz _).symm))
    exact (vertProj_symm_windowPlacement (p true)).trans
      ((congrArg (windowCoord e) ((hp true).trans (hp false).symm)).trans
        (vertProj_symm_windowPlacement (p false)).symm)
  exact absurd (congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) he) (F.toDrawing.higher k).ne'

variable {Y : Σ P : PD, P.Orientation} {G : Knot.Frame Y} {E : Knot.LinkCobordism F.link G.link}
  (hE : ∀ x t, (x, t) ∈ E.carrier ↔ ((windowPlacement e z).symm x, t) ∈ windowCarrier L c)

include hL hF hE in
/-- The band rests over the crossings. -/
theorem restsOver_crossingPoint (k : Fin X.1.numCrossings) :
    Knot.Frame.RestsOver E (F.toDrawing.crossingPoint k) := by
  filter_upwards [isClosed_bandPlaces.isOpen_compl.mem_nhds
    (crossingPoint_notMem_bandPlaces hL hF k)] with q hq y hy t _
  rw [hE, ← symm_mem_carrier_iff hF y]
  refine hL.mem_windowCarrier_iff_of_outside (p := (_, t)) ?_
  rw [(symm_windowPlacement_apply y).1, (symm_windowPlacement_apply y).2, hy]
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  exact hq hcon

include hL hF hE in
/-- **A band in a window is computed on a relabelled diagram.**  The relabelling `M` of `D` takes
the slots `x` and `u` to edges of the frame on which the middles of the two strands of the window
lie.  Then the band leads to a frame with a relabelling of the saddle of `D` along these edges
that commutes with a formal value, keeps the crossings, and keeps the points of the other edges. -/
theorem exists_saddle_reading_of_step {s : Knot.MovieStep X Y} (hk : s.kind = .saddle)
    (hs : Knot.IsSaddleStep F G E s) {D : LinkDiagram}
    (M : D.Relabelling (X.1.toLinkDiagram X.2)) {x u : Fin D.numCrossings × Fin 4}
    (hx : D.isOutgoing x = true) (hu : D.isOutgoing u = true) (ne : x ≠ u) (hf : D.CanBand x u)
    (hqx : ∃ q, F.toDrawing.LiesOn (M.point (.inl x)) q ∧
      |windowCoord e (F.link.toPeriodOne.shadow q.1 q.2) 0| = c ∧
      |windowCoord e (F.link.toPeriodOne.shadow q.1 q.2) 1| < 1 / 4)
    (hqu : ∃ q, F.toDrawing.LiesOn (M.point (.inl u)) q ∧
      |windowCoord e (F.link.toPeriodOne.shadow q.1 q.2) 0| = c ∧
      |windowCoord e (F.link.toPeriodOne.shadow q.1 q.2) 1| < 1 / 4) :
    ∃ (ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram)
      (M' : (D.saddle (.betweenEdges x u hx hu ne hf)).Relabelling (Y.1.toLinkDiagram Y.2)),
      E.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
      formalChains GaussianInt ψ ∘ₗ relabelChains GaussianInt M =
        relabelChains GaussianInt M' ∘ₗ
          saddleChains GaussianInt 0 0 (.betweenEdges x u hx hu ne hf) ∧
      (∀ k, G.toDrawing.crossingPoint (M'.crossing k) =
        F.toDrawing.crossingPoint (M.crossing k)) ∧
      ∀ y, D.isOutgoing y = true → y ≠ x → y ≠ u →
        ∀ q, F.toDrawing.LiesOn (M.point (.inl y)) q → ∃ q',
          G.toDrawing.LiesOn (M'.point (.inl y)) q' ∧
            G.link.toPeriodOne.curve q'.1 q'.2 = F.link.toPeriodOne.curve q.1 q.2 := by
  obtain ⟨A, T, a₀, c₀, C, b, L₁, L₁', V, V', pre, post,
    ⟨-, -, -, -, -, -, -, -, -⟩, hund, hA, hag, hFG, hoff, hends, -, -⟩ :=
    hs.exists_movie_places hk
  obtain ⟨ψ, hψ, hψc⟩ :=
    TopologicalFour.BallSurfaces.exists_isFormalValue_of_isSaddleStep hk hs hund
  have hX := F.toDrawing.isPlanar_ofLinkDiagram
  have hY := G.toDrawing.isPlanar_ofLinkDiagram
  have hC : (VirtualTangleDiagram.ofLinkDiagram C).IsPlanar :=
    LinkDiagram.SlidTriangle.isPlanar_of_relabelling pre.inverse hX
  have hS : (VirtualTangleDiagram.ofLinkDiagram (C.saddle b)).IsPlanar :=
    LinkDiagram.SlidTriangle.isPlanar_of_relabelling post hY
  -- the middles of the strands leave the link, so their edges are the ends of the band
  have hend : ∀ y, (∃ q, F.toDrawing.LiesOn (M.point (.inl y)) q ∧
      |windowCoord e (F.link.toPeriodOne.shadow q.1 q.2) 0| = c ∧
      |windowCoord e (F.link.toPeriodOne.shadow q.1 q.2) 1| < 1 / 4) →
      b.IsEndPlace ((LinkDiagram.Relabelling.between pre M.inverse).point (.inl y)) := by
    rintro y ⟨q, hq, h0, h1⟩
    refine (hends _).1 ⟨q, hq, by_contra fun hqA => ?_⟩
    have hmem := (hag.same _ hqA).1 (mem_iUnion.2 ⟨q.1, q.2, rfl⟩)
    rw [G.link.image_toPeriodOne, ← Knot.LinkCobordism.slice_one E, mem_ofPred_eq, hE] at hmem
    refine hL.notMem_windowCarrier_one ?_ ?_ hmem
    · rw [(symm_windowPlacement_apply _).1]
      exact h0
    · rw [(symm_windowPlacement_apply _).2]
      exact h1
  obtain ⟨N, hNc, hNp, hN⟩ := exists_saddle_relabelling (R := GaussianInt)
    (LinkDiagram.Relabelling.between pre M.inverse) x u hx hu ne hf b (hend x hqx) (hend u hqu)
    hC hS
  have hD := LinkDiagram.SlidTriangle.isPlanar_of_relabelling M hX
  have hDS := LinkDiagram.SlidTriangle.isPlanar_of_relabelling N hS
  have hcr : ∀ k, G.toDrawing.crossingPoint
      ((LinkDiagram.Relabelling.between post N.inverse).crossing k) =
        F.toDrawing.crossingPoint (M.crossing k) := fun k => by
    show G.toDrawing.crossingPoint (post.crossing (N.crossing k)) = _
    rw [hNc k]
    exact hFG (M.crossing k)
  refine ⟨ψ, LinkDiagram.Relabelling.between post N.inverse, hψ, ?_, hcr, ?_⟩
  · rw [hψc, LinearMap.comp_assoc, LinearMap.comp_assoc,
      relabelChains_comp_of_isPlanar (P := LinkDiagram.Relabelling.between pre M.inverse)
        (fun _ => rfl) (fun _ => rfl) hD hX hC,
      hN, ← LinearMap.comp_assoc,
      relabelChains_comp_of_isPlanar (P := LinkDiagram.Relabelling.between post N.inverse)
        (fun _ => rfl) (fun _ => rfl) hDS hS hY]
  · intro y hy hyx hyu q hq
    obtain ⟨⟨k, i⟩, rfl⟩ : ∃ w, w = y := ⟨y, rfl⟩
    obtain ⟨top, rfl⟩ : ∃ top, D.outSlot k top = i := by
      have key : ∀ (p : Bool) (v : Fin 4), ![false, p, true, !p] v = true →
          ∃ top : Bool, (if top then (if p then (1 : Fin 4) else 3) else 2) = v := by decide
      exact key _ i hy
    have hnot : ¬ F.toDrawing.MeetsOver A (M.point (.inl (k, D.outSlot k top))) := fun hm => by
      have hm' := (hends _).1 hm
      set M₀ := LinkDiagram.Relabelling.between pre M.inverse
      have hinj : Function.Injective (Prod.map M₀.crossing (id : Fin 4 → Fin 4)) :=
        M₀.crossing.injective.prodMap Function.injective_id
      rcases exists_eq_betweenEdges b ((isOutgoing_relabelled M₀ x).trans hx)
          ((isOutgoing_relabelled M₀ _).trans hy) (hinj.ne hyx.symm) (hend x hqx) hm' with
        ⟨hf₁, e₁⟩ | ⟨hf₁, e₁⟩ <;>
      rcases exists_eq_betweenEdges b ((isOutgoing_relabelled M₀ x).trans hx)
          ((isOutgoing_relabelled M₀ u).trans hu) (hinj.ne ne) (hend x hqx) (hend u hqu) with
        ⟨hf₂, e₂⟩ | ⟨hf₂, e₂⟩
      all_goals
        rw [e₁, LinkDiagram.SaddleBand.betweenEdges.injEq] at e₂
        first
          | exact hyu (hinj e₂.2)
          | exact hyu (hinj e₂.1)
          | exact hyx (hinj e₂.1)
          | exact hyx (hinj e₂.2)
    set k₁ := M.crossing k
    set k₂ := (LinkDiagram.Relabelling.between post N.inverse).crossing k
    have hout : M.point (.inl (k, D.outSlot k top)) =
        .inl (k₁, (X.1.toLinkDiagram X.2).outSlot k₁ top) := by
      refine congrArg Sum.inl (Prod.ext rfl ?_)
      simp only [Prod.map, id, k₁, LinkDiagram.outSlot, M.isPositive_eq]
    have hout' : (LinkDiagram.Relabelling.between post N.inverse).point
        (.inl (k, D.outSlot k top)) =
        .inl (k₂, (Y.1.toLinkDiagram Y.2).outSlot k₂ top) := by
      refine congrArg Sum.inl (Prod.ext rfl ?_)
      have hp : (Y.1.toLinkDiagram Y.2).isPositive k₂ = D.isPositive k :=
        (LinkDiagram.Relabelling.between post N.inverse).isPositive_eq k
      simp only [Prod.map, id, LinkDiagram.outSlot, hp]
    rw [hout] at hnot hq
    obtain ⟨q', hq', he⟩ := (restsOver_crossingPoint hL hF hE k₁).exists_twin_on_outSlot (hcr k) hag
      hA (hoff _) hnot hq
    exact ⟨q', (congrArg (G.toDrawing.LiesOn · q') hout').mpr hq', he⟩

end FarFloer.HaydenSundberg

end
