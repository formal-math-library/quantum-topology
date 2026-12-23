/-
Tests for chosen diagrams and presentations.
-/
import Canon.BarNatan.Movie.Sanity
import Canon.BarNatan.MovieCode.Sanity
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Knot.AssociatedSphereLink.Sanity
import Canon.Knot.Cobordism.Sanity
import Canon.Knot.IsotopyTrack.Sanity
import Canon.Knot.LinkIsotopy.Sanity
import Canon.Knot.Movie.Sanity
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.BarNatan.KinkOutside
import Canon.Lemmas.BarNatan.PlaneRecord
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.PathTrack
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.Cobordism.KinkFamily
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.Knot.ParameterLift
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.Manifold.SphereCurve

/-!
# Tests for chosen diagrams and presentations

A link in general position is its own chosen diagram, in space and in the 3-sphere, a choice
is carried along isotopies, and its code is a diagram of the link: none of the Hopf link shows
the unlink.  Tracks compose and are invertible, and no sphere is one.  The round circle is shown with its inside on the left, and the
trefoil has a diagram with three crossings.  The idle movie presents the product cobordism and
every isotopy isotopic to rest, but no sphere and no exchange of components; the movie without
steps presents the product too; composites of movies present composites of cobordisms.
The birth of a circle presents the disc, and a first Reidemeister move with its reverse presents
the product cobordism and the isotopy at rest, through a record that shows the curl outside.
-/

namespace ClarkMorrisonWalker.PresentationTest

open BarNatan BarNatan.MovieSanity Knot
open BarNatan.OrientedTangleDiagram (strand kink)
open Diagram (IsPlanarPairing)
open MovieCodeSanity (wires)
open scoped Manifold ContDiff
open Metric

noncomputable section

variable {X : OrientedTangleDiagram []} (F : Frame X.toCode)

/-- A link in general position with a diagram has this diagram, with the regions of the plane
diagram of the link, as a choice. -/
abbrev ofFrame : DiagramChoice F.link where
  diagram := X.ofFrame F
  frame := X.frameOfFrame F
  showsFrame := OrientedTangleDiagram.isPlaneRecord_ofFrame X F
  components := Equiv.refl _
  isotopy := Link.Isotopy.refl _

/-- The same in the 3-sphere. -/
abbrev ofSphereFrame : SphereDiagramChoice F.link.associatedSphereLink where
  diagram := X.ofFrame F
  frame := X.frameOfFrame F
  showsFrame := OrientedTangleDiagram.isPlaneRecord_ofFrame X F
  components := Equiv.refl _
  isotopy := Link.Isotopy.refl _

/-- The record of a circle has a frame of one component. -/
theorem exists_frame_circle (b : Bool) :
    ∃ F : Frame (circle b).toCode, F.n = 1 := by
  have hm : (circle b).toCode.1.IsMarking (circle b).toCode.2 Diagram.Example.roundPlane
      (fun d => d.1.elim0) (fun d => d.1.elim0) := by
    refine ⟨fun d => d.1.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
      fun d => d.1.elim0, ?_⟩
    · rw [Diagram.Example.roundPlane_crossings]
      exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
    · show (circle b).toCode.1.loops = Nat.card {i : Fin 1 //
        ∀ t, Diagram.Example.roundPlane i t ∉ Diagram.Example.roundPlane.crossings}
      rw [Diagram.Example.roundPlane_crossings]
      simp
      rfl
  exact ⟨⟨1, Knot.unknot, Diagram.Example.roundPlane,
    Diagram.Example.roundPlane_isProjectionOf_unknot, fun d => d.1.elim0, fun d => d.1.elim0, hm,
    (finCongr hm.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩, rfl⟩

/-- A link of one component, with its diagram, on both sides. -/
theorem exists_choice_circle :
    ∃ F : Frame (circle true).toCode, F.n = 1 ∧ Nonempty (DiagramChoice F.link) ∧
      Nonempty (SphereDiagramChoice F.link.associatedSphereLink) := by
  obtain ⟨F, h⟩ := exists_frame_circle true
  exact ⟨F, h, ⟨ofFrame F⟩, ⟨ofSphereFrame F⟩⟩

/-- A chosen diagram shows as many components as the link has. -/
theorem frame_n {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (D : DiagramChoice L) :
    D.frame.n = n :=
  (Fin.equiv_iff_eq.1 ⟨D.components⟩).symm

/-- In the 3-sphere too a chosen diagram shows as many components as the link has. -/
theorem sphere_frame_n {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (D : SphereDiagramChoice L) : D.frame.n = n :=
  (Fin.equiv_iff_eq.1 ⟨D.components⟩).symm

/-- A plane circle shows its direction, so the two records of a circle, left region inside and left
region outside, are never chosen diagrams with one frame. -/
theorem not_heq_frame_circle {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (D D' : DiagramChoice L) (h : D.diagram = OrientedTangleDiagram.circles 1 fun _ => true)
    (h' : D'.diagram = OrientedTangleDiagram.circles 1 fun _ => false) :
    ¬ HEq D.frame D'.frame := by
  obtain ⟨X, F, hF, _, _⟩ := D
  obtain ⟨Y, G, hG, _, _⟩ := D'
  change X = circle true at h
  change Y = circle false at h'
  subst h h'
  intro he
  obtain rfl : F = G := eq_of_heq he
  obtain ⟨-, -, -, eR, -, hb, -, hl⟩ := (OrientedTangleDiagram.isPlaneRecord_iff _ _).1 hF
  obtain ⟨-, -, -, eR', -, hb', -, hl'⟩ := (OrientedTangleDiagram.isPlaneRecord_iff _ _).1 hG
  have h1 : ((circle false).ofFrame F).left (0 : Fin 1) =
      ((circle false).ofFrame F).base none :=
    (hl' (0 : Fin 1)).trans
      ((congrArg eR' (((circles_left 1 fun _ => false).2 (0 : Fin 1)).2 rfl)).trans hb'.symm)
  have h2 : (circle true).left (0 : Fin 1) = (circle true).base none :=
    eR.injective ((hl (0 : Fin 1)).symm.trans (h1.trans hb))
  exact absurd (((circles_left 1 fun _ => true).2 (0 : Fin 1)).1 h2) (by decide)

/-- In the 3-sphere too a plane circle shows its direction. -/
theorem not_heq_sphere_frame_circle {n : ℕ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (D D' : SphereDiagramChoice L)
    (h : D.diagram = OrientedTangleDiagram.circles 1 fun _ => true)
    (h' : D'.diagram = OrientedTangleDiagram.circles 1 fun _ => false) :
    ¬ HEq D.frame D'.frame := by
  obtain ⟨X, F, hF, _, _⟩ := D
  obtain ⟨Y, G, hG, _, _⟩ := D'
  change X = circle true at h
  change Y = circle false at h'
  subst h h'
  intro he
  obtain rfl : F = G := eq_of_heq he
  obtain ⟨-, -, -, eR, -, hb, -, hl⟩ := (OrientedTangleDiagram.isPlaneRecord_iff _ _).1 hF
  obtain ⟨-, -, -, eR', -, hb', -, hl'⟩ := (OrientedTangleDiagram.isPlaneRecord_iff _ _).1 hG
  have h1 : ((circle false).ofFrame F).left (0 : Fin 1) =
      ((circle false).ofFrame F).base none :=
    (hl' (0 : Fin 1)).trans
      ((congrArg eR' (((circles_left 1 fun _ => false).2 (0 : Fin 1)).2 rfl)).trans hb'.symm)
  have h2 : (circle true).left (0 : Fin 1) = (circle true).base none :=
    eR.injective ((hl (0 : Fin 1)).symm.trans (h1.trans hb))
  exact absurd (((circles_left 1 fun _ => true).2 (0 : Fin 1)).1 h2) (by decide)

/-- The track of a chosen diagram is a track of its isotopy, and the only one: every cobordism
between the same links that is a track of that isotopy is isotopic to it. -/
theorem isTrackOf_track {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (D : DiagramChoice L) : D.track.IsTrackOf D.isotopy ∧
      ∀ T : LinkCobordism L D.frame.link, T.IsTrackOf D.isotopy → T.IsotopicB D.track :=
  ⟨Link.Isotopy.isTrackOf_track _ _ _, fun _ h =>
    IsotopyTrack.Sanity.isotopic_of_isTrackOf h (Link.Isotopy.isTrackOf_track _ _ _)⟩

/-- The track of a link in general position at rest is the product cobordism. -/
theorem track_ofFrame : (ofFrame F).track.IsotopicB (LinkCobordism.cylinder F.link) :=
  ((isTrackOf_track (ofFrame F)).2 _ ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩).symm

/-- The track of a chosen diagram of a link with a component has points at every height. -/
theorem exists_mem_track {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (D : DiagramChoice L) (hn : 0 < n) (t : ℝ) : ∃ x, (x, t) ∈ D.track.carrier :=
  ⟨D.isotopy.toFun t ⟨0, hn⟩ 0,
    ((isTrackOf_track D).1.2 t _).2 (Set.mem_iUnion.2 ⟨⟨0, hn⟩, 0, rfl⟩)⟩

/-- The idle movie. -/
def idle (X : OrientedTangleDiagram []) : Movie X X :=
  @Quiver.Path.cons _ BarNatan.movieQuiver _ _ _ (@Quiver.Path.nil _ BarNatan.movieQuiver X)
    (MovieStep.relabel (Equiv.refl _) (fun _ => 0) (Equiv.refl _) (isRelabelling_refl X))

/-- The idle movie presents the product cobordism of the link in every frame. -/
theorem represents_idle : (idle X).toKnot.Represents F [] F (LinkCobordism.cylinder F.link) := by
  have e : (MovieStep.relabel (Equiv.refl _) (fun _ => 0) (Equiv.refl _)
      (isRelabelling_refl X)).toKnot =
        ((MoveKind.isotopy, Eq, Eq, fun _ _ => False, fun _ _ => False) :
          Knot.MovieStep X.toCode X.toCode) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext x y
    refine propext ?_
    show y = OrientedTangleDiagram.dartOf
      (TangleDiagram.relabel (Equiv.refl _) (fun _ => 0) (Sum.inr ⟨x.1, x.2⟩)) ↔ x = y
    rw [TangleDiagram.relabel_refl_zero]
    exact eq_comm
  show ((Knot.Movie.nil X.toCode).snoc _).Represents F [] F _
  rw [e]
  exact represents_isotopy_cylinder F

/-- The idle movie has no diagram between its ends. -/
theorem hasPlaneFrames_idle (Y : OrientedTangleDiagram []) : (idle Y).HasPlaneFrames [] :=
  ⟨[], rfl, rfl, by simp⟩

/-- The idle movie presents the product cobordism between chosen diagrams. -/
theorem isPresentedBy_idle :
    IsPresentedBy (ofFrame F) (ofFrame F) (LinkCobordism.cylinder F.link)
      (idle (X.ofFrame F)) :=
  ⟨[], LinkCobordism.cylinder F.link, hasPlaneFrames_idle _, represents_idle (X.frameOfFrame F),
    ((track_ofFrame F).stack_left _).trans ((track_ofFrame F).symm.stack_right _)⟩

/-- The idle movie presents the isotopy at rest in the 3-sphere. -/
theorem isSpherePresentedBy_idle :
    IsSpherePresentedBy (ofSphereFrame F) (ofSphereFrame F)
      (Link.Isotopy.refl F.link.associatedSphereLink) (idle (X.ofFrame F)) := by
  refine ⟨[], LinkCobordism.cylinder F.link, Link.Isotopy.refl _,
    hasPlaneFrames_idle _, represents_idle (X.frameOfFrame F),
    ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩, ?_⟩
  rw [IsotopyTrack.Sanity.toSphere_refl]
  exact Link.Isotopy.Sanity.isIsotopic_self _

/-- A movie without steps, the single frame of a chosen diagram, presents the product cobordism
of the link. -/
theorem isPresentedBy_nil :
    IsPresentedBy (ofFrame F) (ofFrame F) (LinkCobordism.cylinder F.link)
      (@Quiver.Path.nil _ BarNatan.movieQuiver (X.ofFrame F)) :=
  ⟨[], LinkCobordism.cylinder F.link, ⟨[], rfl, rfl, by simp⟩,
    (Knot.Movie.represents_nil _ _ _ _).2 ⟨rfl, rfl, LinkCobordism.IsotopicB.refl _⟩,
    ((track_ofFrame F).stack_left _).trans ((track_ofFrame F).symm.stack_right _)⟩

/-- A movie without steps presents the isotopy at rest in the 3-sphere. -/
theorem isSpherePresentedBy_nil :
    IsSpherePresentedBy (ofSphereFrame F) (ofSphereFrame F)
      (Link.Isotopy.refl F.link.associatedSphereLink)
      (@Quiver.Path.nil _ BarNatan.movieQuiver (X.ofFrame F)) := by
  refine ⟨[], LinkCobordism.cylinder F.link, Link.Isotopy.refl _, ⟨[], rfl, rfl, by simp⟩,
    (Knot.Movie.represents_nil _ _ _ _).2 ⟨rfl, rfl, LinkCobordism.IsotopicB.refl _⟩,
    ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩, ?_⟩
  rw [IsotopyTrack.Sanity.toSphere_refl]
  exact Link.Isotopy.Sanity.isIsotopic_self _

/-- The surface of `K` splits into disjoint compact pieces, one for each free loop of the code,
each of which holds the curve of its loop at both ends. -/
def SeparatesLoops {Y : Σ P : Diagram.PD, P.Orientation} (A B : Frame Y)
    (K : LinkCobordism A.link B.link) : Prop :=
  ∃ C : Fin Y.1.loops → Set (EuclideanSpace ℝ (Fin 3) × ℝ),
    (∀ j, IsCompact (C j) ∧ C j ⊆ K.surface) ∧ K.surface ⊆ ⋃ j, C j ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      ∀ j s, (A.link (A.loop j) s, (0 : ℝ)) ∈ C j ∧ (B.link (B.loop j) s, (1 : ℝ)) ∈ C j

/-- A link without crossings consists of the curves of its free loops. -/
theorem exists_loop_eq {Y : Σ P : Diagram.PD, P.Orientation} (hc : Y.1.numCrossings = 0)
    (A : Frame Y) (i : Fin A.n) : ∃ j, (A.loop j : Fin A.n) = i := by
  have h : ∀ θ, A.diagram i θ ∉ A.diagram.crossings := by
    intro θ hθ
    rw [Frame.crossings_eq_range_dartPoint] at hθ
    obtain ⟨d, -⟩ := hθ
    exact (Fin.cast hc d.1).elim0
  exact ⟨A.loop.symm ⟨i, h⟩, congrArg Subtype.val (A.loop.apply_symm_apply _)⟩

/-- An isotopy of the plane that takes each loop to itself separates the loops. -/
theorem separatesLoops_of_isotopyStep {Y : Σ P : Diagram.PD, P.Orientation}
    (hc : Y.1.numCrossings = 0) {A B : Frame Y} {K : LinkCobordism A.link B.link}
    {r : Knot.MovieStep Y Y} (h : IsIsotopyStep A B K r) (hr : ∀ j, r.loop j j) :
    SeparatesLoops A B K := by
  obtain ⟨Φ, e, ⟨hsm, h0, h1, hlev⟩, -, -, hloop, -, -⟩ := h
  refine ⟨fun j => (fun q : ℝ × ℝ => (Φ q.1 (A.loop j) q.2, q.1)) ''
    (Set.Icc 0 1 ×ˢ Set.Icc 0 (2 * Real.pi)), fun j => ⟨?_, ?_⟩, ?_, fun i j hij => ?_,
    fun j s => ⟨?_, ?_⟩⟩
  · exact (isCompact_Icc.prod isCompact_Icc).image
      ((hsm _).continuous.prodMk continuous_fst)
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨(hlev q.1 hq.1 _).2 (Set.mem_iUnion.2 ⟨_, q.2, rfl⟩), hq.1⟩
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 ((hlev t ht x).1 hx)
    obtain ⟨j, rfl⟩ := exists_loop_eq hc A i
    obtain ⟨u, hu, hu'⟩ := ((Φ t).periodic _).exists_mem_Ico₀ Real.two_pi_pos s
    exact Set.mem_iUnion.2 ⟨j, (t, u), ⟨ht, Set.Ico_subset_Icc_self hu⟩, Prod.ext hu'.symm rfl⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, -, rfl⟩ ⟨q', -, hq'⟩
    obtain ⟨hx, ht⟩ := Prod.ext_iff.1 hq'
    simp only at hx ht
    rw [ht] at hx
    exact hij (A.loop.injective (Subtype.ext ((Φ q.1).injective hx).1.symm))
  · obtain ⟨u, hu, hu'⟩ := ((Φ 0).periodic (A.loop j)).exists_mem_Ico₀ Real.two_pi_pos s
    exact ⟨(0, u), ⟨by simp, Set.Ico_subset_Icc_self hu⟩, 
      Prod.ext (by show Φ 0 (A.loop j) u = _; rw [← hu', h0]) rfl⟩
  · obtain ⟨u, hu, hu'⟩ := ((Φ 1).periodic (A.loop j)).exists_mem_Ico₀ Real.two_pi_pos s
    refine ⟨(1, u), ⟨by simp, Set.Ico_subset_Icc_self hu⟩, Prod.ext ?_ rfl⟩
    show Φ 1 (A.loop j) u = B.link (B.loop j) s
    rw [← hu', h1, (hloop j j).1 (hr j)]

/-- Stacking keeps the loops separated. -/
theorem SeparatesLoops.stack {Y : Σ P : Diagram.PD, P.Orientation} (hc : Y.1.numCrossings = 0)
    {A B G : Frame Y}
    {K : LinkCobordism A.link B.link} {K' : LinkCobordism B.link G.link}
    (h : SeparatesLoops A B K) (h' : SeparatesLoops B G K') :
    SeparatesLoops A G (K.stack K') := by
  obtain ⟨C, hC, hcov, hdis, hend⟩ := h
  obtain ⟨C', hC', hcov', hdis', hend'⟩ := h'
  have hmid : ∀ x i j, (x, (1 : ℝ)) ∈ C i → (x, (0 : ℝ)) ∈ C' j → i = j := by
    intro x i j hi hj
    obtain ⟨ε, hε, htop⟩ := K.top'
    obtain ⟨k, s, rfl⟩ :=
      Set.mem_iUnion.1 (((htop 1 (by linarith)).1 x).1 ((hC i).2 hi).1)
    obtain ⟨l, rfl⟩ := exists_loop_eq hc B k
    have e1 : i = l := by
      by_contra hne
      exact Set.disjoint_left.1 (hdis _ _ hne) hi (hend l s).2
    have e2 : j = l := by
      by_contra hne
      exact Set.disjoint_left.1 (hdis' _ _ hne) hj (hend' l s).1
    exact e1.trans e2.symm
  let lo : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun p => (p.1, p.2 / 2)
  let hi : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun p => (p.1, (p.2 + 1) / 2)
  refine ⟨fun j => lo '' C j ∪ hi '' C' j, fun j => ⟨((hC j).1.image (by fun_prop)).union
    ((hC' j).1.image (by fun_prop)), ?_⟩, ?_, fun i j hij => ?_,
    fun j s => ⟨Or.inl ⟨_, (hend j s).1, by simp [lo]⟩,
      Or.inr ⟨_, (hend' j s).2, by norm_num [hi]⟩⟩⟩
  · rintro _ (⟨⟨x, t⟩, hx, rfl⟩ | ⟨⟨x, t⟩, hx, rfl⟩)
    · obtain ⟨hx', ht⟩ := (hC j).2 hx
      exact ⟨Or.inl ⟨by simp [lo]; linarith [ht.2], by
        show (x, 2 * (t / 2)) ∈ K.carrier
        rwa [show 2 * (t / 2) = t by ring]⟩, by
          constructor <;> simp [lo] <;> linarith [ht.1, ht.2]⟩
    · obtain ⟨hx', ht⟩ := (hC' j).2 hx
      exact ⟨Or.inr ⟨by simp [hi]; linarith [ht.1], by
        show (x, 2 * ((t + 1) / 2) - 1) ∈ K'.carrier
        rwa [show 2 * ((t + 1) / 2) - 1 = t by ring]⟩, by
          constructor <;> simp [hi] <;> linarith [ht.1, ht.2]⟩
  · rintro ⟨x, t⟩ ⟨⟨h2, hx⟩ | ⟨h2, hx⟩, ht⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (a := (x, 2 * t))
        ⟨hx, by constructor <;> simp at h2 ht ⊢ <;> linarith⟩)
      exact Set.mem_iUnion.2 ⟨j, Or.inl ⟨_, hj, by simp [lo]⟩⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov' (a := (x, 2 * t - 1))
        ⟨hx, by constructor <;> simp at h2 ht ⊢ <;> linarith⟩)
      exact Set.mem_iUnion.2 ⟨j, Or.inr ⟨_, hj, by simp [hi]⟩⟩
  · refine Set.disjoint_left.2 ?_
    rintro p (⟨⟨x, t⟩, hx, rfl⟩ | ⟨⟨x, t⟩, hx, rfl⟩) (⟨⟨y, u⟩, hy, e⟩ | ⟨⟨y, u⟩, hy, e⟩) <;>
      simp only [lo, hi, Prod.ext_iff] at e <;> obtain ⟨rfl, e⟩ := e
    · obtain rfl : u = t := by linarith
      exact Set.disjoint_left.1 (hdis i j hij) hx hy
    · have ht := ((hC i).2 hx).2
      have hu := ((hC' j).2 hy).2
      obtain rfl : t = 1 := by linarith [ht.2, hu.1]
      obtain rfl : u = 0 := by linarith
      exact hij (hmid _ i j hx hy)
    · have ht := ((hC j).2 hy).2
      have hu := ((hC' i).2 hx).2
      obtain rfl : u = 1 := by linarith [ht.2, hu.1]
      obtain rfl : t = 0 := by linarith
      exact hij (hmid _ j i hy hx).symm
    · obtain rfl : u = t := by linarith
      exact Set.disjoint_left.1 (hdis' i j hij) hx hy

/-- The idle movie of a link without crossings presents no track of an isotopy that exchanges
components: the surface pairs each circle at the bottom with itself at the top. -/
theorem endPerm_of_represents_idle (hc : X.toCode.1.numCrossings = 0)
    {J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y)}
    {S : LinkCobordism (X.frameOfFrame F).link (X.frameOfFrame F).link}
    {g : Link.Isotopy ((X.frameOfFrame F).link.sublink (Equiv.refl _).toEmbedding)
      ((X.frameOfFrame F).link.sublink (Equiv.refl _).toEmbedding)}
    (hm : (idle (X.ofFrame F)).toKnot.Represents (X.frameOfFrame F) J (X.frameOfFrame F) S)
    (hg : S.IsTrackOf g) : ∀ i, g.endPerm i = i := by
  obtain ⟨A, B, I, T, I', hI, hT, hI', hS⟩ :=
    ((Knot.Movie.represents_single _ _ _ _ _).1 hm).2
  have hk : (MovieStep.relabel (Equiv.refl _) (fun _ => 0) (Equiv.refl _)
      (isRelabelling_refl (X.ofFrame F))).toKnot.kind = MoveKind.isotopy := rfl
  simp only [MovieStep.IsRealizedBy, hk] at hT
  obtain ⟨C, hC, hcov, hdis, hend⟩ :=
    ((separatesLoops_of_isotopyStep hc hI fun _ => rfl).stack hc
      (separatesLoops_of_isotopyStep hc hT fun _ => rfl)).stack hc
      (separatesLoops_of_isotopyStep hc hI' fun _ => rfl)
  obtain ⟨ψ, -, -, hfix, him, -⟩ := hS
  intro i
  obtain ⟨j, hj⟩ := exists_loop_eq (Y := (X.ofFrame F).toCode) hc (X.frameOfFrame F) i
  obtain ⟨k, hk'⟩ :=
    exists_loop_eq (Y := (X.ofFrame F).toCode) hc (X.frameOfFrame F) (g.endPerm i)
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun t => ψ 1 (g.toFun t i 0, t)
  have hγ : Continuous γ := (ψ 1).continuous.comp
    (((g.contMDiff' i).continuous.comp (continuous_id.prodMk continuous_const)).prodMk
      continuous_id)
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ⋃ l, C l := by
    intro t ht
    refine hcov ⟨him ▸ Set.mem_image_of_mem _ ((hg.2 t _).2 (Set.mem_iUnion.2 ⟨i, 0, rfl⟩)), ?_⟩
    by_contra hne
    have hout : (γ t).2 ≤ 0 ∨ 1 ≤ (γ t).2 := by
      simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hne
      rcases hne with hne | hne
      · exact Or.inl hne.le
      · exact Or.inr hne.le
    have e := (ψ 1).injective (hfix 1 (γ t) hout)
    apply hne
    rw [e]
    exact ht
  have hb : γ 0 ∈ C j := by
    obtain ⟨ε, hε, hs⟩ := g.start'
    simp only [γ]
    rw [hfix 1 _ (Or.inl le_rfl), hs 0 hε]
    exact (hj ▸ (hend j 0).1 :)
  have ht : γ 1 ∈ C k := by
    simp only [γ]
    rw [hfix 1 _ (Or.inr le_rfl), (g.endParam_spec i).2.2.2 0]
    exact (hk' ▸ (hend k _).2 :)
  have hjk : j = k := by
    by_contra hne
    obtain ⟨t, htI, h1, h2⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0 : ℝ))
      (b := 1)) (γ ⁻¹' C j) (γ ⁻¹' ⋃ l ∈ {l | l ≠ j}, C l) ((hC j).1.isClosed.preimage hγ)
      (((Set.toFinite _).isClosed_biUnion fun l _ => (hC l).1.isClosed).preimage hγ)
      (fun t ht => by
        obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (hmem t ht)
        by_cases e : l = j
        · exact Or.inl (show γ t ∈ C j from e ▸ hl)
        · exact Or.inr (Set.mem_biUnion (show l ∈ {l | l ≠ j} from e) hl))
      ⟨0, by simp, hb⟩ ⟨1, by simp, Set.mem_biUnion (show k ∈ {l | l ≠ j} from Ne.symm hne) ht⟩
    obtain ⟨l, hl, hl'⟩ := Set.mem_iUnion₂.1 h2
    exact Set.disjoint_left.1 (hdis l j hl) hl' h1
  rw [← hk', ← hjk, hj]

/-- For a link without crossings the idle movie presents no isotopy in the 3-sphere that exchanges
components, such as the exchange of two circles. -/
theorem endPerm_of_isSpherePresentedBy_idle (hc : X.toCode.1.numCrossings = 0)
    {f : Link.Isotopy F.link.associatedSphereLink F.link.associatedSphereLink}
    (h : IsSpherePresentedBy (ofSphereFrame F) (ofSphereFrame F) f (idle (X.ofFrame F))) :
    f.endPerm = Equiv.refl _ := by
  obtain ⟨J, S, g, -, hm, hg, hiso⟩ := h
  have hg' : ∀ i, g.endPerm i = i := endPerm_of_represents_idle F hc hm hg
  have hgs : g.toSphere.endPerm = g.endPerm := by
    refine (Link.Isotopy.Sanity.endPerm_endParam_unique _ _ g.endParam fun i t => ?_).1.symm
    show (g.toFun 1).associatedSphereLink i t = _
    rw [Link.Isotopy.associatedSphereLink_coe, Link.Isotopy.associatedSphereLink_coe,
      (g.endParam_spec i).2.2.2 t]
  have hr : (Link.Isotopy.refl F.link.associatedSphereLink).endPerm = Equiv.refl _ :=
    (Link.Isotopy.Sanity.endPerm_endParam_unique _ (Equiv.refl _) (fun _ => id)
      fun _ _ => rfl).1.symm
  have e := Link.Isotopy.Sanity.endPerm_eq_of_isIsotopic hiso
  rw [Link.Isotopy.Sanity.endPerm_trans, Link.Isotopy.Sanity.endPerm_trans, hgs] at e
  change Equiv.trans (Link.Isotopy.refl F.link.associatedSphereLink).endPerm g.endPerm =
    Equiv.trans f.endPerm (Link.Isotopy.refl F.link.associatedSphereLink).endPerm at e
  rw [hr] at e
  refine Equiv.ext fun i => ?_
  have := Equiv.congr_fun e i
  simp only [Equiv.trans_apply, Equiv.refl_apply] at this
  exact (this.symm.trans (hg' i))

/-- A movie that presents a cobordism presents every cobordism isotopic to it. -/
theorem isPresentedBy_of_isotopicB {n n' : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'} {D : DiagramChoice L} {D' : DiagramChoice L'}
    {S S' : LinkCobordism L L'} {m : Movie D.diagram D'.diagram}
    (h : IsPresentedBy D D' S m) (hS : S.IsotopicB S') : IsPresentedBy D D' S' m := by
  obtain ⟨J, T, hp, hT, hiso⟩ := h
  exact ⟨J, T, hp, hT, hiso.trans (hS.stack_left D'.track)⟩

/-- The idle movie between frames without components presents no cobordism whose surface has a
point, such as a sphere: presentation sees the cobordism, not only the diagrams at its ends. -/
theorem not_isPresentedBy_idle_of_nonempty (hc : X.toCode.1.numCrossings = 0)
    (hl : X.toCode.1.loops = 0) (hn : F.n = 0) (S : LinkCobordism F.link F.link)
    (hS : S.surface.Nonempty) : ¬ IsPresentedBy (ofFrame F) (ofFrame F) S (idle (X.ofFrame F)) := by
  rintro ⟨J, S', -, hm, hiso₀⟩
  have hiso : ((LinkCobordism.cylinder F.link).stack S').IsotopicB
      (S.stack (LinkCobordism.cylinder F.link)) :=
    (((track_ofFrame F).symm.stack_left S').trans hiso₀).trans ((track_ofFrame F).stack_right S)
  obtain ⟨F', G', I, T, I', hI, hT, hI', hS'⟩ :=
    ((Knot.Movie.represents_single _ _ _ _ _).1 hm).2
  have hk : (MovieStep.relabel (Equiv.refl _) (fun _ => 0) (Equiv.refl _)
      (isRelabelling_refl (X.ofFrame F))).toKnot.kind = MoveKind.isotopy := rfl
  simp only [MovieStep.IsRealizedBy, hk] at hT
  have h0 : IsEmpty (Fin F.n) := hn ▸ Fin.isEmpty'
  have key : ∀ {A B : Frame (X.ofFrame F).toCode} {K : LinkCobordism A.link B.link} {r},
      IsIsotopyStep A B K r → ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → (x, t) ∉ K.carrier := by
    rintro A B K r ⟨Φ, _, hΦ, -, -⟩ x t ht hx
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 ((hΦ.2.2.2 t ht x).1 hx)
    revert i
    rw [Frame.eq_of_empty hc hl A (X.frameOfFrame F)]
    exact fun i => (h0.false i)
  obtain ⟨⟨x, s⟩, hx, hs⟩ := hS
  obtain ⟨e⟩ := (hiso.symm.trans (hS'.stack_right (LinkCobordism.cylinder F.link))
    ).nonempty_homeomorph_surface
  have hp : (x, s / 2) ∈ (S.stack (LinkCobordism.cylinder F.link)).surface :=
    ⟨Or.inl ⟨by linarith [hs.2], by rwa [show 2 * (s / 2) = s by ring]⟩,
      by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨⟨y, t⟩, hy, ht⟩ := e ⟨_, hp⟩
  rcases hy with ⟨h1, hy⟩ | ⟨h1, hy⟩
  · exact Set.mem_iUnion.1 hy |>.elim fun i _ => h0.elim i
  · rcases hy with ⟨h2, hy⟩ | ⟨h2, hy⟩
    · rcases hy with ⟨h3, hy⟩ | ⟨h3, hy⟩
      · exact key hI _ _ ⟨by linarith, by linarith⟩ hy
      · exact key hT _ _ ⟨by linarith, by linarith⟩ hy
    · exact key hI' _ _ ⟨by linarith, by linarith [ht.2]⟩ hy

/-- A product cobordism is a track. -/
theorem isTrack_cylinder {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (LinkCobordism.cylinder L).IsTrack :=
  ⟨L, Link.Isotopy.refl L, ⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩

/-- A track does not end at the empty link unless it starts there: no death is a track. -/
theorem not_isTrack_death {m m' : ℕ} {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (S : LinkCobordism A B) (hm : 0 < m)
    (hm' : m' = 0) : ¬ S.IsTrack := by
  rintro ⟨A', f, -, h⟩
  obtain ⟨ε, hε, htop⟩ := S.top'
  have hx : ((f.toFun 1) ⟨0, hm⟩ 0, (1 : ℝ)) ∈ S.carrier :=
    (h _ _).2 (Set.mem_iUnion.2 ⟨⟨0, hm⟩, 0, rfl⟩)
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 (((htop 1 (by linarith)).1 _).1 hx)
  exact (hm' ▸ i).elim0

/-- Relative to the boundary, the idle movie of a link without crossings presents the track of an
isotopy only if this gives back every component: the exchange of two circles, whose track is
homeomorphic to the product, is not presented. -/
theorem endPerm_of_isPresentedBy_idle (hc : X.toCode.1.numCrossings = 0)
    {S : LinkCobordism F.link F.link} {g : Link.Isotopy F.link F.link} (hg : S.IsTrackOf g)
    (h : IsPresentedBy (ofFrame F) (ofFrame F) S (idle (X.ofFrame F))) :
    g.endPerm = Equiv.refl _ := by
  obtain ⟨J, S', -, hm, hiso⟩ := h
  have e : S.IsotopicB S' := ((LinkCobordism.isotopic_stack_cylinder S).trans
    ((((track_ofFrame F).symm.stack_right S).trans hiso.symm).trans
      ((track_ofFrame F).stack_left S'))).trans
        (LinkCobordism.isotopic_cylinder_stack S').symm
  exact Equiv.ext (endPerm_of_represents_idle F hc (hm.of_isotopic e) hg)

/-- The record of two circles. -/
abbrev pair : OrientedTangleDiagram [] := OrientedTangleDiagram.circles 2 fun _ => true

/-- Two circles have a track, that of their exchange, which the idle movie does not present,
although it presents their product, with the same ends and a homeomorphic surface. -/
theorem exists_track_not_isPresentedBy : ∃ (F : Frame pair.toCode)
    (S : LinkCobordism F.link F.link), S.IsTrack ∧
      IsPresentedBy (ofFrame F) (ofFrame F) (LinkCobordism.cylinder F.link)
          (idle (pair.ofFrame F)) ∧
      ¬ IsPresentedBy (ofFrame F) (ofFrame F) S (idle (pair.ofFrame F)) := by
  have hflat : ∀ i s, Link.Isotopy.Sanity.twoCircles 0 i s 2 = 0 := fun i s => by
    simp [Link.Isotopy.Sanity.twoCircles, Link.Isotopy.Sanity.circleAt, Link.ofContDiff]
  let D := Diagram.PlaneDiagram.ofLinkInjective (Link.Isotopy.Sanity.twoCircles 0)
    (vertProj_deriv_ne_zero_of_flat _ hflat) (sameParam_of_vertProj_eq_of_flat _ hflat)
  have hD : D.crossings = ∅ := Diagram.PlaneDiagram.crossings_ofLinkInjective _ _ _
  have hm : pair.toCode.1.IsMarking pair.toCode.2 D (fun d => d.1.elim0) (fun d => d.1.elim0) := by
    refine ⟨fun d => d.1.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
      fun d => d.1.elim0, ?_⟩
    · rw [hD]
      exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
    · show pair.toCode.1.loops = Nat.card {i : Fin 2 // ∀ t, D i t ∉ D.crossings}
      rw [hD]
      simp
      rfl
  let F : Frame pair.toCode := ⟨2, Link.Isotopy.Sanity.twoCircles 0, D,
    Diagram.PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _, fun d => d.1.elim0,
    fun d => d.1.elim0, hm, (finCongr hm.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  refine ⟨F, Link.Isotopy.Sanity.exchange.track (Equiv.refl _) fun _ _ => rfl,
    ⟨_, Link.Isotopy.Sanity.exchange, Link.Isotopy.isTrackOf_track _ _ _⟩, isPresentedBy_idle F,
    fun h => ?_⟩
  have e : Link.Isotopy.Sanity.exchange.endPerm 0 = 0 := by
    rw [endPerm_of_isPresentedBy_idle F rfl (Link.Isotopy.isTrackOf_track _ _ _) h]
    rfl
  have h1 : Link.Isotopy.Sanity.exchange.toFun 1 0 0 = Link.Isotopy.Sanity.twoCircles 0 1 0 := by
    simp [Link.Isotopy.Sanity.exchange, Link.Isotopy.Sanity.twoCircles,
      Link.Isotopy.Sanity.circleAt, Link.ofContDiff,
      TangleB.Curve.smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]
  rw [(Link.Isotopy.Sanity.exchange.endParam_spec 0).2.2.2 0, e] at h1
  exact absurd ((Link.Isotopy.Sanity.twoCircles 0).injective h1).1 (by decide)

/-- The chain of codes of a movie followed by another is the two chains one after the other. -/
theorem toKnot_comp {X Y Z : OrientedTangleDiagram []} (m : Movie X Y) (m' : Movie Y Z) :
    BarNatan.Movie.toKnot (@Quiver.Path.comp _ BarNatan.movieQuiver _ _ _ m m') =
      @Quiver.Path.comp _ Knot.movieQuiver _ _ _ m.toKnot m'.toKnot := by
  induction m' with
  | nil => rfl
  | cons m' σ ih => exact congrArg (fun p => Knot.Movie.snoc p σ.toKnot) ih

/-- Movies whose frames show their records compose to one, the frame at which they meet being
among the frames of the composite. -/
theorem exists_comp_of_hasPlaneFrames {X Y Z : OrientedTangleDiagram []} {F : Frame X.toCode}
    {G : Frame Y.toCode} {H : Frame Z.toCode}
    {J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)}
    {S : LinkCobordism F.link G.link} {S' : LinkCobordism G.link H.link} {m : Movie X Y}
    {m' : Movie Y Z} (hG : Y.IsPlaneRecord G) (hp : m.HasPlaneFrames J)
    (hT : m.toKnot.Represents F J G S) (hp' : m'.HasPlaneFrames J')
    (hT' : m'.toKnot.Represents G J' H S') :
    ∃ I, BarNatan.Movie.HasPlaneFrames (@Quiver.Path.comp _ BarNatan.movieQuiver _ _ _ m m') I ∧
      (BarNatan.Movie.toKnot (@Quiver.Path.comp _ BarNatan.movieQuiver _ _ _ m m')).Represents
        F I H (S.stack S') := by
  rw [toKnot_comp]
  rcases m' with _ | ⟨m', s'⟩
  · obtain ⟨-, rfl, hS'⟩ := (Knot.Movie.represents_nil _ _ _ _).1 hT'
    exact ⟨J, hp, hT.of_isotopic
      ((hS'.stack_right S).trans (LinkCobordism.isotopic_stack_cylinder S).symm)⟩
  rcases m with _ | ⟨m, s⟩
  · obtain ⟨-, rfl, hS⟩ := (Knot.Movie.represents_nil _ _ _ _).1 hT
    refine ⟨J', ?_, ?_⟩
    · rwa [@Quiver.Path.nil_comp _ BarNatan.movieQuiver]
    · erw [@Quiver.Path.nil_comp _ Knot.movieQuiver]
      exact hT'.of_isotopic
        ((hS.stack_left S').trans (LinkCobordism.isotopic_cylinder_stack S').symm)
  refine ⟨_, ?_, hT.comp hT' (Nat.succ_pos _) (Nat.succ_pos _)⟩
  obtain ⟨K, hK, rfl, hk⟩ := hp
  obtain ⟨K', hK', rfl, hk'⟩ := hp'
  refine ⟨K ++ ⟨Y, G⟩ :: K', ?_, by simp, fun p hmem => ?_⟩
  · have h0 := @Quiver.Path.vertices_ne_nil _ BarNatan.movieQuiver _ _ m
    have h1 := List.cons_head_tail (@Quiver.Path.vertices_ne_nil _ BarNatan.movieQuiver _ _ m')
    rw [@Quiver.Path.vertices_head_eq _ BarNatan.movieQuiver] at h1
    simp only [Quiver.Path.vertices_cons, List.concat_eq_append] at hK hK'
    rw [List.tail_append_of_ne_nil h0, List.dropLast_concat] at hK
    rw [← h1, List.cons_append, List.tail_cons, List.dropLast_concat] at hK'
    simp only [Quiver.Path.vertices_comp, Quiver.Path.vertices_cons, List.concat_eq_append,
      List.dropLast_concat, List.map_append, List.map_cons, hK, hK']
    rw [List.tail_append_of_ne_nil h0, ← List.append_assoc, List.dropLast_concat, h1]
  · rcases List.mem_append.1 hmem with h | h
    · exact hk p h
    · rcases List.mem_cons.1 h with rfl | h
      exacts [hG, hk' p h]

/-- One movie after another presents one cobordism after the other: presentation is functorial. -/
theorem isPresentedBy_comp {n n' n'' : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}
    {L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n''} {D : DiagramChoice L}
    {D' : DiagramChoice L'} {D'' : DiagramChoice L''} {S : LinkCobordism L L'}
    {S' : LinkCobordism L' L''} {m : Movie D.diagram D'.diagram}
    {m' : Movie D'.diagram D''.diagram} (h : IsPresentedBy D D' S m)
    (h' : IsPresentedBy D' D'' S' m') :
    IsPresentedBy D D'' (S.stack S') (@Quiver.Path.comp _ BarNatan.movieQuiver _ _ _ m m') := by
  obtain ⟨J, T, hp, hT, e⟩ := h
  obtain ⟨J', T', hp', hT', e'⟩ := h'
  obtain ⟨I, hpI, hI⟩ := exists_comp_of_hasPlaneFrames D'.showsFrame hp hT hp' hT'
  refine ⟨I, T.stack T', hpI, hI, ?_⟩
  exact ((LinkCobordism.isotopic_stack_assoc D.track T T').symm.trans
    ((e.stack_left T').trans ((LinkCobordism.isotopic_stack_assoc S D'.track T').trans
      ((e'.stack_right S).trans (LinkCobordism.isotopic_stack_assoc S S' D''.track).symm))))

/-- In the 3-sphere too, composing with one isotopy afterwards keeps isotopy of isotopies. -/
theorem isIsotopic_trans_congr_left_sphere {n : ℕ}
    {K K' K'' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {f f' : Link.Isotopy K K'}
    (h : f.IsIsotopic f') (g : Link.Isotopy K' K'') : (f.trans g).IsIsotopic (f'.trans g) := by
  obtain ⟨F, h0, h1, hF⟩ := h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨fun u => (F u).trans g, congrArg (·.trans g) h0, congrArg (·.trans g) h1, fun i => ?_⟩
  have hperm : ∀ u, (F u).endPerm i = (F 0).endPerm i := fun u => by
    refine congrFun (congrArg DFunLike.coe (Link.Isotopy.Sanity.endPerm_eq_of_isIsotopic
      ⟨fun v => F (u * (1 - v)), by simp, by simp, fun j => ?_⟩)) i
    exact (hF j).comp (((contMDiff_iff_contDiff.2
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).comp contMDiff_fst).prodMk
      contMDiff_snd)
  set j := (F 0).endPerm i
  have hin : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) ∞
      fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2) :=
    contDiff_fst.contMDiff.prodMk ((contDiff_fst.comp contDiff_snd).contMDiff.prodMk
      (contDiff_snd.comp contDiff_snd).contMDiff)
  have hout : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2) :=
    contMDiff_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).prodMk_space
      (contMDiff_snd.comp contMDiff_snd))
  have hFs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      ((F p.1).toFun p.2.1 i p.2.2 : EuclideanSpace ℝ (Fin 4)) :=
    (contMDiff_coe_sphere.comp ((hF i).comp hin)).contDiff
  have hgs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (g.toFun p.1 j p.2 : EuclideanSpace ℝ (Fin 4)) := by
    have hin2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ => (p.1, p.2) :=
      contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
    exact (contMDiff_coe_sphere.comp ((g.contMDiff' j).comp hin2)).contDiff
  have hend : ∀ u s, (F u).toFun 1 i s = K' j ((F u).endParam i s) := fun u s => by
    rw [((F u).endParam_spec i).2.2.2 s, hperm u]
  have hKs : ContDiff ℝ ∞ fun s => (K' j s : EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (K'.contMDiff j))
  have hsec : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      (g.toFun (2 * p.2.1 - 1) j ((F p.1).endParam i p.2.2) : EuclideanSpace ℝ (Fin 4)) := by
    have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (K' j ((F p.1).endParam i p.2.2) : EuclideanSpace ℝ (Fin 4)) := by
      simp only [← hend]
      exact hFs.comp (contDiff_fst.prodMk (contDiff_const.prodMk
        (contDiff_snd.comp contDiff_snd)))
    exact contDiff_comp_curveParameter hKs
      (fun s => congrArg Subtype.val (K'.periodic j s))
      (fun t => Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
        ((K'.contMDiff j).mdifferentiableAt (by simp)) (K'.mfderiv_ne_zero j t))
      (fun s t h => (K'.injective (Subtype.ext h)).2) hθ
      (G := fun y : (ℝ × ℝ × ℝ) × ℝ =>
        (g.toFun (2 * y.1.2.1 - 1) j y.2 : EuclideanSpace ℝ (Fin 4)))
      (hgs.comp (((contDiff_const.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).sub
        contDiff_const).prodMk contDiff_snd))
      fun y t => congrArg Subtype.val ((g.toFun (2 * y.2.1 - 1)).periodic j t)
  have hall : (fun p : ℝ × ℝ × ℝ =>
      (((F p.1).trans g).toFun p.2.1 i p.2.2 : EuclideanSpace ℝ (Fin 4))) = fun p =>
      ((F p.1).toFun (2 * p.2.1) i p.2.2 : EuclideanSpace ℝ (Fin 4)) +
        (g.toFun (2 * p.2.1 - 1) j ((F p.1).endParam i p.2.2) : EuclideanSpace ℝ (Fin 4)) -
        ((F p.1).toFun 1 i p.2.2 : EuclideanSpace ℝ (Fin 4)) := by
    funext p
    by_cases ht : p.2.1 ≤ 1 / 2
    · obtain ⟨ε, hε, hg⟩ := g.start'
      rw [(F p.1).trans_apply_of_le g ht, hg _ (by linarith), hend, add_sub_cancel_right]
    · obtain ⟨ε, hε, hf⟩ := (F p.1).finish'
      rw [(F p.1).trans_apply_of_gt g (not_le.1 ht) i p.2.2 (hend p.1 p.2.2),
        hf (2 * p.2.1) (by linarith [not_le.1 ht]), add_sub_cancel_left]
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      (((F p.1).trans g).toFun p.2.1 i p.2.2 : EuclideanSpace ℝ (Fin 4)) := by
    rw [hall]
    exact ((hFs.comp (contDiff_fst.prodMk ((contDiff_const.mul
      (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)))).add hsec).sub
      (hFs.comp (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))))
  exact ((h.contMDiff.comp hout).codRestrict_sphere fun p => Subtype.prop _)

/-- What a movie presents in the 3-sphere depends only on the isotopy class of the isotopy. -/
theorem isSpherePresentedBy_of_isIsotopic {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {D : SphereDiagramChoice L} {D' : SphereDiagramChoice L'} {f f' : Link.Isotopy L L'}
    {m : Movie D.diagram D'.diagram} (h : IsSpherePresentedBy D D' f m) (hf : f.IsIsotopic f') :
    IsSpherePresentedBy D D' f' m := by
  obtain ⟨J, S, g, hp, hm, hg, hiso⟩ := h
  exact ⟨J, S, g, hp, hm, hg, Link.Isotopy.Sanity.isIsotopic_trans hiso
    (isIsotopic_trans_congr_left_sphere hf D'.isotopy)⟩

/-- Sliding a link along itself is not rest, is isotopic to it, and is presented by the idle
movie. -/
theorem isSpherePresentedBy_idle_slide (c : ℝ) :
    IsSpherePresentedBy (ofSphereFrame F) (ofSphereFrame F)
      (Link.Isotopy.Sanity.slide F.link.associatedSphereLink c) (idle (X.ofFrame F)) :=
  isSpherePresentedBy_of_isIsotopic (isSpherePresentedBy_idle F)
    (Link.Isotopy.Sanity.isIsotopic_symm (Link.Isotopy.Sanity.slide_isIsotopic_refl _ c))

/-- A chosen diagram is carried back along an isotopy: linked by an isotopy, links of the 3-sphere
have the same diagrams to choose from. -/
theorem exists_sphereChoice_of_isotopy {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (f : Link.Isotopy L' L)
    (D : SphereDiagramChoice L) : ∃ D' : SphereDiagramChoice L',
      D'.diagram = D.diagram :=
  ⟨⟨D.diagram, D.frame, D.showsFrame, D.components, f.trans D.isotopy⟩, rfl⟩

/-- In space, too; the track of the carried choice is the track of the isotopy followed by the old
track. -/
theorem exists_choice_of_isotopy {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (f : Link.Isotopy L' L) (D : DiagramChoice L) : ∃ D' : DiagramChoice L',
      D'.diagram = D.diagram ∧ ∃ T : LinkCobordism L' L, T.IsTrackOf f ∧
        ∀ t x, (x, t) ∈ D'.track.carrier ↔ (x, t) ∈ (T.stack D.track).carrier := by
  let D' : DiagramChoice L' :=
    ⟨D.diagram, D.frame, D.showsFrame, D.components, f.trans D.isotopy⟩
  refine ⟨D', rfl, f.track (Equiv.refl _) fun _ _ => rfl, Link.Isotopy.isTrackOf_track _ _ _, ?_⟩
  intro t x
  let T' := D.isotopy.track (Equiv.refl _) fun _ _ => rfl
  have h := (IsotopyTrack.Sanity.stack_isTrackOf_trans
    (S := f.track (Equiv.refl _) fun _ _ => rfl) (S' := T')
    (Link.Isotopy.isTrackOf_track f _ _) (Link.Isotopy.isTrackOf_track D.isotopy _ _)).2 t x
  exact h.symm

/-! ### Tracks -/

/-- Every isotopy has a track, so isotopy classes of isotopies go to cobordisms. -/
theorem exists_isTrack {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (f : Link.Isotopy L L') : ∃ S : LinkCobordism L L', S.IsTrackOf f ∧ S.IsTrack :=
  ⟨f.track (Equiv.refl _) fun _ _ => rfl, Link.Isotopy.isTrackOf_track _ _ _,
    _, f, Link.Isotopy.isTrackOf_track _ _ _⟩

/-- The stack of the tracks of two isotopies is a track, that of the composite isotopy. -/
theorem isTrack_stack {n : ℕ} {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S : LinkCobordism L L'} {T : LinkCobordism L' L''} {f : Link.Isotopy L L'}
    {g : Link.Isotopy L' L''} (hS : S.IsTrackOf f) (hT : T.IsTrackOf g) :
    (S.stack T).IsTrack ∧ (S.stack T).IsTrackOf (f.trans g) :=
  ⟨⟨_, _, IsotopyTrack.Sanity.stack_isTrackOf_trans hS hT⟩,
    IsotopyTrack.Sanity.stack_isTrackOf_trans hS hT⟩

/-- A path of links and its reverse sweep out the product cobordism, up to isotopy. -/
theorem isotopicB_stack_reverse_of_levels {n : ℕ}
    {A B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hp : IsIsotopyPath A B Φ)
    {m : ℕ} {B' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {S : LinkCobordism A B'}
    (hf : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier) :
    (LinkCobordism.cylinder A).IsotopicB (S.stack S.reverse) := by
  have hc := LinkCobordism.isotopic_cylinder_track_stack_back hp
  rw [LinkCobordism.stack_track] at hc
  obtain ⟨hs, δ, hδ, hstart, -⟩ := hp.comp hp.back
  refine hc.trans (LinkCobordism.isotopic_of_levels _ _ hs (fun _ _ => Iff.rfl) (fun t x => ?_)
    fun t ht => hstart t (ht.trans hδ))
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ S.carrier ∨
    1 / 2 ≤ t ∧ (x, 1 - (2 * t - 1)) ∈ S.carrier) ↔ x ∈ (IsotopyPath.comp _ _ t).carrier
  simp only [hf, IsotopyPath.comp, IsotopyPath.back]
  rcases lt_trichotomy t (1 / 2) with ht | ht | ht
  · rw [if_pos ht.le]
    simp only [ht.le, not_le.2 ht, true_and, false_and, or_false]
  · subst ht
    norm_num
  · rw [if_neg (not_le.2 ht)]
    simp only [ht.le, not_le.2 ht, true_and, false_and, false_or]

/-- A track followed by itself seen backwards is the product up to isotopy: tracks are
invertible. -/
theorem isotopicB_stack_reverse {m m' : ℕ} {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : LinkCobordism A B} (h : S.IsTrack) :
    (LinkCobordism.cylinder A).IsotopicB (S.stack S.reverse) := by
  obtain ⟨A', f, ⟨e, he⟩, hf⟩ := h
  obtain ⟨ε, hε, h0⟩ := f.start'
  obtain ⟨ε', hε', h1⟩ := f.finish'
  have hp : IsIsotopyPath A (f.toFun 1) f.toFun :=
    ⟨fun i => Link.contMDiff_prod_iff_contDiff.1 (f.contMDiff' i), min ε ε', lt_min hε hε',
      fun t ht => h0 t (ht.trans_le (min_le_left _ _)),
      fun t ht => h1 t (by linarith [min_le_right ε ε'])⟩
  exact isotopicB_stack_reverse_of_levels hp hf

/-- The track of the exchange of two circles is a track that is no product. -/
theorem exists_isTrack_not_cylinder :
    ∃ S : LinkCobordism (Link.Isotopy.Sanity.twoCircles 0) (Link.Isotopy.Sanity.twoCircles 0),
      S.IsTrack ∧ S.carrier ≠
        (LinkCobordism.cylinder (Link.Isotopy.Sanity.twoCircles 0)).carrier := by
  obtain ⟨S, hS, hS'⟩ := exists_isTrack Link.Isotopy.Sanity.exchange
  refine ⟨S, hS', fun e => IsotopyTrack.Sanity.not_isTrackOf_refl_of_exchange hS ?_⟩
  exact IsotopyTrack.Sanity.isTrackOf_iff.2 fun t x => (Set.ext_iff.1 e (x, t)).trans Iff.rfl

/-- The stack of two tracks is the track of the composite, also when the cobordisms number the
components of their ends in another way than the isotopies. -/
theorem stack_isTrackOf_trans_numbered {n n₀ n₁ n₂ : ℕ}
    {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀} {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {S : LinkCobordism A B}
    {S' : LinkCobordism B C} {f : Link.Isotopy L L'} {g : Link.Isotopy L' L''}
    (hS : S.IsTrackOf f) (hS' : S'.IsTrackOf g) : (S.stack S').IsTrackOf (f.trans g) := by
  refine ⟨hS.1, fun t x => ?_⟩
  have hfol : (f.follow g (2 * t - 1)).carrier = (g.toFun (2 * t - 1)).carrier := by
    rw [Link.Isotopy.follow, Link.carrier_reparam, Link.carrier_reindex]
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ S.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ S'.carrier) ↔
    x ∈ (if t ≤ 1 / 2 then f.toFun (2 * t) else f.follow g (2 * t - 1)).carrier
  rw [hS.2, hS'.2]
  rcases lt_trichotomy t (1 / 2) with ht | ht | ht
  · rw [if_pos ht.le]; simp only [ht.le, not_le.2 ht, true_and, false_and, or_false]
  · obtain ⟨ε, hε, hg⟩ := g.start'
    have h2 : g.toFun (2 * t - 1) = L' := hg _ (by rw [ht]; linarith)
    have h1 : (f.toFun (2 * t)).carrier = L'.carrier := by
      rw [ht, show (2 : ℝ) * (1 / 2) = 1 by norm_num, IsotopyTrack.Sanity.carrier_toFun_one]
    rw [if_pos ht.le, h1]; simp only [ht.le, ht.ge, true_and, h2, or_self]
  · rw [if_neg (not_le.2 ht), hfol]; simp only [ht.le, not_le.2 ht, true_and, false_and, false_or]

/-- One movie after another presents one isotopy after the other in the 3-sphere: presentation
respects composition of isotopies, as a functor has to. -/
theorem isSpherePresentedBy_comp {n : ℕ}
    {L L' L'' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {D : SphereDiagramChoice L} {D' : SphereDiagramChoice L'} {D'' : SphereDiagramChoice L''}
    {f : Link.Isotopy L L'} {f' : Link.Isotopy L' L''} {m : Movie D.diagram D'.diagram}
    {m' : Movie D'.diagram D''.diagram} (h : IsSpherePresentedBy D D' f m)
    (h' : IsSpherePresentedBy D' D'' f' m') :
    IsSpherePresentedBy D D'' (f.trans f')
      (@Quiver.Path.comp _ BarNatan.movieQuiver _ _ _ m m') := by
  obtain ⟨J, T, g, hp, hT, hg, e⟩ := h
  obtain ⟨J', T', g', hp', hT', hg', e'⟩ := h'
  obtain ⟨I, hpI, hI⟩ := exists_comp_of_hasPlaneFrames D'.showsFrame hp hT hp' hT'
  refine ⟨I, T.stack T', g.trans g', hpI, hI, stack_isTrackOf_trans_numbered hg hg', ?_⟩
  rw [IsotopyTrack.Sanity.toSphere_trans]
  refine Link.Isotopy.Sanity.isIsotopic_trans
    (Link.Isotopy.Sanity.isIsotopic_symm
      (Link.Isotopy.Sanity.trans_assoc_isIsotopic D.isotopy g.toSphere g'.toSphere)) ?_
  refine Link.Isotopy.Sanity.isIsotopic_trans (isIsotopic_trans_congr_left_sphere e g'.toSphere) ?_
  refine Link.Isotopy.Sanity.isIsotopic_trans
    (Link.Isotopy.Sanity.trans_assoc_isIsotopic f D'.isotopy g'.toSphere) ?_
  refine Link.Isotopy.Sanity.isIsotopic_trans
    (Link.Isotopy.Sanity.isIsotopic_trans_congr_right f e') ?_
  exact Link.Isotopy.Sanity.isIsotopic_symm
    (Link.Isotopy.Sanity.trans_assoc_isIsotopic f f' D''.isotopy)

/-- The movie of an isotopy that is in general position throughout, in the usual sense: the track
of the isotopy is itself cut at the frames into planar isotopies and Reidemeister moves, or into
any other pieces.  It presents the isotopy, in space and hence in the 3-sphere. -/
theorem isSpherePresentedBy_of_isCutExactly {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {D : SphereDiagramChoice L} {D' : SphereDiagramChoice L'} {f : Link.Isotopy L L'}
    (g : Link.Isotopy (D.frame.link.sublink D.components.toEmbedding)
      (D'.frame.link.sublink D'.components.toEmbedding))
    (hf : (D.isotopy.trans g.toSphere).IsIsotopic (f.trans D'.isotopy))
    {S : LinkCobordism D.frame.link D'.frame.link} (hS : S.IsTrackOf g)
    {m : Movie D.diagram D'.diagram}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)}
    (hp : m.HasPlaneFrames J) (hm : m.toKnot.IsCutExactly D.frame J D'.frame S) :
    IsSpherePresentedBy D D' f m :=
  ⟨J, S, g, hp, by unfold Knot.Movie.Represents; exact ⟨S, LinkCobordism.IsotopicB.refl S, hm⟩,
    hS, hf⟩

/-- A link in general position, its components numbered in any way, chosen at rest. -/
abbrev restChoice {n : ℕ} {X : OrientedTangleDiagram []} (F : Frame X.toCode)
    (hX : X.IsPlaneRecord F) (e : Fin n ≃ Fin F.n) : DiagramChoice (F.link.sublink e.toEmbedding) :=
  ⟨X, F, hX, e, Link.Isotopy.refl _⟩

/-- The same in the 3-sphere. -/
abbrev sphereRestChoice {n : ℕ} {X : OrientedTangleDiagram []} (F : Frame X.toCode)
    (hX : X.IsPlaneRecord F) (e : Fin n ≃ Fin F.n) :
    SphereDiagramChoice (F.link.sublink e.toEmbedding).associatedSphereLink :=
  ⟨X, F, hX, e, Link.Isotopy.refl _⟩

/-- The maps of isotopies are those of their tracks: every movie that presents, as a cobordism,
the track of an isotopy in space presents that isotopy in the 3-sphere, whatever steps it has. -/
theorem isSpherePresentedBy_of_isPresentedBy_track {n : ℕ} {X Y : OrientedTangleDiagram []}
    (F : Frame X.toCode) (hX : X.IsPlaneRecord F) (e : Fin n ≃ Fin F.n) (G : Frame Y.toCode)
    (hY : Y.IsPlaneRecord G) (e' : Fin n ≃ Fin G.n)
    (f : Link.Isotopy (F.link.sublink e.toEmbedding) (G.link.sublink e'.toEmbedding))
    {T : LinkCobordism (F.link.sublink e.toEmbedding) (G.link.sublink e'.toEmbedding)}
    (hT : T.IsTrackOf f) {m : Movie X Y}
    (h : IsPresentedBy (restChoice F hX e) (restChoice G hY e') T m) :
    IsSpherePresentedBy (sphereRestChoice F hX e) (sphereRestChoice G hY e') f.toSphere m := by
  obtain ⟨J, S', hp, hm, hiso⟩ := h
  set d := (restChoice F hX e).track
  set d' := (restChoice G hY e').track
  have hd : d.IsTrackOf (Link.Isotopy.refl _) := (isTrackOf_track _).1
  have hd' : d'.IsTrackOf (Link.Isotopy.refl _) := (isTrackOf_track _).1
  have hrev : d.reverse.IsTrackOf (Link.Isotopy.refl (F.link.sublink e.toEmbedding)) :=
    ⟨⟨e, fun _ _ => rfl⟩, fun t x => hd.2 (1 - t) x⟩
  have hrr : d.reverse.reverse.IsotopicB d := by
    refine IsotopyTrack.Sanity.isotopic_of_isTrackOf ⟨hd.1, fun t x => ?_⟩ hd
    exact hrev.2 (1 - t) x
  have hcar : (F.link.sublink e.toEmbedding).carrier = F.link.carrier := by
    ext x
    simp only [Link.mem_carrier]
    exact ⟨fun ⟨i, s, hs⟩ => ⟨e i, s, hs⟩,
      fun ⟨j, s, hs⟩ => ⟨e.symm j, s, by
        show F.link (e (e.symm j)) s = x
        rw [Equiv.apply_symm_apply]; exact hs⟩⟩
  have hcyl : (LinkCobordism.cylinder F.link).IsotopicB (d.reverse.stack d) :=
    (isotopicB_stack_reverse ⟨F.link, Link.Isotopy.refl _, ⟨Equiv.refl _, fun _ _ => rfl⟩,
      fun t x => (hrev.2 t x).trans (Set.ext_iff.1 hcar x)⟩).trans (hrr.stack_right d.reverse)
  refine ⟨J, d.reverse.stack (T.stack d'),
    (Link.Isotopy.refl _).trans (f.trans (Link.Isotopy.refl _)), hp,
    hm.of_isotopic (((hiso.symm.stack_right d.reverse).trans
      ((LinkCobordism.isotopic_stack_assoc d.reverse d S').symm.trans
        ((hcyl.symm.stack_left S').trans (LinkCobordism.isotopic_cylinder_stack S').symm)))),
    stack_isTrackOf_trans_numbered hrev (stack_isTrackOf_trans_numbered hT hd'), ?_⟩
  refine Link.Isotopy.Sanity.isIsotopic_trans
    (Link.Isotopy.Sanity.refl_trans_isIsotopic _) ?_
  refine IsotopyTrack.Sanity.toSphere_trans f (Link.Isotopy.refl _) ▸ ?_
  refine Link.Isotopy.Sanity.isIsotopic_trans (IsotopyTrack.Sanity.toSphere_isIsotopic
    (Link.Isotopy.Sanity.refl_trans_isIsotopic _)) ?_
  rw [IsotopyTrack.Sanity.toSphere_trans, IsotopyTrack.Sanity.toSphere_refl]
  exact Link.Isotopy.Sanity.isIsotopic_self _

/-- A track ends at a link with as many components as the one at which it starts. -/
theorem eq_of_isTrack {m m' : ℕ} {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : LinkCobordism A B} (h : S.IsTrack) :
    m = m' := by
  obtain ⟨A', f, -, hf⟩ := h
  obtain ⟨ε, hε, htop⟩ := S.top'
  exact (f.toFun 2).eq_of_carrier_eq B
    (Set.ext fun x => (hf 2 x).symm.trans ((htop 2 (by linarith)).1 x))

/-! ### A round circle and a trefoil -/

/-- In the record of a frame on the round circle of the plane, run counterclockwise, the left of
the circle is not the outer region. -/
theorem left_ne_base_of_round {X : OrientedTangleDiagram []} (F : Frame X.toCode)
    (hround : ∀ i t, F.diagram i t = Diagram.roundCurve t) (l : Fin X.arcs.loops) :
    (X.ofFrame F).left l ≠ (X.ofFrame F).base none := by
  have hcurve : ∀ i, F.complexDrawing.curve i =
      fun t => Diagram.planeToComplex (Diagram.roundCurve t) := fun i =>
    funext fun t => by rw [Frame.complexDrawing_curve, hround]
  have hset : F.partData.loopSet l = Metric.sphere (0 : ℂ) 1 := by
    show Set.range (F.complexDrawing.curve (F.partData.free l)) = _
    rw [hcurve]
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨t, rfl⟩
      show ‖Diagram.planeToComplex (Diagram.roundCurve t)‖ = 1
      rw [show Diagram.planeToComplex (Diagram.roundCurve t) =
        Complex.exp (t * Complex.I) from ?_, Complex.norm_exp_ofReal_mul_I]
      apply Complex.ext <;>
        simp [Diagram.planeToComplex_re, Diagram.planeToComplex_im, Diagram.roundCurve,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · intro hz
      obtain ⟨t, rfl⟩ := (Complex.norm_eq_one_iff z).1 hz
      refine ⟨t, ?_⟩
      apply Complex.ext <;>
        simp [Diagram.planeToComplex_re, Diagram.planeToComplex_im, Diagram.roundCurve,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hvel : F.complexDrawing.velocity (F.partData.free l) 0 = Complex.I := by
    refine (F.complexDrawing.hasDerivAt _ 0).unique ?_
    rw [hcurve]
    have h : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    apply Complex.ext <;>
      simp [Diagram.planeToComplex_re, Diagram.planeToComplex_im, Diagram.roundCurve,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hin : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), F.complexDrawing.curve (F.partData.free l) 0 +
      ε * (F.complexDrawing.velocity (F.partData.free l) 0 * Complex.I) ∈
        Jordan.inside (F.partData.loopSet l) := by
    rw [hset, Jordan.inside_sphere one_pos, hcurve, hvel]
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    have e : Diagram.planeToComplex (Diagram.roundCurve 0) +
        (ε : ℂ) * (Complex.I * Complex.I) = ((1 - ε : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp [Diagram.planeToComplex_re, Diagram.planeToComplex_im, Diagram.roundCurve]
      ring
    rw [e, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hε.1, hε.2]
  intro e
  have e : X.frameRegion F (F.partData.innerValue_mem l) =
      X.frameRegion F (Set.mem_insert _ _) := by
    refine Eq.trans ?_ e
    exact (if_pos hin).symm
  have := congrArg Subtype.val ((X.frameRegionEquiv F).injective e)
  have h1 := congrFun this (Sum.inr l)
  simp [Diagram.RawPD.ComplexDrawing.PartData.innerValue, PlaneMap.nestedValue] at h1

/-- A chosen diagram that is one circle, drawn on the round circle run counterclockwise, has the
inside on the left: the convention of the outer region and of the left side is pinned. -/
theorem ccw_of_round {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (D : DiagramChoice L)
    (b : Bool) (h : D.diagram = circle b)
    (hround : ∀ i t, D.frame.diagram i t = Diagram.roundCurve t) : b = true := by
  suffices key : ∀ (X : OrientedTangleDiagram []) (G : Frame X.toCode),
      X.IsRelabelling (X.ofFrame G) (Equiv.refl _) (fun _ => 0) (Equiv.refl _) → X = circle b →
      (∀ i t, G.diagram i t = Diagram.roundCurve t) → b = true from
    key D.diagram D.frame ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 D.showsFrame) h
      hround
  intro X G hG hX hr
  subst hX
  obtain ⟨-, -, -, eR, -, hb, -, hl⟩ := hG
  have hne := left_ne_base_of_round G hr (0 : Fin 1)
  rw [show ((circle b).ofFrame G).left (0 : Fin 1) = eR ((circle b).left (0 : Fin 1)) from
    hl (0 : Fin 1), hb] at hne
  cases b
  · exact absurd (congrArg eR (((circles_left 1 fun _ => false).2 (0 : Fin 1)).2 rfl)) hne
  · rfl

/-- In the 3-sphere too the circle run counterclockwise has the inside on the left. -/
theorem sphere_ccw_of_round {n : ℕ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (D : SphereDiagramChoice L)
    (b : Bool) (h : D.diagram = circle b)
    (hround : ∀ i t, D.frame.diagram i t = Diagram.roundCurve t) : b = true :=
  ccw_of_round ⟨D.diagram, D.frame, D.showsFrame, Equiv.refl _, Link.Isotopy.refl _⟩ b h hround

/-- The frames show the records: a circle in the middle of a movie that is drawn on the round
circle run counterclockwise has the inside on the left. -/
theorem eq_true_of_hasPlaneFrames_round (b : Bool) (G : Frame (circle b).toCode)
    (hround : ∀ i t, G.diagram i t = Diagram.roundCurve t)
    (h : BarNatan.Movie.HasPlaneFrames (@Quiver.Path.comp _ BarNatan.movieQuiver _ _ _
      (idle (circle b)) (idle (circle b))) [⟨_, G⟩]) : b = true := by
  obtain ⟨K, hK, hG, hp⟩ := h
  obtain ⟨q, rfl⟩ : ∃ q, K = [q] :=
    List.length_eq_one_iff.1 (by simpa using congrArg List.length hG)
  obtain ⟨Z, G'⟩ := q
  obtain rfl : Z = circle b := by simpa [idle] using hK
  obtain rfl : G' = G := eq_of_heq (Sigma.mk.inj_iff.1 (List.singleton_inj.1 hG)).2
  exact ccw_of_round ⟨circle b, G', hp _ (List.mem_singleton_self _), Equiv.refl _,
    Link.Isotopy.refl _⟩ b rfl hround

/-- At the ends of a movie, in a chosen diagram, and between them alike a round circle drawn
counterclockwise has the inside on the left. -/
theorem counterclockwise_of_round :
    (∀ (b : Bool) (G : Frame (circle b).toCode),
      (∀ i t, G.diagram i t = Diagram.roundCurve t) →
      BarNatan.Movie.HasPlaneFrames (@Quiver.Path.comp _ BarNatan.movieQuiver _ _ _
        (idle (circle b)) (idle (circle b))) [⟨_, G⟩] → b = true) ∧
      ∀ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : DiagramChoice L) (b : Bool),
        D.diagram = circle b → (∀ i t, D.frame.diagram i t = Diagram.roundCurve t) → b = true :=
  ⟨eq_true_of_hasPlaneFrames_round, fun _ _ D b h hr => ccw_of_round D b h hr⟩

/-- A record of one circle with the inside on the left is what the round circle shows. -/
theorem isRelabelling_round (X : OrientedTangleDiagram []) (F : Frame X.toCode)
    (hround : ∀ i t, F.diagram i t = Diagram.roundCurve t) (hn : X.numCrossings = 0)
    (hl : X.arcs.loops = 1) (hr : X.regions = 2)
    (hside : ∀ l, X.sides l = s(X.base none, X.left l)) (hne : ∀ l, X.left l ≠ X.base none) :
    X.IsRelabelling (X.ofFrame F) (Equiv.refl _) (fun _ => 0) (Equiv.refl _) := by
  let Y := X.ofFrame F
  let l₀ : Fin X.arcs.loops := ⟨0, by omega⟩
  have hl₀ : ∀ l, l = l₀ := fun l => Fin.ext (by omega)
  have hY : Y.regions = X.regions := by
    have h := Y.isRegions.2.2.2.2
    have h' := X.isRegions.2.2.2.2
    change X.arcs.numFaces + X.arcs.loops + 1 = X.arcs.numPieces + Y.regions at h
    omega
  have hYne : Y.left l₀ ≠ Y.base none := left_ne_base_of_round F hround l₀
  let g : Fin X.regions → Fin Y.regions :=
    fun a => if a = X.base none then Y.base none else Y.left l₀
  have htwo : ∀ a, a = X.base none ∨ a = X.left l₀ := fun a => by
    have := hne l₀
    omega
  have hgb : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a a' h => ?_, by simp [hY]⟩
    rcases htwo a with rfl | rfl <;> rcases htwo a' with rfl | rfl <;>
      simp [g, hne, hYne, hYne.symm] at h ⊢
  have hgl : g (X.left l₀) = Y.left l₀ := if_neg (hne l₀)
  have hgb0 : g (X.base none) = Y.base none := if_pos rfl
  refine ⟨fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast hn y.1).elim0),
    fun c => (Fin.cast hn c).elim0,
    fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast hn y.1).elim0),
    Equiv.ofBijective g hgb,
    fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast hn y.1).elim0),
    hgb0.symm, fun l => ?_, fun l => ?_⟩
  · obtain rfl := hl₀ l
    show Y.sides l₀ = (X.sides l₀).map g
    rw [hside, Sym2.map_mk, hgb0, hgl]
    obtain ⟨r, hr⟩ := Y.left_mem l₀
    have hY2 : r = Y.base none ∨ r = Y.left l₀ := by
      have := hYne
      omega
    rcases hY2 with rfl | rfl
    · rw [hr, Sym2.eq_swap]
    · exfalso
      have e : F.partData.innerValue l₀ = F.partData.outerValue l₀ := by
        rcases Sym2.eq_iff.1 hr with ⟨a, b⟩ | ⟨a, b⟩ <;>
          exact congrArg Subtype.val ((X.frameRegionEquiv F).injective (a.trans b.symm))
      have h1 := congrFun e (Sum.inr l₀)
      simp [Diagram.RawPD.ComplexDrawing.PartData.innerValue,
        Diagram.RawPD.ComplexDrawing.PartData.outerValue, PlaneMap.nestedValue] at h1
  · obtain rfl := hl₀ l
    exact hgl.symm

/-- The round circle has the counterclockwise circle as a chosen diagram. -/
theorem exists_choice_round : ∃ (F : Frame (circle true).toCode) (D : DiagramChoice F.link),
    D.diagram = circle true ∧ ∀ i t, D.frame.diagram i t = Diagram.roundCurve t := by
  have hm : (circle true).toCode.1.IsMarking (circle true).toCode.2 Diagram.Example.roundPlane
      (fun d => d.1.elim0) (fun d => d.1.elim0) := by
    refine ⟨fun d => d.1.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
      fun d => d.1.elim0, ?_⟩
    · rw [Diagram.Example.roundPlane_crossings]
      exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
    · show (circle true).toCode.1.loops = Nat.card {i : Fin 1 //
        ∀ t, Diagram.Example.roundPlane i t ∉ Diagram.Example.roundPlane.crossings}
      rw [Diagram.Example.roundPlane_crossings]
      simp
      rfl
  let F : Frame (circle true).toCode := ⟨1, Knot.unknot, Diagram.Example.roundPlane,
    Diagram.Example.roundPlane_isProjectionOf_unknot, fun d => d.1.elim0, fun d => d.1.elim0, hm,
    (finCongr hm.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  have hshow := isRelabelling_round (circle true) F (fun _ _ => rfl) rfl rfl rfl (by decide +kernel)
    (by decide +kernel)
  exact ⟨F, ⟨circle true, F, (OrientedTangleDiagram.isPlaneRecord_iff _ _).2 hshow, Equiv.refl _,
    Link.Isotopy.refl _⟩, rfl, fun _ _ => rfl⟩

/-- The 3-sphere less a point is the space: a chosen diagram of a link in space is one of this link
in the 3-sphere, with the same frame. -/
theorem exists_sphereChoice_of_choice {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (D : DiagramChoice L) : ∃ D' : SphereDiagramChoice L.associatedSphereLink,
      (⟨D'.diagram, D'.frame⟩ : Σ X : OrientedTangleDiagram [], Frame X.toCode) =
        ⟨D.diagram, D.frame⟩ :=
  ⟨⟨D.diagram, D.frame, D.showsFrame, D.components, D.isotopy.toSphere⟩, rfl⟩

/-- In the 3-sphere too the round circle has the counterclockwise circle as a chosen diagram. -/
theorem exists_sphereChoice_round : ∃ (F : Frame (circle true).toCode)
    (D : SphereDiagramChoice F.link.associatedSphereLink),
    D.diagram = circle true ∧ ∀ i t, D.frame.diagram i t = Diagram.roundCurve t := by
  obtain ⟨F, D, hD, hr⟩ := exists_choice_round
  exact ⟨F, ⟨D.diagram, D.frame, D.showsFrame, D.components, D.isotopy.toSphere⟩, hD, hr⟩

/-- The left-handed trefoil, a knot with three crossings in the plane, has a chosen diagram, in
space and in the 3-sphere. -/
theorem exists_choice_trefoil :
    ∃ (D : DiagramChoice Knot.leftTrefoil)
      (D' : SphereDiagramChoice Knot.leftTrefoil.associatedSphereLink),
      D.diagram.numCrossings = 3 ∧ D'.diagram = D.diagram := by
  obtain ⟨⟨F, hn, hL, -⟩, -⟩ := Knot.exists_frame_trefoil
  obtain ⟨T, hT⟩ := OrientedTangleDiagram.exists_toCode_eq (Diagram.Example.trefoilCode true)
    (Diagram.Example.trefoilCodeOrientation true)
  obtain ⟨n, L, D₀, hD, comp, par, hm, loop⟩ := F
  subst hn
  obtain rfl : L = Knot.leftTrefoil := eq_of_heq hL
  have hT' : T.toCode = ⟨Diagram.Example.trefoilCode true,
      Diagram.Example.trefoilCodeOrientation true⟩ := hT.trans (congrArg (Sigma.mk _) (by
      rcases Diagram.Example.trefoilCodeOrientation true with ⟨out, h₁, h₂, dir⟩
      congr 1
      exact funext fun i => i.elim0))
  have key : ∀ {Z : Σ P : Diagram.PD, P.Orientation} (G : Frame Z), T.toCode = Z →
      ∀ h : G.n = 1, HEq G.link Knot.leftTrefoil → ∃ G' : Frame T.toCode, G'.n = 1 ∧
        HEq G'.link Knot.leftTrefoil := by
    rintro Z G rfl h hh
    exact ⟨G, h, hh⟩
  obtain ⟨G, hn, hG⟩ := key ⟨1, Knot.leftTrefoil, D₀, hD, comp, par, hm, loop⟩ hT' rfl HEq.rfl
  have hc : T.numCrossings = 3 := congrArg (fun Z => Z.1.numCrossings) hT'
  obtain ⟨n, L, D₁, hD, comp, par, hm, loop⟩ := G
  subst hn
  obtain rfl : L = Knot.leftTrefoil := eq_of_heq hG
  let F : Frame T.toCode := ⟨1, Knot.leftTrefoil, D₁, hD, comp, par, hm, loop⟩
  exact ⟨ofFrame F, ofSphereFrame F, hc, rfl⟩

/-- The curl closed up on the outside of the closed curve, a record of one crossing. -/
abbrev closedCurl (b : Bool) : OrientedTangleDiagram [] := (loopOtherKink b true).frame

/-- The closed curl has one crossing and no free loop. -/
theorem closedCurl_counts (b : Bool) :
    (closedCurl b).toCode.1.numCrossings = 1 ∧ (closedCurl b).toCode.1.loops = 0 := by
  cases b <;> decide +kernel

/-- The closed strand, one circle with the inside on the left. -/
abbrev closedStrand : OrientedTangleDiagram [] := (loopOtherStrand true).frame

/-- The closed strand is one free loop between two regions. -/
theorem closedCircle_counts :
    closedStrand.numCrossings = 0 ∧ closedStrand.arcs.loops = 1 ∧ closedStrand.regions = 2 := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
/-- The three regions of the closed curl lie at its darts, and only the outer one lies at two of
them: at the two ends of one passage. -/
theorem closedCurl_regions (b : Bool) :
    (closedCurl b).regions = 3 ∧
    (∀ r, ∃ x, (closedCurl b).region x = r) ∧
    (∀ x y, (closedCurl b).region x = (closedCurl b).region y → x = y ∨
      y = ArcDiagram.rotPerm _ _ _ ((closedCurl b).arcs.pair x)) ∧
    ∀ (c : Fin (closedCurl b).numCrossings) (p : Fin 4),
      (closedCurl b).region (Sum.inr ⟨c, p⟩) = (closedCurl b).region (Sum.inr ⟨c, p + 2⟩) →
      (closedCurl b).region (Sum.inr ⟨c, p⟩) = (closedCurl b).base none := by
  cases b <;> decide +kernel

open Filter Topology in
/-- The circle with a kink at its top shows the closed curl: the curl lies outside, and so the
outer region is the one that meets the crossing twice. -/
theorem isPlaneRecord_closedCurl (b : Bool) (G : Frame (closedCurl b).toCode) (hn : G.n = 1)
    (hd : HEq G.diagram (Diagram.Witness.kinkDiagram true false true true)) :
    (closedCurl b).IsPlaneRecord G := by
  obtain ⟨n, L, D, hD, comp, par, hm, loop⟩ := G
  obtain rfl : n = 1 := hn
  obtain rfl := eq_of_heq hd
  let X := closedCurl b
  let G : Frame X.toCode := ⟨1, L, _, hD, comp, par, hm, loop⟩
  let Y := X.ofFrame G
  obtain ⟨hr, hsurj, hinj, hpass⟩ := closedCurl_regions b
  let c : Fin X.numCrossings := Fin.cast (closedCurl_counts b).1.symm 0
  have hl : X.arcs.loops = 0 := (closedCurl_counts b).2
  choose sec hsec using hsurj
  let g : Fin X.regions → Fin Y.regions := fun r => Y.region (sec r)
  have hg : ∀ x, g (X.region x) = Y.region x := fun x => by
    rcases hinj _ x (hsec (X.region x)) with h | h
    · exact congrArg Y.region h
    · exact ((congrArg Y.region h).trans (Y.isRegions.2.1 _)).symm
  have hgs : Function.Surjective g := fun r => by
    by_contra h
    push Not at h
    have h' : ∀ x, Y.region x ≠ r := fun x e => h _ ((hg x).trans e)
    simpa [h'] using Y.isRegions.2.2.2.1 (fun r' => decide (r' = r)) (fun x => by simp [h'])
      (fun l => (Fin.cast hl l).elim0) r (Y.region (Sum.inr ⟨c, 0⟩))
  have hY : Y.regions = X.regions := by
    have h := Y.isRegions.2.2.2.2
    have h' := X.isRegions.2.2.2.2
    change X.arcs.numFaces + X.arcs.loops + 1 = X.arcs.numPieces + Y.regions at h
    omega
  have hgb : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨hgs, by simp [hY]⟩
  obtain ⟨C, hCinj, hC, -, hub, hside, -⟩ := OrientedTangleDiagram.isPlaneRecord_ofFrame X G
  have hout : ∀ (p : Fin 4), (∃ k : ℤ, par (c, p) = 5 * Real.pi / 6 + k * (2 * Real.pi)) →
      Y.region (Sum.inr ⟨c, p⟩) = Y.base none := by
    rintro p ⟨k, hk⟩
    let s : ℝ := if X.toCode.2.out (c, p) = true then 1 else -1
    have hs : s = 1 ∨ s = -1 := by unfold s; split_ifs <;> simp
    obtain ⟨θ, h1, h2⟩ := ((hside c p).and
      (Diagram.Witness.eventually_right_unbounded (r₁ := true) (r₂ := true)
        (comp (c, p)) hs k)).exists
    obtain ⟨ε, e1, hqO, hfar⟩ := (h1.and h2).exists
    rw [← hk] at hqO hfar
    obtain ⟨x, hx, hx2⟩ : ∃ x ∈ C (Y.base none), 2 < ‖x‖ := by
      by_contra! h
      exact hub (isBounded_iff_forall_norm_le.2 ⟨2, h⟩)
    refine hCinj ?_
    obtain ⟨q, -, hq⟩ := hC (Y.region (Sum.inr ⟨c, p⟩))
    obtain ⟨q', -, hq'⟩ := hC (Y.base none)
    rw [hq] at e1
    rw [hq'] at hx
    rw [hq, hq', connectedComponentIn_eq e1, connectedComponentIn_eq hx]
    exact connectedComponentIn_eq (hfar x hx2)
  obtain ⟨p, hp⟩ : ∃ p : Fin 4, ∃ k : ℤ, par (c, p) = 5 * Real.pi / 6 + k * (2 * Real.pi) := by
    have h0 : Diagram.Witness.kinkDiagram true false true true (comp (c, 0)) (par (c, 0)) =
        !₂[0, 1 / 2] := by
      have h := hm.2.2.2.2.1.mapsTo (Set.mem_univ c)
      rwa [Diagram.Witness.crossings_kinkDiagram_true_false] at h
    obtain ⟨he, hne⟩ := hm.2.1 c
    obtain ⟨k, hk | hk⟩ := Diagram.Witness.exists_int_param_of_kinkDiagram_eq h0
    · obtain ⟨k', hk' | hk'⟩ :=
        Diagram.Witness.exists_int_param_of_kinkDiagram_eq (he.symm.trans h0)
      · exact absurd ⟨Subsingleton.elim _ _, k - k', by rw [hk, hk']; push_cast; ring⟩ hne
      · exact ⟨1, k', hk'⟩
    · exact ⟨0, k, hk⟩
  have hb : g (X.base none) = Y.base none := by
    have h1 := hout p hp
    have h2 := hout (p + 2) (hp.imp fun k hk => ((hm.1 (c, p)).2).trans hk)
    rw [← hpass c p (hgb.injective ((hg _).trans (h1.trans (h2.symm.trans (hg _).symm))))]
    exact (hg _).trans h1
  refine (OrientedTangleDiagram.isPlaneRecord_iff X G).2
    ⟨fun x => (congrArg _ (TangleDiagram.relabel_refl_zero x)).trans
      (TangleDiagram.relabel_refl_zero _).symm, fun _ => (Bool.xor_false _).symm,
    fun x => congrArg _ (TangleDiagram.relabel_refl_zero x), Equiv.ofBijective g hgb,
    fun x => (congrArg _ (TangleDiagram.relabel_refl_zero x)).trans (hg x).symm, hb.symm,
    fun l => (Fin.cast hl l).elim0, fun l => (Fin.cast hl l).elim0⟩

/-- The arcs of a code with one crossing, from the end of the arc at the dart `0`. -/
def edgeOf (v i : ZMod 4) : ZMod 4 :=
  if i = 0 then v else if i = v then 0 else 6 - v - i

/-- A pairing of four ends is determined by the partner of the first. -/
theorem eq_edgeOf : ∀ f : ZMod 4 → ZMod 4, (∀ i, f (f i) = i) → (∀ i, f i ≠ i) →
    ∀ i, f i = edgeOf (f 0) i := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
/-- Every planar directed code of one crossing is a rotation of a closed curl. -/
theorem exists_closedCurl_rotation : ∀ (v : ZMod 4) (g : ZMod 4 → Bool) (ov : Bool), v ≠ 0 →
    IsPlanarPairing (fun d : Fin 1 × ZMod 4 => (d.1, edgeOf v d.2)) →
    (∀ i, g (edgeOf v i) = !g i) → (∀ i, g (i + 2) = !g i) →
    ∃ b : Bool, ∃ r : ZMod 4, ∀ (c : Fin (closedCurl b).toCode.1.numCrossings) (i : ZMod 4),
      (closedCurl b).toCode.1.edge (c, i + r) = (c, edgeOf v i + r) ∧
      (closedCurl b).toCode.1.isOver (c, i + r) = (decide (i = 1 ∨ i = 3) == ov) ∧
      (closedCurl b).toCode.2.out (c, i + r) = g i := by
  decide +kernel



/-- A plane diagram of one component and one crossing has the code of a closed curl. -/
theorem exists_frame_closedCurl {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {D : Diagram.PlaneDiagram 1} (hD : D.IsProjectionOf L) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : D.crossings = {q}) :
    ∃ b, ∃ G : Frame (closedCurl b).toCode,
      G.n = 1 ∧ HEq G.link L ∧ HEq G.diagram D := by
  obtain ⟨P, o, comp, par, hm⟩ := Diagram.PD.exists_presents D
  have hn : P.numCrossings = 1 := by
    have h := hm.2.2.2.2.1.injOn.ncard_image
    rw [hm.2.2.2.2.1.image_eq, hq, Set.ncard_singleton, Set.ncard_univ, Nat.card_fin] at h
    exact h.symm
  have hl : P.loops = 0 := by
    rw [hm.2.2.2.2.2.2, Nat.card_eq_zero]
    refine Or.inl ⟨fun i => ?_⟩
    obtain ⟨c, -, hc⟩ := hm.2.2.2.2.1.surjOn (hq ▸ Set.mem_singleton q)
    refine i.2 (par (c, 0)) ?_
    rw [Subsingleton.elim (i : Fin 1) (comp (c, 0))]
    exact hm.2.2.2.2.1.mapsTo (Set.mem_univ c)
  obtain ⟨n, edge, edge_edge, edge_ne, isOver, isOver_rot, loops⟩ := P
  subst hn
  have hfst : ∀ d, (edge d).1 = 0 := fun d => Fin.fin_one_eq_zero _
  let f : ZMod 4 → ZMod 4 := fun i => (edge (0, i)).2
  have he : ∀ d : Fin 1 × ZMod 4, edge d = (d.1, edgeOf (f 0) d.2) := by
    rintro ⟨c, i⟩
    obtain rfl := Fin.fin_one_eq_zero c
    refine Prod.ext (hfst _) ?_
    refine eq_edgeOf f (fun i => ?_) (fun i h => ?_) i
    · show (edge (0, (edge (0, i)).2)).2 = i
      rw [show ((0 : Fin 1), (edge (0, i)).2) = edge (0, i) from Prod.ext (hfst _).symm rfl,
        edge_edge]
    · exact edge_ne (0, i) (Prod.ext (hfst _) h)
  obtain ⟨b, r, hb⟩ := exists_closedCurl_rotation (f 0) (fun i => o.out (0, i)) (isOver (0, 1))
    (fun h => edge_ne (0, 0) (Prod.ext (hfst _) h))
    (by
      have h := (inferInstance : Fact (IsPlanarPairing edge)).out
      rwa [show edge = fun d => (d.1, edgeOf (f 0) d.2) from funext he] at h)
    (fun i => by
      have h : o.out (edge (0, i)) = !o.out (0, i) := o.out_edge (0, i)
      rwa [show edge (0, i) = (0, edgeOf (f 0) i) from he _] at h)
    (fun i => o.out_opp (0, i))
  let e : Fin 1 ≃ Fin (closedCurl b).toCode.1.numCrossings :=
    finCongr (closedCurl_counts b).1.symm
  have hv : Diagram.PD.IsIsoVia
      ⟨1, edge, edge_edge, edge_ne, isOver, isOver_rot, loops⟩ (closedCurl b).toCode.1 e
      (fun _ => r) := by
    refine ⟨hl.trans (closedCurl_counts b).2.symm, fun c i => ?_, fun c i => ?_⟩
    · show _ = (e (edge (c, i)).1, (edge (c, i)).2 + r)
      rw [he]
      exact (hb (e c) i).1
    · obtain rfl := Fin.fin_one_eq_zero c
      exact ((hb (e 0) i).2.1).trans
        (Diagram.PD.isOver_eq ⟨1, edge, edge_edge, edge_ne, isOver, isOver_rot, loops⟩ 0 i).symm
  have hout : (hv.mapOrientation o).out = (closedCurl b).toCode.2.out := funext fun d => by
    obtain ⟨⟨c, i⟩, rfl⟩ := hv.dartEquiv.surjective d
    refine (congrArg o.out (hv.dartEquiv.symm_apply_apply _)).trans ?_
    obtain rfl := Fin.fin_one_eq_zero c
    exact ((hb (e 0) i).2.2).symm
  have hm' : (closedCurl b).toCode.1.IsMarking (closedCurl b).toCode.2 D
      (fun d => comp (hv.dartEquiv.symm d)) (fun d => par (hv.dartEquiv.symm d)) := by
    have h := hv.isMarking hm
    simp only [Diagram.PD.IsMarking, hout] at h
    exact h
  exact ⟨b, ⟨1, L, D, hD, _, _, hm', (finCongr hm'.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩,
    rfl, HEq.rfl, HEq.rfl⟩

/-- The circle of the closed strand has the outer region on its right. -/
theorem closedStrand_sides :
    ∀ l, closedStrand.sides l = s(closedStrand.base none, closedStrand.left l) ∧
      closedStrand.left l ≠ closedStrand.base none := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
/-- The circle lies on the strand of every dart of the closed curl, and it is the only closed
curve of the closed strand. -/
theorem onStrand_closedCurl : (Fintype.card ((wires (loopOther true)).SubstLoop fun j =>
        (pieces (strand true) noPieces j).arcs) = 1 ∧
      MovieCodeSanity.OnEveryLoop (wires (loopOther true)) (pieces (strand true) noPieces)
        (Sum.inr ⟨0, (0 : Fin 2)⟩) ∧
      0 = (wires (loopOther true)).loops + ∑ i, (pieces (strand true) noPieces i).arcs.loops) ∧
    ∀ (b : Bool) (x : Fin (∑ j, (pieces (kink b true) noPieces j).numCrossings) × ZMod 4),
      ∃ z, MovieCodeSanity.OnCurve (wires (loopOther true)) (pieces (strand true) noPieces)
          (Sum.inl z)
          (Sum.inl (Sum.inr ⟨0, (0 : Fin 2)⟩)) ∧
        (wires (loopOther true)).OnStrand (pieces (kink b true) noPieces) true (Sum.inl z)
          (ArcDiagram.dartPoint (pieces (kink b true) noPieces) x) := by
  decide +kernel

/-- The first Reidemeister move that adds a curl to the circle. -/
abbrev curl (b : Bool) : BarNatan.MovieStep closedStrand (closedCurl b) :=
  actStep (loopOther true) (.r1Inv b true) noPieces (loopOtherStrand true) (loopOtherKink b true)

/-- The first Reidemeister move that removes it. -/
abbrev uncurl (b : Bool) : BarNatan.MovieStep (closedCurl b) closedStrand :=
  actStep (loopOther true) (.r1 b true) noPieces (loopOtherKink b true) (loopOtherStrand true)

/-- The circle is related to all four darts of the new crossing, and they to it. -/
theorem toKnot_curl (b : Bool) : (∀ j d, (curl b).toKnot.loopDart j d) ∧
    ∀ d j, (uncurl b).toKnot.dartLoop d j := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := onStrand_closedCurl
  have hn := closedCircle_counts.2.1
  exact ⟨fun j d => (MovieCodeSanity.loopOnStrand_iff (wires (loopOther true))
      (pieces (strand true) noPieces) (pieces (kink b true) noPieces) (loopOtherStrand true).seam
      true j d h1 _ h2 ((Nat.lt_one_iff.1 (lt_of_lt_of_eq j.isLt hn)).trans h3)).2 (h4 b d),
    fun d j => (MovieCodeSanity.loopOnStrand_iff (wires (loopOther true))
      (pieces (strand true) noPieces) (pieces (kink b true) noPieces) (loopOtherStrand true).seam
      true j d h1 _ h2 ((Nat.lt_one_iff.1 (lt_of_lt_of_eq j.isLt hn)).trans h3)).2 (h4 b d)⟩

/-- Example. A first Reidemeister move and its reverse present the product cobordism and the
isotopy at rest, between chosen diagrams of one circle. -/
theorem isPresentedBy_curl_uncurl :
    ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : DiagramChoice L)
      (D' : SphereDiagramChoice L.associatedSphereLink)
      (m : BarNatan.Movie D.diagram D.diagram) (m' : BarNatan.Movie D'.diagram D'.diagram),
      MovieCodeSanity.kinds m.toKnot = [.reidemeister, .reidemeister] ∧
      MovieCodeSanity.kinds m'.toKnot = [.reidemeister, .reidemeister] ∧
      IsPresentedBy D D (LinkCobordism.cylinder L) m ∧
      IsSpherePresentedBy D' D' (Link.Isotopy.refl L.associatedSphereLink) m' := by
  have e0 : kinkFamily 0 = kinkLink 0 := kinkFamily_of_le (by norm_num)
  have hp0 : (Diagram.Witness.kinkDiagram false false true true).IsProjectionOf (kinkFamily 0) := by
    rw [e0]
    exact isProjectionOf_kinkLink false kinkMix_zero
  have hp1 : (Diagram.Witness.kinkDiagram true false true true).IsProjectionOf (kinkFamily 1) := by
    rw [kinkFamily_of_ge (by norm_num)]
    exact isProjectionOf_kinkLink true kinkMix_one
  obtain ⟨b, G, hGn, hGl, hGd⟩ := exists_frame_closedCurl hp1
    (Diagram.Witness.crossings_kinkDiagram_true_false true true)
  obtain ⟨n₁, L₁, D₁, hD₁, c₁, p₁, m₁, l₁⟩ := G
  obtain rfl : n₁ = 1 := hGn
  obtain rfl : L₁ = kinkFamily 1 := eq_of_heq hGl
  obtain rfl : D₁ = Diagram.Witness.kinkDiagram true false true true := eq_of_heq hGd
  let G : Frame (closedCurl b).toCode := ⟨1, _, _, hD₁, c₁, p₁, m₁, l₁⟩
  obtain ⟨hn, hl, hreg⟩ := closedCircle_counts
  have hX : closedStrand.toCode.1.Presents closedStrand.toCode.2
      (Diagram.Witness.kinkDiagram false false true true) :=
    Diagram.PD.presents_of_numCrossings_eq_zero _ _ _ hn hl
      (Diagram.Witness.crossings_kinkDiagram_false_false true true)
  obtain ⟨c₀, p₀, m₀⟩ := hX
  let F : Frame closedStrand.toCode := ⟨1, kinkFamily 0, _, hp0, c₀, p₀, m₀,
    (finCongr m₀.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  have hshow := isRelabelling_round closedStrand F (fun i t => by
    show Diagram.Witness.kinkDiagram false false true true i t = _
    rw [Diagram.Witness.kinkDiagram_false_false_apply]
    rfl) hn hl hreg (fun l => (closedStrand_sides l).1) fun l => (closedStrand_sides l).2
  let D : DiagramChoice F.link := ⟨closedStrand, F,
    (OrientedTangleDiagram.isPlaneRecord_iff _ _).2 hshow, Equiv.refl _, Link.Isotopy.refl _⟩
  let D' : SphereDiagramChoice F.link.associatedSphereLink :=
    ⟨closedStrand, F, (OrientedTangleDiagram.isPlaneRecord_iff _ _).2 hshow, Equiv.refl _,
      Link.Isotopy.refl _⟩
  let σ := curl b
  let σ' := uncurl b
  obtain ⟨hld, hdl'⟩ := toKnot_curl b
  have h1 : σ.toKnot.IsRealizedBy F G kinkTrace := by
    show IsReidemeisterStep F G kinkTrace σ.toKnot
    refine ⟨kinkFamily, Equiv.refl _, Diagram.Witness.kinkDiagram true false true true,
      Diagram.Witness.kinkCentre, 197 / 100, 1 / 2,
      ⟨contDiff_kinkFamily, rfl, fun i θ => rfl, fun t _ x => Iff.rfl⟩, hp1,
      by norm_num, by norm_num, fun t _ => exists_isProjectionOf_kinkFamily_iff t, ?_,
      Or.inl ⟨0, -Diagram.Witness.kinkArc, Diagram.Witness.kinkArc, Real.pi / 6, 5 * Real.pi / 6,
        Or.inl (Diagram.PlaneDiagram.addsKink_kinkDiagram true true)⟩,
      fun d => (Fin.cast hn d.1).elim0,
      fun _ j' => (Fin.cast (closedCurl_counts b).2 j').elim0,
      fun j d' => iff_of_true (hld j d') (Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm),
      fun d => (Fin.cast hn d.1).elim0⟩
    intro t ht i θ
    have h := kinkLink_disc (smoothStep_nonneg (1 / 3) (2 / 3) t)
      (smoothStep_le_one (1 / 3) (2 / 3) t) i θ
    show (kinkFamily 0 i θ ∉ vertCylinder _ → kinkFamily t i θ = kinkFamily 0 i θ) ∧
      (kinkFamily 0 i θ ∈ vertCylinder _ → kinkFamily t i θ ∈ vertCylinder _)
    rw [e0]
    exact h
  have hrev : σ'.toKnot = σ.toKnot.reverse := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · funext x y
      exact (Fin.cast hn y.1).elim0
    · funext j
      exact (Fin.cast (closedCurl_counts b).2 j).elim0
    · funext j
      exact (Fin.cast (closedCurl_counts b).2 j).elim0
    · funext x j
      exact propext (iff_of_true (hdl' x j) (hld j x))
  have h2 : σ'.toKnot.IsRealizedBy G F kinkTrace.reverse := hrev ▸ h1.reverse
  have hcyl : (LinkCobordism.cylinder F.link).IsotopicB (kinkTrace.stack kinkTrace.reverse) := by
    refine isotopicB_stack_reverse_of_levels (B := kinkFamily 1)
      ⟨contDiff_kinkFamily, 1 / 3, by norm_num,
      fun t ht => ?_, fun t ht => ?_⟩ fun _ _ => Iff.rfl
    · show kinkFamily t = kinkFamily 0
      rw [e0, kinkFamily_of_le ht.le]
    · show kinkFamily t = kinkFamily 1
      rw [kinkFamily_of_ge (by linarith), kinkFamily_of_ge (by norm_num)]
  let m : BarNatan.Movie closedStrand closedStrand :=
    BarNatan.Movie.snoc (BarNatan.Movie.snoc (BarNatan.Movie.nil _) σ) σ'
  have hrep : m.toKnot.Represents F [⟨_, G⟩] F (LinkCobordism.cylinder F.link) :=
    ((Knot.Movie.represents_single_of_isShownBy h1.isShownBy).snoc Nat.one_pos
      h2.isShownBy).of_isotopic
      hcyl
  have htr : D.track.IsotopicB (LinkCobordism.cylinder F.link) :=
    ((isTrackOf_track D).2 _ ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩).symm
  have hframes : m.HasPlaneFrames [⟨_, G⟩] := by
    refine ⟨[⟨closedCurl b, G⟩], rfl, rfl, fun p hp => ?_⟩
    obtain rfl := List.mem_singleton.1 hp
    exact isPlaneRecord_closedCurl b G rfl HEq.rfl
  refine ⟨F.link, D, D', m, m, rfl, rfl,
    ⟨_, _, hframes, hrep, (htr.stack_left _).trans (htr.symm.stack_right _)⟩,
    ⟨_, _, Link.Isotopy.refl _, hframes, hrep,
      ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩, ?_⟩⟩
  rw [IsotopyTrack.Sanity.toSphere_refl]
  exact Link.Isotopy.Sanity.isIsotopic_self _

/-- Example. The birth of a circle presents the disc, from the empty link to the round circle. -/
theorem isPresentedBy_birth :
    ∃ (n n' : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n') (D : DiagramChoice L)
      (D' : DiagramChoice L') (S : LinkCobordism L L') (m : BarNatan.Movie D.diagram D'.diagram),
      n = 0 ∧ n' = 1 ∧ MovieCodeSanity.kinds m.toKnot = [.birth] ∧ IsPresentedBy D D' S m ∧
        (⟨_, _, m⟩ : Σ X Y, BarNatan.Movie X Y) =
          ⟨_, _, BarNatan.Movie.snoc (BarNatan.Movie.nil islandEmpty.frame) (birthStep true)⟩ := by
  let X : OrientedTangleDiagram [] := islandEmpty.frame
  let Y : OrientedTangleDiagram [] := (islandCircle true).frame
  have hc : X.numCrossings = 0 ∧ X.arcs.loops = 0 ∧ X.regions = 1 ∧ Y.numCrossings = 0 ∧
      Y.arcs.loops = 1 ∧ Y.regions = 2 := by decide +kernel
  have hs : ∀ l, Y.sides l = s(Y.base none, Y.left l) ∧ Y.left l ≠ Y.base none := by
    decide +kernel
  obtain ⟨hXn, hXl, hXr, hYn, hYl, hYr⟩ := hc
  obtain ⟨c₀, p₀, m₀⟩ := Diagram.PD.presents_of_numCrossings_eq_zero X.toCode.1 X.toCode.2
    (Diagram.PlaneExample.splitCircles 0) hXn hXl (Diagram.PlaneExample.crossings_splitCircles 0)
  obtain ⟨c₁, p₁, m₁⟩ := Diagram.PD.presents_of_numCrossings_eq_zero Y.toCode.1 Y.toCode.2
    Diagram.Example.roundPlane hYn hYl Diagram.Example.roundPlane_crossings
  let F : Frame X.toCode := ⟨0, unlink 0, _,
    Diagram.PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _, c₀, p₀, m₀,
    (finCongr m₀.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  let G : Frame Y.toCode := ⟨1, unknot, _, Diagram.Example.roundPlane_isProjectionOf_unknot,
    c₁, p₁, m₁, (finCongr m₁.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  have hX : X.IsRelabelling (X.ofFrame F) (Equiv.refl _) (fun _ => 0) (Equiv.refl _) := by
    have hreg : (X.ofFrame F).regions = X.regions := by
      have h := (X.ofFrame F).isRegions.2.2.2.2
      have h' := X.isRegions.2.2.2.2
      change X.arcs.numFaces + X.arcs.loops + 1 = X.arcs.numPieces + (X.ofFrame F).regions at h
      omega
    refine ⟨fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast hXn y.1).elim0),
      fun c => (Fin.cast hXn c).elim0,
      fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast hXn y.1).elim0), finCongr hreg.symm,
      fun x => x.elim (fun q => q.elim0) (fun y => (Fin.cast hXn y.1).elim0),
      Fin.ext (by omega), fun l => (Fin.cast hXl l).elim0, fun l => (Fin.cast hXl l).elim0⟩
  have hY := isRelabelling_round Y G (fun _ _ => rfl) hYn hYl hYr (fun l => (hs l).1)
    fun l => (hs l).2
  let D : DiagramChoice F.link :=
    ⟨X, F, (OrientedTangleDiagram.isPlaneRecord_iff _ _).2 hX, Equiv.refl _, Link.Isotopy.refl _⟩
  let D' : DiagramChoice G.link :=
    ⟨Y, G, (OrientedTangleDiagram.isPlaneRecord_iff _ _).2 hY, Equiv.refl _, Link.Isotopy.refl _⟩
  let σ := MovieSanity.birthStep true
  have hr : σ.toKnot.IsRealizedBy F G capCobordism := by
    show IsBirthStep F G capCobordism σ.toKnot
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin 3),
        ‖Diagram.vertProj x - 0‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x => by
      rw [sub_zero, EuclideanSpace.norm_sq_eq]
      simp [Diagram.vertProj, Fin.sum_univ_two]
    have hball : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 ≤ 2 →
        x ∈ vertCylinder (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) := fun x h => by
      show Diagram.vertProj x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
      rw [mem_closedBall_iff_norm]
      by_contra hcon
      nlinarith [hnorm x, norm_nonneg (Diagram.vertProj x - 0), not_le.1 hcon]
    refine ⟨0, 2, 0, 1 / 2, capProfile, two_pos, by norm_num, by norm_num, fun t ht x hx => ?_,
      fun t _ x _ => ?_, fun t ht => ⟨capProfile_neg, fun h => ⟨capProfile_pos h, ?_⟩⟩,
      fun d => (Fin.cast hXn d.1).elim0, fun j => (Fin.cast hXl j).elim0,
      fun j => (Fin.cast hXl j).elim0, fun d => (Fin.cast hXn d.1).elim0⟩
    · refine ⟨fun h => (hx (hball x ?_)).elim, fun h => (notMem_carrier_of_fin_zero _ x h).elim⟩
      rw [(h : x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t).2]
      exact capProfile_le_two ht.2
    · show (x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile t) ↔ _
      rw [hnorm]
    · linarith [capProfile_le_two ht.2]
  have hrep : (BarNatan.Movie.snoc (BarNatan.Movie.nil _) σ).toKnot.Represents F [] G
      capCobordism := Knot.Movie.represents_single_of_isShownBy hr.isShownBy
  have h0 : D.track.IsotopicB (LinkCobordism.cylinder F.link) :=
    ((isTrackOf_track D).2 _ ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩).symm
  have h1 : D'.track.IsotopicB (LinkCobordism.cylinder G.link) :=
    ((isTrackOf_track D').2 _ ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩).symm
  exact ⟨0, 1, _, _, D, D', capCobordism, _, rfl, rfl, rfl, ⟨[], _, ⟨[], rfl, rfl, by simp⟩, hrep,
    ((h0.stack_left _).trans (LinkCobordism.isotopic_cylinder_stack _).symm).trans
      ((LinkCobordism.isotopic_stack_cylinder _).trans (h1.symm.stack_right _))⟩, rfl⟩

/-! ### Chosen diagrams are diagrams, and no sphere is a track -/

/-- The code of a chosen diagram is a diagram of the link, crossings and directions included: it
presents the projection of a link isotopic to it. -/
theorem isDiagramOf_diagram {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (D : DiagramChoice L) :
    D.diagram.toCode.1.IsDiagramOf D.diagram.toCode.2 L := by
  obtain ⟨Y, G, -, c, f⟩ := D
  obtain ⟨m, K, P, hP, comp, par, hm, loop⟩ := G
  obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨c⟩
  obtain ⟨σ, hσ⟩ := Link.Isotopy.Sanity.nonempty_isotopy_iff.1 ⟨f⟩
  obtain ⟨P', hP', K', hK, hPK⟩ :=
    (show Y.toCode.1.IsDiagramOf Y.toCode.2 K from
      ⟨P, ⟨comp, par, hm⟩, K, Link.IsotopicB.refl K, hP⟩).reindex c
  have h := (show Y.toCode.1.IsDiagramOf Y.toCode.2 (L.reindex σ) from
    ⟨P', hP', K', hσ.trans hK, hPK⟩).reindex σ⁻¹
  rwa [Link.reindex_reindex, mul_inv_cancel, Link.reindex_one] at h

/-- In the 3-sphere too the code of a chosen diagram is a diagram of the link. -/
theorem isDiagramOfSphere_diagram {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (D : SphereDiagramChoice L) :
    D.diagram.toCode.1.IsDiagramOfSphere D.diagram.toCode.2 L := by
  obtain ⟨Y, G, -, c, f⟩ := D
  obtain ⟨m, K, P, hP, comp, par, hm, loop⟩ := G
  obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨c⟩
  obtain ⟨σ, hσ⟩ := Link.Isotopy.Sanity.nonempty_isotopy_iff.1 ⟨f⟩
  have hd : Y.toCode.1.IsDiagramOf Y.toCode.2 K :=
    ⟨P, ⟨comp, par, hm⟩, K, Link.IsotopicB.refl K, hP⟩
  refine ⟨(K.reindex c).reindex σ⁻¹, ?_, (hd.reindex c).reindex σ⁻¹⟩
  have h := hσ.reindex σ⁻¹
  rw [Link.reindex_reindex, mul_inv_cancel, Link.reindex_one] at h
  rw [Knot.AssociatedSphereLinkSanity.associatedSphereLink_eq_toSphere] at h
  exact h

/-- A chosen diagram follows the link type: no chosen diagram of the Hopf link shows the unlink of
two components, in any numbering. -/
theorem not_heq_frame_link_unlink (D : DiagramChoice hopfLink) :
    ¬ HEq D.frame.link (unlink 2) := by
  obtain ⟨Y, G, -, c, f⟩ := D
  obtain ⟨m, K, P, hP, comp, par, hm, loop⟩ := G
  obtain rfl : 2 = m := Fin.equiv_iff_eq.1 ⟨c⟩
  intro h
  obtain rfl : K = unlink 2 := eq_of_heq h
  have h1 : hopfLink.Equivalent ((unlink 2).reindex c) :=
    Link.Isotopy.Sanity.nonempty_isotopy_iff.1 ⟨f⟩
  obtain ⟨g⟩ := Link.Isotopy.Sanity.nonempty_isotopy_iff.2
    (h1.trans (Link.equivalent_reindex (unlink 2) c).symm)
  exact Link.Isotopy.Sanity.isEmpty_isotopy_hopfLink_unlink.false g

/-- The track of an isotopy of the empty link is empty. -/
theorem carrier_eq_empty_of_isTrack {m' : ℕ} {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0}
    {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : LinkCobordism A B} (h : S.IsTrack) :
    S.carrier = ∅ := by
  obtain ⟨A', f, -, hf⟩ := h
  refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 ((hf p.2 p.1).1 hp)
  exact i.elim0

/-- The birth of a circle and its death make a sphere with the ends of the product of the empty
link, and it is no track: the levels between count, not only the two ends. -/
theorem not_isTrack_sphere : ¬ (capCobordism.stack capCobordism.reverse).IsTrack := by
  intro h
  obtain ⟨ε, hε, htop⟩ := capCobordism.top'
  have hx : (unknot 0 0, (1 : ℝ)) ∈ capCobordism.carrier :=
    ((htop 1 (by linarith)).1 _).2 (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)
  have hy : (unknot 0 0, (1 / 2 : ℝ)) ∈ (capCobordism.stack capCobordism.reverse).carrier :=
    Or.inl ⟨le_rfl, by rwa [show 2 * (1 / 2 : ℝ) = 1 by norm_num]⟩
  rw [carrier_eq_empty_of_isTrack h] at hy
  exact hy

end

end ClarkMorrisonWalker.PresentationTest
