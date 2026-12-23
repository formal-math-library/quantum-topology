import Canon.Bridge.Proofs.Heegaard.Moves
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareFromFingers

/-!
# The squares of a system that become strips

In the system that a drawing gives, a square at each crossing lies between two parallel strands
of one alpha circle, with the marked region beyond both of its beta sides and sheltered faces
across its alpha sides. The nice system made from it has a stack in place of each square, and its
beta circles bound discs wherever those of the given system do.

## Main definitions

* `FloerAnalysis.BDC.KeptSquares`: squares to keep.

## Main results

* `FloerAnalysis.BDC.KeptSquares.exists_keeps`: the nice system with stacks and discs.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.BDC

open Canon Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

attribute [local implicit_reducible] CurveFrame.toSquareMap

/-- The system of a diagram, read with no further base points. -/
abbrev ownSystem (H : PointedHeegaardDiagram)
    (c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints) :
    CurveSystem H.surface (H.genus + H.numBasepoints - 1) (H.numBasepoints + 0) :=
  c.addBases (Fin.elim0 : Fin 0 → H.surface)

/-- Squares of a diagram to be kept, indexed by `X`, with a union of faces around them. -/
structure KeptSquares (H : PointedHeegaardDiagram) (X : Type) where
  /-- The frame. -/
  frame : (ownSystem H H.curves).CurveFrame H.orientation
  times_nonempty : ∀ b i, (frame.times b i).Nonempty
  pos : 0 < H.genus + H.numBasepoints - 1
  /-- Faces that fingers go around. -/
  faces : Set (ownSystem H H.curves).Dart
  faces_closed : ∀ b, ∀ y ∈ faces, frame.edgeStep b y ∈ faces
  canFingerAround : frame.CanFingerAround faces
  /-- The first corner of a square. -/
  corner : X → (ownSystem H H.curves).Dart
  corner_mem : ∀ c, corner c ∈ faces
  square : ∀ c, ¬ frame.toSquareMap.marked (corner c) ∧ frame.toSquareMap.half (corner c) = 2
  marked_rungs : ∀ c, frame.toSquareMap.marked (frame.toSquareMap.fB (corner c)) ∧
    frame.toSquareMap.marked (frame.toSquareMap.fB (frame.toSquareMap.sA (corner c)))
  sheltered : ∀ c y, frame.toSquareMap.SameFace (corner c) y →
    (∃ j ≤ 1, frame.toSquareMap.Reach j (frame.toSquareMap.fA y)) ∨
      frame.toSquareMap.fA y ∈ faces ∧ frame.toSquareMap.half (frame.toSquareMap.fA y) ≤ 2 ∧
        ∀ w, frame.toSquareMap.SameFace (frame.toSquareMap.fA y) w →
          (∃ j ≤ 1, frame.toSquareMap.Reach j (frame.toSquareMap.fA w)) ∧
            ∃ j ≤ 2, frame.toSquareMap.Reach j (frame.toSquareMap.fB w)
  rung_ends : ∀ c y, y = corner c ∨ y = frame.edgeStep true (corner c) →
    y.1 ≠ (frame.edgeStep false y).1 ∧
      (frame.edgeStep false ((ownSystem H H.curves).flipDart true y)).1 ≠
        (frame.edgeStep false y).1
  corners_ne : ∀ c, (frame.edgeStep false (corner c)).1 ≠ (frame.edgeStep true (corner c)).1 ∧
    (corner c).1 ≠ (frame.edgeStep false (frame.edgeStep true (corner c))).1
  parallel : ∀ c, ∃ i t t' τ v,
    frame.DartAt true i t τ v ((ownSystem H H.curves).flipDart true (corner c)) ∧
      frame.DartAt true i t' τ v (frame.edgeStep false (corner c))

namespace KeptSquares

variable {H : PointedHeegaardDiagram} {X : Type} (K : KeptSquares H X)

/-- A changed system keeps the squares: it is nice with polygon regions and the same alpha circles
and base points, each square has become a stack between marked faces, and the beta circles are
unchanged near the beta sides. -/
structure IsKept (c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints)
    (F : (ownSystem H c).CurveFrame H.orientation)
    (O : (ownSystem H H.curves).Dart → (ownSystem H c).Dart) : Prop where
  change : ∃ H', H.IsCurveChange c H'
  alpha_eq : c.alpha = H.curves.alpha
  base_eq : c.base = H.curves.base
  nice : (ownSystem H c).IsNice H.orientation
  polygons : (ownSystem H c).HasPolygonRegions H.orientation
  samePlaces : K.frame.SamePlaces F O
  edgeStep_of : ∀ y y', F.edgeStep false (O y) = O y' → K.frame.edgeStep false y = y'
  near : ∀ x y, y = K.corner x ∨ y = K.frame.edgeStep true (K.corner x) →
    ∀ p ∈ K.frame.edgeArc false y, ∀ᶠ q in 𝓝 p, q ∈ c.betaUnion ↔ q ∈ H.curves.betaUnion
  stack : ∀ x, F.toSquareMap.IsStack (range O) (O (K.corner x))
    (O (K.frame.toSquareMap.sA (K.corner x)))
  first_rung : ∀ x, F.toSquareMap.sB (O (K.corner x)) = O (K.frame.toSquareMap.sB (K.corner x))
  last_rung : ∀ x, F.toSquareMap.sB (O (K.frame.toSquareMap.sA (K.corner x))) =
    O (K.frame.toSquareMap.sB (K.frame.toSquareMap.sA (K.corner x)))
  first_marked : ∀ x, F.toSquareMap.marked (F.toSquareMap.fB (O (K.corner x)))
  last_marked : ∀ x, F.toSquareMap.marked
    (F.toSquareMap.fB (O (K.frame.toSquareMap.sA (K.corner x))))

/-- There is a nice system that keeps the squares, whose beta circles bound singular discs in
every given space in which those of the diagram do. -/
theorem exists_keeps {J : Type*} {Y : J → Type} [∀ j, TopologicalSpace (Y j)]
    [∀ j, T2Space (Y j)] (ι : ∀ j, H.surface → Y j) (hι : ∀ j, Topology.IsEmbedding (ι j))
    {T : ∀ j, Set (Y j)} (hT : ∀ j x, ι j x ∈ T j)
    (hdisc : ∀ j i, Bridge.BoundsSingularDisc (T j) (ι j '' H.curves.beta i)) :
    ∃ c F O, K.IsKept c F O ∧
      ∀ j i, Bridge.BoundsSingularDisc (T j) (ι j '' c.beta i) := by
  let Good : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints → Prop :=
    fun c => c.alpha = H.curves.alpha ∧ c.base = H.curves.base ∧ (∃ H', H.IsCurveChange c H') ∧
      ∀ j i, Bridge.BoundsSingularDisc (T j) (ι j '' c.beta i)
  -- an isotopy keeps the discs
  have hpush : ∀ c, Good c → ∀ (Φ : ℝ → H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ H.surface),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × H.surface => Φ p.1 p.2) →
      (∀ z, Φ 0 z = z) → ∀ i, ∀ j, Bridge.BoundsSingularDisc (T j)
        (ι j '' (Φ 1 '' c.beta i)) := by
    rintro c ⟨-, -, ⟨_, _, hβc, -⟩, hd⟩ Φ hΦ h0 i j
    obtain ⟨f, hf, hfr⟩ := hβc i
    exact Bridge.BoundsSingularDisc.of_homotopy (hι j) (hT j) (Φ := fun t => Φ t) hΦ.continuous
      h0 (Φ 1).toHomeomorph.isEmbedding hf.isEmbedding hfr (hd j i)
  have hmove : ∀ c, Good c → ∀ χ : (ownSystem H c).FingerChart H.orientation,
      ∃ d, Good d ∧ χ.IsFingered (ownSystem H d) := fun c hgood χ => by
    obtain ⟨H', hc⟩ := hgood.2.2.1
    obtain ⟨d, H'', f, -, hd, -, hf, hiso, hbeta⟩ :=
      PointedHeegaardDiagram.exists_fingerMove_addBases (fun i : Fin 0 => i.elim0) hc χ
    obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hiso
    refine ⟨d, ⟨hf.alpha_eq.trans hgood.1, ?_, ⟨H'', hd⟩, fun j i => ?_⟩, hf⟩
    · refine (funext fun l => ?_).trans hgood.2.1
      have := congrFun hf.base_eq (Fin.castAdd 0 l)
      simpa [CurveSystem.addBases, CurveSystem.base_triple] using this
    · rw [hbeta]
      exact hpush c hgood Φ hΦ h0 i j
  have hsite : ∀ c, Good c → ∀ site : (ownSystem H c).SlideSite H.orientation,
      ∃ d, Good d ∧ ownSystem H d = site.slidSystem := fun c hgood site => by
    obtain ⟨H', hc⟩ := hgood.2.2.1
    obtain ⟨hα', hβ', hαd', hβd', ht', hw', hwα', hwβ', rfl⟩ := hc
    set Hc : PointedHeegaardDiagram := { H with
      curves := c
      alpha_circle := hα'
      beta_circle := hβ'
      alpha_disjoint := hαd'
      beta_disjoint := hβd'
      isTransverse := ht'
      base_mem_complement := hw'
      existsUnique_base_alpha := hwα'
      existsUnique_base_beta := hwβ' }
    let s := site.ofAddBases
    obtain ⟨H'', hd, -⟩ := PointedHeegaardDiagram.exists_slideMove_of_site Hc s
    obtain ⟨δ, hδ, -, Φ, hΦ, h0, -, -, -, hβs⟩ := s.exists_push hβd'
    obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, rfl⟩ := hd
    refine ⟨s.slidSystem, ⟨hgood.1, hgood.2.1, ⟨_, ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, rfl⟩⟩,
      fun j => ?_⟩, rfl⟩
    have hpar : ∀ i, Bridge.BoundsSingularDisc (T j) (ι j '' (s.parallelSystem δ).beta i) :=
      fun i => by
        rw [← congrFun hβs i]
        exact hpush c hgood Φ hΦ h0 i j
    rcases (s.isHandleslide_parallel hβd' hδ).2 with ⟨-, hbeq⟩ | ⟨hsl, -⟩
    · exact fun i => hbeq ▸ hpar i
    · exact Bridge.BoundsSingularDisc.of_circleSlide (hι j) (hT j) hsl hpar
  obtain ⟨c, hc, hn, hp, F, O, hO, hsB, -, hnear, hst⟩ :=
    H.exists_isNice_keepSquares_of_fingers (Fin.elim0 : Fin 0 → H.surface) Good
      (fun c hc => ⟨fun i => i.elim0, hc.2.2.1⟩) hmove hsite K.pos
      (c := H.curves) ⟨rfl, rfl, ⟨H, H.isCurveChange_self⟩, hdisc⟩
      K.frame K.times_nonempty K.faces_closed K.canFingerAround K.corner K.corner_mem K.square
      K.marked_rungs K.sheltered K.rung_ends
  exact ⟨c, F, O, ⟨hc.2.2.1, hc.1, hc.2.1, hn, hp, hO, hsB, hnear, fun x => (hst x).1,
    fun x => (hst x).2.1, fun x => (hst x).2.2.1, fun x => (hst x).2.2.2.1,
    fun x => (hst x).2.2.2.2⟩, hc.2.2.2⟩

end KeptSquares

end FloerAnalysis.BDC

end
