import Canon.Lemmas.FloerAnalysis.BDC.CodeCircles
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CubeSystem
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareFirstSquare
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareGadget
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareHand
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedTransport
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.SystemCode

/-!
# The code of a system with kept squares

The nice system that keeps the squares of a system has a code with cells whose corners are its
darts, with the colours of the parities.  In it every kept square has become a strip on its own
lower circle, whose first square lies in the old square between parts of its two alpha sides.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Section 6.

## Main definitions

* `FloerAnalysis.BDC.IsSystemCode`: a code with cells on a system, read as its darts.

## Main results

* `FloerAnalysis.BDC.CutSquares.exists_isSystemCode`: the code of the system that keeps squares.
* `FloerAnalysis.BDC.CutSquares.exists_strips`: its strips.
* `FloerAnalysis.BDC.CutSquares.cut_mem_of_isResolution`: where their crosscuts are.
-/

noncomputable section

open Set Filter Function Topology HeegaardFloer
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o}

omit [T2Space S] in
/-- The two sides of an edge are one closed edge. -/
theorem edgeArc_flipDart_subset (a : Bool) (d : H.Dart) :
    F.edgeArc a (H.flipDart a d) ⊆ F.edgeArc a d := by
  rintro p ⟨i, t, t', σ, v, hlt, hfree, hd, ht', hp⟩
  refine ⟨i, t, t', σ, !v, hlt, hfree, ?_, ht', hp⟩
  simpa [flipDart, flipSide_flipSide] using hd.flip_side

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

namespace FloerAnalysis.BDC

open CodeDarts (IsDartCode endColour)
open Gadget (IsStrip pos IsRigidBase isDartCode_mirror endColour_mirrorEnd)
open Canon Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

attribute [local implicit_reducible] CurveFrame.toSquareMap

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g k : ℕ} {H : CurveSystem S g k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o} {m n : ℕ}
  {a b : Fin n → Circle → S} {w : S} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin n} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → S}
  {χ : Fin m → OpenPartialHomeomorph (univ : Set S) ℂ} {arc : Fin m × ZMod 4 → ℝ → S}
  {σ : Fin m × ZMod 4 ≃ H.Dart}

/-- A code with cells on the circles of a system whose corners are its darts: the arc of an end is
in the edge of its dart and the corner in the region of the dart. -/
structure IsSystemCode (F : H.CurveFrame o) (a b : Fin n → Circle → S) (w : S)
    (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin n)
    (P : Finset (Fin m × ZMod 4)) (pt : Fin m → S)
    (χ : Fin m → OpenPartialHomeomorph (univ : Set S) ℂ) (arc : Fin m × ZMod 4 → ℝ → S)
    (σ : Fin m × ZMod 4 ≃ H.Dart) : Prop where
  /-- The lower circles are those of alpha. -/
  lower : range (uncurry a) = H.alphaUnion
  /-- The upper circles are those of beta. -/
  upper : range (uncurry b) = H.betaUnion
  /-- The code has cells. -/
  cells : CellModel univ (uncurry a) (uncurry b) w edge circ P pt χ arc
  /-- It reads as the map of the system. -/
  reads : ReadsAs F.toSquareMap edge P σ
  /-- The dart of a corner is at its crossing. -/
  point : ∀ d, ((σ d).1 : S) = pt d.1
  /-- The arc of an end is in the edge of its dart. -/
  arc_mem : ∀ d, arc d '' Ioo 0 1 ⊆ F.edgeArc (!endColour d) (σ d)
  /-- A corner is in the region of its dart. -/
  corner : ∀ d, cornerSet (χ d.1) d.2 ⊆ H.regionSet (dartRegion F.isTransverse (σ d))

namespace IsSystemCode

variable (h : IsSystemCode F a b w edge circ P pt χ arc σ)
include h

/-- The region of a corner is in the region of its dart. -/
theorem cornerRegion_subset (d : Fin m × ZMod 4) :
    cornerRegion (range (uncurry a) ∪ range (uncurry b)) χ d ⊆
      H.regionSet (dartRegion F.isTransverse (σ d)) := by
  have hz : (((χ d.1).symm (cornerDir d.2) : (univ : Set S)) : S) ∈ cornerSet (χ d.1) d.2 :=
    ⟨_, cornerDir_mem_sector d.2, rfl⟩
  refine subset_regionSet_of_isPreconnected isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans ?_)
    (h.cells.readOff.cornerSet_subset_cornerRegion d hz) (h.corner d hz)
  rintro y ⟨-, hy⟩
  rw [h.lower, h.upper] at hy
  exact hy

/-- The mirror code is read as the same darts. -/
theorem mirror (hc : IsDartCode edge circ) :
    IsSystemCode F a b w (mirrorEdge edge) circ (mirrorBase P) pt (fun p => mirrorChart (χ p))
      (fun d => arc (mirrorEnd d)) (ReadsAs.mirrorEquiv.trans σ) := by
  refine ⟨h.lower, h.upper, h.cells.mirror, h.reads.mirror hc, fun d => h.point (mirrorCorner d),
    fun d => ?_, fun d => ?_⟩
  · have hj : ∀ j : ZMod 4, -j - 1 = -j + 3 := by decide
    have hd : mirrorCorner d = ((mirrorEnd d).1, (mirrorEnd d).2 + 3) := Prod.ext rfl (hj _)
    refine (h.arc_mem (mirrorEnd d)).trans ?_
    rw [endColour_mirrorEnd]
    show _ ⊆ F.edgeArc _ (σ (mirrorCorner d))
    have hA := h.reads.fA_eq (mirrorEnd d)
    have hB := h.reads.fB_eq (mirrorEnd d)
    rw [endColour_mirrorEnd] at hA hB
    rw [hd]
    cases hcol : endColour d <;> simp only [hcol, cond_true, cond_false] at hA hB ⊢
    · rw [← hA]
      intro y hy
      have : σ (mirrorEnd d) = H.flipDart true (H.flipDart true (σ (mirrorEnd d))) :=
        (F.toSquareMap.fA_fA _).symm
      rw [this] at hy
      exact CurveFrame.edgeArc_flipDart_subset true _ hy
    · rw [← hB]
      intro y hy
      have : σ (mirrorEnd d) = H.flipDart false (H.flipDart false (σ (mirrorEnd d))) :=
        (F.toSquareMap.fB_fB _).symm
      rw [this] at hy
      exact CurveFrame.edgeArc_flipDart_subset false _ hy
  · rw [cornerSet_mirrorChart]
    exact h.corner (mirrorCorner d)

end IsSystemCode

/-- A code read off the circles of a system with cells reads as its darts. -/
theorem exists_isSystemCode_of_cellModel (F : H.CurveFrame o)
    (hα : range (uncurry a) = H.alphaUnion) (hβ : range (uncurry b) = H.betaUnion)
    (hw : range H.base = {w})
    (C : CellModel univ (uncurry a) (uncurry b) w edge circ P pt χ arc) :
    ∃ σ, IsSystemCode F a b w edge circ P pt χ arc σ := by
  obtain ⟨σ, hσ, hpt, hray, hcorner⟩ := exists_readsAs F hα hβ hw C.readOff
  refine ⟨σ, hα, hβ, C, hσ, hpt, fun d => ?_, hcorner⟩
  have hno : ∀ y, y ∈ H.crossings → y ∈ range pt := fun y hy =>
    (C.readOff.crossings.2 y).2 ⟨hα ▸ hy.1, hβ ▸ hy.2⟩
  have hu : ∀ c y, y ∈ range (bif c then uncurry b else uncurry a) ↔ y ∈ H.circleUnion (!c) := by
    intro c y
    cases c
    exacts [by rw [cond_false, hα]; rfl, by rw [cond_true, hβ]; rfl]
  have hball : ∀ r ∈ Ioo (0 : ℝ) 1, (r : ℂ) * Complex.I ^ d.2.val ∈ Metric.ball (0 : ℂ) 1 :=
    fun r hr => by simp [abs_of_pos hr.1, hr.2]
  -- the whole ray is in the edge
  have hL : (fun r : ℝ => (((χ d.1).symm ((r : ℂ) * Complex.I ^ d.2.val) : (univ : Set S)) : S)) ''
      Ioo 0 1 ⊆ F.edgeArc (!endColour d) (σ d) := by
    obtain ⟨ht, -, hax⟩ := C.readOff.chart d.1
    refine CurveFrame.subset_edgeArc_of_isPreconnected (isPreconnected_Ioo.image _ ?_) ?_ ?_ ?_
    · exact continuous_subtype_val.comp_continuousOn ((χ d.1).continuousOn_symm.comp
        (by fun_prop) fun r hr => ht ▸ hball r hr)
    · rintro _ ⟨r, hr, rfl⟩
      refine (hu _ _).1 ?_
      obtain ⟨hA, hB⟩ := hax _ (hball r hr)
      have h0 := (axisCoord_ray_eq_zero_iff d.1 d.2 hr.1 (endColour d)).2 rfl
      cases hcol : endColour d <;> rw [hcol] at h0
      exacts [hA.2 h0, hB.2 h0]
    · rintro _ ⟨r, hr, rfl⟩ hy
      obtain ⟨hA, hB⟩ := hax _ (hball r hr)
      have := (axisCoord_ray_eq_zero_iff d.1 d.2 hr.1 (!endColour d)).1
      cases hcol : endColour d <;> rw [hcol] at this
      · exact absurd (this (hB.1 (hβ ▸ hy.2))) (by decide)
      · exact absurd (this (hA.1 (hα ▸ hy.1))) (by decide)
    · obtain ⟨r, h1, hr⟩ := ((hray d).and (Ioo_mem_nhdsGT zero_lt_one)).exists
      exact ⟨_, ⟨r, hr, rfl⟩, h1⟩
  refine CurveFrame.subset_edgeArc_of_isPreconnected
    (isPreconnected_Ioo.image _ ((C.continuous_arc d).mono Ioo_subset_Icc_self)) ?_ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact (hu _ _).1 (C.arc_mem d t (Ioo_subset_Icc_self ht))
  · rintro _ ⟨t, ht, rfl⟩ hy
    exact C.arc_notMem d t ht (hno _ hy)
  · obtain ⟨ε, hε, hst⟩ := C.start d
    obtain ⟨t, ht, ht'⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (Ioo_mem_nhdsGT hε) (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))))
    obtain ⟨r, hr, e⟩ := hst t ht
    exact ⟨_, ⟨t, ht', rfl⟩, hL ⟨r, hr, e.symm⟩⟩

end

namespace KeptSquares

variable {H : PointedHeegaardDiagram} {X : Type} (K : KeptSquares H X)

/-- The face of the first corner of a square is a square with the darts at its corners, and no
other face has its region. -/
theorem face_corner (x : X) {y : (ownSystem H H.curves).Dart}
    (hy : y = K.corner x ∨ y = K.frame.edgeStep false (K.corner x)) :
    (∀ d, dartRegion K.frame.isTransverse d = dartRegion K.frame.isTransverse y →
        K.frame.SameFace y d) ∧
      ∀ d, K.frame.SameFace y d → d = y ∨ d = K.frame.edgeStep true y ∨
        d = K.frame.edgeStep false y ∨ d = K.frame.edgeStep true (K.frame.edgeStep false y) := by
  have hmem : y ∈ K.faces := by
    rcases hy with rfl | rfl
    exacts [K.corner_mem x, K.faces_closed false _ (K.corner_mem x)]
  refine ⟨fun d hd => by_contra fun hn => (K.canFingerAround y d hd.symm hn).1 hmem, ?_⟩
  have hcomm : K.frame.edgeStep true (K.frame.edgeStep false y) =
      K.frame.edgeStep false (K.frame.edgeStep true y) := by
    have e : K.frame.edgeStep true (K.frame.edgeStep false (K.corner x)) =
        K.frame.edgeStep false (K.frame.edgeStep true (K.corner x)) :=
      SquareMap.sA_sB_comm (K.square x).2
    rcases hy with rfl | rfl
    · exact e
    · rw [K.frame.involutive_edgeStep false, e, K.frame.involutive_edgeStep false]
  intro d hd
  set T : Set (ownSystem H H.curves).Dart := {d | d = y ∨ d = K.frame.edgeStep true y ∨
    d = K.frame.edgeStep false y ∨ d = K.frame.edgeStep true (K.frame.edgeStep false y)}
  refine (hd.mem_iff (T := T) fun b z hz => ?_).1 (Or.inl rfl)
  have iA : ∀ z, K.frame.edgeStep true (K.frame.edgeStep true z) = z :=
    K.frame.involutive_edgeStep true
  have iB : ∀ z, K.frame.edgeStep false (K.frame.edgeStep false z) = z :=
    K.frame.involutive_edgeStep false
  rcases hz with rfl | rfl | rfl | rfl <;> cases b
  exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl),
    Or.inr (Or.inr (Or.inr hcomm.symm)), Or.inl (iA y), Or.inl (iB y),
    Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inl (by rw [hcomm, iB])),
    Or.inr (Or.inr (Or.inl (iA _)))]

namespace IsKept

variable {K} {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
  {F : (ownSystem H c).CurveFrame H.orientation}
  {O : (ownSystem H H.curves).Dart → (ownSystem H c).Dart} (h : K.IsKept c F O)
include h

/-- An old crossing stays a crossing. -/
theorem mem_crossings {p : H.surface} (hp : p ∈ (ownSystem H H.curves).crossings) :
    p ∈ (ownSystem H c).crossings :=
  Eq.subst (motive := fun q => q ∈ (ownSystem H c).crossings) (h.samePlaces (⟨p, hp⟩, 0)).1
    (O (⟨p, hp⟩, 0)).1.2

/-- The regions and circles of a nice polygon system: the complement is dense, there are finitely
many regions, every circle is crossed and every dart is reached from the marked face. -/
theorem regions (hk : H.numBasepoints = 1) :
    (∀ b i, (F.times b i).Nonempty) ∧ F.toSquareMap.IsCovered ∧
      (∀ x y, F.toSquareMap.marked x → F.toSquareMap.marked y → F.toSquareMap.SameFace x y) ∧
      Finite (ownSystem H c).Region ∧ closure (ownSystem H c).complement = univ ∧
      (∀ i, (ownSystem H c).base i ∈ (ownSystem H c).complement) ∧
      ∀ a, ∀ z ∉ (ownSystem H c).circleUnion a, ∃ i,
        (ownSystem H c).base i ∈ connectedComponentIn ((ownSystem H c).circleUnion a)ᶜ z := by
  obtain ⟨-, hα, hβ, hαd, hβd, ht, hw, hwα, hwβ, -⟩ := h.change
  have slice : ∀ d : Fin (H.genus + H.numBasepoints - 1) → Set H.surface,
      (∀ i, ∃ f : Circle → H.surface,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = d i) →
      ∀ i, IsSliceCircle (d i) := fun d hd i => by
    obtain ⟨f, hf, hr⟩ := hd i
    exact hr ▸ isSliceCircle_range hf
  have : Finite (ownSystem H c).Region :=
    finite_region (H := c) (slice _ hα) (slice _ hβ) ht hαd hβd
  have hdense : closure (ownSystem H c).complement = univ := closure_complement (H := c)
    (fun i => (hα i).imp fun _ e => ⟨e.1.isEmbedding, e.2⟩)
    (fun i => (hβ i).imp fun _ e => ⟨e.1.isEmbedding, e.2⟩)
  have hb : ∀ i, ∃ j, (ownSystem H c).base i = c.base j := by
    refine Fin.addCases (fun j => ⟨j, ?_⟩) fun j => j.elim0
    exact Fin.append_left c.base _ j
  have hw' : ∀ i, (ownSystem H c).base i ∈ (ownSystem H c).complement := fun i => by
    obtain ⟨j, hj⟩ := hb i
    rw [hj]
    exact hw j
  have hbase : ∀ a, ∀ z ∉ (ownSystem H c).circleUnion a, ∃ i,
      (ownSystem H c).base i ∈ connectedComponentIn ((ownSystem H c).circleUnion a)ᶜ z := by
    intro a z hz
    obtain ⟨j, hj⟩ : ∃ j,
        c.base j ∈ connectedComponentIn ((ownSystem H c).circleUnion a)ᶜ z := by
      cases a
      exacts [(hwβ z hz).exists, (hwα z hz).exists]
    refine ⟨Fin.castAdd 0 j, ?_⟩
    show Fin.append c.base Fin.elim0 (Fin.castAdd 0 j) ∈ _
    rwa [Fin.append_left]
  refine ⟨CurveFrame.times_nonempty h.polygons hdense,
    F.isCovered_toSquareMap h.polygons hdense hw' (hbase true), ?_, this, hdense, hw', hbase⟩
  rintro x y ⟨i, hi⟩ ⟨j, hj⟩
  have : Subsingleton (Fin (H.numBasepoints + 0)) :=
    Fin.subsingleton_iff_le_one.2 (by omega)
  rw [Subsingleton.elim j i] at hj
  exact (CurveFrame.sameFace_toSquareMap_iff h.polygons).2 (eq_of_mem_regionSet hi hj)

/-- The closed square at a first corner lies in the old one, and so do its alpha sides. -/
theorem square_subset (hk : H.numBasepoints = 1) (x : X) :
    (ownSystem H c).regionSet (dartRegion F.isTransverse (O (K.corner x))) ⊆
        (ownSystem H H.curves).regionSet (dartRegion K.frame.isTransverse (K.corner x)) ∧
      F.edgeArc true (O (K.corner x)) ⊆ K.frame.edgeArc true (K.corner x) ∧
      F.edgeArc true (O (K.frame.edgeStep false (K.corner x))) ⊆
        K.frame.edgeArc true (K.frame.edgeStep false (K.corner x)) := by
  obtain ⟨hne', -, -, -, -, -, -⟩ := h.regions hk
  have hα : (ownSystem H c).alphaUnion = (ownSystem H H.curves).alphaUnion :=
    show (⋃ i, c.alpha i) = ⋃ i, H.curves.alpha i by rw [h.alpha_eq]
  obtain ⟨hr₁, hr₂⟩ := K.rung_ends x _ (Or.inl rfl)
  have hcr : ∀ p ∈ (ownSystem H H.curves).crossings, p ∈ (ownSystem H c).betaUnion :=
    fun p hp => (h.mem_crossings hp).2
  have hstay : ∀ y, y = K.corner x ∨ y = K.frame.edgeStep true (K.corner x) →
      ∀ p ∈ K.frame.edgeArc false y, p ∈ (ownSystem H c).betaUnion := fun y hy p hp =>
    (h.near x y hy p hp).self_of_nhds.2 (CurveFrame.edgeArc_subset_circleUnion hp)
  obtain ⟨hface, hfour⟩ := K.face_corner x (Or.inl rfl)
  have hkeep : ∀ d, K.frame.SameFace (K.corner x) d →
      K.frame.edgeArc false d ⊆ (ownSystem H c).betaUnion := fun d hd p hp => by
    by_cases hc : p ∈ (ownSystem H H.curves).crossings
    · exact hcr p hc
    obtain ⟨i, u, v, rfl, hon⟩ := CurveFrame.exists_onEdge_of_mem_edgeArc hp hc
    have hp' := hon.edgeStep.core_mem_edgeArc
    have e := SquareMap.sA_sB_comm (M := K.frame.toSquareMap) (K.square x).2
    rcases hfour d hd with rfl | rfl | rfl | rfl
    · exact hstay _ (Or.inl rfl) _ hp
    · exact hstay _ (Or.inr rfl) _ hp
    · rw [K.frame.involutive_edgeStep false] at hp'
      exact hstay _ (Or.inl rfl) _ hp'
    · rw [show K.frame.edgeStep true (K.frame.edgeStep false (K.corner x)) =
        K.frame.edgeStep false (K.frame.edgeStep true (K.corner x)) from e,
        K.frame.involutive_edgeStep false] at hp'
      exact hstay _ (Or.inr rfl) _ hp'
  have hbase : (ownSystem H c).base = (ownSystem H H.curves).base := by
    show Fin.append c.base _ = Fin.append H.curves.base _
    rw [h.base_eq]
  have hsub := h.samePlaces.regionSet_subset h.edgeStep_of K.times_nonempty (hne' false) hface hα
    hkeep (h.near x _ (Or.inl rfl)) hbase (fun l hl => (K.square x).1 ⟨l, hl⟩) (h.first_marked x)
    hr₁ hr₂
  refine ⟨hsub, h.samePlaces.edgeArc_true_subset K.times_nonempty hface hfour hα hsub hr₁ ?_, ?_⟩
  · have e := SquareMap.sA_sB_comm (M := K.frame.toSquareMap) (K.square x).2
    exact fun q => (K.corners_ne x).2 (q.trans (congrArg Prod.fst e))
  obtain ⟨hface', hfour'⟩ := K.face_corner x (Or.inr rfl)
  refine h.samePlaces.edgeArc_true_subset K.times_nonempty hface' hfour' hα ?_ ?_ ?_
  · rw [← show F.edgeStep false (O (K.corner x)) = O (K.frame.edgeStep false (K.corner x)) from
      h.first_rung x, CurveFrame.dartRegion_edgeStep, CurveFrame.dartRegion_edgeStep]
    exact hsub
  · rw [K.frame.involutive_edgeStep false]
    exact hr₁.symm
  · rw [K.frame.involutive_edgeStep false]
    exact (K.corners_ne x).1

end IsKept

end KeptSquares

namespace CutSquares

variable {H : PointedHeegaardDiagram} {X : Type} (K : CutSquares H X)
  {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
  {F : (ownSystem H c).CurveFrame H.orientation}
  {O : (ownSystem H H.curves).Dart → (ownSystem H c).Dart}

/-- **The code of the system that keeps squares**, with cells, the colours being the parities. -/
theorem exists_isSystemCode (h : K.IsKept c F O)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {γ : X → ℝ → H.surface} {s : X → Bool}
    {ι : H.surface → Y} {H₁ H₂ : Set Y} (hdiag : K.IsDiagram γ c.beta ∅ s ι H₁ H₂) :
    ∃ (a b : Fin (H.genus + H.numBasepoints - 1) → Circle → H.surface) (w : H.surface) (m : ℕ)
      (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
      (circ : Fin m × Bool → Fin (H.genus + H.numBasepoints - 1))
      (P : Finset (Fin m × ZMod 4)) (pt : Fin m → H.surface)
      (χ : Fin m → OpenPartialHomeomorph (univ : Set H.surface) ℂ)
      (arc : Fin m × ZMod 4 → ℝ → H.surface) (σ : Fin m × ZMod 4 ≃ (ownSystem H c).Dart),
      (∀ i, IsEmbedding (a i) ∧ range (a i) = H.curves.alpha i) ∧
      (∀ i, range (b i) = c.beta i) ∧
      IsSystemCode F a b w edge circ P pt χ arc σ ∧ IsDartCode edge circ ∧
      IsRigidBase edge P ∧ IsAdmissibleCode edge P ∧ (∀ e i, ∃ p, circ (p, e) = i) ∧
      ∀ y, endColour (σ.symm y) = F.toSquareMap.parity y := by
  have hk := K.numBasepoints_eq
  obtain ⟨hne', hcov, hone, hfin, hdense, hw', hbase⟩ := h.regions hk
  obtain ⟨H', hα, hβ, hαd, hβd, ht, hwc, hwα, hwβ, rfl⟩ := h.change
  set Hc : PointedHeegaardDiagram := { H with
    curves := c
    alpha_circle := hα
    beta_circle := hβ
    alpha_disjoint := hαd
    beta_disjoint := hβd
    isTransverse := ht
    base_mem_complement := hwc
    existsUnique_base_alpha := hwα
    existsUnique_base_beta := hwβ }
  obtain ⟨hι, hr, a₀, b₀, hd, ha₀, hb₀⟩ := hdiag
  have hX : Surface.IsOfType H.surface H.genus 0 0 := by
    obtain ⟨e⟩ := hd.isHeegaardSplitting.nonempty_homeomorph_inter
    have := (Manifold3.isOfType_frontier_handlebody (H.genus + H.numBasepoints - 1)).of_homeomorph
      (e.symm.trans (hι.toHomeomorph.trans (Homeomorph.setCongr hr)).symm)
    rwa [hk, Nat.add_sub_cancel] at this
  obtain ⟨a, b, w, m, edge, circ, P, ha, hb, hw, hcode, hbs, hadm⟩ :=
    exists_isCellCode_of_isNice Hc hX hk (PointedHeegaardDiagram.isNice_of_addBases h.nice)
  obtain ⟨pt, χ, hR⟩ := exists_isReadOff hcode
  have hra : ∀ i, range (a i) = c.alpha i := fun i => (ha i).2
  have hrb : ∀ i, range (b i) = c.beta i := fun i => (hb i).2
  have hA : ∀ i, range (a₀ i) = ι '' range fun u => uncurry a (i, u) := fun i => by
    rw [ha₀, K.resolved_of_forall_ne fun x hx => absurd hx (Finset.notMem_empty x), ← h.alpha_eq,
      ← hra]
    rfl
  have hB : ∀ i, range (b₀ i) = ι '' range fun u => uncurry b (i, u) := fun i => by
    rw [hb₀, ← hrb]
    rfl
  have hc : IsDartCode edge circ :=
    isDartCode_of_isHeegaardDiagram hd (hR.isCellCode_of_embedding hι hr hA hB)
  have hαu : range (uncurry a) = (ownSystem H c).alphaUnion := by
    ext y
    show _ ↔ y ∈ ⋃ i, c.alpha i
    simp only [mem_iUnion, ← hra, mem_range, Prod.exists, uncurry_apply_pair]
    exact Iff.rfl
  have hβu : range (uncurry b) = (ownSystem H c).betaUnion := by
    ext y
    show _ ↔ y ∈ ⋃ i, c.beta i
    simp only [mem_iUnion, ← hrb, mem_range, Prod.exists, uncurry_apply_pair]
    exact Iff.rfl
  have hmeet : ∀ e i, ∃ p, circ (p, e) = i := by
    intro e i
    obtain ⟨t, ht'⟩ := hne' (!e) i
    obtain ⟨p, hp⟩ := (hR.crossings.2 _).2 ⟨hαu ▸ ht'.1, hβu ▸ ht'.2⟩
    refine ⟨p, by_contra fun hne => ?_⟩
    have hi := F.core_mem_circle (!e) i t
    rw [← hp] at hi
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hR.circles p
    cases e
    · exact disjoint_left.1 (hαd hne) ((hra _).subset ⟨u, hu⟩) hi
    · exact disjoint_left.1 (hβd hne) ((hrb _).subset ⟨v, hv⟩) hi
  obtain ⟨arc, C⟩ := exists_cellModel_of_embedding hι hr hd hA hB hR hmeet
  have hbase' : range (ownSystem H c).base = {w} := by
    rw [← hw]
    show range (Fin.append c.base Fin.elim0) = range c.base
    rw [Fin.append_elim0]
    try exact (finCongr (Nat.add_zero _)).surjective.range_comp c.base
  obtain ⟨σ, hσ⟩ := exists_isSystemCode_of_cellModel F hαu hβu hbase' C
  -- functions without jumps along one family vanish
  have hgood : IsRigidBase edge P := by
    refine ⟨fun d => ?_, hbs, fun e f hf hz hj => ?_⟩
    · rw [hσ.reads.mem_iff, hσ.reads.mem_iff]
      cases hd' : endColour d
      · rw [hσ.reads.lower d hd', F.toSquareMap.marked_sA]
      · rw [hσ.reads.upper d hd', F.toSquareMap.marked_sB]
    by_contra hne
    obtain ⟨d₀, hd₀⟩ := Function.ne_iff.1 hne
    have hT₁ : ∀ b, ∀ y ∈ ({y | f (σ.symm y) ≠ 0} : Set (ownSystem H c).Dart),
        F.edgeStep b y ∈ ({y | f (σ.symm y) ≠ 0} : Set (ownSystem H c).Dart) := by
      intro b y hy
      obtain ⟨d, rfl⟩ := σ.surjective y
      simp only [mem_ofPred_eq, σ.symm_apply_apply] at hy ⊢
      -- a step of the map is a step along the boundary or one back
      have hback : ∀ s : (ownSystem H c).Dart → (ownSystem H c).Dart, (∀ z, s (s z) = z) →
          ∀ u, σ (faceNext edge u) = s (σ u) →
          f (σ.symm (s (σ (faceNext edge u)))) = f (faceNext edge u) := fun s hs u hu => by
        rw [hu, hs, σ.symm_apply_apply, hf]
      cases hd' : endColour d <;> cases b
      · obtain ⟨u, rfl⟩ : ∃ u, faceNext edge u = d :=
          ⟨_, Gadget.faceNext_facePrev hc d⟩
        rw [hback _ (F.involutive_edgeStep false) u (hσ.reads.upper u (by
          rwa [endColour_faceNext hc, Bool.not_eq_false'] at hd'))]
        exact hy
      · rw [show F.edgeStep true (σ d) = _ from (hσ.reads.lower d hd').symm, σ.symm_apply_apply,
          hf]
        exact hy
      · rw [show F.edgeStep false (σ d) = _ from (hσ.reads.upper d hd').symm, σ.symm_apply_apply,
          hf]
        exact hy
      · obtain ⟨u, rfl⟩ : ∃ u, faceNext edge u = d :=
          ⟨_, Gadget.faceNext_facePrev hc d⟩
        rw [hback _ (F.involutive_edgeStep true) u (hσ.reads.lower u (by
          rwa [endColour_faceNext hc, Bool.not_eq_true'] at hd'))]
        exact hy
    have hT₂ : ∀ y ∈ ({y | f (σ.symm y) ≠ 0} : Set (ownSystem H c).Dart),
        (ownSystem H c).flipDart (!e) y ∈ ({y | f (σ.symm y) ≠ 0} : Set (ownSystem H c).Dart) := by
      intro y hy
      obtain ⟨⟨p, j⟩, rfl⟩ := σ.surjective y
      simp only [mem_ofPred_eq, σ.symm_apply_apply] at hy ⊢
      have hstep : ∀ d : Fin m × ZMod 4, endColour d = e → f (d.1, d.2 + 3) = f d := fun d hd' => by
        rw [← hj d hd', ← hf (edge d), faceNext, hc.edge_edge]
        have : ∀ j : ZMod 4, j + 3 = j - 1 := by decide
        rw [this]
      have h4 : ∀ j : ZMod 4, j + 1 + 3 = j := by decide
      have hA' := hσ.reads.fA_eq (p, j)
      have hB' := hσ.reads.fB_eq (p, j)
      cases e <;> cases hd' : endColour (p, j) <;> simp only [hd', cond_true, cond_false] at hA' hB' <;>
        simp only [Bool.not_false, Bool.not_true]
      · rw [show (ownSystem H c).flipDart true (σ (p, j)) = _ from hA', σ.symm_apply_apply,
          hstep (p, j) hd']
        exact hy
      · rw [show (ownSystem H c).flipDart true (σ (p, j)) = _ from hA', σ.symm_apply_apply]
        have := hstep (p, j + 1) (by rw [(endColour_add p j).1, hd']; rfl)
        simp only [h4] at this
        rwa [← this]
      · rw [show (ownSystem H c).flipDart false (σ (p, j)) = _ from hB', σ.symm_apply_apply]
        have := hstep (p, j + 1) (by rw [(endColour_add p j).1, hd']; rfl)
        simp only [h4] at this
        rwa [← this]
      · rw [show (ownSystem H c).flipDart false (σ (p, j)) = _ from hB', σ.symm_apply_apply,
          hstep (p, j) hd']
        exact hy
    obtain ⟨y, hy, hmark⟩ := F.exists_based_dart e hdense
      (fun R _ => h.polygons.isDisc R) hw' (hbase e) {y | f (σ.symm y) ≠ 0}
      ⟨σ d₀, by simpa using hd₀⟩ hT₁ hT₂
    exact hy (hz _ ((hσ.reads.mem_iff _).2 (by rw [σ.apply_symm_apply]; exact hmark)))
  have ha' : ∀ i, IsEmbedding (a i) ∧ range (a i) = H.curves.alpha i := fun i =>
    ⟨(ha i).1, by rw [hra, h.alpha_eq]⟩
  by_cases hhand : ∀ y, endColour (σ.symm y) = F.toSquareMap.parity y
  · exact ⟨a, b, w, m, edge, circ, P, pt, χ, arc, σ, ha', hrb, hσ, hc, hgood, hadm, hmeet, hhand⟩
  push Not at hhand
  obtain ⟨y₀, hy₀⟩ := hhand
  refine ⟨a, b, w, m, mirrorEdge edge, circ, mirrorBase P, pt, _, _, _, ha', hrb, hσ.mirror hc,
    isDartCode_mirror hc, hgood.mirror hc, (isAdmissibleCode_mirror hc.edge_edge).2 hadm, hmeet,
    fun y => ?_⟩
  have := mt (hσ.reads.parity_eq_iff hc hcov hone y y₀).1 hy₀
  refine (ReadsAs.mirror_colour (M := F.toSquareMap) (σ := σ) y).trans ?_
  revert this
  cases endColour (σ.symm y) <;> cases F.toSquareMap.parity y <;> simp

variable {n m : ℕ} {a b : Fin n → Circle → H.surface} {w : H.surface}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin n}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.surface}
  {χ : Fin m → OpenPartialHomeomorph (univ : Set H.surface) ℂ}
  {arc : Fin m × ZMod 4 → ℝ → H.surface} {σ : Fin m × ZMod 4 ≃ (ownSystem H c).Dart}

/-- **The strips of the kept squares**: the right strand starts at the first corner. -/
theorem exists_strips (h : K.IsKept c F O) (hC : IsSystemCode F a b w edge circ P pt χ arc σ)
    (hc : IsDartCode edge circ) (hhand : ∀ y, endColour (σ.symm y) = F.toSquareMap.parity y)
    (x : X) :
    ∃ (o : Fin m × ZMod 4) (L k N : ℕ), IsStrip hc o P L k N ∧
      σ o = O ((ownSystem H H.curves).flipDart true (K.corner x)) ∧
      σ (pos hc o k) = O (K.frame.edgeStep false (K.corner x)) := by
  have hσ₁ : ∀ d d', (σ d).1 = (σ d').1 ↔ d.1 = d'.1 := fun d d' => by
    rw [Subtype.ext_iff, hC.point, hC.point]
    exact hC.cells.readOff.crossings.1.eq_iff
  have he := SquareMap.sA_sB_comm (M := K.frame.toSquareMap) (K.square x).2
  obtain ⟨o, L, k, N, hs, ⟨h₁, h₂, -⟩ | ⟨h₁, -, -⟩⟩ := exists_isStrip_of_keptSquare hC.reads hσ₁ hc
    h.samePlaces (h.stack x) (h.first_rung x) (h.last_rung x) (h.first_marked x) (h.last_marked x)
    ⟨(K.rung_ends x _ (Or.inl rfl)).1, (K.corners_ne x).1, (K.corners_ne x).2⟩ (K.parallel x)
  · exact ⟨o, L, k, N, hs, h₁, h₂⟩
  · -- the other strand would start at a dart of the wrong parity
    exfalso
    have e := hhand (σ o)
    rw [σ.symm_apply_apply, hs.colour, h₁, h.samePlaces.parity_eq] at e
    rw [show (ownSystem H H.curves).flipDart true (K.frame.edgeStep false (K.corner x)) =
      K.frame.toSquareMap.fA (K.frame.toSquareMap.sB (K.corner x)) from rfl,
      K.frame.toSquareMap.parity_fA, K.frame.toSquareMap.parity_sB, K.parity_corner] at e
    simp at e

/-- A crosscut of the first square of the strip of a kept square is a crosscut of the square. -/
theorem cut_mem_of_isResolution (h : K.IsKept c F O)
    (hC : IsSystemCode F a b w edge circ P pt χ arc σ) {hc : IsDartCode edge circ} {x : X}
    {o : Fin m × ZMod 4} {L k N : ℕ} {γ : ℝ → H.surface} {t₀ t₁ : ℝ}
    (hR : IsResolution univ (uncurry a) (uncurry b) w P pt χ arc hc o L k N γ t₀ t₁)
    (h₁ : σ o = O ((ownSystem H H.curves).flipDart true (K.corner x)))
    (h₂ : σ (pos hc o k) = O (K.frame.edgeStep false (K.corner x))) :
    γ 0 ∈ K.frame.edgeArc true (K.corner x) \ (ownSystem H H.curves).crossings ∧
      γ 1 ∈ K.frame.edgeArc true (K.frame.edgeStep false (K.corner x)) \
        (ownSystem H H.curves).crossings ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈
        (ownSystem H H.curves).regionSet (dartRegion K.frame.isTransverse (K.corner x)) := by
  obtain ⟨hsub, hA₀, hA₁⟩ := h.square_subset K.numBasepoints_eq x
  have hoff : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, arc d t ∉ (ownSystem H H.curves).crossings :=
    fun d t ht hp => hC.cells.arc_notMem d t ht ((hC.cells.readOff.crossings.2 _).2
      ⟨hC.lower ▸ (h.mem_crossings hp).1, hC.upper ▸ (h.mem_crossings hp).2⟩)
  have hcol : endColour (pos hc o k) = false :=
    (Gadget.colour_pos hc o k).trans hR.strip.colour
  refine ⟨⟨?_, hR.zero ▸ hoff _ _ hR.mem₀⟩, ⟨?_, hR.one ▸ hoff _ _ hR.mem₁⟩, fun t ht => ?_⟩
  · refine hA₀ (CurveFrame.edgeArc_flipDart_subset true _ ?_)
    have := hC.arc_mem o ⟨t₀, hR.mem₀, rfl⟩
    rw [hR.strip.colour, h₁, h.samePlaces.flipDart] at this
    exact hR.zero ▸ this
  · refine hA₁ ?_
    have := hC.arc_mem (pos hc o k) ⟨t₁, hR.mem₁, rfl⟩
    rw [hcol, h₂] at this
    exact hR.one ▸ this
  · refine hsub ?_
    have := hC.cornerRegion_subset _ (hR.inner t ht)
    rw [Gadget.corner_zero, h₂, ← show F.edgeStep false (O (K.corner x)) =
      O (K.frame.edgeStep false (K.corner x)) from h.first_rung x,
      CurveFrame.dartRegion_edgeStep] at this
    exact this

end CutSquares

end FloerAnalysis.BDC

end
