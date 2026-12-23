/-
Ribbon graphs in a 3-manifold with all their ribbons reversed.
-/
import Canon.Lemmas.CGP.Keychain.Value
import Canon.Lemmas.CGP.ReversedRibbons.Reverse
import Canon.Lemmas.Manifold3.ReversedSurgery
import Canon.Lemmas.RibbonGraph.LegsOnCoupon

/-!
# Ribbon graphs in a manifold with reversed ribbons

The ribbons of a closed ribbon diagram are reversed by `CGP.ReversedRibbons.reverse`.  Where two
diagrams are placed in a manifold with one figure, the reversed diagrams have one figure too.  So
the ribbons of a ribbon graph in a manifold can be reversed, in any of its drawings, and a surgery
presentation of the graph gives one of the reversed graph.

## Main definitions

* `CGP.ReversedRibbons.IsPlacement`: a part of a diagram with all its coupons, in a manifold.
* `CGP.ReversedRibbons.reverseDrawing`: a drawing of a ribbon graph with all its ribbons reversed.

## Main results

* `CGP.ReversedRibbons.graph_reverseDrawing_congr`: the reversed graph does not depend on the
  drawing.
* `CGP.ReversedRibbons.isSurgeryPresentation_reverse`: surgery presentations of a reversed graph.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped Manifold ContDiff

noncomputable section

namespace CGP.ReversedRibbons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D] [BraidedCategory D]
  {θD : 𝟭 D ≅ 𝟭 D} (hθD : TensorCat.IsRibbon θD) (F : C ⥤ D) [F.Monoidal] {c : C → D}
  (ι : ∀ V, F.obj V ≅ (c V)ᘁ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {T T' : Diagram (Boundary.empty : Boundary C) Boundary.empty}

omit [BraidedCategory D] in
/-- The points of a reversed ribbon. -/
theorem image_strand_reverseWith (k : (reverseGraph T.graph).Colouring D)
    (r : Fin T.graph.ribbons) : (reverseWith T k).strand r '' Icc 0 1 = T.strand r '' Icc 0 1 := by
  refine Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, flipParam_mem_Icc hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, flipParam_mem_Icc hs, congrArg (T.strand r) (flipParam_flipParam _ s)⟩

/-- The points of a ribbon of the reversed diagram with replaced colours. -/
theorem image_strand_reverse (r : Fin T.graph.ribbons) :
    (reverse hθD F ι T).strand r '' Icc 0 1 = T.strand r '' Icc 0 1 :=
  image_strand_reverseWith (reverseColouring hθD F ι T.graph T.colouring) r

/-- A reversed diagram has the same points. -/
theorem support_reverse : (reverse hθD F ι T).support = T.support :=
  congrArg₂ (· ∪ ·) (iUnion_congr fun r => image_strand_reverse hθD F ι r) rfl

/-- The part of the figure of a diagram in the set `N`: its ribbons there, and its coupons. -/
def partFigure {K : Type*} [Category K] [MonoidalCategory K] [RightRigidCategory K]
    (T : Diagram (Boundary.empty : Boundary K) Boundary.empty) (N : Set (ℝ × ℝ × ℝ)) : Figure K :=
  ({z ∈ T.figure.1 | z.1 ∈ N}, T.figure.2)

/-- The map `ψ` places in a manifold the part of a diagram in the set `N`, which contains its
coupons: on `N` it is injective and has an injective differential. -/
structure IsPlacement (I : ModelWithCorners ℝ E H)
    (T : Diagram (Boundary.empty : Boundary C) Boundary.empty) (N : Set (ℝ × ℝ × ℝ))
    (ψ : ℝ × ℝ × ℝ → M) : Prop where
  plaque_mem : ∀ k, ∀ q ∈ unitSquare, T.plaque k q ∈ N
  injOn : InjOn ψ N
  mdifferentiableAt : ∀ p ∈ N, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p
  injective_mfderiv : ∀ p ∈ N, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p)

variable {N N' : Set (ℝ × ℝ × ℝ)} {ψ ψ' : ℝ × ℝ × ℝ → M}

omit [IsManifold I ∞ M] in
/-- The ribbons of a reversed diagram in a manifold. -/
theorem image_partFigure_reverse_fst :
    (Figure.image I ψ (partFigure (reverse hθD F ι T) N)).1 =
      (fun z => ⟨z.1, -z.2.1, z.2.2.1, c z.2.2.2⟩) '' (Figure.image I ψ (partFigure T N)).1 := by
  have h : (partFigure (reverse hθD F ι T) N).1 =
      (fun z => (z.1, -z.2.1, z.2.2.1, c z.2.2.2)) '' (partFigure T N).1 := by
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨hz, hn⟩
      obtain ⟨y, hy, rfl⟩ := (strandFigure_reverse hθD F ι).le hz
      exact ⟨y, ⟨hy, hn⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
      exact ⟨(strandFigure_reverse hθD F ι).ge ⟨y, hy, rfl⟩, hn⟩
  simp only [Figure.image, h, image_image]
  exact image_congr fun z _ => congrArg
    (fun τ => (⟨ψ z.1, τ, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 z.2.2.1, c z.2.2.2⟩ :
      Σ x : M, TangentSpace I x × TangentSpace I x × D))
    (ContinuousLinearMap.map_neg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1) z.2.1)

/-- Two coupons of diagrams that are placed in a manifold with one figure have the same legs when
they are the same coupon there. -/
theorem legEnds_eq_of_isSameCoupon (hψ : IsPlacement I T N ψ) (hψ' : IsPlacement I T' N' ψ')
    (h : Figure.image I ψ (partFigure T N) = Figure.image I ψ' (partFigure T' N'))
    {k : Fin T.graph.coupons} {k' : Fin T'.graph.coupons}
    (hk : IsSameCoupon (ψ ∘ unitSquare.domRestrict (T.plaque k))
      (ψ' ∘ unitSquare.domRestrict (T'.plaque k'))) (top : Bool) :
    legEnds T'.graph T'.colouring.ribbon k' top = legEnds T.graph T.colouring.ribbon k top := by
  refine Diagram.map_legs_eq_of_isSameCoupon (g := id) hk (hψ.plaque_mem k) hψ.injOn
    (hψ'.plaque_mem k') hψ'.injOn
    (fun q hq => ⟨hψ.mdifferentiableAt _ (hψ.plaque_mem k q hq),
      hψ.injective_mfderiv _ (hψ.plaque_mem k q hq)⟩)
    (fun q hq => hψ'.mdifferentiableAt _ (hψ'.plaque_mem k' q hq))
    (fun z hz hn _ => ?_) (fun z hz hn _ => ?_) top
  · obtain ⟨y, hy, e⟩ := (congrArg Prod.fst h).le ⟨z, ⟨hz, hn⟩, rfl⟩
    exact ⟨y, hy.1, hy.2, congrArg Sigma.fst e⟩
  · obtain ⟨y, hy, e⟩ := (congrArg Prod.fst h).ge ⟨z, ⟨hz, hn⟩, rfl⟩
    refine ⟨y, hy.1, hy.2, congrArg Sigma.fst e, ?_, ?_⟩
    · exact congrArg (fun w : Σ x : M, TangentSpace I x × TangentSpace I x × C => (w.2.1 : E)) e
    · exact congrArg (fun w : Σ x : M, TangentSpace I x × TangentSpace I x × C => w.2.2.2) e

/-- The coupons of a reversed diagram in a manifold. -/
theorem image_partFigure_reverse_snd_subset (hψ : IsPlacement I T N ψ)
    (hψ' : IsPlacement I T' N' ψ')
    (h : Figure.image I ψ (partFigure T N) = Figure.image I ψ' (partFigure T' N')) :
    (Figure.image I ψ (partFigure (reverse hθD F ι T) N)).2 ⊆
      (Figure.image I ψ' (partFigure (reverse hθD F ι T') N')).2 := by
  rintro w ⟨_, ⟨k, rfl⟩, hw, hs⟩
  have hk : (ψ ∘ unitSquare.domRestrict (T.plaque k), Arrow.mk (T.colouring.coupon k)) ∈
      (Figure.image I ψ (partFigure T N)).2 := ⟨_, ⟨k, rfl⟩, rfl, IsSameCoupon.refl _⟩
  rw [h] at hk
  obtain ⟨_, ⟨k', rfl⟩, hcol, hsame⟩ := hk
  refine ⟨_, ⟨k', rfl⟩, hw.trans ((arrow_reverseColouring hθD F ι _ _ _).trans (Eq.trans ?_
    (arrow_reverseColouring hθD F ι _ _ _).symm)), hsame.trans hs⟩
  have hl := legEnds_eq_of_isSameCoupon hψ' hψ h.symm hsame
  refine arrow_turnHom_congr hθD F ι (hl false) (hl true) ?_
  exact (arrow_eqToHom_conj _ _ _).trans (hcol.trans (arrow_eqToHom_conj _ _ _).symm)

/-- **Reversed ribbons in a manifold.** Diagrams placed in a manifold with one figure have reversed
diagrams with one figure. -/
theorem image_partFigure_reverse_congr (hψ : IsPlacement I T N ψ) (hψ' : IsPlacement I T' N' ψ')
    (h : Figure.image I ψ (partFigure T N) = Figure.image I ψ' (partFigure T' N')) :
    Figure.image I ψ (partFigure (reverse hθD F ι T) N) =
      Figure.image I ψ' (partFigure (reverse hθD F ι T') N') :=
  Prod.ext ((image_partFigure_reverse_fst hθD F ι).trans ((congrArg _ (congrArg Prod.fst h)).trans
    (image_partFigure_reverse_fst hθD F ι).symm))
    ((image_partFigure_reverse_snd_subset hθD F ι hψ hψ' h).antisymm
      (image_partFigure_reverse_snd_subset hθD F ι hψ' hψ h.symm))

/-- A diagram in a set has all its figure there. -/
theorem partFigure_eq_figure {K : Type*} [Category K] [MonoidalCategory K] [RightRigidCategory K]
    {T : Diagram (Boundary.empty : Boundary K) Boundary.empty} (h : T.support ⊆ N) :
    partFigure T N = T.figure :=
  Prod.ext (sep_eq_self_iff_mem_true.2 fun _ hz =>
    h (T.support_eq_figure.ge (Or.inl (mem_image_of_mem _ hz)))) rfl

/-- The figure of the graph of a drawing. -/
theorem figure_graph_eq {K : Type*} [Category K] [MonoidalCategory K] [RightRigidCategory K]
    (P : InManifold.Drawing K o) :
    P.graph.figure = Figure.image I P.chart (partFigure P.diagram P.nhd) := by
  rw [partFigure_eq_figure P.support_subset_nhd]
  rfl

/-- A drawing with all its ribbons reversed. -/
def reverseDrawing (P : InManifold.Drawing C o) : InManifold.Drawing D o :=
  ⟨(reverse hθD F ι P.diagram, P.nhd, P.chart), P.2.1,
    (support_reverse hθD F ι).trans_subset P.2.2.1, P.2.2.2⟩

/-- A drawing places its diagram. -/
theorem isPlacement_drawing (P : InManifold.Drawing C o) :
    IsPlacement I P.diagram P.nhd P.chart where
  plaque_mem k q hq := P.support_subset_nhd (Or.inr (mem_iUnion.2 ⟨k, q, hq, rfl⟩))
  injOn := P.injOn_chart
  mdifferentiableAt p hp := (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp))
    |>.mdifferentiableAt (by simp)
  injective_mfderiv p hp := by
    obtain ⟨A, hA, -⟩ := P.preservesAt_chart p hp
    exact fun v w h => A.injective ((hA v).trans (h.trans (hA w).symm))

/-- **The reversed graph does not depend on the drawing.** -/
theorem graph_reverseDrawing_congr {P Q : InManifold.Drawing C o} (h : P.graph = Q.graph) :
    (reverseDrawing hθD F ι P).graph = (reverseDrawing hθD F ι Q).graph :=
  InManifold.ext_figure ((figure_graph_eq (reverseDrawing hθD F ι P)).trans
    ((image_partFigure_reverse_congr hθD F ι (isPlacement_drawing P) (isPlacement_drawing Q)
      ((figure_graph_eq P).symm.trans ((congrArg _ h).trans (figure_graph_eq Q)))).trans
        (figure_graph_eq (reverseDrawing hθD F ι Q)).symm))

section Surgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {κ : Fin n → Fin T.graph.ribbons}

/-- A surgery presentation places the part of its diagram off the link. -/
theorem isPlacement_isSurgeryPresentation {G : InManifold C o}
    (h : IsSurgeryPresentation Tb φ T κ G) :
    IsPlacement I T {p | ∀ i s, p ≠ T.strand (κ i) s} (φ ∘ sphereChart) := by
  obtain ⟨hφ, -, hκ, -⟩ := h
  have hL : ∀ p ∈ {p | ∀ i s, p ≠ T.strand (κ i) s}, sphereChart p ∈ L.complement := fun p hp =>
    sphereChart_mem_complement_of_forall_ne (fun i => (hκ i).2.2) hp
  refine ⟨fun k q hq i s e => ?_, hφ.injOn.comp sphereChart_injective.injOn hL, fun p hp =>
    (contMDiffAt_comp_sphereChart hφ (hL p hp)).1.mdifferentiableAt (by simp), fun p hp => ?_⟩
  · have hs := (T.annular_periodic (κ i) (hκ i).1).1.sub_int_mul_eq (x := s) ⌊s⌋
    rw [mul_one] at hs
    obtain ⟨e', top', hb, -⟩ := T.strand_plaque (κ i) k (s - ⌊s⌋) q
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ hq (hs.trans e.symm)
    exact Bool.false_ne_true ((T.annular_eq_false_of_mem_legs hb).symm.trans (hκ i).1)
  · obtain ⟨A, hA, -⟩ := (contMDiffAt_comp_sphereChart hφ (hL p hp)).2
    exact fun v w h => A.injective ((hA v).trans (h.trans (hA w).symm))

omit [BraidedCategory D] in
/-- A surgery presentation with all its ribbons reversed, also those over the link, presents every
graph with the right figure. -/
theorem isSurgeryPresentation_reverseWith {G : InManifold C o} {G' : InManifold D o}
    (h : IsSurgeryPresentation Tb φ T κ G) {k : (reverseGraph T.graph).Colouring D}
    (hG : G'.figure = Figure.image I (φ ∘ sphereChart)
      (partFigure (reverseWith T k) {p | ∀ i s, p ≠ T.strand (κ i) s})) :
    IsSurgeryPresentation Tb.rev φ (reverseWith T k) κ G' := by
  obtain ⟨hmap, hinj, hann, -⟩ := h
  have hf : ∀ i s, flipParam (T.graph.annular (κ i)) s = 1 - s := fun i s => by
    rw [(hann i).1, flipParam_true]
  refine ⟨hmap.rev, hinj, fun i => ⟨(hann i).1, ?_, ?_⟩, hG.trans ?_⟩
  · change (T.graph.annular (κ i) == T.graph.dir (κ i)) = true
    rw [(hann i).1, (hann i).2.1]
    rfl
  · obtain ⟨ε, hε, h1⟩ := (hann i).2.2
    refine ⟨ε, hε, fun s a ha => ?_⟩
    change sphereChart (T.strand (κ i) (flipParam (T.graph.annular (κ i)) s) +
      (a * ε) • T.framing (κ i) (flipParam (T.graph.annular (κ i)) s)) =
        Tb i (-(2 * Real.pi * s), (starRingEnd ℂ) a)
    rw [hf, h1 (1 - s) a ha, Complex.conj_ofReal, ← Tb.periodic i (-(2 * Real.pi * s))]
    congr 2
    ring
  · have e : ({p | ∀ i s, p ≠ (reverseWith T k).strand (κ i) s} : Set (ℝ × ℝ × ℝ)) =
        {p | ∀ i s, p ≠ T.strand (κ i) s} := by
      refine Set.ext fun p => forall_congr' fun i => ⟨fun h s => ?_, fun h s => h _⟩
      have h1 := h (1 - s)
      change p ≠ T.strand (κ i) (flipParam (T.graph.annular (κ i)) (1 - s)) at h1
      rwa [hf, sub_sub_cancel] at h1
    rw [← e]
    rfl

/-- **Surgery presentations of a reversed graph.** A surgery presentation with all its ribbons
reversed, also those over the link, presents the graph with all its ribbons reversed. -/
theorem isSurgeryPresentation_reverse {P : InManifold.Drawing C o}
    (h : IsSurgeryPresentation Tb φ T κ P.graph) :
    IsSurgeryPresentation Tb.rev φ (reverse hθD F ι T) κ (reverseDrawing hθD F ι P).graph :=
  isSurgeryPresentation_reverseWith h ((figure_graph_eq (reverseDrawing hθD F ι P)).trans
    (image_partFigure_reverse_congr hθD F ι (isPlacement_drawing P)
      (isPlacement_isSurgeryPresentation h) ((figure_graph_eq P).symm.trans h.2.2.2)))

end Surgery

end CGP.ReversedRibbons
