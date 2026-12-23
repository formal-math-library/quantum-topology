/-
Paths of embeddings of the plane and the values of the diagrams that they move.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Reframe
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation
import Canon.Lemmas.RibbonGraph.Lanes
import Canon.Lemmas.RibbonGraph.MovingHomotopy
import Canon.Lemmas.RibbonGraph.Surface.IsotopicEmbeddings
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Strands

/-!
# Diagrams moved along a path of the plane

A smooth path of embeddings of an open set of the plane into the square, starting at the identity,
carries a diagram of the cube over this set to a diagram between the moved boundaries.  When the
moved ends are centred again and the framings at the ends keep a positive first coordinate on the
way and end pointing at the viewer, the lanes of the moved ends intertwine the values of the two
diagrams: figures do not see the lengths of framings.

## Main definitions

* `FieldTheoryResults.Orbifold.planeLift`: a map of the plane at every height.
* `FieldTheoryResults.Orbifold.IsPlanePath`: the paths.

## Main results

* `FieldTheoryResults.Orbifold.IsPlanePath.exists_track`: the lanes of the moved points of a boundary.
* `FieldTheoryResults.Orbifold.IsPlanePath.exists_moved`: the moved diagram and the two composites.
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace RibbonGraphB
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A map of the plane at every height. -/
def planeLift (g : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((g (p.1, p.2.1)).1, (g (p.1, p.2.1)).2, p.2.2)

/-- A smooth path of embeddings of an open set of the plane into the square, from the identity. -/
structure IsPlanePath (U : Set (ℝ × ℝ)) (P : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => P z.1 z.2) (univ ×ˢ U)
  zero : ∀ q ∈ U, P 0 q = q
  mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ U, P t q ∈ openSquare
  injOn : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (P t) U
  det_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ U, 0 < (fderiv ℝ (P t) q).det

/-- The points of a boundary that a path of the plane carries to centred points, with a positive
first coordinate of the framing on the way and, at the end, no other coordinate. -/
def MovesCentred {C : Type u} (U : Set (ℝ × ℝ)) (P : ℝ → ℝ × ℝ → ℝ × ℝ) (A : Boundary C) : Prop :=
  ∀ a ∈ A.pts, a.1 ∈ U ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < (fderiv ℝ (P t) a.1 (1, 0)).1) ∧
    (P 1 a.1).1 = 1 / 2 ∧ (fderiv ℝ (P 1) a.1 (1, 0)).2 = 0

variable {C : Type u} {U : Set (ℝ × ℝ)} {P : ℝ → ℝ × ℝ → ℝ × ℝ}

/-- The time of the lanes is smooth, in the unit interval, and rests near the ends. -/
theorem time_facts : ContDiff ℝ ∞ SkeinCat.traced.time ∧
    (∀ t, SkeinCat.traced.time t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t ≤ (1 / 3 : ℝ), SkeinCat.traced.time t = 0) ∧
    ∀ t, (2 / 3 : ℝ) ≤ t → SkeinCat.traced.time t = 1 :=
  ⟨SkeinCat.traced.contDiff_time, SkeinCat.traced.time_mem_Icc,
    fun _ h => SkeinCat.traced.time_of_le h, fun _ h => SkeinCat.traced.time_of_ge h⟩

/-- The image of a moving point depends smoothly on the time. -/
theorem IsPlanePath.contDiff_apply (hP : IsPlanePath U P) {q : ℝ × ℝ} (hq : q ∈ U) :
    ContDiff ℝ ∞ fun t => P t q :=
  contDiffOn_univ.1 (hP.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ _ => ⟨mem_univ _, hq⟩)

/-- The differential along the first direction depends smoothly on the time. -/
theorem IsPlanePath.contDiff_fderiv_apply (hP : IsPlanePath U P) {q : ℝ × ℝ} (hq : q ∈ U) :
    ContDiff ℝ ∞ fun t => fderiv ℝ (P t) q (1, 0) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  exact ((hP.smooth.contDiffAt ((isOpen_univ.prod hP.isOpen).mem_nhds ⟨mem_univ t, hq⟩)).fderiv
    (f := fun t q => P t q) contDiffAt_const (by simp)).clm_apply contDiffAt_const

/-- **The lanes of the moved points of a boundary.** -/
theorem IsPlanePath.exists_track (hP : IsPlanePath U P) {A : Boundary C}
    (h : MovesCentred U P A) (hA : A.IsCentred) {k : ℕ}
    {a : Fin k → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : range a = A.pts)
    (hinj : Function.Injective a) :
    ∃ L : Lanes k, ∀ i t, L.pos i t = P (SkeinCat.traced.time t) (a i).1 := by
  obtain ⟨hc, hmem, h0, h1⟩ := time_facts
  have hU : ∀ i, (a i).1 ∈ U := fun i => (h _ (ha ▸ mem_range_self i)).1
  refine ⟨{
    pos := fun i t => P (SkeinCat.traced.time t) (a i).1
    contDiff_pos := fun i => (hP.contDiff_apply (hU i)).comp hc
    pos_mem := fun i t => hP.mem _ (hmem t) _ (hU i)
    pos_injective := fun i j t e => hinj (A.position_injective _ (ha ▸ mem_range_self i) _
      (ha ▸ mem_range_self j) (hP.injOn _ (hmem t) (hU i) (hU j) e))
    const_near := ⟨1 / 3, by norm_num, fun i t =>
      ⟨fun ht => by rw [h0 t ht, h0 0 (by norm_num)],
        fun ht => by rw [h1 t (by linarith), h1 1 (by norm_num)]⟩⟩
    fst_zero := fun i => by
      rw [h0 0 (by norm_num), hP.zero _ (hU i)]
      exact (hA _ (ha ▸ mem_range_self i)).1
    fst_one := fun i => by
      rw [h1 1 (by norm_num)]
      exact (h _ (ha ▸ mem_range_self i)).2.2.1 }, fun _ _ => rfl⟩

variable [Category.{v} C]

/-- Reading a figure in the plane times the line loses nothing. -/
theorem figure_toSurface_injective : Function.Injective (Figure.toSurface (C := C)) := by
  intro S T e
  refine Prod.ext ((Function.Injective.image_injective fun z z' h => ?_) (congrArg Prod.fst e))
    ((Function.Injective.image_injective fun z z' h => ?_) (congrArg Prod.snd e))
  · exact Prod.ext (surfacePt_injective (congrArg Prod.fst h)) (congrArg (fun w => w.2) h)
  · exact Prod.ext (funext fun q => surfacePt_injective (congrFun (congrArg Prod.fst h) q))
      (congrArg (fun w => w.2) h)

/-- Moving every height by one map of the plane, read in the plane times the line. -/
theorem toSurface_map_planeLift (T : Figure C) {g : ℝ × ℝ → ℝ × ℝ} (hg : Differentiable ℝ g) :
    (T.map (planeLift g)).toSurface = T.toSurface.map g := by
  have hd : ∀ p v : ℝ × ℝ × ℝ, fderiv ℝ (planeLift g) p v =
      mapDeriv g (p.1, p.2.1) v := fun p v => by
    have hπ : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt
    have hh := (hg _).hasFDerivAt.comp p hπ
    have hz : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    rw [(hh.fst.prodMk (hh.snd.prodMk hz)).fderiv (f := planeLift g), mapDeriv, mfderiv_eq_fderiv]
    rfl
  refine Prod.ext ?_ ?_
  · simp only [Figure.map, Figure.toSurface, SurfaceFigure.map, image_image]
    refine image_congr fun z _ => ?_
    rw [hd, hd]
    rfl
  · simp only [Figure.map, Figure.toSurface, SurfaceFigure.map, image_image]
    rfl

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A diagram of the cube over an open set of the plane is a diagram over this set. -/
theorem exists_restrict {A B : Boundary C} (D : Diagram A B) {W : Opens (ℝ × ℝ)}
    (hD : ∀ p ∈ D.support, ((p.1, p.2.1) : ℝ × ℝ) ∈ W) :
    ∃ (X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C) (S : SurfaceDiagram W X Y),
      X.pts = A.toSurface.pts ∧ Y.pts = B.toSurface.pts ∧ S.figure = D.figure.toSurface := by
  have hface : ∀ (top : Bool), ∀ a ∈ (if top then B else A).pts, a.1 ∈ W := fun top a ha => by
    obtain ⟨b, -, e⟩ := D.boundary_covered top a ha
    have := hD _ (D.strand_mem_support b.1 (level_mem_Icc b.2))
    rwa [e] at this
  let X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C :=
    { A.toSurface with mem_surface := by rintro _ ⟨a, ha, rfl⟩; exact hface false a ha }
  let Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C :=
    { B.toSurface with mem_surface := by rintro _ ⟨a, ha, rfl⟩; exact hface true a ha }
  let T := D.toSurface
  have hpl : ∀ (c : Fin D.graph.coupons), ∀ q ∈ unitSquare, D.plaque c q ∈ D.support :=
    fun c q hq => D.plaque_mem_support c hq
  refine ⟨X, Y,
    { graph := T.graph
      colouring := T.colouring
      strand := T.strand
      framing := T.framing
      plaque := T.plaque
      boundary_covered := fun top a ha => T.boundary_covered top a (by cases top <;> exact ha)
      plaque_upward := T.plaque_upward
      strand_contMDiff := T.strand_contMDiff
      framing_contMDiff := T.framing_contMDiff
      plaque_contMDiff := T.plaque_contMDiff
      framing_independent := T.framing_independent
      plaque_immersion := T.plaque_immersion
      annular_periodic := T.annular_periodic
      strand_injective := T.strand_injective
      plaque_injective := T.plaque_injective
      strand_plaque := T.strand_plaque
      legs_attached := T.legs_attached
      strand_mem := fun r s hs h => ⟨hD _ (D.strand_mem_support r hs), (T.strand_mem r s hs h).2⟩
      plaque_mem := fun c q hq => ⟨hD _ (hpl c q hq), (T.plaque_mem c q hq).2⟩
      free_end := fun b hb => by
        obtain ⟨top, a, ha, h⟩ := T.free_end b hb
        exact ⟨top, a, by cases top <;> exact ha, h⟩ },
    rfl, rfl, D.figure_toSurface⟩

/-- **Strands traced by a path are the moving points**: the image of the vertical ribbons over
some points. -/
theorem figure_mapLevel_verticals_eq {W : Opens (ℝ × ℝ)} {f : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hf : IsEmbeddingIsotopy f W openSquareOpens) {k : ℕ} (M : MovingPoints (Fin k) C)
    {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} (p v : Fin k → ℝ × ℝ)
    (hX : X.pts = range fun i =>
      ((⟨p i, v i⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), M.colour i, M.dir i))
    (hpos : ∀ i t, M.pos i t = f (SkeinCat.traced.time t) (p i))
    (hframe : ∀ i t, M.frame i t = fderiv ℝ (f (SkeinCat.traced.time t)) (p i) (v i)) :
    ((SurfaceDiagram.verticals X).mapLevel hf isLevelChange_time).figure =
      M.figure.toSurface := by
  have hvel : ∀ i t, spaceDeriv
      (fun h => levelMap f SkeinCat.traced.time id (p i, h)) t 1 = M.velocity i t := fun i t => by
    have e : (fun h => levelMap f SkeinCat.traced.time id (p i, h)) =
        fun h => (((M.curve i h).1, (M.curve i h).2.1), (M.curve i h).2.2) := funext fun h => by
      simp [levelMap, MovingPoints.curve, hpos]
    rw [e, spaceDeriv_plane ((M.contDiff_curve i).differentiable (by simp) t), ← M.deriv_curve]
    rfl
  have hmap : ∀ i t, mapDeriv (f (SkeinCat.traced.time t)) (p i) ((v i).1, (v i).2, 0) =
      M.normal i t := fun i t => by
    rw [mapDeriv, mfderiv_eq_fderiv]
    simp only [MovingPoints.normal, hframe]
    rfl
  have key : ∀ i (t y w : ℝ), spaceMapCLM (levelMap f SkeinCat.traced.time id) (p i, t)
      (y * (v i).1, y * (v i).2, w) = y • M.normal i t + w • M.velocity i t := fun i t y w => by
    rw [spaceMapCLM_levelMap_apply hf.contMDiff SkeinCat.traced.contDiff_time, hvel, hmap]
  rw [SurfaceDiagram.figure_mapLevel, SurfaceDiagram.isVertical_verticals X]
  refine Prod.ext ?_ ((image_empty _).trans (image_empty _).symm)
  ext z
  simp only [SurfaceFigure.across, SurfaceBoundary.cylinder, Figure.toSurface,
    MovingPoints.figure, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨b, hb, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ := hX ▸ hb
    refine ⟨_, ⟨i, t, ht, x, hx, y, hy, w, rfl⟩, Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
    · simp [levelMap, MovingPoints.curve, hpos]
    · have := key i t 0 (x * outward (M.dir i))
      simpa using this.symm
    · exact (key i t y w).symm
  · rintro ⟨_, ⟨i, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, hX ▸ mem_range_self i, t, ht, x, hx, y, hy, w, rfl⟩,
      Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
    · simp [levelMap, MovingPoints.curve, hpos]
    · have := key i t 0 (x * outward (M.dir i))
      simpa using this
    · exact key i t y w

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A diagram between boundaries with framings of other lengths gives one between the given
boundaries with the same figure. -/
theorem exists_figure_reframe {X Y : Boundary C} {μ : Bool → ℝ × ℝ → ℝ}
    (hμ : ∀ top x, 0 < μ top x)
    (D : Diagram (X.reframe (μ false) (hμ false)) (Y.reframe (μ true) (hμ true))) :
    ∃ D' : Diagram X Y, D'.figure = D.figure := by
  set ν : Bool → ℝ × ℝ → ℝ := fun top x => (μ top x)⁻¹
  have hν : ∀ top x, 0 < ν top x := fun top x => inv_pos.2 (hμ top x)
  have hback : ∀ (Z : Boundary C) top,
      (Z.reframe (μ top) (hμ top)).reframe (ν top) (hν top) = Z := fun Z top => by
    have hp : ((Z.reframe (μ top) (hμ top)).reframe (ν top) (hν top)).pts = Z.pts := by
      show (fun c => _) '' ((fun c => _) '' Z.pts) = Z.pts
      rw [image_image]
      refine (image_congr fun a _ => ?_).trans (image_id' _)
      simp [ν, smul_smul, inv_mul_cancel₀ (hμ top a.1).ne']
    rcases Z with ⟨pts, _, _, _, _⟩
    simp only [Boundary.reframe] at hp ⊢
    congr
  have := D.figure_reframe ν hν
  generalize D.reframe ν hν = D' at this
  revert D'
  rw [hback, hback]
  exact fun D' h => ⟨D', h⟩

include hθ in
/-- Two stacks over the open square that are isomorphic give equal composites of values. -/
theorem presentedVal_comp_of_surface {A A₁ B B₁ : Boundary C} (hA : A.IsCentred)
    (hA₁ : A₁.IsCentred) (hB : B.IsCentred) (hB₁ : B₁.IsCentred)
    {XA XA₁ XB XB₁ : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C}
    {μ : Bool → ℝ × ℝ → ℝ} (hμ : ∀ top x, 0 < μ top x) (eA : A.toSurface = XA)
    (eA₁ : (A₁.reframe (μ false) (hμ false)).toSurface = XA₁) (eB : B.toSurface = XB)
    (eB₁ : (B₁.reframe (μ true) (hμ true)).toSurface = XB₁)
    {T : SurfaceDiagram openSquareOpens XA XB}
    {M : SurfaceDiagram openSquareOpens XB XB₁} {M' : SurfaceDiagram openSquareOpens XA XA₁}
    {T' : SurfaceDiagram openSquareOpens XA₁ XB₁} {L E R : SurfaceDiagram openSquareOpens XA XB₁}
    (hL : T.IsStack M L) (hR : M'.IsStack T' R) (hLE : L.SpaceIsotopic E) (hE : E.figure = R.figure)
    {D : Diagram A B} (hD : D.figure.toSurface = T.figure) :
    ∃ (MA : Diagram A A₁) (D' : Diagram A₁ B₁) (MB : Diagram B B₁),
      MA.figure.toSurface = M'.figure ∧ MB.figure.toSurface = M.figure ∧
      D'.figure.toSurface = T'.figure ∧
      D.presentedVal hθ hA hB ≫ MB.presentedVal hθ hB hB₁ =
        MA.presentedVal hθ hA hA₁ ≫ D'.presentedVal hθ hA₁ hB₁ := by
  subst eA eA₁ eB eB₁
  have hfig : ∀ {X Y : Boundary C} (S : SurfaceDiagram openSquareOpens X.toSurface Y.toSurface),
      S.ofSurface.figure.toSurface = S.figure := fun S => by
    rw [← Diagram.figure_toSurface, show S.ofSurface.toSurface = S from
      Diagram.surfaceEquiv.right_inv S]
  -- the diagrams between the boundaries with the framings `(1, 0)`
  have hone : ∀ Z : Boundary C, Z.reframe (fun _ => 1) (fun _ => one_pos) = Z := fun Z => by
    have hp : (Z.reframe (fun _ => 1) fun _ => one_pos).pts = Z.pts := by
      show (fun c => _) '' Z.pts = Z.pts
      simp
    rcases Z with ⟨pts, _, _, _, _⟩
    simp only [Boundary.reframe] at hp ⊢
    congr
  have hright : ∀ {X Y : Boundary C} {f : ℝ × ℝ → ℝ} (hf : ∀ x, 0 < f x)
      (D₀ : Diagram X (Y.reframe f hf)), ∃ D' : Diagram X Y, D'.figure = D₀.figure := by
    intro X Y f hf D₀
    let ν : Bool → ℝ × ℝ → ℝ := fun top => bif top then f else fun _ => 1
    have key : ∀ X' : Boundary C, X' = X → ∀ D₁ : Diagram X (Y.reframe f hf),
        ∃ D' : Diagram X' (Y.reframe f hf), D'.figure = D₁.figure := by
      rintro _ rfl D₁
      exact ⟨D₁, rfl⟩
    obtain ⟨D₁, hD₁⟩ := key _ (hone X) D₀
    obtain ⟨D', hD'⟩ := exists_figure_reframe (μ := ν)
      (fun top x => by cases top <;> simp [ν, hf x]) D₁
    exact ⟨D', hD'.trans hD₁⟩
  choose φ hφ using hright (X := A) (Y := B₁) (hμ true)
  obtain ⟨MA, hMA⟩ := hright (hμ false) M'.ofSurface
  obtain ⟨MB, hMB⟩ := hright (hμ true) M.ofSurface
  obtain ⟨D', hD'⟩ := exists_figure_reframe hμ T'.ofSurface
  refine ⟨MA, D', MB, by rw [hMA, hfig], by rw [hMB, hfig], by rw [hD', hfig], ?_⟩
  have h₁ : T.ofSurface.IsStack MB (φ L.ofSurface) := by
    have := (Diagram.isStack_toSurface_iff T.ofSurface M.ofSurface L.ofSurface).1 hL
    simp only [Diagram.IsStack, hφ, hMB] at this ⊢
    exact this
  have h₂ : MA.IsStack D' (φ R.ofSurface) := by
    have := (Diagram.isStack_toSurface_iff M'.ofSurface T'.ofSurface R.ofSurface).1 hR
    simp only [Diagram.IsStack, hφ, hMA, hD'] at this ⊢
    exact this
  have hstep : ∀ D₀ D₁ : Diagram A (B₁.reframe (μ true) (hμ true)), (∃ H, D₀.IsIsotopy H D₁) →
      (φ D₀).IsotopicB (φ D₁) := by
    rintro D₀ D₁ ⟨H, hs, h0, hK, hmid, hlast⟩
    have hsupp : (φ D₀).support = D₀.support := Set.ext fun p => by
      rw [Diagram.mem_support_iff_figure, Diagram.mem_support_iff_figure, hφ]
    refine Or.inl ⟨H, hs, h0, hK, fun t ht => ⟨by rw [hsupp]; exact (hmid t ht).1, ?_⟩, by
      rw [hφ, hφ, hlast]⟩
    obtain ⟨E₀, hE₀⟩ := (hmid t ht).2
    exact ⟨φ E₀, by rw [hφ, hE₀, hφ]⟩
  have e₃ : (φ L.ofSurface).presentedVal hθ hA hB₁ = (φ E.ofSurface).presentedVal hθ hA hB₁ := by
    clear hL h₁ hE
    induction hLE with
    | rel S S' h =>
      refine (hstep _ _ ((Diagram.isotopic_toSurface_iff _ _).1 ?_)).presentedVal_eq hθ hA hB₁
      rwa [show S.ofSurface.toSurface = S from Diagram.surfaceEquiv.right_inv S,
        show S'.ofSurface.toSurface = S' from Diagram.surfaceEquiv.right_inv S']
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rw [Diagram.presentedVal_eq_of_figure_eq hθ hA hB
      (figure_toSurface_injective (hD.trans (hfig T).symm)),
    ← h₁.presentedVal_eq hθ hA hB hB₁, e₃, Diagram.presentedVal_eq_of_figure_eq hθ hA hB₁
      (show (φ E.ofSurface).figure = (φ R.ofSurface).figure by
        rw [hφ, hφ]
        exact figure_toSurface_injective ((hfig E).trans (hE.trans (hfig R).symm))),
    h₂.presentedVal_eq hθ hA hA₁ hB₁]

include hθ in
/-- Moving points whose framings keep a positive first coordinate have the value of the lanes
through their places. -/
theorem presentedVal_eq_tracks {k : ℕ} (L : Lanes k) (M : MovingPoints (Fin k) C)
    (hpos : ∀ i t, M.pos i t = L.pos i t) (hframe : ∀ i t, 0 < (M.frame i t).1)
    (hend : ∀ i, M.frame i 0 = (1, 0) ∧ M.frame i 1 = (1, 0)) {X Y : Boundary C}
    (hX : X.IsCentred) (hY : Y.IsCentred) (hXp : X.pts = (M.boundary 0).pts)
    (hYp : Y.pts = (M.boundary 1).pts) {D D' : Diagram X Y} (hD : D.figure = M.figure)
    (hD' : D'.figure = (L.tracks M.colour M.dir).figure) :
    D.presentedVal hθ hX hY = D'.presentedVal hθ hX hY := by
  obtain ⟨δ, hδ, hrest⟩ := M.const_near
  refine MovingPoints.presentedVal_eq_of_homotopy hθ (fun i z => L.pos i z.2)
    (fun i z => (1 - z.1) • M.frame i z.2 + z.1 • ((1 : ℝ), (0 : ℝ)))
    (fun i => (L.contDiff_pos i).comp contDiff_snd)
    (fun i => ((contDiff_const.sub contDiff_fst).smul
      ((M.frame_contDiff i).comp contDiff_snd)).add (contDiff_fst.smul contDiff_const))
    (fun i u _ t => L.pos_mem i t) (fun i u hu t h => ?_)
    (fun i j u _ t h => L.pos_injective i j t h)
    ⟨δ, hδ, fun i u _ t => ⟨fun ht => ?_, fun ht => ?_⟩⟩ M (L.tracks M.colour M.dir) rfl rfl
    (fun i t => ⟨hpos i t, by simp⟩) (fun i t => ⟨rfl, by simp [Lanes.tracks]⟩) hX hY hXp hYp hD
    hD'
  · have h1 := congrArg Prod.fst h
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, Prod.fst_zero] at h1
    rcases eq_or_lt_of_le hu.1 with e | e
    · subst e
      linarith [hframe i t]
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (hframe i t).le]
  · obtain ⟨h1, h2⟩ := (hrest i t).1 ht
    simp only [← hpos, h1, h2, (hend i).1]
    exact ⟨trivial, by module⟩
  · obtain ⟨h1, h2⟩ := (hrest i t).2 ht
    simp only [← hpos, h1, h2, (hend i).2]
    exact ⟨trivial, by module⟩

include hθ in
/-- **The diagram moved along a path of the plane**, between the moved boundaries: followed or
preceded by the lanes of the moved ends it gives the same composites of values. -/
theorem IsPlanePath.exists_moved (hP : IsPlanePath U P) {A B A₁ B₁ : Boundary C}
    (hA : A.IsCentred) (hB : B.IsCentred) (hA₁ : A₁.IsCentred) (hB₁ : B₁.IsCentred)
    (hAm : MovesCentred U P A) (hBm : MovesCentred U P B)
    (hA₁p : A₁.pts = (fun a => (P 1 a.1, a.2)) '' A.pts)
    (hB₁p : B₁.pts = (fun a => (P 1 a.1, a.2)) '' B.pts)
    (D : Diagram A B) (hD : ∀ p ∈ D.support, ((p.1, p.2.1) : ℝ × ℝ) ∈ U)
    {k l : ℕ} {a : Fin k → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {b : Fin l → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : range a = A.pts) (hb : range b = B.pts)
    (L : Lanes k) (hL : ∀ i t, L.pos i t = P (SkeinCat.traced.time t) (a i).1)
    (L' : Lanes l) (hL' : ∀ i t, L'.pos i t = P (SkeinCat.traced.time t) (b i).1)
    {MA : Diagram A A₁}
    (hMA : MA.figure = (L.tracks (fun i => (a i).2.2.1) fun i => (a i).2.2.2).figure)
    {MB : Diagram B B₁}
    (hMB : MB.figure = (L'.tracks (fun i => (b i).2.2.1) fun i => (b i).2.2.2).figure) :
    ∃ D' : Diagram A₁ B₁, D'.figure = D.figure.map (planeLift (P 1)) ∧
      D.presentedVal hθ hA hB ≫ MB.presentedVal hθ hB hB₁ =
        MA.presentedVal hθ hA hA₁ ≫ D'.presentedVal hθ hA₁ hB₁ := by
  classical
  obtain ⟨hc, hcmem, hc0, hc1⟩ := time_facts
  -- a global family that agrees with the path near the diagram
  set π : ℝ × ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2.1)
  have hK : IsCompact (π '' D.support) :=
    D.isCompact_support.image (continuous_fst.prodMk continuous_snd.fst)
  obtain ⟨χ, hχ, -, hχ1, K', hK', hK'U, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hK hP.isOpen
    (by rintro _ ⟨p, hp, rfl⟩; exact hD p hp)
  obtain ⟨W₀, hW₀, hKW, hW1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  let W : Opens (ℝ × ℝ) := ⟨W₀ ∩ U, hW₀.inter hP.isOpen⟩
  set f : ℝ → ℝ × ℝ → ℝ × ℝ := fun t q => q + χ q • (P t q - q)
  have hfd : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => f z.1 z.2 := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z.2 ∈ K'
    · exact contDiffAt_snd.add (((hχ.comp contDiff_snd).contDiffAt).smul
        ((hP.smooth.contDiffAt ((isOpen_univ.prod hP.isOpen).mem_nhds
          ⟨mem_univ _, hK'U hz⟩)).sub contDiffAt_snd))
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hK'.isClosed.isOpen_compl.mem_nhds hz)] with y hy
      simp [f, hχ0 _ hy]
  have hfP : ∀ t, ∀ q ∈ W, f t =ᶠ[𝓝 q] P t := fun t q hq => by
    filter_upwards [W.isOpen.mem_nhds hq] with y hy
    simp [f, hW1 y hy.1]
  have hf : IsEmbeddingIsotopy f W openSquareOpens :=
    { contMDiff := hfd.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
      mapsTo := fun t ht q hq => by
        rw [(hfP t q hq).self_of_nhds]
        exact hP.mem t ht q hq.2
      injOn := fun t ht q hq q' hq' e => by
        rw [(hfP t q hq).self_of_nhds, (hfP t q' hq').self_of_nhds] at e
        exact hP.injOn t ht hq.2 hq'.2 e
      det_pos := fun t ht q hq => by
        rw [mfderiv_eq_fderiv, (hfP t q hq).fderiv_eq]
        exact hP.det_pos t ht q hq.2 }
  have hDW : ∀ p ∈ D.support, π p ∈ W := fun p hp =>
    ⟨hKW (mem_image_of_mem π hp), hD p hp⟩
  obtain ⟨X, Y, S, hXp, hYp, hS⟩ := exists_restrict D hDW
  obtain ⟨c, φ, hLc, h0, h1, hst⟩ :=
    S.exists_isStack_mapLevel_top hf (isLevelChange_const (left_mem_Icc.2 zero_le_one))
  obtain ⟨c', φ', hLc', h0', h1', hst'⟩ :=
    S.exists_isStack_mapLevel_bottom hf (isLevelChange_const (right_mem_Icc.2 zero_le_one))
  obtain ⟨E, hiso, hEfig⟩ :=
    S.exists_isomorphic_mapLevel hf hLc hLc' (h0.trans h0'.symm) (h1.trans h1'.symm)
  -- the boundaries
  have hptW : ∀ (top : Bool), ∀ x ∈ (if top then B else A).pts, x.1 ∈ W := fun top x hx => by
    obtain ⟨r, -, e⟩ := D.boundary_covered top x hx
    have := hDW _ (D.strand_mem_support r.1 (level_mem_Icc r.2))
    rwa [e] at this
  have him : ∀ (top : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (Z : Boundary C),
      (Z.pts = (fun x => (P t x.1, fderiv ℝ (P t) x.1 x.2.1, x.2.2)) ''
        (if top then B else A).pts) →
      Z.toSurface = (if top then hf.image ht Y else hf.image ht X) :=
      fun top t ht Z hZ => by
    refine SurfaceBoundary.ext_pts ?_
    have hpts : (if top then hf.image ht Y else hf.image ht X).pts =
        (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool =>
          ((⟨f t z.1.proj, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) z.1.proj z.1.snd⟩ :
            TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), z.2)) '' (if top then B else A).toSurface.pts := by
      cases top
      · simp only [Bool.false_eq_true, if_false]
        rw [← hXp]; rfl
      · simp only [if_true]
        rw [← hYp]; rfl
    rw [hpts]
    show _ '' Z.pts = _ '' (_ '' _)
    rw [hZ, image_image, image_image]
    refine image_congr fun x hx => ?_
    have hfe := hfP t x.1 (hptW top x hx)
    have e2 : fderiv ℝ (f t) x.1 x.2.1 = fderiv ℝ (P t) x.1 x.2.1 := by
      rw [hfe.fderiv_eq]
    have e3 : ((P t x.1, fderiv ℝ (P t) x.1 x.2.1) : (ℝ × ℝ) × (ℝ × ℝ)) =
        (f t x.1, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) x.1 x.2.1) := by
      refine Prod.ext hfe.self_of_nhds.symm ?_
      rw [mfderiv_eq_fderiv]
      exact e2.symm
    exact congrArg (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((⟨q.1, q.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), x.2.2)) e3
  have hzero : ∀ x : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool, x.1 ∈ W →
      fderiv ℝ (P 0) x.1 (1, 0) = (1, 0) := fun x hx => by
    rw [Filter.EventuallyEq.fderiv_eq (f := id) (by
      filter_upwards [hP.isOpen.mem_nhds hx.2] with y hy using hP.zero y hy), fderiv_id]
    rfl
  have hid : ∀ top : Bool, (if top then B else A).pts =
      (fun x => (P 0 x.1, fderiv ℝ (P 0) x.1 x.2.1, x.2.2)) '' (if top then B else A).pts :=
      fun top => by
    refine (image_id' _).symm.trans (image_congr fun x hx => ?_)
    have hfr : x.2.1 = (1, 0) := by
      cases top
      exacts [(hA x hx).2, (hB x hx).2]
    rw [hP.zero _ (hptW top x hx).2, hfr, hzero x (hptW top x hx), ← hfr]
  have eA := him false 0 (left_mem_Icc.2 zero_le_one) A (hid false)
  have eB := him true 0 (left_mem_Icc.2 zero_le_one) B (hid true)
  -- the lengths of the framings at the end
  let μ : Bool → ℝ × ℝ → ℝ := fun top y =>
    if h : ∃ x ∈ (if top then B else A).pts, P 1 x.1 = y then
      (fderiv ℝ (P 1) h.choose.1 (1, 0)).1 else 1
  have hμ : ∀ top y, 0 < μ top y := fun top y => by
    by_cases h : ∃ x ∈ (if top then B else A).pts, P 1 x.1 = y
    · simp only [μ, dif_pos h]
      cases top
      exacts [(hAm _ h.choose_spec.1).2.1 1 (right_mem_Icc.2 zero_le_one),
        (hBm _ h.choose_spec.1).2.1 1 (right_mem_Icc.2 zero_le_one)]
    · simp only [μ, dif_neg h, one_pos]
  have hlast : ∀ (top : Bool) (Z : Boundary C),
      Z.pts = (fun x => (P 1 x.1, x.2)) '' (if top then B else A).pts →
      (Z.reframe (μ top) (hμ top)).pts =
        (fun x => (P 1 x.1, fderiv ℝ (P 1) x.1 x.2.1, x.2.2)) '' (if top then B else A).pts := by
    intro top Z hZ
    show _ '' Z.pts = _
    rw [hZ, image_image]
    refine image_congr fun x hx => ?_
    have hm : x.1 ∈ U ∧ x.2.1 = (1, 0) ∧ (fderiv ℝ (P 1) x.1 (1, 0)).2 = 0 := by
      cases top
      exacts [⟨(hAm x hx).1, (hA x hx).2, (hAm x hx).2.2.2⟩,
        ⟨(hBm x hx).1, (hB x hx).2, (hBm x hx).2.2.2⟩]
    have h : ∃ x' ∈ (if top then B else A).pts, P 1 x'.1 = P 1 x.1 := ⟨x, hx, rfl⟩
    have e : h.choose.1 = x.1 := hP.injOn 1 (right_mem_Icc.2 zero_le_one)
      (hptW top _ h.choose_spec.1).2 hm.1 h.choose_spec.2
    simp only [μ, dif_pos h, e, hm.2.1]
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) rfl) <;> simp [hm.2.2]
  have eA₁ := him false 1 (right_mem_Icc.2 zero_le_one) _ (hlast false A₁ hA₁p)
  have eB₁ := him true 1 (right_mem_Icc.2 zero_le_one) _ (hlast true B₁ hB₁p)
  have hD0 : D.figure.toSurface = (S.mapLevel hf
      (isLevelChange_const (left_mem_Icc.2 zero_le_one))).figure := by
    rw [SurfaceDiagram.figure_mapLevel, ← hS, ← SurfaceFigure.map_eq_across _
      fun q => (hf.contMDiff_apply 0).mdifferentiableAt (by simp)]
    have hid0 : ∀ q ∈ W, f 0 =ᶠ[𝓝 q] id := fun q hq => by
      filter_upwards [hfP 0 q hq, hP.isOpen.mem_nhds hq.2] with y hy hyU
      rw [hy, hP.zero y hyU]
      rfl
    refine Prod.ext ?_ ?_
    · refine ((image_congr fun z hz => ?_).trans (image_id' _)).symm
      have hzW : z.1.1 ∈ W := S.fst_mem_of_mem_support (S.fst_mem_support_of_mem_figure hz)
      have hd : ∀ w, mapDeriv (f 0) z.1.1 w = w := fun w => by
        rw [mapDeriv, mfderiv_eq_fderiv, (hid0 _ hzW).fderiv_eq, fderiv_id]
        rfl
      rw [hd, hd, (hid0 _ hzW).self_of_nhds]
      rfl
    · refine ((image_congr fun w hw => ?_).trans (image_id' _)).symm
      refine Prod.ext (funext fun q => Prod.ext ?_ rfl) rfl
      obtain ⟨c₀, rfl⟩ := hw
      exact (hid0 _ (S.plaque_mem c₀ q.1 q.2).1).self_of_nhds
  obtain ⟨NA, D', NB, hNA, hNB, hD', he⟩ := presentedVal_comp_of_surface hθ hA hA₁ hB hB₁
    hμ eA eA₁ eB eB₁ hst hst' hiso hEfig hD0
  refine ⟨D', figure_toSurface_injective ?_, ?_⟩
  · rw [hD', SurfaceDiagram.figure_mapLevel, ← SurfaceFigure.map_eq_across _
      fun q => (hf.contMDiff_apply 1).mdifferentiableAt (by simp), hS,
      ← toSurface_map_planeLift _ ((hf.contMDiff_apply 1).contDiff.differentiable (by simp))]
    refine congrArg Figure.toSurface (Figure.map_congr (fun z hz => ?_) fun q hq x => ?_)
    · have hπc : Continuous π := continuous_fst.prodMk continuous_snd.fst
      filter_upwards [(hπc.tendsto z.1).eventually
        (hfP 1 _ (hDW _ (D.fst_mem_support_of_mem_figure hz)))] with y hy
      simp [planeLift, show f 1 (y.1, y.2.1) = P 1 (y.1, y.2.1) from hy]
    · have := (hfP 1 _ (hDW _ (D.apply_mem_support_of_mem_figure hq x))).self_of_nhds
      simp [planeLift, π, show f 1 ((q.1 x).1, (q.1 x).2.1) = _ from this]
  -- the lanes
  have hlane : ∀ (top : Bool) {m : ℕ} (x : Fin m → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
      (Λ : Lanes m) (Z : Boundary C) (hZ : Z.IsCentred)
      (hQ : (if top then B else A).IsCentred)
      (hm : MovesCentred U P (if top then B else A))
      (Q N : Diagram (if top then B else A) Z),
      range x = (if top then B else A).pts →
      (∀ i t, Λ.pos i t = P (SkeinCat.traced.time t) (x i).1) →
      Q.figure = (Λ.tracks (fun i => (x i).2.2.1) fun i => (x i).2.2.2).figure →
      Z.pts = (fun y => (P 1 y.1, y.2)) '' (if top then B else A).pts →
      N.figure.toSurface = (if top then
        ((SurfaceDiagram.verticals Y).mapLevel hf isLevelChange_time).figure
        else ((SurfaceDiagram.verticals X).mapLevel hf isLevelChange_time).figure) →
      N.presentedVal hθ hQ hZ = Q.presentedVal hθ hQ hZ := by
    intro top m x Λ Z hZ hQ hm Q N hx hΛ hQf hZp hN
    have hxm : ∀ i, x i ∈ (if top then B else A).pts := fun i => hx ▸ mem_range_self i
    have hxW : ∀ i, (x i).1 ∈ W := fun i => hptW top _ (hxm i)
    have hx1 : ∀ i, (x i).2.1 = (1, 0) := fun i => (hQ _ (hxm i)).2
    let M₀ : MovingPoints (Fin m) C :=
      { pos := Λ.pos
        frame := fun i t => fderiv ℝ (P (SkeinCat.traced.time t)) (x i).1 (1, 0)
        colour := fun i => (x i).2.2.1
        dir := fun i => (x i).2.2.2
        pos_contDiff := Λ.contDiff_pos
        frame_contDiff := fun i => (hP.contDiff_fderiv_apply (hxW i).2).comp hc
        pos_mem := Λ.pos_mem
        frame_ne_zero := fun i t h => by
          have := (hm _ (hxm i)).2.1 _ (hcmem t)
          simp [h] at this
        pos_injective := Λ.pos_injective
        const_near := ⟨1 / 3, by norm_num, fun i t =>
          ⟨fun ht => by simp only [hΛ, hc0 t ht, hc0 0 (by norm_num), and_self],
            fun ht => by simp only [hΛ, hc1 t (by linarith), hc1 1 (by norm_num), and_self]⟩⟩ }
    have hpos : ∀ i t, 0 < (M₀.frame i t).1 := fun i t => (hm _ (hxm i)).2.1 _ (hcmem t)
    -- the same with the first coordinate of the framing made one
    let M : MovingPoints (Fin m) C :=
      { M₀ with
        frame := fun i t => ((M₀.frame i t).1)⁻¹ • M₀.frame i t
        frame_contDiff := fun i =>
          ((M₀.frame_contDiff i).fst.inv fun t => (hpos i t).ne').smul (M₀.frame_contDiff i)
        frame_ne_zero := fun i t =>
          smul_ne_zero (inv_ne_zero (hpos i t).ne') (M₀.frame_ne_zero i t)
        const_near := by
          obtain ⟨δ, hδ, h⟩ := M₀.const_near
          exact ⟨δ, hδ, fun i t =>
            ⟨fun ht => ⟨((h i t).1 ht).1, by rw [((h i t).1 ht).2]⟩,
              fun ht => ⟨((h i t).2 ht).1, by rw [((h i t).2 ht).2]⟩⟩⟩ }
    have hfigure : M.figure = M₀.figure := by
      refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
      · rintro ⟨i, s, hs, a', ha', b', hb', c', rfl⟩
        refine ⟨i, s, hs, a', ha', b' * ((M₀.frame i s).1)⁻¹,
          mul_pos hb' (inv_pos.2 (hpos i s)), c', ?_⟩
        simp [M, MovingPoints.normal, MovingPoints.curve, MovingPoints.velocity, mul_assoc]
      · rintro ⟨i, s, hs, a', ha', b', hb', c', rfl⟩
        refine ⟨i, s, hs, a', ha', b' * (M₀.frame i s).1, mul_pos hb' (hpos i s), c', ?_⟩
        simp [M, MovingPoints.normal, MovingPoints.curve, MovingPoints.velocity, mul_assoc,
          (hpos i s).ne']
    refine presentedVal_eq_tracks hθ Λ M (fun _ _ => rfl)
      (fun i t => by simp [M, (hpos i t).ne']) (fun i => ⟨?_, ?_⟩) hQ hZ ?_ ?_ ?_ hQf
    · simp [M, M₀, hc0 0 (by norm_num), hzero _ (hxW i)]
    · have h2 := (hm _ (hxm i)).2.2.2
      have h1 := (hm _ (hxm i)).2.1 1 (right_mem_Icc.2 zero_le_one)
      refine Prod.ext ?_ ?_ <;> simp [M, M₀, hc1 1 (by norm_num), h1.ne', h2]
    · rw [← hx]
      refine congrArg range (funext fun i => ?_)
      simp only [M, M₀, hΛ, hc0 0 (by norm_num : (0 : ℝ) ≤ 1 / 3), hP.zero _ (hxW i).2,
        hzero _ (hxW i), inv_one, one_smul]
      exact Prod.ext rfl (Prod.ext (hx1 i) rfl)
    · rw [hZp, ← hx, ← range_comp]
      refine congrArg range (funext fun i => ?_)
      simp only [M, M₀, Function.comp_apply, hΛ, hc1 1 (by norm_num : (2 / 3 : ℝ) ≤ 1)]
      have h2 := (hm _ (hxm i)).2.2.2
      have h1 := (hm _ (hxm i)).2.1 1 (right_mem_Icc.2 zero_le_one)
      refine Prod.ext rfl (Prod.ext ((hx1 i).trans ?_) rfl)
      refine Prod.ext ?_ ?_ <;> simp [h1.ne', h2]
    · rw [hfigure]
      refine figure_toSurface_injective (hN.trans ?_)
      have hXY : (if top then B else A).toSurface.pts = range fun i =>
          ((⟨(x i).1, (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), M₀.colour i, M₀.dir i) := by
        show _ '' _ = _
        rw [← hx, ← range_comp]
        refine congrArg range (funext fun i => ?_)
        simp [M₀, hx1 i]
      have hp : ∀ i t, M₀.pos i t = f (SkeinCat.traced.time t) (x i).1 := fun i t =>
        (hΛ i t).trans (hfP _ _ (hxW i)).self_of_nhds.symm
      have hv : ∀ i t, M₀.frame i t =
          fderiv ℝ (f (SkeinCat.traced.time t)) (x i).1 (1, 0) := fun i t => by
        rw [(hfP _ _ (hxW i)).fderiv_eq]
      cases top
      · exact figure_mapLevel_verticals_eq hf M₀ _ _ (hXp.trans hXY) hp hv
      · exact figure_mapLevel_verticals_eq hf M₀ _ _ (hYp.trans hXY) hp hv
  rw [← hlane false a L A₁ hA₁ hA hAm MA NA ha hL hMA hA₁p hNA,
    ← hlane true b L' B₁ hB₁ hB hBm MB NB hb hL' hMB hB₁p hNB]
  exact he

end FieldTheoryResults.Orbifold

end
