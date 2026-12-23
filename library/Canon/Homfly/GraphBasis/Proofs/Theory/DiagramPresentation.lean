/-
Common surgery presentations of graphs that show diagrams in one column.
-/
import Canon.Bridge.Proofs.CGP.Graph.SquaresReplaced
import Canon.Bridge.Proofs.CGP.PresentationOfGluing
import Canon.DGGPR.Proofs.Local.ColumnCores
import Canon.Homfly.GraphBasis.Proofs.Spanning.DiagramFamily
import Canon.Homfly.GraphBasis.Proofs.Theory.Squeeze
import Canon.Lemmas.RibbonGraph.DrawingFigure
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.Surface.CubeValues
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubePicture
import Canon.Lemmas.RibbonGraph.Surface.SkeinPlane
import Canon.Lemmas.Skein.BallSign

/-!
# Common surgery presentations of graphs that show diagrams

Graphs in a connected closed 3-manifold that show diagrams in the column of a chart and are one
figure elsewhere are moved by one diffeomorphism of the manifold and then presented on one framed
link: the closed diagrams agree outside one cube and show the diagrams in it, and the link misses
the cube.  The diffeomorphism squeezes the diagrams towards the axis of the column, so that one
cube keeps all their squares upward.

## Main results

* `SkeinStructure.GraphBasis.exists_diagramPresentation`: the presentations.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function Metric DGGPR DGGPR.Spanning

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The column -/

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of a translate of vertical ribbons. -/
private theorem mem_cylinder_shift_iff (A : Boundary C) (a : ℝ)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (A.cylinder.map (shift a)).1 ↔
      (((z.1.1, z.1.2.1, z.1.2.2 - a), z.2) : (ℝ × ℝ × ℝ) × _) ∈ A.cylinder.1 := by
  have hd : ∀ p, fderiv ℝ (shift a) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun p => by
    have e : shift a = fun q => q + (0, 0, a) := funext fun q => by simp [shift, Prod.ext_iff]
    rw [e, fderiv_add_const, fderiv_fun_id]
  simp only [Figure.map, mem_image, hd, ContinuousLinearMap.id_apply]
  constructor
  · rintro ⟨z₀, h, rfl⟩
    simpa [shift] using h
  · exact fun h => ⟨_, h, by simp [shift]⟩

variable {X Y : FreeMonoidalCategory (C × Bool)}
  {F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)}

/-- The part of the figure of the column in the cube is that of the diagram. -/
private theorem sep_diagramColumnFigure_Icc
    (F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)) :
    {z ∈ (diagramColumnFigure F).1 | z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1} = F.figure.1 := by
  refine Subset.antisymm ?_ fun z hz => ⟨⟨Or.inl (Or.inr hz),
    shortColumn_subset_columnSlab (Icc_subset_shortColumn (F.mem_Icc_of_mem_figure.1 z hz))⟩,
    F.mem_Icc_of_mem_figure.1 z hz⟩
  obtain ⟨δ, hδ, -, -, hout, -⟩ := F.exists_collar_abs
  rintro z ⟨⟨(hz | hz) | hz, -⟩, ⟨-, -, h0⟩, -, -, h1⟩
  · rw [mem_cylinder_shift_iff] at hz
    obtain ⟨a, ha, t, ht, x, hx, y, hy, w, e⟩ := hz
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    simp only [Prod.mk.injEq] at e₁
    have hl : z.1.2.2 = level false := by
      simp only [level, Bool.false_eq_true, if_false]
      exact le_antisymm (by linarith [e₁.2.2, ht.2]) h0
    refine hout false z ⟨a, ha, 0, ⟨le_rfl, zero_le_one⟩, x, hx, y, hy, w,
      Prod.ext (Prod.ext e₁.1 (Prod.ext e₁.2.1 hl)) e₂⟩ ?_
    rw [hl, sub_self, abs_zero]
    exact hδ.le
  · exact hz
  · rw [mem_cylinder_shift_iff] at hz
    obtain ⟨a, ha, t, ht, x, hx, y, hy, w, e⟩ := hz
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    simp only [Prod.mk.injEq] at e₁
    have hl : z.1.2.2 = level true := by
      simp only [level, if_true]
      exact le_antisymm h1 (by linarith [e₁.2.2, ht.1])
    refine hout true z ⟨a, ha, 1, ⟨zero_le_one, le_rfl⟩, x, hx, y, hy, w,
      Prod.ext (Prod.ext e₁.1 (Prod.ext e₁.2.1 hl)) e₂⟩ ?_
    rw [hl, sub_self, abs_zero]
    exact hδ.le

/-- Outside the cube the figures of the column are the same for all diagrams. -/
private theorem mem_diagramColumnFigure_of_notMem_Icc
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (diagramColumnFigure F).1)
    (h : z.1 ∉ Icc (0 : ℝ × ℝ × ℝ) 1)
    (F' : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)) :
    z ∈ (diagramColumnFigure F').1 := by
  rcases hz with ⟨(hz | hz) | hz, hs⟩
  exacts [⟨Or.inl (Or.inl hz), hs⟩, absurd (F.mem_Icc_of_mem_figure.1 z hz) h, ⟨Or.inr hz, hs⟩]

/-- The figure of the column meets the boundary of the short column in the middle plane only. -/
private theorem side_diagramColumnFigure
    (F : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (diagramColumnFigure F).1) :
    (z.1.1 ∈ Ioo (0 : ℝ) 1 ∧ z.1.2.1 ∈ Ioo (0 : ℝ) 1 ∧
      z.1.2.2 ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) ∨ z.1.1 = 1 / 2 := by
  rcases hz with ⟨(hz | hz) | hz, -⟩
  · rw [mem_cylinder_shift_iff] at hz
    exact Or.inr ((RibbonDiagramB.isUprightFigure_id X).2 _ hz).1
  · rcases F.mem_openCube_or_vertical_of_mem_figure hz with h | ⟨⟨hx, hy⟩, h, -⟩
    · exact Or.inl ⟨h.1.1, h.1.2, by linarith [h.2.1], by linarith [h.2.2]⟩
    · refine Or.inl ⟨hx, hy, ?_⟩
      rcases h with h | h <;> rw [h] <;> constructor <;> norm_num
  · rw [mem_cylinder_shift_iff] at hz
    exact Or.inr ((RibbonDiagramB.isUprightFigure_id Y).2 _ hz).1

/-- The points of the open cube lie in the column. -/
private theorem openCube_subset_column : openCube ⊆ column := fun _ h =>
  columnSlab_subset_column (shortColumn_subset_columnSlab
    (Icc_subset_shortColumn (openCube_subset_Icc h)))

/-! ### Gluings read in space -/

section Space

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {X₀ : Canon.ClosedOrientedManifold 3}
  {e : X₀.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}

open Canon in
/-- Off the link the map of a surgery gluing, read in space, is injective and immersive. -/
private theorem gluing_chart (he : IsOrientationPreserving X₀.orientation o.toOther e)
    {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → X₀.carrier} {σ : Fin L.numComponents → ℝ × ℂ → X₀.carrier}
    (g : L.IsSurgeryGluing X₀.orientation τ ψ σ) :
    InjOn ((fun y => e (ψ y)) ∘ CGP.sphereChart) (Skein.ofCoords3 ⁻¹' L.imageᶜ) ∧
      ∀ y ∈ Skein.ofCoords3 ⁻¹' L.imageᶜ,
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ((fun y => e (ψ y)) ∘ CGP.sphereChart) y ∧
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ((fun y => e (ψ y)) ∘ CGP.sphereChart) y) := by
  let j : ℝ × ℝ × ℝ → SphereThree := fun y => Knot.stereoInv (Skein.ofCoords3 y)
  rw [show CGP.sphereChart = j from funext CGP.sphereChart_eq_stereoInv]
  have hout : ∀ y ∈ Skein.ofCoords3 ⁻¹' L.imageᶜ, j y ∉ L.sphereImage := fun y hy hm => hy <| by
    rw [show j y = toSphereThree (Skein.ofCoords3 y) from
      (congrFun Knot.toSphereThree_eq_stereoInv _).symm] at hm
    exact toSphereThree_injective.mem_set_image.1 hm
  refine ⟨fun y hy y' hy' h => injective_stereoInv_ofCoords3
    (g.exterior_injective (hout y hy) (hout y' hy') (e.injective h)), fun y hy => ?_⟩
  have hψd := (g.exterior_localDiffeomorph _ (hout y hy)).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hjd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) j y :=
    (contMDiff_stereoInv_ofCoords3 y).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ((fun y => e (ψ y)) ∘ j) y :=
    (e.mdifferentiable (by simp) _).comp y (hψd.comp y hjd)
  refine ⟨hd, ?_⟩
  have he' : (Manifold.Orientation.ofOther X₀.orientation).Preserves o e :=
    (Manifold.Orientation.preserves_toOther_iff _ o e).1
      (by rwa [Manifold.Orientation.toOther_ofOther])
  have hp : spaceManifoldOrientation.PreservesAt o ((fun y => e (ψ y)) ∘ j) y :=
    (he' _).comp ((g.preservesAt_exterior (hout y hy)).comp (preserves_stereoInv_ofCoords3 y)
      hψd hjd) (e.mdifferentiable (by simp) _) (hψd.comp y hjd)
  obtain ⟨A, hA, -⟩ := hp
  rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ((fun y => e (ψ y)) ∘ j) y) = A from
    funext fun v => (hA v).symm]
  exact A.injective

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold (𝓡 3) ∞ M] in
/-- Coloured points over a part where a map is injective and immersive are told apart by their
images. -/
private theorem eq_of_image_eq {f : ℝ × ℝ × ℝ → M} {O : Set (ℝ × ℝ × ℝ)} (hf : InjOn f O)
    (hd : ∀ y ∈ O, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f y))
    {S S' : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)}
    (hS : ∀ z ∈ S, z.1 ∈ O) (hS' : ∀ z ∈ S', z.1 ∈ O)
    (h : (Figure.image (𝓡 3) f ((S, ∅) : Figure C)).1 = (Figure.image (𝓡 3) f (S', ∅)).1) :
    S = S' := by
  let push : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C →
      Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C := fun z =>
    ⟨f z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f z.1 z.2.1,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f z.1 z.2.2.1, z.2.2.2⟩
  have key : InjOn push {z | z.1 ∈ O} := by
    rintro ⟨x, v, w, c⟩ hx ⟨x', v', w', c'⟩ hx' he
    obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.mp he
    obtain rfl : x = x' := hf hx hx' e1
    obtain ⟨hv, hwc⟩ := Prod.mk.inj (eq_of_heq e2)
    obtain ⟨hw, hc⟩ := Prod.mk.inj hwc
    obtain rfl : v = v' := hd x hx hv
    obtain rfl : w = w' := hd x hx hw
    obtain rfl : c = c' := hc
    rfl
  exact (key.image_eq_image_iff hS hS').1 h

open Canon in
/-- A drawing pulled back to space with upward parameters on its coupons, which may be prescribed:
a diagram without the link whose image is the graph. -/
private theorem exists_squares' (P : InManifold.Drawing C o) {f : ℝ × ℝ × ℝ → M}
    {O : Set (ℝ × ℝ × ℝ)} (hf : InjOn f O)
    (hfd : ∀ y ∈ O, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f y)
    {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)} (hΘ : ContDiff ℝ ∞ Θ) (hV : IsOpen V)
    (hsV : P.diagram.support ⊆ V) (hinj : InjOn Θ V)
    (hdet : ∀ q ∈ V, 0 < det3 (fderiv ℝ Θ q (1, 0, 0)) (fderiv ℝ Θ q (0, 1, 0))
      (fderiv ℝ Θ q (0, 0, 1)))
    (hmap : ∀ q ∈ V, Θ q ∈ O ∧ f (Θ q) = P.chart q)
    (hcube : ∀ q ∈ P.diagram.support, Θ q ∈ openCube)
    {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)}
    (hK : ∀ k ∈ K, ∃ κ : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ κ ∧
      (∀ q ∈ unitSquare, Injective (fderiv ℝ κ q) ∧ 0 < (fderiv ℝ κ q (0, 1)).2.2 ∧ κ q ∈ O) ∧
      k.1 = unitSquare.domRestrict κ)
    (hu : ∀ k ∈ K, ∀ k' ∈ K, ∀ q q', k.1 q = k'.1 q' → k = k')
    (hKT : P.graph.figure.2 = (Figure.image (𝓡 3) f ((∅, K) : Figure C)).2) :
    ∃ R : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      R.figure.2 = K ∧ P.graph.figure = Figure.image (𝓡 3) f R.figure ∧
        ∀ p ∈ R.support, p ∈ O := by
  set d := P.diagram
  rw [InManifold.Drawing.figure_graph] at hKT ⊢
  have hk : ∀ c : Fin d.graph.coupons, ∃ k ∈ K, Arrow.mk (d.colouring.coupon c) = k.2 ∧
      IsSameCoupon (f ∘ k.1) (P.chart ∘ unitSquare.domRestrict (d.plaque c)) := fun c => by
    have hw : (P.chart ∘ unitSquare.domRestrict (d.plaque c), Arrow.mk (d.colouring.coupon c)) ∈
        (Figure.image (𝓡 3) P.chart d.figure).2 :=
      ⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩
    rw [hKT] at hw
    exact hw
  choose k hkK hk₂ hksame using hk
  choose κ hκ hκp hκk using fun c => hK (k c) (hkK c)
  have hsame : ∀ c, IsSameCoupon (Θ ∘ unitSquare.domRestrict (d.plaque c))
      (unitSquare.domRestrict (κ c)) := fun c => by
    obtain ⟨ρ, hρ, hb, hm⟩ := hksame c
    refine IsSameCoupon.symm ⟨ρ, fun q => ?_, hb, hm⟩
    have hq := hmap _ (hsV (d.plaque_mem_support c q.2))
    refine hf hq.1 (hκp c _ (ρ q).2).2.2 (hq.2.trans ((hρ q).trans ?_))
    rw [comp_apply, hκk]
  obtain ⟨R, hR₁, hR₂⟩ := d.exists_mapSpace_squares hΘ (hinj.mono hsV) hcube
    (fun q hq => hdet q (hsV hq)) hκ (fun c q hq => (hκp c q hq).1)
    (fun c q hq => (hκp c q hq).2.1) hsame
  have hK' : R.figure.2 = K := by
    rw [hR₂]
    refine Subset.antisymm ?_ fun k' hk' => ?_
    · rintro _ ⟨c, rfl⟩
      simp only [← hκk, hk₂]
      exact hkK c
    · have hw : (f ∘ k'.1, k'.2) ∈ (Figure.image (𝓡 3) P.chart d.figure).2 := by
        rw [hKT]
        exact ⟨k', hk', rfl, IsSameCoupon.refl _⟩
      obtain ⟨w₀, ⟨c, rfl⟩, -, hs⟩ := hw
      refine ⟨c, ?_⟩
      simp only [← hκk, hk₂]
      let q : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      obtain ⟨q', hq'⟩ : f (k'.1 q) ∈ range (f ∘ (k c).1) :=
        (((hksame c).trans hs).range_eq).le (mem_range_self q)
      refine hu _ (hkK c) _ hk' q' q (hf ?_ ?_ hq')
      · rw [hκk]
        exact (hκp c _ q'.2).2.2
      · obtain ⟨κ', -, hκ', e'⟩ := hK k' hk'
        rw [e']
        exact (hκ' _ q.2).2.2
  have hfst : ∀ z ∈ d.figure.1, z.1 ∈ d.support := fun z hz => by
    rw [d.support_eq_figure]
    exact Or.inl ⟨z, hz, rfl⟩
  have himg : Figure.image (𝓡 3) f (d.figure.map Θ) = Figure.image (𝓡 3) P.chart d.figure :=
    Figure.image_map_of_eventuallyEq d.figure (fun z _ => hΘ.differentiable (by simp) _)
      (fun z hz => hfd _ (hmap _ (hsV (hfst z hz))).1)
      (fun z hz => by
        filter_upwards [hV.mem_nhds (hsV (hfst z hz))] with p hp
        exact (hmap p hp).2)
      fun w hw q => (hmap _ (hsV (by
        rw [d.support_eq_figure]
        exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)))).2
  refine ⟨R, hK', Prod.ext ?_ ?_, fun p hp => ?_⟩
  · rw [← himg]
    simp only [Figure.image, hR₁]
  · rw [hKT]
    simp only [Figure.image, hK']
  · rw [R.support_eq_figure, hR₁, hK', mem_union, mem_iUnion₂] at hp
    rcases hp with ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨w, hw, q, rfl⟩
    · exact (hmap _ (hsV (hfst z hz))).1
    · obtain ⟨κ', -, hκ', e'⟩ := hK w hw
      rw [e']
      exact (hκ' _ q.2).2.2

end Space

/-! ### Annuli and pictures -/

open Canon in
/-- A diagram off a framed link with the annuli over the link. -/
private theorem exists_union_annuli {F : SpatialFramedLink}
    {A : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {κa : Fin F.numComponents → Fin A.graph.ribbons} (hκa : Bijective κa)
    (hA : IsEmpty (Fin A.graph.coupons))
    (hann : ∀ i, A.graph.annular (κa i) = true ∧ A.graph.dir (κa i) = true)
    (hcs : ∀ i t, Skein.ofCoords3 (A.strand (κa i) t) = F.curve i t)
    (R : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hR : ∀ p ∈ R.support, Skein.ofCoords3 p ∉ F.toLink.image) :
    ∃ (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (κ : Fin F.numComponents → Fin G.graph.ribbons), Function.Injective κ ∧
      (∀ i, G.strand (κ i) = A.strand (κa i) ∧ G.framing (κ i) = A.framing (κa i) ∧
        G.graph.annular (κ i) = true ∧ G.graph.dir (κ i) = true) ∧
      G.figure = R.figure ⊔ A.figure ∧
      ({z ∈ G.figure.1 | ∀ i s, z.1 ≠ G.strand (κ i) s}, G.figure.2) = R.figure := by
  have hAs : ∀ p ∈ A.support, Skein.ofCoords3 p ∈ F.toLink.image := fun p hp => by
    simp only [Diagram.support, mem_union, mem_iUnion] at hp
    rcases hp with ⟨ρ, t, -, rfl⟩ | ⟨c, -⟩
    · obtain ⟨i, rfl⟩ := hκa.2 ρ
      exact mem_iUnion.2 ⟨i, t, (hcs i t).symm⟩
    · exact hA.false c |>.elim
  have hdisj : Disjoint R.support A.support :=
    disjoint_left.2 fun p hp hpA => hR p hp (hAs p hpA)
  have hempty : (Boundary.empty : Boundary C).pts =
      (Boundary.empty : Boundary C).pts ∪ (Boundary.empty : Boundary C).pts := by
    simp [Boundary.empty]
  let G := R.union A hdisj hempty hempty
  have hfig : G.figure = R.figure ⊔ A.figure := R.figure_union A hdisj hempty hempty
  have hA₂ : A.figure.2 = ∅ := range_eq_empty _
  have hst : ∀ i, G.strand (Fin.natAdd _ (κa i)) = A.strand (κa i) ∧
      G.framing (Fin.natAdd _ (κa i)) = A.framing (κa i) ∧
      G.graph.annular (Fin.natAdd _ (κa i)) = true ∧ G.graph.dir (Fin.natAdd _ (κa i)) = true :=
    fun i => by simp [G, Diagram.union, (hann i).1, (hann i).2]
  refine ⟨G, fun i => Fin.natAdd _ (κa i), (Fin.natAdd_injective _ _).comp hκa.1, hst, hfig,
    Prod.ext (Set.ext fun z => ?_) ?_⟩
  · rw [hfig]
    constructor
    · rintro ⟨hz | ⟨ρ, s, -, c₁, -, c₂, -, c₃, rfl⟩, hne⟩
      · exact hz
      · obtain ⟨i, rfl⟩ := hκa.2 ρ
        exact absurd (congrFun (hst i).1 s).symm (hne i s)
    · refine fun hz => ⟨Or.inl hz, fun i s hzi => hR z.1 ?_ ?_⟩
      · rw [R.support_eq_figure]
        exact Or.inl ⟨z, hz, rfl⟩
      · rw [hzi, (hst i).1]
        exact mem_iUnion.2 ⟨i, s, (hcs i s).symm⟩
  · rw [hfig]
    exact (congrArg (R.figure.2 ∪ ·) hA₂).trans (union_empty _)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The part of a figure in a set, read in the plane times the line. -/
private theorem toSurface_inside (F : Figure C) (Q : Set (ℝ × ℝ × ℝ)) :
    F.toSurface.inside (surfacePt '' Q) =
      Figure.toSurface ({z ∈ F.1 | z.1 ∈ Q}, {w ∈ F.2 | (range w.1 ∩ Q).Nonempty}) := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, hq⟩
      exact ⟨x, ⟨hx, surfacePt_injective.mem_set_image.1 hq⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hq⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, mem_image_of_mem _ hq⟩
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, _, ⟨q, rfl⟩, hq⟩
      exact ⟨x, ⟨hx, _, ⟨q, rfl⟩, surfacePt_injective.mem_set_image.1 hq⟩, rfl⟩
    · rintro ⟨x, ⟨hx, _, ⟨q, rfl⟩, hq⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, _, ⟨q, rfl⟩, mem_image_of_mem _ hq⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The part of a figure away from a set, read in the plane times the line. -/
private theorem toSurface_outside (F : Figure C) (Q : Set (ℝ × ℝ × ℝ)) :
    F.toSurface.outside (surfacePt '' Q) =
      Figure.toSurface ({z ∈ F.1 | z.1 ∉ Q}, {w ∈ F.2 | Disjoint (range w.1) Q}) := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, hq⟩
      exact ⟨x, ⟨hx, fun h => hq (mem_image_of_mem _ h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hq⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun h => hq (surfacePt_injective.mem_set_image.1 h)⟩
  · constructor
    · rintro ⟨⟨x, hx, rfl⟩, hq⟩
      refine ⟨x, ⟨hx, disjoint_left.2 ?_⟩, rfl⟩
      rintro _ ⟨q, rfl⟩ h
      exact disjoint_left.1 hq ⟨q, rfl⟩ (mem_image_of_mem _ h)
    · rintro ⟨x, ⟨hx, hq⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, disjoint_left.2 ?_⟩
      rintro _ ⟨q, rfl⟩ h
      exact disjoint_left.1 hq ⟨q, rfl⟩ (surfacePt_injective.mem_set_image.1 h)

/-! ### The presentations -/

open Canon in
/-- **Common surgery presentations.** Graphs in a connected closed 3-manifold that show diagrams
in the column of a chart and are one figure elsewhere are carried by one diffeomorphism to graphs
with surgery presentations on one framed link that agree outside a cube off the link and show the
diagrams in it. -/
theorem exists_diagramPresentation (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] {ι : Type w} [Finite ι] {X Y : FreeMonoidalCategory (C × Bool)}
    (F : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    (T : ι → InManifold C M.orientation)
    {χ : ℝ × ℝ × ℝ → M.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hcU : column ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ U) (hinj : InjOn χ U)
    (hor : ∀ p ∈ U,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt M.orientation χ p)
    {rest : Set (Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ×
      Set ((unitSquare → M.carrier) × Arrow C)}
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hT : ∀ i, (T i).figure = rest ⊔ Figure.image (𝓡 3) χ (diagramColumnFigure (F i))) :
    ∃ (Ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier)
      (hΨ : M.orientation.Preserves M.orientation Ψ) (n : ℕ)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (Tb : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier)
      (G : ι → Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (κ : ∀ i, Fin n → Fin (G i).graph.ribbons) (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ),
      (∀ i, CGP.IsSurgeryPresentation Tb φ (G i) (κ i) ((T i).mapDiffeomorph Ψ hΨ)) ∧
      (∀ {m : ℕ} (f : Fin m → ι),
        SurfaceDiagram.IsCubePicture ε (fun a => (F (f a)).figure) fun a => (G (f a)).toSurface) ∧
      (∀ i j, ∀ s ∈ Icc (0 : ℝ) 1,
        (((((G i).strand (κ i j) s).1, ((G i).strand (κ i j) s).2.1),
          ((G i).strand (κ i j) s).2.2) : (ℝ × ℝ) × ℝ) ∉ ε '' Icc 0 1) ∧
      ∀ i i' j, (G i).strand (κ i j) '' Icc 0 1 = (G i').strand (κ i' j) '' Icc 0 1 := by
  classical
  -- the graphs near and off the column
  set colPts : ι → Set (ℝ × ℝ × ℝ) := fun i =>
    Prod.fst '' (diagramColumnFigure (F i)).1 ∪ ⋃ w ∈ (diagramColumnFigure (F i)).2, range w.1
  set rp : Set M.carrier := Sigma.fst '' rest.1 ∪ ⋃ w ∈ rest.2, range w.1
  have hsup : ∀ i, (T i).support = rp ∪ χ '' colPts i := fun i => by
    rw [InManifold.support_eq_figure, show (T i).strands = (T i).figure.1 from rfl,
      show (T i).coupons = (T i).figure.2 from rfl, hT i]
    simp only [Prod.fst_sup, Prod.snd_sup, sup_eq_union, image_union, biUnion_union]
    rw [union_union_union_comm, Figure.image_fst_union_iUnion_range]
  have hsq : ∀ i, ∀ w ∈ (F i).figure.2, ∀ q : unitSquare, w.1 q ∈ openCube := by
    rintro i _ ⟨c, rfl⟩ q
    exact (F i).plaque_mem_openCube c q q.2
  have hcube : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ column :=
    (Icc_subset_shortColumn.trans shortColumn_subset_columnSlab).trans columnSlab_subset_column
  have hshort : shortColumn ⊆ column :=
    shortColumn_subset_columnSlab.trans columnSlab_subset_column
  have hcol : ∀ i, colPts i ⊆ column := by
    rintro i _ (⟨z, hz, rfl⟩ | hp)
    · exact columnSlab_subset_column hz.2
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hp
      exact openCube_subset_column (hsq i w hw q)
  have hrp' : ∀ y ∈ rp, y ∉ χ '' shortColumn := by
    rintro _ (⟨z, hz, rfl⟩ | hy) hm
    · exact hr₁ z hz (image_mono shortColumn_subset_columnSlab hm)
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hy
      exact hr₂ w hw q (image_mono hshort hm)
  -- a drawing of what they share
  obtain ⟨P₀, hsupp₀, hside, hcoupon, hcoup⟩ : ∃ P₀ : InManifold.Drawing C M.orientation,
      (∀ i, (T i).support ⊆ P₀.graph.support ∪ χ '' shortColumn) ∧
      (∀ p ∈ shortColumn, χ p ∈ P₀.graph.support →
        (p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.2 ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) ∨
          p.1 = 1 / 2) ∧
      (∀ w ∈ P₀.graph.figure.2,
        (∀ q, w.1 q ∉ χ '' column) ∨ range w.1 ⊆ χ '' shortColumn) ∧
      ∀ i, (T i).figure.2 = {w ∈ P₀.graph.figure.2 | ∀ q, w.1 q ∉ χ '' column} ∪
        (Figure.image (𝓡 3) χ (diagramColumnFigure (F i))).2 := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · refine ⟨InManifold.Drawing.void M.orientation (χ 0), isEmptyElim, fun p _ hp => ?_,
        fun w hw => ?_, isEmptyElim⟩
      · rw [InManifold.Drawing.void_graph, InManifold.void_support] at hp
        exact hp.elim
      · rw [InManifold.Drawing.void_graph] at hw
        exact hw.elim
    obtain ⟨P, hP⟩ := (T i₀).exists_graph_eq
    have himg₂ : ∀ i, ∀ w ∈ (Figure.image (𝓡 3) χ (diagramColumnFigure (F i))).2,
        range w.1 ⊆ χ '' openCube := by
      rintro i w ⟨w₀, hw₀, -, hs⟩ _ hy
      rw [hs.range_eq] at hy
      obtain ⟨q, rfl⟩ := hy
      exact mem_image_of_mem χ (hsq i w₀ hw₀ q)
    refine ⟨P, fun i y hy => ?_, fun p hp hy => ?_, fun w hw => ?_, fun i => ?_⟩
    · rw [hsup i] at hy
      rw [hP, hsup i₀]
      rcases hy with hy | ⟨p, hp, rfl⟩
      · exact Or.inl (Or.inl hy)
      by_cases hps : p ∈ shortColumn
      · exact Or.inr (mem_image_of_mem χ hps)
      refine Or.inl (Or.inr (mem_image_of_mem χ ?_))
      rcases hp with ⟨z, hz, rfl⟩ | hp
      · exact Or.inl ⟨z, mem_diagramColumnFigure_of_notMem_Icc hz
          (fun h => hps (Icc_subset_shortColumn h)) _, rfl⟩
      · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hp
        exact absurd (Icc_subset_shortColumn (openCube_subset_Icc (hsq i w hw q))) hps
    · rw [hP, hsup i₀] at hy
      rcases hy with hy | ⟨p', hp', he'⟩
      · exact absurd (mem_image_of_mem χ hp) (hrp' _ hy)
      obtain rfl : p' = p := hinj (hcU (hcol i₀ hp')) (hcU (hshort hp)) he'
      rcases hp' with ⟨z, hz, rfl⟩ | hp'
      · exact side_diagramColumnFigure _ hz
      · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hp'
        have h := hsq i₀ w hw q
        exact Or.inl ⟨h.1.1, h.1.2, by linarith [h.2.1], by linarith [h.2.2]⟩
    · rw [hP, hT i₀] at hw
      exact hw.imp (hr₂ w) fun h => (himg₂ i₀ w h).trans
        (image_mono (openCube_subset_Icc.trans Icc_subset_shortColumn))
    · rw [hP, hT i₀, hT i]
      refine congrArg (· ∪ _) (Set.ext fun w => ⟨fun h => ⟨Or.inl h, hr₂ w h⟩, ?_⟩)
      rintro ⟨h | h, hoff⟩
      · exact h
      · exact absurd (image_mono openCube_subset_column
          (himg₂ i₀ w h (mem_range_self (⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ :
            unitSquare)))) (hoff _)
  -- one surgery
  obtain ⟨X₀, e, he⟩ := CGP.exists_smallModel M.orientation
  obtain ⟨L, τ, ψ, σ, hτ, g, hcov⟩ := exists_surgery_off_column he P₀ hU (hshort.trans hcU) hχ
    hinj hor hside fun c => by
      have hr : range (P₀.chart ∘ unitSquare.domRestrict (P₀.diagram.plaque c)) =
          P₀.chart '' (P₀.diagram.plaque c '' unitSquare) := by
        rw [range_comp, range_domRestrict]
      rw [← hr]
      exact (hcoupon (_, _) ⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩).imp
        (fun h => disjoint_left.2 <| by
          rintro _ ⟨q, rfl⟩ hy
          exact h q (image_mono hshort hy)) id
  obtain ⟨Θc, Vc, hΘc, hVc, hsVc, hΘcinj, hΘcdet, hΘcmap⟩ := CGP.exists_pullback_chart he hU hχ
    hinj hor isCompact_Icc (hshort.trans hcU) g
    fun q hq => hcov _ (Or.inr (mem_image_of_mem χ hq))
  obtain ⟨Θ₀, V₀, hΘ₀, hV₀, hsV₀, hΘ₀inj, hΘ₀det, hΘ₀map⟩ := CGP.exists_pullback he P₀ g
    fun q hq => hcov _ (Or.inl (by
      rw [InManifold.Drawing.support_graph]
      exact mem_image_of_mem _ hq))
  -- the slice of the column and the shared coupons
  let J := {c : Fin P₀.diagram.graph.coupons //
    ∀ q ∈ unitSquare, P₀.chart (P₀.diagram.plaque c q) ∉ χ '' column}
  let L₀ : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => ((1 / 2 : ℝ), q)
  have hL₀ : ∀ q, HasFDerivAt L₀
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) q := fun q =>
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id q)
  have hL₀m : ∀ q ∈ unitSquare, L₀ q ∈ shortColumn := fun q hq => by
    refine mem_shortColumn_iff.2 ⟨⟨⟨?_, ?_⟩, hq.1⟩, ?_, ?_⟩ <;>
      simp only [L₀] <;> linarith [hq.2.1, hq.2.2]
  let enum := (Fintype.equivFin J).symm
  let fam : Fin (Fintype.card J + 1) → ℝ × ℝ → ℝ × ℝ × ℝ :=
    Fin.cons (fun q => Θc (L₀ q)) fun a q => Θ₀ (P₀.diagram.plaque (enum a).1 q)
  have hpm : ∀ (c : Fin P₀.diagram.graph.coupons), ∀ q ∈ unitSquare,
      P₀.diagram.plaque c q ∈ V₀ := fun c q hq => hsV₀ (P₀.diagram.plaque_mem_support c hq)
  obtain ⟨a, ha, v, e₁, Dm, τ', ε₀, ψ', σ', hε₀, hFcube, hline, hpos, hg', hDL, hDψ, hDS, hup⟩ :=
    CGP.exists_placed_gluing hτ g (f := fam)
      (Fin.cases (hΘc.comp (contDiff_const.prodMk contDiff_id))
        fun a => hΘ₀.comp (P₀.diagram.plaque_contDiff _))
      (Fin.cases
        (fun q hq x y hxy => by
          simp only [fam, Fin.cons_zero] at hxy
          rw [fderiv_comp_space (hΘc.differentiable (by simp) _) (hL₀ q).differentiableAt,
            fderiv_comp_space (hΘc.differentiable (by simp) _) (hL₀ q).differentiableAt] at hxy
          have h := injective_of_det3_pos _ (hΘcdet _ (hsVc (hL₀m q hq))) hxy
          simp only [(hL₀ q).fderiv] at h
          exact congrArg Prod.snd h)
        fun a q hq x y hxy => by
          simp only [fam, Fin.cons_succ] at hxy
          rw [fderiv_comp_space (hΘ₀.differentiable (by simp) _)
              ((P₀.diagram.plaque_contDiff _).differentiable (by simp) q),
            fderiv_comp_space (hΘ₀.differentiable (by simp) _)
              ((P₀.diagram.plaque_contDiff _).differentiable (by simp) q)] at hxy
          exact P₀.diagram.plaque_immersion _ q hq
            (injective_of_det3_pos _ (hΘ₀det _ (hpm _ q hq)) hxy))
      (by
        have hx : ∀ (q : ℝ × ℝ), q ∈ unitSquare → ∀ (j : J), ∀ q' ∈ unitSquare,
            Θc (L₀ q) ≠ Θ₀ (P₀.diagram.plaque j.1 q') := fun q hq j q' hq' h => by
          refine j.2 q' hq' ⟨L₀ q, hshort (hL₀m q hq), ?_⟩
          rw [← (hΘcmap _ (hsVc (hL₀m q hq))).2, ← (hΘ₀map _ (hpm j.1 q' hq')).2, h]
        refine Fin.cases (Fin.cases (fun q hq q' hq' h => ⟨rfl, ?_⟩) fun a' q hq q' hq' h => ?_)
          fun a => Fin.cases (fun q hq q' hq' h => ?_) fun a' q hq q' hq' h => ?_
        · simp only [fam, Fin.cons_zero] at h
          exact congrArg Prod.snd (hΘcinj (hsVc (hL₀m q hq)) (hsVc (hL₀m q' hq')) h)
        · simp only [fam, Fin.cons_zero, Fin.cons_succ] at h
          exact absurd h (hx q hq _ q' hq')
        · simp only [fam, Fin.cons_zero, Fin.cons_succ] at h
          exact absurd h.symm (hx q' hq' _ q hq)
        · simp only [fam, Fin.cons_succ] at h
          obtain ⟨h1, h2⟩ := P₀.diagram.plaque_injective _ _ q q' hq hq'
            (hΘ₀inj (hpm _ q hq) (hpm _ q' hq') h)
          exact ⟨congrArg Fin.succ (enum.injective (Subtype.ext h1)), h2⟩)
      (Fin.cases (fun q hq => (hΘcmap _ (hsVc (hL₀m q hq))).1)
        fun a q hq => (hΘ₀map _ (hpm _ q hq)).1)
      ((((isCompact_Icc (a := ((0, 0, -(1 / 2)) : ℝ × ℝ × ℝ)) (b := (1, 1, 3 / 2))).image
        hΘc.continuous).union
          (P₀.diagram.isCompact_support.image hΘ₀.continuous)).image Skein.ofCoords3.continuous)
  set Fl := L.moved ha v
  -- moved maps
  set mv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun p => Knot.coords3 (Dm.toFun 1 (Skein.ofCoords3 p)) with hmv
  set O := Skein.ofCoords3 ⁻¹' Fl.toLink.imageᶜ with hO
  set Φ := (fun y => e (ψ' y)) ∘ CGP.sphereChart
  obtain ⟨hΦinj, hΦd⟩ := gluing_chart he hg'
  have hDFimg : ∀ x, Dm.toFun 1 x ∈ Fl.toLink.image ↔ x ∈ L.toLink.image := fun x => by
    simp only [Link.image, mem_iUnion, mem_range]
    refine ⟨fun ⟨k, t, hk⟩ => ?_, fun ⟨k, t, hk⟩ => ⟨e₁ k, t, by rw [← hDL k t, hk]⟩⟩
    obtain ⟨k, rfl⟩ := e₁.surjective k
    exact ⟨k, t, Dm.injective_at 1 ((hDL k t).trans hk)⟩
  have moved : ∀ {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {W : Set (ℝ × ℝ × ℝ)} {ch : ℝ × ℝ × ℝ → M.carrier},
      ContDiff ℝ ∞ θ → InjOn θ W →
      (∀ q ∈ W, 0 < det3 (fderiv ℝ θ q (1, 0, 0)) (fderiv ℝ θ q (0, 1, 0))
        (fderiv ℝ θ q (0, 0, 1))) →
      (∀ q ∈ W, Skein.ofCoords3 (θ q) ∉ L.toLink.image ∧
        e (ψ (toSphereThree (Skein.ofCoords3 (θ q)))) = ch q) →
      ContDiff ℝ ∞ (mv ∘ θ) ∧ InjOn (mv ∘ θ) W ∧
      (∀ q ∈ W, 0 < det3 (fderiv ℝ (mv ∘ θ) q (1, 0, 0)) (fderiv ℝ (mv ∘ θ) q (0, 1, 0))
        (fderiv ℝ (mv ∘ θ) q (0, 0, 1))) ∧
      ∀ q ∈ W, (mv ∘ θ) q ∈ O ∧ Φ ((mv ∘ θ) q) = ch q := fun {θ W ch} hθ hθi hθd hθm => by
    have hDs : ContDiff ℝ ∞ (Dm.toFun 1) := Dm.smooth_at 1
    refine ⟨Knot.coords3.contDiff.comp (hDs.comp (Skein.ofCoords3.contDiff.comp hθ)),
      fun q hq q' hq' h => hθi hq hq'
        (injective_ofCoords3 (Dm.injective_at 1 (Knot.coords3_injective h))),
      fun q hq => ?_, fun q hq => ⟨?_, ?_⟩⟩
    · have hd : fderiv ℝ (mv ∘ θ) q =
          (Knot.coords3.comp ((fderiv ℝ (Dm.toFun 1) (Skein.ofCoords3 (θ q))).comp
            (Skein.ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] E3))).comp (fderiv ℝ θ q) :=
        ((Knot.coords3.hasFDerivAt.comp _ (((hDs.differentiable (by simp) _).hasFDerivAt).comp _
          (Skein.ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] E3).hasFDerivAt)).comp q
            (hθ.differentiable (by simp) q).hasFDerivAt).fderiv
      rw [hd]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      have h := det3_map (Knot.coords3.comp ((fderiv ℝ (Dm.toFun 1) (Skein.ofCoords3 (θ q))).comp
        (Skein.ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] E3))) (fderiv ℝ θ q (1, 0, 0))
        (fderiv ℝ θ q (0, 1, 0)) (fderiv ℝ θ q (0, 0, 1))
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h
      rw [h]
      refine mul_pos ?_ (hθd q hq)
      exact (Dm.det_fderiv_pos 1 _).trans_eq (Skein.det3_coords3_eq_det _).symm
    · rw [hO, mem_preimage, hmv, Function.comp_apply, Skein.ofCoords3_coords3]
      exact fun h => (hθm q hq).1 ((hDFimg _).1 h)
    · show e (ψ' (CGP.sphereChart (mv (θ q)))) = ch q
      rw [CGP.sphereChart_eq_stereoInv, hmv, Skein.ofCoords3_coords3,
        ← Knot.toSphereThree_eq_stereoInv, hDψ _ (hθm q hq).1]
      exact (hθm q hq).2
  obtain ⟨hcs₀, hci₀, hcd₀, hcm₀⟩ := moved hΘc hΘcinj hΘcdet hΘcmap
  obtain ⟨h₀s, h₀i, h₀d, h₀m⟩ := moved hΘ₀ hΘ₀inj hΘ₀det hΘ₀map
  -- squeezing the column
  have haxis : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (fderiv ℝ (mv ∘ Θc) (1 / 2, 1 / 2, t) (0, 0, 1)).2.2 := fun t ht => by
    have h := hup 0 ((1 / 2 : ℝ), t) ⟨⟨by norm_num, by norm_num⟩, ht⟩
    simp only [fam, Fin.cons_zero] at h
    change 0 < (fderiv ℝ (fun r => (mv ∘ Θc) (L₀ r)) ((1 / 2 : ℝ), t) (0, 1)).2.2 at h
    rw [fderiv_comp_space (hcs₀.differentiable (by simp) _) (hL₀ _).differentiableAt,
      (hL₀ _).fderiv] at h
    simpa [L₀] using h
  obtain ⟨η, hη, hη1, hηup⟩ := exists_pos_forall_shrink_upward (ι := Σ i, Fin (F i).graph.coupons)
    hcs₀ haxis (fun c => (F c.1).plaque c.2) (fun c => (F c.1).plaque_contDiff c.2)
    fun c q hq => ⟨(F c.1).plaque_upward c.2 q hq,
      Ioo_subset_Icc_self ((F c.1).plaque_mem_openCube c.2 q hq).2⟩
  obtain ⟨a₀, ha₀, hbox⟩ : ∃ a : ℝ, 0 < a ∧ ∀ c : Σ i, Fin (F i).graph.coupons, ∀ q ∈ unitSquare,
      (F c.1).plaque c.2 q ∈ innerBox a := by
    have hev : ∀ (c : Σ i, Fin (F i).graph.coupons), ∀ᶠ a : ℝ in 𝓝 0, ∀ q ∈ unitSquare,
        (F c.1).plaque c.2 q ∈ innerBox a := fun c =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => by
        obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := (F c.1).plaque_mem_openCube c.2 q hq
        have hp := ((F c.1).plaque_contDiff c.2).continuous.comp (continuous_snd (X := ℝ))
        have ho : IsOpen {x : ℝ × (ℝ × ℝ) | (F c.1).plaque c.2 x.2 ∈ innerBox x.1} :=
          (((isOpen_lt continuous_fst hp.fst).inter
            (isOpen_lt hp.fst (continuous_const.sub continuous_fst))).inter
            (((isOpen_lt continuous_fst hp.snd.fst).inter
              (isOpen_lt hp.snd.fst (continuous_const.sub continuous_fst))).inter
            ((isOpen_lt continuous_const hp.snd.snd).inter
              (isOpen_lt hp.snd.snd continuous_const))))
        exact ho.mem_nhds ⟨⟨h1, by simpa using h2⟩, ⟨h3, by simpa using h4⟩,
          lt_trans (by norm_num) h5, lt_trans h6 (by norm_num)⟩
    obtain ⟨a, h, ha⟩ := (((Filter.eventually_all.2 hev).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨a, ha, h⟩
  obtain ⟨gs, Ψ, hgs, hgb, hgdet, hgout, hgshort, hgbox, hΨ, hΨχ, hΨout⟩ :=
    exists_squeeze M.orientation hU (hshort.trans hcU) hχ hinj hor hη hη1 ha₀
  have hgU : ∀ p ∈ U, gs p ∈ U := fun p hp => by
    by_cases h : p ∈ shortColumn
    · exact hcU (hshort ((hgshort p).1 h))
    · rwa [hgout p h]
  have hgmem : ∀ {S : Set (ℝ × ℝ × ℝ)}, shortColumn ⊆ S → ∀ {p}, p ∈ S → gs p ∈ S :=
    fun {S} hS {p} hp => by
      by_cases h : p ∈ shortColumn
      · exact hS ((hgshort p).1 h)
      · rwa [hgout p h]
  -- the chart and the graphs after squeezing
  set χ' := χ ∘ gs with hχ'
  have hinj' : InjOn χ' U := hinj.comp hgb.1.injOn hgU
  have himg : ∀ {S : Set (ℝ × ℝ × ℝ)}, shortColumn ⊆ S → χ' '' S = χ '' S := fun {S} hS => by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => mem_image_of_mem χ (hgmem hS hp)) ?_
    rintro _ ⟨p, hp, rfl⟩
    by_cases h : p ∈ shortColumn
    · obtain ⟨p', rfl⟩ := hgb.2 p
      exact ⟨p', hS ((hgshort p').2 h), rfl⟩
    · exact ⟨p, hp, by rw [hχ', Function.comp_apply, hgout p h]⟩
  set T' : ι → InManifold C M.orientation := fun i => (T i).mapDiffeomorph Ψ hΨ with hT'def
  have hclosed : IsClosed (χ '' shortColumn) :=
    ((isCompact_Icc (a := ((0, 0, -(1 / 2)) : ℝ × ℝ × ℝ))
      (b := (1, 1, 3 / 2))).image_of_continuousOn
      (hχ.continuousOn.mono (hshort.trans hcU))).isClosed
  have hT' : ∀ i, (T' i).figure =
      rest ⊔ Figure.image (𝓡 3) χ' (diagramColumnFigure (F i)) := fun i => by
    have hcolim : Figure.image (𝓡 3) (Ψ ∘ χ) (diagramColumnFigure (F i)) =
        Figure.image (𝓡 3) χ' (diagramColumnFigure (F i)) := by
      have hmem : ∀ p ∈ colPts i, p ∈ U := fun p hp => hcU (hcol i hp)
      conv_lhs => rw [← RibbonGraphB.Figure.map_id (diagramColumnFigure (F i))]
      refine Figure.image_map_of_eventuallyEq (diagramColumnFigure (F i))
        (fun _ _ => differentiableAt_id) (fun z hz => ?_)
        (fun z hz => Filter.eventually_of_mem
          (hU.mem_nhds (hmem _ (Or.inl (mem_image_of_mem _ hz)))) hΨχ)
        fun w hw q => hΨχ _ (hmem _ (Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)))
      exact (Ψ.mdifferentiable (by simp) _).comp _ ((hχ.contMDiffAt
        (hU.mem_nhds (hmem _ (Or.inl (mem_image_of_mem _ hz))))).mdifferentiableAt (by simp))
    rw [← hcolim, Figure.image_diffeomorph_comp]
    refine Prod.ext ?_ ?_
    · show _ '' (T i).figure.1 = _
      rw [hT i]
      simp only [Prod.fst_sup, sup_eq_union, image_union]
      refine congrArg (· ∪ _) ((image_congr fun z hz => ?_).trans (image_id' _))
      have hz' : z.1 ∉ χ '' shortColumn :=
        fun h => hr₁ z hz (image_mono shortColumn_subset_columnSlab h)
      have hev : (Ψ : M.carrier → M.carrier) =ᶠ[𝓝 z.1] id :=
        Filter.eventually_of_mem (hclosed.isOpen_compl.mem_nhds hz') hΨout
      refine sigma_tangent_ext (hΨout _ hz') ?_
      rw [hev.mfderiv_eq, mfderiv_id]
      rfl
    · show _ '' (T i).figure.2 = _
      rw [hT i]
      simp only [Prod.snd_sup, sup_eq_union, image_union]
      refine congrArg (· ∪ _) ((image_congr fun w hw => ?_).trans (image_id' _))
      exact Prod.ext (funext fun q => hΨout _ fun h => hr₂ w hw q (image_mono hshort h)) rfl
  have hsup' : ∀ i, (T' i).support = rp ∪ χ' '' colPts i := fun i => by
    rw [InManifold.support_eq_figure, show (T' i).strands = (T' i).figure.1 from rfl,
      show (T' i).coupons = (T' i).figure.2 from rfl, hT' i]
    simp only [Prod.fst_sup, Prod.snd_sup, sup_eq_union, image_union, biUnion_union]
    rw [union_union_union_comm, Figure.image_fst_union_iUnion_range]
  have hsupp' : ∀ i, (T' i).support ⊆ P₀.graph.support ∪ χ '' shortColumn := fun i y hy => by
    rw [hsup' i] at hy
    rcases hy with hy | ⟨p, hp, rfl⟩
    · exact hsupp₀ i (hsup i ▸ Or.inl hy)
    by_cases hps : p ∈ shortColumn
    · exact Or.inr (mem_image_of_mem χ ((hgshort p).1 hps))
    · rw [hχ', Function.comp_apply, hgout p hps]
      exact hsupp₀ i (hsup i ▸ Or.inr (mem_image_of_mem χ hp))
  have hcoup' : ∀ i, (T' i).figure.2 = {w ∈ P₀.graph.figure.2 | ∀ q, w.1 q ∉ χ '' column} ∪
      (Figure.image (𝓡 3) χ' (diagramColumnFigure (F i))).2 := fun i => by
    refine (congrArg Prod.snd (hT' i)).trans (congrArg (· ∪ _) ?_)
    show rest.2 = _
    have hc : rest.2 ∪ (Figure.image (𝓡 3) χ (diagramColumnFigure (F i))).2 = _ :=
      ((congrArg Prod.snd (hT i)).symm.trans (hcoup i) :)
    have himg₂ : ∀ w ∈ (Figure.image (𝓡 3) χ (diagramColumnFigure (F i))).2,
        ∃ q, w.1 q ∈ χ '' column := by
      rintro w ⟨w₀, hw₀, -, ρ, hρ, -⟩
      refine ⟨⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, ?_⟩
      rw [hρ]
      exact mem_image_of_mem χ (openCube_subset_column (hsq i w₀ hw₀ _))
    refine Set.ext fun w => ⟨fun h => (hc.subset (Or.inl h)).resolve_right fun h' => ?_,
      fun h => (hc.ge (Or.inl h)).resolve_right fun h' => ?_⟩
    · obtain ⟨q, hq⟩ := himg₂ w h'
      exact hr₂ w h q hq
    · obtain ⟨q, hq⟩ := himg₂ w h'
      exact h.2 q hq
  choose P hP using fun i => (T' i).exists_graph_eq
  have hcovP : ∀ i, ∀ q ∈ (P i).diagram.support,
      (P i).chart q ∈ P₀.graph.support ∪ χ '' shortColumn := fun i q hq => by
    refine hsupp' i ?_
    rw [← hP i, InManifold.Drawing.support_graph]
    exact mem_image_of_mem _ hq
  have hpull := fun i => CGP.exists_pullback he (P i) g fun q hq => hcov _ (hcovP i q hq)
  choose Θ V hΘ hV hsV hΘinj hΘdet hΘmap using hpull
  set Θc' := (mv ∘ Θc) ∘ gs
  set Vc' := gs ⁻¹' Vc
  have hVc' : IsOpen Vc' := hVc.preimage hgs.continuous
  have hsVc' : shortColumn ⊆ Vc' := fun p hp => hsVc ((hgshort p).1 hp)
  have hcs : ContDiff ℝ ∞ Θc' := hcs₀.comp hgs
  have hci : InjOn Θc' Vc' := hci₀.comp hgb.1.injOn fun p hp => hp
  have hcd : ∀ p ∈ Vc', 0 < det3 (fderiv ℝ Θc' p (1, 0, 0)) (fderiv ℝ Θc' p (0, 1, 0))
      (fderiv ℝ Θc' p (0, 0, 1)) := fun p hp => by
    rw [show fderiv ℝ Θc' p = (fderiv ℝ (mv ∘ Θc) (gs p)).comp (fderiv ℝ gs p) from
      fderiv_comp p (hcs₀.differentiable (by simp) _) (hgs.differentiable (by simp) _)]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [det3_map]
    exact mul_pos (hcd₀ _ hp) (hgdet p)
  have hcm : ∀ p ∈ Vc', Θc' p ∈ O ∧ Φ (Θc' p) = χ' p := fun p hp => hcm₀ (gs p) hp
  have himgQ : ∀ p ∈ shortColumn, Θc' p ∈ openCube := fun p hp =>
    hDS _ (mem_image_of_mem _ (Or.inl (mem_image_of_mem _ ((hgshort p).1 hp))))
  have hQV : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ Vc' := Icc_subset_shortColumn.trans hsVc'
  have hQcube : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Θc' p ∈ openCube := fun p hp =>
    himgQ p (Icc_subset_shortColumn hp)
  set Q := Θc' '' Icc (0 : ℝ × ℝ × ℝ) 1
  have hQO : Q ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hcm p (hQV hp)).1
  have hQiff : ∀ y ∈ O, (y ∈ Q ↔ Φ y ∈ χ' '' Icc (0 : ℝ × ℝ × ℝ) 1) := fun y hy => by
    refine ⟨fun ⟨p, hp, hpy⟩ => ⟨p, hp, ?_⟩, fun ⟨p, hp, hpy⟩ => ⟨p, hp, ?_⟩⟩
    · rw [← hpy, (hcm p (hQV hp)).2]
    · exact hΦinj (hcm p (hQV hp)).1 hy ((hcm p (hQV hp)).2.trans hpy)
  -- the drawings
  let K₀ : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C) := range fun j : J =>
    (unitSquare.domRestrict ((mv ∘ Θ₀) ∘ P₀.diagram.plaque j.1),
      Arrow.mk (P₀.diagram.colouring.coupon j.1))
  have hmapF : ∀ i, Figure.image (𝓡 3) Φ ((F i).figure.map Θc') =
      Figure.image (𝓡 3) χ' (F i).figure := fun i =>
    Figure.image_map_of_eventuallyEq (F i).figure (fun z _ => hcs.differentiable (by simp) _)
      (fun z hz => (hΦd _ (hcm _ (hQV ((F i).mem_Icc_of_mem_figure.1 _ hz))).1).1)
      (fun z hz => by
        filter_upwards [hVc'.mem_nhds (hQV ((F i).mem_Icc_of_mem_figure.1 _ hz))] with p hp
        exact (hcm p hp).2)
      fun w hw q => (hcm _ (hQV (openCube_subset_Icc (hsq i w hw q)))).2
  have hK₀out : ∀ k ∈ K₀, Disjoint (range k.1) Q := by
    rintro _ ⟨j, rfl⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ hq
    have h := (hQiff _ (h₀m _ (hpm j.1 q q.2)).1).1 hq
    rw [show Φ _ = _ from (h₀m _ (hpm j.1 q q.2)).2] at h
    exact j.2 q q.2 ((himg hshort).le (image_mono hcube h))
  have hKFin : ∀ i, ∀ k ∈ ((F i).figure.map Θc').2, ∀ q, k.1 q ∈ Q := by
    rintro i _ ⟨w, hw, rfl⟩ q
    exact mem_image_of_mem _ (openCube_subset_Icc (hsq i w hw q))
  have hex : ∀ i, ∃ R : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      R.figure.2 = ((F i).figure.map Θc').2 ∪ K₀ ∧
      (T' i).figure = Figure.image (𝓡 3) Φ R.figure ∧ ∀ p ∈ R.support, p ∈ O := fun i => by
    obtain ⟨hs, hi, hd, hm⟩ := moved (hΘ i) (hΘinj i) (hΘdet i) (hΘmap i)
    rw [← hP i]
    refine exists_squares' (P i) hΦinj (fun y hy => (hΦd y hy).1) hs (hV i) (hsV i) hi hd hm
      (fun q hq => by
        obtain ⟨hqO, hqΦ⟩ := hm q (hsV i hq)
        rcases hcovP i q hq with h | ⟨p, hp, hpe⟩
        · rw [InManifold.Drawing.support_graph] at h
          obtain ⟨p, hp, hpe⟩ := h
          have hp' := hsV₀ hp
          rw [hΦinj hqO (h₀m p hp').1 (hqΦ.trans (hpe.symm.trans (h₀m p hp').2.symm))]
          exact hDS _ (mem_image_of_mem _ (Or.inr (mem_image_of_mem _ hp)))
        · have hp' := hsVc hp
          rw [hΦinj hqO (hcm₀ p hp').1 (hqΦ.trans (hpe.symm.trans (hcm₀ p hp').2.symm))]
          exact hDS _ (mem_image_of_mem _ (Or.inl (mem_image_of_mem _ hp)))) ?_ ?_ ?_
    · rintro k (⟨w, hw, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨c, rfl⟩ := hw
        refine ⟨Θc' ∘ (F i).plaque c, hcs.comp ((F i).plaque_contDiff c), fun q hq => ?_, rfl⟩
        have hp := (F i).plaque_mem_openCube c q hq
        have hpV := hQV (openCube_subset_Icc hp)
        have hdd := fderiv_comp_space (hcs.differentiable (by simp) _)
          (((F i).plaque_contDiff c).differentiable (by simp) q)
        refine ⟨fun x y hxy => (F i).plaque_immersion c q hq (injective_of_det3_pos _ (hcd _ hpV)
          ((hdd x).symm.trans (hxy.trans (hdd y)))), ?_, (hcm _ hpV).1⟩
        show 0 < (fderiv ℝ (fun r => Θc' ((F i).plaque c r)) q (0, 1)).2.2
        have hb := hbox ⟨i, c⟩ q hq
        have hev : gs =ᶠ[𝓝 ((F i).plaque c q)] lateralShrink η := Filter.eventually_of_mem
          ((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds hb) hgbox
        rw [hdd, fderiv_comp _ (hcs₀.differentiable (by simp) _) (hgs.differentiable (by simp) _),
          ContinuousLinearMap.comp_apply, hev.fderiv_eq, hev.self_of_nhds]
        exact hηup ⟨i, c⟩ q hq
      · refine ⟨(mv ∘ Θ₀) ∘ P₀.diagram.plaque j.1,
          h₀s.comp (P₀.diagram.plaque_contDiff _), fun q hq => ⟨fun x y hxy => ?_, ?_,
            (h₀m _ (hpm j.1 q hq)).1⟩, rfl⟩
        · have hdd := fderiv_comp_space (h₀s.differentiable (by simp) _)
            ((P₀.diagram.plaque_contDiff j.1).differentiable (by simp) q)
          exact P₀.diagram.plaque_immersion j.1 q hq (injective_of_det3_pos _
            (h₀d _ (hpm j.1 q hq)) ((hdd x).symm.trans (hxy.trans (hdd y))))
        · have h := hup (Fintype.equivFin J j).succ q hq
          simp only [fam, Fin.cons_succ, enum, Equiv.symm_apply_apply] at h
          exact h
    · intro k hk k' hk' q q' h
      rcases hk with hk | hk <;> rcases hk' with hk' | hk'
      · obtain ⟨w, hw, rfl⟩ := hk
        obtain ⟨w', hw', rfl⟩ := hk'
        have hww : w.1 q = w'.1 q' :=
          hci (hQV (openCube_subset_Icc (hsq i w hw q)))
            (hQV (openCube_subset_Icc (hsq i w' hw' q'))) h
        obtain ⟨c, rfl⟩ := hw
        obtain ⟨c', rfl⟩ := hw'
        obtain ⟨rfl, -⟩ := (F i).plaque_injective c c' q q' q.2 q'.2 hww
        rfl
      · exact absurd (h ▸ hKFin i k hk q) (disjoint_left.1 (hK₀out k' hk') (mem_range_self q'))
      · exact absurd (h ▸ hKFin i k' hk' q') (disjoint_left.1 (hK₀out k hk) (mem_range_self q))
      · obtain ⟨j, rfl⟩ := hk
        obtain ⟨j', rfl⟩ := hk'
        obtain ⟨hj, -⟩ := P₀.diagram.plaque_injective j.1 j'.1 q q' q.2 q'.2
          (h₀i (hpm _ q q.2) (hpm _ q' q'.2) h)
        rw [Subtype.ext hj]
    · rw [hP i, hcoup' i]
      have hu : (Figure.image (𝓡 3) Φ
          ((∅, ((F i).figure.map Θc').2 ∪ K₀) : Figure C)).2 =
          (Figure.image (𝓡 3) Φ ((∅, K₀) : Figure C)).2 ∪
            (Figure.image (𝓡 3) Φ ((F i).figure.map Θc')).2 := by
        ext w
        simp only [Figure.image, mem_ofPred_eq, mem_union, or_and_right, exists_or]
        exact or_comm
      rw [hu, hmapF]
      refine congrArg (· ∪ _) (Set.ext fun w => ?_)
      have hpl : ∀ j : J, Φ ∘ unitSquare.domRestrict ((mv ∘ Θ₀) ∘ P₀.diagram.plaque j.1) =
          P₀.chart ∘ unitSquare.domRestrict (P₀.diagram.plaque j.1) := fun j =>
        funext fun q => (h₀m _ (hpm j.1 q q.2)).2
      constructor
      · rintro ⟨⟨_, ⟨c, rfl⟩, h2, hs⟩, hoff⟩
        have hj : ∀ q ∈ unitSquare, P₀.chart (P₀.diagram.plaque c q) ∉ χ '' column :=
          fun q hq hm => by
            obtain ⟨q', hq'⟩ : P₀.chart (P₀.diagram.plaque c q) ∈ range w.1 := by
              rw [hs.range_eq]
              exact ⟨⟨q, hq⟩, rfl⟩
            exact hoff q' (hq' ▸ hm)
        refine ⟨_, ⟨⟨c, hj⟩, rfl⟩, h2, ?_⟩
        rw [hpl ⟨c, hj⟩]
        exact hs
      · rintro ⟨_, ⟨j, rfl⟩, h2, hs⟩
        rw [hpl j] at hs
        refine ⟨⟨_, ⟨j.1, rfl⟩, h2, hs⟩, fun q hm => ?_⟩
        obtain ⟨q', hq'⟩ := hs.range_eq.le (mem_range_self q)
        have e' : P₀.chart (P₀.diagram.plaque j.1 q') = w.1 q := hq'
        exact j.2 q' q'.2 (e'.symm ▸ hm)
  choose R hR₂ hRT hRO using hex
  -- the annuli
  obtain ⟨A, κa, hκa, hAc, hann, hcsA⟩ := Diagram.exists_annuli Fl (𝟙_ C) hFcube
  have hG := fun i => exists_union_annuli hκa hAc hann (fun k t => (hcsA k t).1) (R i) (hRO i)
  choose G κ hκ hst hGfig hfilter using hG
  set o₀ := Manifold.Orientation.ofOther X₀.orientation
  have hg'' : Fl.toLink.IsSurgeryGluing o₀.toOther τ' ψ' σ' := by
    rwa [Manifold.Orientation.toOther_ofOther]
  have he' : o₀.Preserves M.orientation e :=
    (Manifold.Orientation.preserves_toOther_iff o₀ M.orientation e).1
      (by rwa [Manifold.Orientation.toOther_ofOther])
  have hmap := (SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing hg'' hpos).comp_diffeomorph
    e he'
  -- the parts inside and outside the cube
  have hRfst : ∀ i, ∀ z ∈ (R i).figure.1, z.1 ∈ O := fun i z hz => hRO i _ (by
    rw [(R i).support_eq_figure]
    exact Or.inl ⟨z, hz, rfl⟩)
  have hAO : ∀ z ∈ A.figure.1, z.1 ∉ O := by
    rintro _ ⟨ρ, t, -, c₁, -, c₂, -, c₃, rfl⟩ h
    obtain ⟨k, rfl⟩ := hκa.2 ρ
    exact h (mem_iUnion.2 ⟨k, t, ((hcsA k t).1).symm⟩)
  have hsep : ∀ i (B : Set M.carrier), (Figure.image (𝓡 3) Φ
      (({z ∈ (R i).figure.1 | Φ z.1 ∈ B}, ∅) : Figure C)).1 =
      {y ∈ (T' i).figure.1 | y.1 ∈ B} := fun i B => by
    rw [hRT i]
    ext y
    simp only [Figure.image, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨hz, hB⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hB⟩
    · rintro ⟨⟨z, hz, rfl⟩, hB⟩
      exact ⟨z, ⟨hz, hB⟩, rfl⟩
  have hin₁ : ∀ i, {z ∈ (R i).figure.1 | z.1 ∈ Q} = ((F i).figure.map Θc').1 := fun i => by
    have h : {z ∈ (R i).figure.1 | z.1 ∈ Q} =
        {z ∈ (R i).figure.1 | Φ z.1 ∈ χ' '' Icc (0 : ℝ × ℝ × ℝ) 1} :=
      Set.ext fun z => and_congr_right fun hz => hQiff _ (hRfst i z hz)
    refine eq_of_image_eq hΦinj (fun y hy => (hΦd y hy).2) (fun z hz => hRfst i z hz.1)
      (fun _ ⟨z, hz, e⟩ => e ▸ (hcm _ (hQV ((F i).mem_Icc_of_mem_figure.1 _ hz))).1) ?_
    rw [h, hsep i]
    refine Eq.trans ?_ (congrArg Prod.fst (hmapF i).symm :)
    rw [hT' i]
    ext y
    constructor
    · rintro ⟨hy | ⟨z, hz, rfl⟩, p, hp, hpy⟩
      · exact absurd ((himg shortColumn_subset_columnSlab).le
          ⟨p, shortColumn_subset_columnSlab (Icc_subset_shortColumn hp), hpy⟩) (hr₁ y hy)
      · obtain rfl : p = z.1 := hinj' (hcU (hcube hp))
          (hcU (columnSlab_subset_column hz.2)) hpy
        exact ⟨z, (sep_diagramColumnFigure_Icc (F i)).le ⟨hz, hp⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz, hp⟩ := (sep_diagramColumnFigure_Icc (F i)).ge hz
      exact ⟨Or.inr ⟨z, hz, rfl⟩, mem_image_of_mem χ' hp⟩
  have hout₁ : ∀ i j,
      {z ∈ (R i).figure.1 | z.1 ∉ Q} = {z ∈ (R j).figure.1 | z.1 ∉ Q} := fun i j => by
    have h : ∀ i, {z ∈ (R i).figure.1 | z.1 ∉ Q} =
        {z ∈ (R i).figure.1 | Φ z.1 ∈ (χ' '' Icc (0 : ℝ × ℝ × ℝ) 1)ᶜ} := fun i =>
      Set.ext fun z => and_congr_right fun hz => not_congr (hQiff _ (hRfst i z hz))
    refine eq_of_image_eq hΦinj (fun y hy => (hΦd y hy).2) (fun z hz => hRfst i z hz.1)
      (fun z hz => hRfst j z hz.1) ?_
    rw [h i, h j, hsep i, hsep j, hT' i, hT' j]
    have aux : ∀ i j, ∀ y ∈ (rest ⊔ Figure.image (𝓡 3) χ' (diagramColumnFigure (F i))).1,
        y.1 ∉ χ' '' Icc (0 : ℝ × ℝ × ℝ) 1 →
          y ∈ (rest ⊔ Figure.image (𝓡 3) χ' (diagramColumnFigure (F j))).1 := by
      rintro i j y (hy | ⟨z, hz, rfl⟩) hn
      · exact Or.inl hy
      · exact Or.inr ⟨z, mem_diagramColumnFigure_of_notMem_Icc hz
          (fun hp => hn (mem_image_of_mem χ' hp)) _, rfl⟩
    exact Set.ext fun y => ⟨fun hy => ⟨aux i j y hy.1 hy.2, hy.2⟩,
      fun hy => ⟨aux j i y hy.1 hy.2, hy.2⟩⟩
  have hG₂ : ∀ i, (G i).figure.2 = ((F i).figure.map Θc').2 ∪ K₀ := fun i => by
    rw [← hR₂ i]
    exact (congrArg Prod.snd (hfilter i) :)
  have hGin : ∀ i, (({z ∈ (G i).figure.1 | z.1 ∈ Q},
      {w ∈ (G i).figure.2 | (range w.1 ∩ Q).Nonempty}) : Figure C) = (F i).figure.map Θc' :=
    fun i => by
      refine Prod.ext ?_ ?_
      · show {z ∈ (G i).figure.1 | z.1 ∈ Q} = _
        rw [← hin₁ i, hGfig i]
        exact Set.ext fun z => ⟨fun hz => ⟨hz.1.resolve_right fun h => hAO z h (hQO hz.2), hz.2⟩,
          fun hz => ⟨Or.inl hz.1, hz.2⟩⟩
      · show {w ∈ (G i).figure.2 | (range w.1 ∩ Q).Nonempty} = _
        rw [hG₂ i]
        refine Set.ext fun w => ⟨fun hw => hw.1.resolve_right fun h =>
          not_disjoint_iff_nonempty_inter.2 hw.2 (hK₀out w h), fun hw => ⟨Or.inl hw, ?_⟩⟩
        let q : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
        exact ⟨_, mem_range_self q, hKFin i w hw q⟩
  have hGout : ∀ i, (({z ∈ (G i).figure.1 | z.1 ∉ Q},
      {w ∈ (G i).figure.2 | Disjoint (range w.1) Q}) : Figure C) =
      ({z ∈ (R i).figure.1 | z.1 ∉ Q} ∪ A.figure.1, K₀) := fun i => by
    refine Prod.ext ?_ ?_
    · show {z ∈ (G i).figure.1 | z.1 ∉ Q} = _
      rw [hGfig i]
      exact Set.ext fun z => ⟨fun hz => hz.1.imp (fun h => ⟨h, hz.2⟩) id,
        fun hz => hz.elim (fun h => ⟨Or.inl h.1, h.2⟩)
          fun h => ⟨Or.inr h, fun hq => hAO z h (hQO hq)⟩⟩
    · show {w ∈ (G i).figure.2 | Disjoint (range w.1) Q} = _
      rw [hG₂ i]
      refine Set.ext fun w => ⟨fun hw => hw.1.resolve_left fun h => ?_,
        fun hw => ⟨Or.inr hw, hK₀out w hw⟩⟩
      let q : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      exact disjoint_left.1 hw.2 (mem_range_self q) (hKFin i w h q)
  have hεimg : (fun p => surfacePt (Θc' p)) '' Icc 0 1 = surfacePt '' Q :=
    image_comp surfacePt Θc' _
  have hεd : ∀ p w, spaceDeriv (M := ℝ × ℝ) (fun p => surfacePt (Θc' p)) p w =
      fderiv ℝ Θc' p w := fun p w => spaceDeriv_plane (hcs.differentiable (by simp) p) w
  have hεcube : IsSurfaceCube openSquareOpens fun p => surfacePt (Θc' p) :=
    ⟨contMDiff_iff_contDiff.2 (hcs.fst.prodMk hcs.snd.fst), hcs.snd.snd,
      fun p hp p' hp' h => hci (hQV hp) (hQV hp') (surfacePt_injective h),
      fun p hp => ⟨(hQcube p hp).1, Ioo_subset_Icc_self (hQcube p hp).2, by
        rw [hεd, hεd, hεd]
        exact hcd p (hQV hp)⟩⟩
  have hpush : ∀ T : Figure C, Figure.push (M := ℝ × ℝ) (fun p => surfacePt (Θc' p)) T =
      (T.map Θc').toSurface := fun T => by
    simp only [Figure.push, Figure.toSurface, Figure.map, image_image, hεd]
    rfl
  refine ⟨Ψ, hΨ, _, _, (Knot.Tube.ofPeriodOne hg''.tubes (Equiv.refl _)).toSphere,
    fun y => e (ψ' y),
    G, κ, fun p => surfacePt (Θc' p), fun i => ?_, fun {m} f => ⟨hεcube, fun a => ?_,
      fun a b => ?_⟩, fun i k s _ hmem => ?_, fun i i' k => by rw [(hst i k).1, (hst i' k).1]⟩
  · refine ⟨hmap, hκ i, fun k => ⟨(hst i k).2.2.1, (hst i k).2.2.2, ε₀, hε₀, fun s c hc => ?_⟩, ?_⟩
    · rw [CGP.sphereChart_eq_stereoInv, map_add, map_smul, (hst i k).1, (hst i k).2.1,
        (hcsA k s).1, (hcsA k s).2, ← hline k s c hc]
      show _ = Knot.stereoInv (τ' k ((2 * Real.pi)⁻¹ * (2 * Real.pi * s), (c : ℂ)))
      rw [inv_mul_cancel_left₀ (by positivity)]
    · rw [hfilter i]
      exact hRT i
  · rw [Diagram.figure_toSurface, hεimg, toSurface_inside, hGin (f a), hpush]
  · rw [Diagram.figure_toSurface, Diagram.figure_toSurface, hεimg, toSurface_outside,
      toSurface_outside, hGout (f a), hGout (f b), hout₁ (f a) (f b)]
  · rw [hεimg] at hmem
    have h := hQO (surfacePt_injective.mem_set_image.1 hmem)
    rw [(hst i k).1] at h
    exact h (mem_iUnion.2 ⟨k, s, ((hcsA k s).1).symm⟩)

end SkeinStructure.GraphBasis

end
