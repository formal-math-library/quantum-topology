/-
The number of the closing turned in a hole.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Rim.Core
import Canon.DefectTQFT.Proofs.RT.Handlebody.Rim.TurnedLink
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Precomposition
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.QuantumRepresentation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The closing turned in a hole

A cofilling by linking loops moved by the turn in a hole differs from the cofilling itself by a
full turn of one linking ribbon, so its numbers are the twist of the colour of that ribbon times
those of the cofilling. Since the turn extends the twist about the rim, the operator of that
twist followed by the cofilling is, up to one scalar, the twist times the cofilling.

## Main definitions

* `DefectTQFT.HandlebodyModel.movedCofilling`: a cofilling moved by a diffeomorphism.

## Main results

* `DefectTQFT.HandlebodyModel.cofillingValue_moved`: the number of the turned cofilling.
* `DefectTQFT.HandlebodyModel.exists_rimTwistCofilling`: the operator of the twist.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat DGGPR DGGPR.Spanning
open DGGPR.StateSpace (Handlebody.solid Handlebody.openSolid)
open DGGPR.StateSpace.SphereGluing (near far turnInv far_eq_near turnInv_ne_zero turnInv_turnInv)
open DGGPR.StateSpace.Handlebody (handleDiagram)
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.RT (centrePoint turnColumn pointTurn IsRestingAngle)

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

/-- The diffeomorphisms of the outside of the handlebody. -/
abbrev ComplementDiffeo (g : ℕ) : Type :=
  (StateSpace.Complement.bordism g).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
    (StateSpace.Complement.bordism g).carrier

section Figures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {g : ℕ}
  (Φ : ComplementDiffeo g)
  (hΦ : (StateSpace.Complement.bordism g).orientation.Preserves
    (StateSpace.Complement.bordism g).orientation Φ)
  {E : Boundary C} (hE : E.pts = ∅) (Γ : Diagram E (Boundary.empty : Boundary C))
  (hΓ : ∀ p ∈ Γ.support, closeMap g p ∉ Handlebody.solid g)

/-- **A cofilling moved by a diffeomorphism of the outside.** -/
def movedCofilling : DecoratedCobordism (handleSurface (C := C) g) DecoratedSurface.empty :=
  ⟨StateSpace.Complement.bordism g,
    { (cofilling g hE Γ hΓ).graph with
      chart := fun _ => Φ ∘ outChart g
      contMDiffOn_chart := fun _ => Φ.contMDiff.comp_contMDiffOn (contMDiffOn_outChart g)
      injOn_chart := fun _ _ hp _ hq h => injOn_outChart g hp hq (Φ.injective h)
      preservesAt_chart := fun _ p hp => (hΦ _).comp (preservesAt_outChart g hp)
        (Φ.mdifferentiable (by simp) _)
        (((contMDiffOn_outChart g).contMDiffAt
          ((isOpen_outNhd g).mem_nhds hp)).mdifferentiableAt (by simp))
      bottom_end := fun a ha => ((Set.eq_empty_iff_forall_notMem.1 hE) a ha).elim
      marks_bottom := fun _ hp => False.elim hp
      top_end := fun _ ha => False.elim ha
      marks_top := fun _ hp => False.elim hp }, 0⟩

include hE hΓ in
theorem support_subset_outNhd : Γ.support ⊆ outNhd g := fun p hp =>
  ⟨support_subset_openCube_of_pts_eq_empty Γ hE rfl hp, hΓ p hp⟩

theorem figure_movedCofilling :
    (movedCofilling Φ hΦ hE Γ hΓ).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (Φ ∘ outChart g) Γ.figure :=
  figure_eq_image (movedCofilling Φ hΦ hE Γ hΓ).graph hE rfl (φ := Φ ∘ outChart g) fun _ => rfl

/-- The inverse diffeomorphism carries the moved graph back. -/
theorem map_figure_movedCofilling (Ψ : ComplementDiffeo g) (h : ∀ w, Ψ (Φ w) = w) :
    BordismFigure.map (C := C) (X := (movedCofilling Φ hΦ hE Γ hΓ).toBordismB.carrier)
        (Y := (cofilling g hE Γ hΓ).toBordismB.carrier) Ψ
        (movedCofilling Φ hΦ hE Γ hΓ).graph.figure =
      (cofilling g hE Γ hΓ).graph.figure := by
  rw [figure_eq_image (cofilling g hE Γ hΓ).graph hE rfl (φ := outChart g) fun _ => rfl,
    figure_movedCofilling]
  exact map_image_eq (W' := StateSpace.Complement.bordism g) (isOpen_outNhd g)
    (Φ.contMDiff.comp_contMDiffOn (contMDiffOn_outChart g)) (Ψ.mdifferentiable (by simp))
    (fun _ _ => h _) Γ (support_subset_outNhd hE Γ hΓ)

/-- The moved graph seen in the sphere, for a diffeomorphism read from a map of space. -/
theorem map_figure_movedCofilling_sphere {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hT : ∀ w, StateSpace.Complement.toSpace g (Φ w) =
      outsideMap T (StateSpace.Complement.toSpace g w))
    (hT0 : ∀ q, q ∉ Handlebody.solid g → T q ≠ 0) :
    BordismFigure.map (X := (movedCofilling Φ hΦ hE Γ hΓ).toBordismB.carrier)
        (far ∘ StateSpace.Complement.toSpace g) (movedCofilling Φ hΦ hE Γ hΓ).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (near ∘ T ∘ closeMap g) Γ.figure := by
  rw [figure_movedCofilling]
  refine map_image_eq (W' := BordismB.sphere 2) (isOpen_outNhd g)
    (Φ.contMDiff.comp_contMDiffOn (contMDiffOn_outChart g)) (mdifferentiableAt_far_toSpace g)
    (fun p hp => ?_) Γ (support_subset_outNhd hE Γ hΓ)
  show far (StateSpace.Complement.toSpace g (Φ (outChart g p))) = near (T (closeMap g p))
  rw [hT, toSpace_outChart g hp, outsideMap_turnInv (closeMap_ne_zero g hp.2),
    far_eq_near (turnInv_ne_zero (hT0 _ hp.2)), turnInv_turnInv]

end Figures

section Value

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (hθ : IsModular k θ) (hD : D ^ 2 = premodularDim k θ) (Z : RTTheory k θ D)
  {g : ℕ} (j : Fin (g + 1))

include hθ hD in
/-- **The number of the turned cofilling** is the twist times that of the cofilling. -/
theorem cofillingValue_moved (Φ : ComplementDiffeo g)
    (hΦ : (StateSpace.Complement.bordism g).orientation.Preserves
      (StateSpace.Complement.bordism g).orientation Φ)
    (hT : ∀ w, StateSpace.Complement.toSpace g (Φ w) =
      outsideMap (rimTurn g j (-rimAngle)) (StateSpace.Complement.toSpace g w))
    {X₀ Y : ℕ → C} (f₀ : 𝟙_ C ⟶ labelObj (footColour X₀ Y) (linkRow (g + 1)))
    {E : Boundary C} (hE : E.pts = ∅) (Γ : Diagram E (Boundary.empty : Boundary C))
    (hΓ : ∀ p ∈ Γ.support, closeMap g p ∉ Handlebody.solid g)
    (hfig : Γ.figure = linkingFigure X₀ Y g f₀) {a : k} (ha : θ.hom.app (Y j) = a • 𝟙 (Y j))
    (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)) :
    Z.unit.inv.hom ((Z.map (movedCofilling Φ hΦ hE Γ hΓ)).hom
        (fillingVector Z.map Z.unit (handleFilling g X φ))) =
      a * Z.unit.inv.hom ((Z.map (cofilling g hE Γ hΓ)).hom
        (fillingVector Z.map Z.unit (handleFilling g X φ))) := by
  obtain ⟨β₀, hβ₀, -⟩ := (handleSurface (C := C) g).isLagrangian
  set m : ℤ := 0 + 0 - β₀.maslovIndexB
    ((StateSpace.Handlebody.bordism g).pushLagrangian
      (DecoratedSurface.empty : DecoratedSurface C).lagrangian)
    (handleSurface (C := C) g).lagrangian
    ((StateSpace.Complement.bordism g).pullLagrangian
      (DecoratedSurface.empty : DecoratedSurface C).lagrangian)
  set N := cofilling g hE Γ hΓ
  set N' := movedCofilling Φ hΦ hE Γ hΓ
  obtain ⟨G, hG⟩ := DecoratedCobordism.exists_isGluing (handleFilling g X φ) N
  obtain ⟨G', hG'⟩ := DecoratedCobordism.exists_isGluing (handleFilling g X φ) N'
  obtain ⟨ψ, hψ, hψfig⟩ := exists_sphereEquiv_of_graph g X φ N.graph 0 hG
  obtain ⟨ψ', hψ', hψfig'⟩ := exists_sphereEquiv_of_graph g X φ N'.graph 0 hG'
  obtain ⟨i₁, i₂, -, -, -, -, β, hβ, hw⟩ := id hG
  obtain rfl : β = β₀ := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ hβ₀
  obtain ⟨i₁', i₂', -, -, -, -, β', hβ', hw'⟩ := id hG'
  obtain rfl : β' = β := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ' hβ
  -- the drawings in the column
  have h0 := RT.isRestingAngle_zero
  have h1 := isRestingAngle_rimAngle
  obtain ⟨E₀, hE₀⟩ := (pointTurn (Y j) h0).exists_diagram (centrePoint (Y j)) (centrePoint (Y j))
    (RT.pts_boundary_pointTurn (Y j) h0).1 (RT.pts_boundary_pointTurn (Y j) h0).2
  obtain ⟨E₁, hE₁⟩ := (pointTurn (Y j) h1).exists_diagram (centrePoint (Y j)) (centrePoint (Y j))
    (RT.pts_boundary_pointTurn (Y j) h1).1 (RT.pts_boundary_pointTurn (Y j) h1).2
  have hθY : θ.hom.app (centrePoint (Y j)).evalObj = a • 𝟙 (centrePoint (Y j)).evalObj := by
    have key : ∀ W : C, W = Y j → θ.hom.app W = a • 𝟙 W := by rintro _ rfl; exact ha
    exact key _ (Boundary.evalObj_of_pts_eq_singleton
      (a := ((1 / 2, 1 / 2), (1, 0), Y j, true)) rfl rfl)
  have hnone : ∀ (E : Diagram (centrePoint (Y j)) (centrePoint (Y j))), E.figure.2 = ∅ →
      ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).1 = 1 / 2 ∧
        ∃ s : ℝ, 0 < s ∧ fderiv ℝ (E.plaque c) q (0, 1) = (0, 0, s) := fun E hE c => by
    exact (Fin.cast (E.coupons_eq_zero_of_figure hE) c).elim0
  -- the chart
  have hU := column_subset_topChartDomain
  have hσd : Differentiable ℝ (linkColumn j) := (contDiff_linkColumn j).differentiable (by simp)
  have hχ : IsSpaceChart (BordismB.sphere 2).orientation (near ∘ linkColumn j) topChartDomain :=
    { isOpen := isOpen_topChartDomain
      contMDiffOn := (StateSpace.SphereGluing.isLocalDiffeomorph_near.contMDiff.comp
        (contMDiff_iff_contDiff.2 (contDiff_linkColumn j))).contMDiffOn
      injOn := fun p hp q hq e => injOn_linkColumn j hp hq
        (StateSpace.SphereGluing.injective_near e)
      preservesAt := fun p hp => (StateSpace.SphereGluing.preservesAt_near _).comp
        (preservesAt_linkColumn hp) (mdifferentiableAt_near _) (hσd p).mdifferentiableAt }
  set R := linkRest g j X₀ Y f₀
  set Hh := (handleDiagram g [] (loopColours g X) φ).figure.map (closingPlace g)
  set rest := Figure.image (𝓡∂ (2 + 1)) (near) R ⊔
    Figure.image (𝓡∂ (2 + 1)) (near ∘ closeMap g) Hh with hrest
  have hmapcol : ∀ ψ : ℝ → ℝ, Figure.image (𝓡∂ (2 + 1)) near
      ((turnColumn (Y j) ψ).map (linkColumn j)) =
      Figure.image (𝓡∂ (2 + 1)) (near ∘ linkColumn j) (turnColumn (Y j) ψ) := fun ψ =>
    image_map_of_mdifferentiableAt _ (fun _ _ => mdifferentiableAt_near _) fun z _ => hσd _
  have hclose : Figure.image (𝓡∂ (2 + 1)) (near ∘ closeMap g) Γ.figure =
      Figure.image (𝓡∂ (2 + 1)) near (linkSpace g X₀ Y f₀) := by
    rw [hfig, linkSpace, image_map_of_mdifferentiableAt _ (fun _ _ => mdifferentiableAt_near _)
      fun z _ => ((contDiff_closeMap g).differentiable (by simp)) _]
  have hoff : ∀ z ∈ Γ.figure.1, closeMap g z.1 ∉ Handlebody.solid g := fun z hz =>
    hΓ _ (Γ.fst_mem_support_of_mem_figure hz)
  have hturn : Figure.image (𝓡∂ (2 + 1)) (near ∘ rimTurn g j (-rimAngle) ∘ closeMap g) Γ.figure =
      Figure.image (𝓡∂ (2 + 1)) near ((linkSpace g X₀ Y f₀).map (rimTurn g j (-rimAngle))) := by
    have hd : ∀ z ∈ (linkSpace g X₀ Y f₀).1,
        DifferentiableAt ℝ (rimTurn g j (-rimAngle)) z.1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact differentiableAt_rimTurn j contDiff_rimAngle.neg (fun _ => neg_rimAngle_int)
        (hoff z (hfig ▸ hz))
    rw [image_map_of_mdifferentiableAt _ (fun _ _ => mdifferentiableAt_near _) hd, linkSpace,
      image_map_of_mdifferentiableAt _ (fun z hz => ?_)
        (fun z _ => ((contDiff_closeMap g).differentiable (by simp)) _), hfig]
    · rfl
    · exact (mdifferentiableAt_near _).comp _
        (hd _ (mem_image_of_mem _ hz)).mdifferentiableAt
  have hT0 : ∀ q, q ∉ Handlebody.solid g → rimTurn g j (-rimAngle) q ≠ 0 := fun q hq =>
    ne_zero_of_notMem (rimTurn_mem_solid_iff j fun h =>
      hq (StateSpace.Handlebody.openSolid_subset_solid g h)).1
  -- the handle is inside
  have hH1 : ∀ z ∈ Hh.1, closeMap g z.1 ∈ Handlebody.openSolid g := by
    rintro _ ⟨z, hz, rfl⟩
    rw [closeMap_closingPlace]
    exact (handleDiagram_support_subset_cubeNhd
      ((handleDiagram g [] (loopColours g X) φ).fst_mem_support_of_mem_figure hz)).2
  have hH2 : ∀ w ∈ Hh.2, ∀ q, closeMap g (w.1 q) ∈ Handlebody.openSolid g := by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ q
    show closeMap g (closingPlace g _) ∈ _
    rw [closeMap_closingPlace]
    exact (handleDiagram_support_subset_cubeNhd
      (Or.inr (mem_iUnion.2 ⟨c, ⟨_, q.2, rfl⟩⟩))).2
  have hnot : ∀ q ∈ Handlebody.openSolid g, q ∉ linkColumn j '' column := by
    rintro _ hq ⟨p, hp, rfl⟩
    exact linkColumn_notMem_solid g j (hU hp)
      (StateSpace.Handlebody.openSolid_subset_solid g hq)
  have key := Z.sum_mul_closedValue_drawings_eq_zero
    (RT.isCentred_centrePoint (Y j)) (RT.isCentred_centrePoint (Y j)) hθ hD ![E₀, E₁]
    (Fin.forall_fin_two.2 ⟨hnone E₀ (by rw [hE₀]; rfl), hnone E₁ (by rw [hE₁]; rfl)⟩)
    ![a, -1]
    (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        RT.presentedVal_pointTurn_rest hθ.1.2 (Y j) h0 hE₀ (fun _ => rfl),
        RT.presentedVal_pointTurn hθ.1.2 (Y j) h1 hE₁ rimAngle_zero_one.1 rimAngle_zero_one.2,
        hθY]
      simp)
    (V := ![G, G']) (B := BordismB.sphere 2) (rest := rest) (n := m) hχ hU
    (by
      intro z hz ⟨p, hp, e⟩
      rcases hz with ⟨z₀, hz₀, rfl⟩ | ⟨z₀, hz₀, rfl⟩ <;>
        replace e := StateSpace.SphereGluing.injective_near e
      · exact hz₀.2 ⟨p, hp, e⟩
      · exact hnot _ (hH1 _ hz₀) ⟨p, columnSlab_subset_column hp, e⟩)
    (by
      intro w hw q ⟨p, hp, e⟩
      rcases hw with ⟨w₀, hw₀, -, ρ, hρ, -⟩ | ⟨w₀, hw₀, -, ρ, hρ, -⟩ <;>
        rw [hρ q] at e <;>
        replace e := StateSpace.SphereGluing.injective_near e
      · exact (rimWindow_bounds (linkColumn_mem_window (hU hp)).1).1.ne'
          (e ▸ linkSpace_coupon_height hw₀ _)
      · exact hnot _ (hH2 _ hw₀ _) ⟨p, hp, e⟩)
    (by
      refine Fin.forall_fin_two.2 ⟨⟨ψ, hψ, hw, ?_⟩, ⟨ψ', hψ', hw', ?_⟩⟩
      · simp only [Matrix.cons_val_zero]
        refine (hψfig.trans (congrArg (· ⊔ _) (map_figure_cofilling g hE Γ hΓ))).trans ?_
        rw [hrest, RT.drawingColumn_pointTurn (Y j) h0 hE₀, hclose, linkingFigure_eq_column j.2,
          Figure.image_sup, hmapcol]
        exact sup_right_comm _ _ _
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        refine (hψfig'.trans (congrArg (· ⊔ _)
          (map_figure_movedCofilling_sphere Φ hΦ hE Γ hΓ hT hT0))).trans ?_
        rw [hrest, RT.drawingColumn_pointTurn (Y j) h1 hE₁, hturn,
          linkingFigure_map_rimTurn j, Figure.image_sup, hmapcol]
        exact sup_right_comm _ _ _)
  have hval : closedValue Z.map Z.unit G' = a * closedValue Z.map Z.unit G := by
    simp [Fin.sum_univ_two] at key
    linear_combination -key
  simpa only [closedValue, Z.vector_of_isGluing hG, Z.vector_of_isGluing hG'] using hval

include hθ hD in
/-- **The operator of the twist about a rim, read through the cofillings**: a scalar for the
surface times the twist of the linking colour of that hole. -/
theorem exists_rimTwistCofilling
    {t : Surface.Mod (StateSpace.Handlebody.surface g).orientation
      (∅ : Set (StateSpace.Handlebody.surface g).carrier)}
    (ht : Surface.IsDehnTwist (StateSpace.Handlebody.surface g).orientation ∅
      (Canon.StandardSurface.rimCircle (g + 1) j) t) :
    ∃ (f : Surface.diffeoGroup (handleSurface (C := C) g).surface.orientation
        (∅ : Set (handleSurface (C := C) g).surface.carrier))
      (f' : (handleSurface (C := C) g).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (handleSurface (C := C) g).surface.carrier)
      (A : Z.obj (handleSurface g) ⟶ Z.obj (handleSurface g)) (c : k),
      QuotientGroup.mk f = t ∧ f'.toHomeomorph = (f : _ ≃ₜ _) ∧
      IsCylinderOperator Z.map f' A ∧ c ≠ 0 ∧
      ∀ {X₀ Y : ℕ → C} (f₀ : 𝟙_ C ⟶ labelObj (footColour X₀ Y) (linkRow (g + 1)))
        {E : Boundary C} (hE : E.pts = ∅) (Γ : Diagram E (Boundary.empty : Boundary C))
        (hΓ : ∀ p ∈ Γ.support, closeMap g p ∉ Handlebody.solid g),
        Γ.figure = linkingFigure X₀ Y g f₀ → ∀ {a : k}, θ.hom.app (Y j) = a • 𝟙 (Y j) →
        ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)),
          Z.unit.inv.hom ((Z.map (cofilling g hE Γ hΓ)).hom
              (A.hom (fillingVector Z.map Z.unit (handleFilling g X φ)))) =
            c * a * Z.unit.inv.hom ((Z.map (cofilling g hE Γ hΓ)).hom
              (fillingVector Z.map Z.unit (handleFilling g X φ))) := by
  obtain ⟨Ψ, f, F, hF, hFf, hΨ, hΨT, hbd⟩ := exists_rimExtension j ht
  have hf : (handleSurface (C := C) g).surface.orientation.Preserves
      (handleSurface (C := C) g).surface.orientation f := by
    have h := F.2.1.1.2.2
    rw [hFf] at h
    exact h
  obtain ⟨φA, hA, -⟩ := MappingCylinder.exists_isCylinderOperator Z.isGraphTQFT.1
    (S := handleSurface (C := C) g) (T := handleSurface g) f hf (image_empty _)
  obtain ⟨c, hc, hP⟩ := RT.exists_comp_map_of_boundary hθ hD Z
    (S := handleSurface (C := C) g) (T := handleSurface g)
    (W := StateSpace.Complement.bordism g) (W' := StateSpace.Complement.bordism g) hf
    (image_empty _) hA Ψ hΨ hbd 0 0
  refine ⟨F, f, φA.hom, c, hF, hFf.symm, hA, hc,
    fun {X₀ Y} f₀ {E} hE Γ hΓ hfig {a} ha X φ => ?_⟩
  have hs := support_subset_outNhd hE Γ hΓ
  have hΦ := hΨ.diffeomorph_symm
  have hG : (cofilling g hE Γ hΓ).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (outChart g) Γ.figure :=
    figure_eq_image (cofilling g hE Γ hΓ).graph hE rfl (φ := outChart g) fun _ => rfl
  have h := hP (cofilling g hE Γ hΓ).graph (movedCofilling Ψ.symm hΦ hE Γ hΓ).graph
    (outChart g '' Γ.support)
    (Γ.isCompact_support.image_of_continuousOn
      ((contMDiffOn_outChart g).continuousOn.mono hs)).isClosed
    (Set.disjoint_left.2 (by
      rintro _ ⟨p, hp, rfl⟩ ⟨y, hy⟩
      have e := congrArg (StateSpace.Complement.toSpace g) hy
      replace e := ((toSpace_inEnd y).symm.trans e).trans (toSpace_outChart g (hs hp))
      exact hΓ p hp ((by simpa [turnInv_turnInv] using congrArg turnInv e :
        surfacePlace g y = closeMap g p) ▸ surfacePlace_mem y)))
    (by
      intro z hz
      obtain ⟨z₀, hz₀, rfl⟩ := hG.le.1 hz
      exact ⟨z₀.1, Γ.fst_mem_support_of_mem_figure hz₀, rfl⟩)
    (by
      intro w hw q
      obtain ⟨w₀, ⟨c', rfl⟩, -, ρ, hρ, -⟩ := hG.le.2 hw
      exact ⟨_, Or.inr (mem_iUnion.2 ⟨c', ⟨_, (ρ q).2, rfl⟩⟩), (hρ q).symm⟩)
    (map_figure_movedCofilling Ψ.symm hΦ hE Γ hΓ Ψ Ψ.apply_symm_apply)
  have hv := congrArg (fun M => Z.unit.inv.hom (M.hom
    (fillingVector Z.map Z.unit (handleFilling g X φ)))) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    map_smul, smul_eq_mul] at hv
  refine hv.trans ?_
  rw [mul_assoc]
  exact congrArg (c * ·) (cofillingValue_moved hθ hD Z j Ψ.symm hΦ hΨT f₀ hE Γ hΓ hfig ha X φ)

end Value

end DefectTQFT.HandlebodyModel

end
