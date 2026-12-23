/-
Tests of the fillings of a surface with a row from drawings of closings.
-/
import Canon.DGGPR.StateSpace.Proofs.Handle.Readings
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Gluing
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Level

/-!
# Tests from drawings of closings

A clear linking part with lines to a row is a cofilling of the surface, so a test of its fillings.
The value of the test on a filling is, up to one non-zero factor, the trace on the product of the
row and the feet round the holes of the linking part followed by the coupon of the filling.

## Main results

* `FieldTheoryResults.DGGPR.exists_testValue_eq_trace_level`: **the tests**.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat Canon Canon.SpinTQFT
  DGGPR DGGPR.Spanning DGGPR.StateSpace DGGPR.Universal
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (footColour cubePlace)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} {s : Shrink}

section Admissible

variable {C : Type (v + 1)} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem rowPoints_eq_rowLevel_pts (R : FreeMonoidalCategory (C × Bool))
    (pt : DefectTQFT.HandlebodyModel.HoleFoot → C × Bool) :
    (rowLevel g R pt).pts = rowPoints g (RibbonDiagramB.ends R) :=
  rfl

/-- A cofilling is admissible: the outside is connected and has the surface as an end. -/
theorem isAdmissible_rowCofilling (row : List (C × Bool)) {B : Boundary C}
    (hB : B.pts = rowPoints g row) (Γ : Diagram B (Boundary.empty : Boundary C))
    (hΓ : ∀ p ∈ Γ.support ∩ openCube, cofillingFrame g s p ∉ Handlebody.solid g) :
    (rowCofilling g s row hB Γ hΓ).IsAdmissible := fun x hx => by
  have : ConnectedSpace (rowCofilling g s row hB Γ hΓ).toBordismB.carrier :=
    Complement.connectedSpace g
  exact (Set.disjoint_left.1 hx
    ((PreconnectedSpace.connectedComponent_eq_univ x).ge (mem_univ _))
    ⟨topPoint g (0, 27 / 10), rfl⟩).elim

end Admissible

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k} {Lw : CobordismLaws C}

omit [MonoidalLinear k C] in
/-- **The tests from drawings of closings**: the cofillings of their parts outside. -/
theorem exists_testValue_eq_trace_level (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (hI : Lyubashenko.IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (hD : D ≠ 0) (hdm : dm ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ ∀ (R : FreeMonoidalCategory (C × Bool))
      (h : ∃ j, Projective ((RibbonDiagramB.ends R).get j).1) {B : Boundary C}
      (hB : B.pts = rowPoints g (RibbonDiagramB.ends R))
      (Γ : Diagram B (Boundary.empty : Boundary C)) {P : Figure C}
      (hΓ : Γ.figure = rowLines g R 0 (1 / 2) ⊔ P.map (squeeze true)) (hP : IsClear g s P)
      (X Y : ℕ → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j))
      (L : Diagram (levelBoundary g R (footColour X Y)) (Boundary.empty : Boundary C)),
      L.figure = P ⊔ holePart g X Y →
      ∃ hQ : isProjective C (levelBoundary g R (footColour X Y)).evalObj,
        testValue (τ := value hZ.congr)
            (Cob.homMk (L := Lw) (S := ⟨rowSurface g s (RibbonDiagramB.ends R)⟩)
              (T := 𝟙_ (Cob Lw))
              (rowCofilling g s (RibbonDiagramB.ends R) hB Γ
                (notMem_solid_of_linkDiagram g s R Γ hΓ hP))
              (isAdmissible_rowCofilling _ hB Γ _))
            (rowClass Lw (value hZ.congr) g s h (fun j => X j) φ) =
          c * t ⟨_, hQ⟩ (L.presentedVal ht.1 (isCentred_levelBoundary g R _)
              Boundary.isCentred_empty ≫ eqToHom Boundary.evalObj_empty ≫ φ ≫
                eqToHom (evalObj_levelBoundary g R X Y).symm) := by
  obtain ⟨m, hm⟩ := exists_weight_closing (C := C) g s
  refine ⟨(D / dm) ^ m * D⁻¹,
    mul_ne_zero (zpow_ne_zero _ (div_ne_zero hD hdm)) (inv_ne_zero hD), ?_⟩
  intro R h B hB Γ P hΓ hP X Y φ L hL
  have hsol := notMem_solid_of_linkDiagram g s R Γ hΓ hP
  have hN := isAdmissible_rowCofilling (RibbonDiagramB.ends R) hB Γ hsol
  obtain ⟨S, hS, hSval⟩ := exists_lowerDiagram g R X Y ht.1 φ
  obtain ⟨G, hG⟩ := S.exists_isStack L
  have hGfig : G.figure = S.figure.map (RibbonGraphB.squeeze false) ⊔
      L.figure.map (RibbonGraphB.squeeze true) := Prod.ext hG.1 hG.2
  rw [hS, hL] at hGfig
  obtain ⟨M, hM⟩ := DecoratedCobordism.exists_isGluing
    (rowFilling g s (RibbonDiagramB.ends R) (fun j => X j) φ)
    (rowCofilling g s (RibbonDiagramB.ends R) hB Γ hsol)
  have hA := isAdmissible_rowFilling (s := s) (g := g) (φ := φ) (.inl h)
  have hMa := hM.isAdmissible hA hN
  obtain ⟨ψ, hψ, hfig⟩ := exists_sphereEquiv_closing R X Y φ hB Γ hΓ hP G hGfig hM
  obtain ⟨j, hj⟩ := h
  obtain ⟨r, hr⟩ : ∃ r : Fin G.graph.ribbons, Projective (G.colouring.ribbon r) := by
    obtain ⟨r, t, ht', a, -, b, -, c, hz⟩ : _ ∈ G.figure.1 :=
      hGfig.ge.1 (Or.inl ⟨_, Or.inl (Or.inl (show _ ∈ (rowLines g R (3 / 4) 1).1 by
        simp only [rowLines, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion]
        exact ⟨j, 1, ⟨by norm_num, le_rfl⟩, 1, one_pos, 1, one_pos, 0, rfl⟩)), rfl⟩)
    refine ⟨r, ?_⟩
    have := congrArg (fun z => z.2.2.2) hz
    simp only [RibbonDiagramB.rowEnd] at this
    rw [← this]
    exact hj
  obtain ⟨κ, x, hx, hval⟩ := exists_cutValue_eq_closed hZ hI ht.1 ht hMa hψ
    (contDiff_closingFrame g s) (injective_closingFrame g s) (det_closingFrame_pos g s) hr hfig
  obtain ⟨hproj, hx'⟩ := cutValue_eq_trace_level k ht
    (isCentred_levelBoundary g R (footColour X Y))
    ⟨_, ⟨Sum.inl j, List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩),
      rfl⟩, hj⟩ hG hx
  refine ⟨hproj, ?_⟩
  have hcomp := Cob.homMk_comp (L := Lw) (S := 𝟙_ _)
    (T := ⟨rowSurface g s (RibbonDiagramB.ends R)⟩) (U := 𝟙_ _) hA hN hMa hM
  rw [rowClass, testValue_classOf]
  refine (congrArg (value hZ.congr) hcomp).trans ?_
  show Z M = _
  rw [hval, hm _ _ φ hB Γ hsol hM, hx', hSval, mul_assoc]

end FieldTheoryResults.DGGPR

end
