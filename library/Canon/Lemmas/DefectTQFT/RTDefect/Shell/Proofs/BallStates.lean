/-
The balls with one coupon are the states of a sphere with a row of points.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.BallPairing
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.ShellMap
import Canon.Lemmas.FurtherTheory.GraphFunctorRestriction
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Spanning.Proofs.SpherePair

/-!
# The states of a sphere with a row of points

In a Reshetikhin–Turaev theory the balls with one coupon, from which straight ribbons lead to the
points of a row, are all states of the sphere with these points, and different coupons give
different states.

## Main results

* `DefectTQFT.RTDefect.exists_ballState_equiv`: **the states are the morphisms to the row.**
* `DefectTQFT.RTDefect.exists_rowState_equiv`: the same for a row of positive punctures.
-/

open BordismB BordismPresentation.ModularFunctor CategoryTheory MonoidalCategory DGGPR
open DGGPR.Spanning RibbonGraphB Set

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Marks

variable {C : Type (v + 1)} (R : FreeMonoidalCategory (C × Bool))

/-- The points of a row on the sphere, in the order of the row. -/
theorem hasMarksList_faceSphere :
    RT.HasMarksList (faceSphere (RibbonDiagramB.boundary R)) (RibbonDiagramB.ends R) := by
  have hm (j : Fin (RibbonDiagramB.ends R).length) :=
    (RibbonDiagramB.mem_boundary_pts_iff R).2 ⟨j, rfl⟩
  let p (j : Fin (RibbonDiagramB.ends R).length) :
      MarkedPoint C (faceSphere (RibbonDiagramB.boundary R)).surface :=
    faceMark (RibbonDiagramB.boundary R) ⟨_, hm j⟩
  refine ⟨List.ofFn p, List.nodup_ofFn.2 fun i j e => ?_, fun q => ?_, ?_⟩
  · have h := congrArg (fun x : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => x.1.2)
      (congrArg Subtype.val (injective_faceMark_pt _ (congrArg MarkedPoint.pt e)))
    exact (RibbonDiagramB.strictMono_rowY R).injective h
  · refine (List.mem_ofFn' p q).trans ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩
      exact mem_range_self _
    · rintro ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨j, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff R).1 ha
      exact ⟨j, rfl⟩
  · rw [List.map_ofFn]
    exact List.ofFn_getElem

end Marks

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {r : k} (Z : RTTheory k θ r) (R : FreeMonoidalCategory (C × Bool))

/-- The space of the sphere with the points of a row is no bigger than that of the morphisms from
the unit to the row. -/
theorem finrank_obj_faceSphere_le :
    Module.finrank k (Z.obj (faceSphere (RibbonDiagramB.boundary R))) ≤
      Module.finrank k (𝟙_ C ⟶ RibbonDiagramB.obj R) := by
  have hθ := Z.isModular
  have hr := Z.sq_eq_premodularDim
  have hF : TensorCat.IsFusion k C := hθ.1.1
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  have hobj : (RibbonDiagramB.ends R).map endColour = RibbonDiagramB.endObjs R := by
    rw [RibbonDiagramB.endObjs_eq_map]
    refine List.map_congr_left fun a _ => ?_
    obtain ⟨V, b⟩ := a
    cases b <;> rfl
  have e : rowObj (RibbonDiagramB.ends R) ≅ RibbonDiagramB.obj R :=
    eqToIso (congrArg RibbonGraphB.tensorList hobj) ≪≫ RibbonDiagramB.rowIso R
  rw [← (Linear.homCongr k (Iso.refl (𝟙_ C)) e).finrank_eq]
  by_cases hne : RibbonDiagramB.ends R = []
  · have h0 : (faceSphere (RibbonDiagramB.boundary R)).marks = ∅ := by
      obtain ⟨m, -, hm, hl⟩ := hasMarksList_faceSphere R
      rw [hne, List.map_eq_nil_iff] at hl
      exact eq_empty_of_forall_notMem fun p hp => by simpa [hl] using (hm p).2 hp
    rw [hne, FurtherTheory.GraphRestriction.eq_ofExtended h0]
    refine (ShortProofs.SurgeryHQFT.finrank_obj_sphereSurface_le_one hθ hr Z).trans_eq ?_
    exact (Module.finrank_self k).symm.trans (LinearEquiv.ofBijective (Algebra.linearMap k
      (End (𝟙_ C))) TensorCat.IsFusion.unit_end).finrank_eq
  · have : ConnectedSpace (faceSphere (RibbonDiagramB.boundary R)).surface.carrier :=
      Manifold.connectedSpace_sphere 2
    have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
        (faceSphere (RibbonDiagramB.boundary R)).surface.carrier ℝ 1) :=
      AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
    exact RT.finrank_obj_sphere_le hθ hr Z _ Module.finrank_zero_of_subsingleton _
      (hasMarksList_faceSphere R) hne

/-- **The states of a sphere with a row of points** are the balls with one coupon: they depend
linearly on the coupon, and every state is that of exactly one. -/
theorem exists_ballState_equiv (M : CGP.UnitBall.Model) :
    ∃ e : (𝟙_ C ⟶ RibbonDiagramB.obj R) ≃ₗ[k] Z.obj (faceSphere (RibbonDiagramB.boundary R)),
      ∀ u, e u = fillingVector Z.map Z.unit (drawnBall M (couponDrawing (.id R) u)) := by
  have hF : TensorCat.IsFusion k C := Z.isModular.1.1
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  let v (u : 𝟙_ C ⟶ RibbonDiagramB.obj R) : Z.obj (faceSphere (RibbonDiagramB.boundary R)) :=
    fillingVector Z.map Z.unit (drawnBall M (couponDrawing (.id R) u))
  have hlin {n : ℕ} (c : Fin n → k) (f : Fin n → (𝟙_ C ⟶ RibbonDiagramB.obj R))
      (hc : ∑ i, c i • f i = 0) : ∑ i, c i • v (f i) = 0 :=
    Z.sum_smul_vector_eq_zero_of_eval Z.isModular Z.sq_eq_premodularDim c
      (E := fun i => .coupon .unit R (f i)) hc (isCubeFamily_drawnBall M _ (.id R)
        (fun i => couponDrawing (.id R) (f i)) fun i => figure_couponDrawing _ _)
  let L : (𝟙_ C ⟶ RibbonDiagramB.obj R) →ₗ[k]
      Z.obj (faceSphere (RibbonDiagramB.boundary R)) :=
    { toFun := v
      map_add' := fun f g => by
        have := hlin ![1, -1, -1] ![f + g, f, g] (by simp [Fin.sum_univ_three])
        rw [Fin.sum_univ_three] at this
        refine sub_eq_zero.1 (Eq.trans ?_ this)
        show v (f + g) - (v f + v g) = (1 : k) • v (f + g) + (-1 : k) • v f + (-1 : k) • v g
        module
      map_smul' := fun c f => by
        have := hlin ![1, -c] ![c • f, f] (by simp)
        rw [Fin.sum_univ_two] at this
        refine sub_eq_zero.1 (Eq.trans ?_ this)
        show v (c • f) - c • v f = (1 : k) • v (c • f) + -c • v f
        module }
  have heval (u : 𝟙_ C ⟶ RibbonDiagramB.obj R) :
      RibbonDiagramB.eval θ (ballExpr (.coupon .unit R u) (.id R)) = u :=
    (Category.id_comp _).trans ((Category.comp_id _).trans (Category.comp_id _))
  have hinj : Function.Injective L := fun u w h => (heval u).symm.trans
    ((eval_eq_of_fillingVector_eq Z M (figure_couponDrawing _ u) (figure_couponDrawing _ w) h).trans
      (heval w))
  have : Module.Finite k (𝟙_ C ⟶ RibbonDiagramB.obj R) :=
    TensorCat.IsLocallyFinite.finite_hom _ _
  have : Module.Finite k (Z.obj (faceSphere (RibbonDiagramB.boundary R))) :=
    RT.finite_obj_of_isModular Z.isModular Z.sq_eq_premodularDim Z _
  exact ⟨.ofBijective L ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
      (finrank_obj_faceSphere_le Z R))).1 hinj⟩, fun _ => rfl⟩

omit R in
/-- **The states of the sphere with a row of punctures** are the morphisms from the unit to the
product of the colours. -/
theorem exists_rowState_equiv (M : CGP.UnitBall.Model) {N : ℕ} (V : Fin N → C) :
    ∃ e : (𝟙_ C ⟶ Anyon.chargeObj V) ≃ₗ[k] Z.obj (rowSphere V), ∀ u, e u = rowState Z M V u := by
  obtain ⟨e, he⟩ := exists_ballState_equiv Z (wordRow (List.ofFn V)) M
  exact ⟨(Linear.homCongr k (Iso.refl _) (eqToIso (obj_wordRow_ofFn V).symm)).trans e, fun u =>
    (he _).trans (by simp [rowState, Linear.homCongr_apply]; rfl)⟩

end DefectTQFT.RTDefect

end
