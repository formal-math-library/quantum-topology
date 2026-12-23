import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.NegatedSheaves.ModuleScaling
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.SatakeTheory.IndCompletion.HomotopyEquivalence

/-!
# The action of a loop of points on a tensor product of sheaves

A loop of dg points over one algebra acts on the modules of a sheaf at its base point.  If it acts
on some sheaves by scalars it acts on their tensor product by the product of the scalars.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat SSet
  SatakeTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack.LoopScalars

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k) (v : (DGAlgebra k) _⦋0⦌)

/-- The tuples of modules of the tuples of sheaves at the dg points. -/
def tupleModules : (dgPoints Y : SSet.{u + 1}) ⊗ (QCohTensor Y : SSet.{u + 1}) ⟶ moduleFamily k :=
  familiesMap (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})

/-- They lie over the algebras of the points and the positions of the tuples. -/
theorem tupleModules_proj : tupleModules Y ≫ moduleFamilyProj k =
    (dgPoints Y : SSet.{u + 1}) ◁ qcohProj Y ≫ dgPoints.algebra Y ▷ NFin.{u + 1} :=
  familiesMap_comp

theorem tupleModules_toAlgebra :
    tupleModules Y ≫ moduleFamilyToAlgebra k = fst _ _ ≫ dgPoints.algebra Y := by
  rw [← whiskerLeft_fst_assoc _ (qcohProj Y), ← whiskerRight_fst, ← Category.assoc,
    ← tupleModules_proj, Category.assoc, moduleFamilyProj, lift_fst]

theorem tupleModules_toNFin :
    tupleModules Y ≫ moduleFamilyToNFin k = snd _ _ ≫ qcohProj Y := by
  rw [← whiskerLeft_snd, ← whiskerRight_snd, ← Category.assoc,
    ← tupleModules_proj, Category.assoc, moduleFamilyProj, lift_snd]

/-- The dg points over one algebra. -/
abbrev pointsOver : (dgPoints Y : SSet.{u + 1}).Subcomplex := fibre (dgPoints.algebra Y) v

/-- The tuples of modules of the tuples of sheaves at the dg points over one algebra. -/
def pointsModules : (pointsOver Y v : SSet.{u + 1}) ⊗ (QCohTensor Y : SSet.{u + 1}) ⟶ Mod v :=
  Subcomplex.lift ((pointsOver Y v).ι ▷ _ ≫ tupleModules Y)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, tupleModules_toAlgebra, whiskerRight_fst_assoc, fibre_ι_comp,
        SSet.comp_const]))

/-- They lie over the positions of the tuples of sheaves. -/
theorem pointsModules_proj : pointsModules Y v ≫ modProj v = snd _ _ ≫ qcohProj Y := by
  refine (Subcomplex.lift_ι_assoc _ _ _).trans ?_
  rw [Category.assoc, tupleModules_toNFin, whiskerRight_snd_assoc]

variable {Y}

/-- The modules of a tuple of sheaves at the dg points over one algebra. -/
def vertexModules (s : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌) :
    (pointsOver Y v : SSet.{u + 1}) ⟶ Mod v :=
  lift (𝟙 _) (SSet.const s) ≫ pointsModules Y v

/-- The maps of modules of a map of tuples of sheaves at the dg points over one algebra. -/
def edgeModules {s t : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌} (θ : Edge s t) :
    (pointsOver Y v : SSet.{u + 1}) ⊗ Δ[1] ⟶ Mod v :=
  _ ◁ SSet.yonedaEquiv.symm θ.edge ≫ pointsModules Y v

theorem vertexModules_proj (s : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌) :
    vertexModules v s ≫ modProj v = SSet.const ((qcohProj Y).app _ s) := by
  rw [vertexModules, Category.assoc, pointsModules_proj, lift_snd_assoc, SSet.const_comp]

theorem edgeModules_proj {s t : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌} (θ : Edge s t) :
    edgeModules v θ ≫ modProj v =
      snd _ _ ≫ SSet.yonedaEquiv.symm ((qcohProj Y).app _ θ.edge) := by
  rw [edgeModules, Category.assoc, pointsModules_proj, whiskerLeft_snd_assoc,
    SSet.yonedaEquiv_symm_comp]

/-- The maps of modules start at those of the source. -/
theorem ι₀_edgeModules {s t : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌} (θ : Edge s t) :
    ι₀ ≫ edgeModules v θ = vertexModules v s := by
  have h : ι₀ ≫ (pointsOver Y v : SSet.{u + 1}) ◁ SSet.yonedaEquiv.symm θ.edge =
      lift (𝟙 _) (SSet.const s) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, ι₀_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, lift_snd, SSet.const_comp,
        HomotopyEquivalence.yonedaEquiv_symm_edge_zero]
  rw [edgeModules, ← Category.assoc, h, vertexModules]

/-- They end at those of the target. -/
theorem ι₁_edgeModules {s t : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌} (θ : Edge s t) :
    ι₁ ≫ edgeModules v θ = vertexModules v t := by
  have h : ι₁ ≫ (pointsOver Y v : SSet.{u + 1}) ◁ SSet.yonedaEquiv.symm θ.edge =
      lift (𝟙 _) (SSet.const t) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, ι₁_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, ι₁_snd_assoc, lift_snd, SSet.const_comp,
        HomotopyEquivalence.yonedaEquiv_symm_edge_one]
  rw [edgeModules, ← Category.assoc, h, vertexModules]

/-- The maps of modules of a coCartesian map of tuples of sheaves are coCartesian. -/
theorem isCoCartesianTransformation_edgeModules {s t : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌}
    {θ : Edge s t} (hθ : IsCoCartesianEdge (qcohProj Y) θ.edge) :
    IsCoCartesianTransformation (modProj v) ((qcohProj Y).app _ θ.edge) (edgeModules v θ) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  refine ⟨edgeModules_proj v θ, fun l => IsCoCartesianEdge.of_isPullback (isPullback_mod v) ?_⟩
  have h := ((isCoCartesianFamily_moduleFamilyProj k).1.isCoCartesianEdge_familiesProj_iff
    (g := dgPoints.algebra Y ▷ _) θ.edge).1 hθ l.1
  refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr h
  exact congrArg₂ (fun x y => (tupleModules Y).app (op ⦋1⦌) (x, y))
    (const_app_one l.1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    (SSet.yonedaEquiv.apply_symm_apply θ.edge)

/-- The modules of a sheaf at the dg points over one algebra. -/
def sheafModules (A : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (pointsOver Y v : SSet.{u + 1}) ⟶ (underlying (modProj v) : SSet.{u + 1}) :=
  Subcomplex.lift (vertexModules v A.1) (range_le_fibre _ _ _ (by
    rw [vertexModules_proj, (vertex_mem_fibre_iff _ _ _).1 A.2]))

/-- **The modules of a tuple of sheaves** at the dg points over one algebra are the tuples of the
modules of the sheaves. -/
theorem isTupleOf_points {n : ℕ} {s : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌}
    (hs : (qcohProj Y).app _ s = NFin.pt n) {A : Fin n → (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (ρ : ∀ i, Edge s (A i).1) (hρ : ∀ i, IsCoCartesianEdge (qcohProj Y) (ρ i).edge)
    (hρn : ∀ i, (qcohProj Y).app _ (ρ i).edge = (NFin.rho n i).edge) :
    IsTupleOf (modProj v) (fun i => sheafModules v (A i)) (vertexModules v s)
      (fun i => edgeModules v (ρ i)) where
  over := (vertexModules_proj v s).trans (congrArg SSet.const hs)
  ι₀_proj i := ι₀_edgeModules v (ρ i)
  ι₁_proj i := ι₁_edgeModules v (ρ i)
  isCoCartesian i := hρn i ▸ isCoCartesianTransformation_edgeModules v (hρ i)

/-- The modules of a sheaf are those of all tuples of sheaves at it. -/
theorem vertexModules_ι (A : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    vertexModules v A.1 ≫ (Mod v).ι = (pointsOver Y v).ι ≫ sectionMap Y A := by
  have h : sectionMap Y A = lift (𝟙 _) (SSet.const A.1) ≫ tupleModules Y :=
    homVertexEquiv_symm_app_eq_lift_comp_uncurry ((QCohTensor Y).ι ≫ fst _ _) A.1
  refine (Category.assoc _ _ _).trans ((congrArg (lift (𝟙 _) (SSet.const A.1) ≫ ·)
    (Subcomplex.lift_ι _ _)).trans ?_)
  rw [lift_whiskerRight_assoc, h, comp_lift_assoc, Category.id_comp, Category.comp_id,
    SSet.comp_const]

/-- The module of a sheaf at a dg point over one algebra. -/
theorem vertexModules_app_val (A : (QCoh Y : SSet.{u + 1}) _⦋0⦌) {d : SimplexCategoryᵒᵖ}
    (z : (pointsOver Y v : SSet.{u + 1}).obj d) :
    ((vertexModules v A.1).app d z).1 = (sectionMap Y A).app d z.1 :=
  congrArg (fun f : (pointsOver Y v : SSet.{u + 1}) ⟶ moduleFamily k => f.app d z)
    (vertexModules_ι v A)

/-- The module of a sheaf at a dg point over one algebra, in the homotopy category. -/
abbrev moduleClass (A : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (y : (pointsOver Y v : SSet.{u + 1}) _⦋0⦌) :
    ((truncation 2).obj (Mod v : SSet.{u + 1})).HomotopyCategory :=
  HomotopyCategory.mk ((vertexModules v A.1).app _ y)

/-- The class of the action of a loop over one algebra on the module of a sheaf. -/
abbrev loopClass (A : (QCoh Y : SSet.{u + 1}) _⦋0⦌) {y : (pointsOver Y v : SSet.{u + 1}) _⦋0⦌}
    (e : Edge y y) : moduleClass v A y ⟶ moduleClass v A y :=
  HomotopyCategory.homMk (e.map (vertexModules v A.1)).toTruncated

/-- **A loop over one algebra negates a sheaf** exactly when it acts by the scalar minus one. -/
theorem isNegatedBy_iff_scalarMap (A : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {y : (pointsOver Y v : SSet.{u + 1}) _⦋0⦌} (e : Edge y y) :
    IsNegatedBy Y A e.edge.1 ↔
      loopClass v A e = (moduleScaling v).scalarMap (moduleClass v A y) fun _ => -1 := by
  have := quasicategory_mod v
  refine Iff.trans ?_ (isNegationEdge_iff_scalarMap (e.map (vertexModules v A.1)))
  rw [Edge.map_edge, vertexModules_app_val, vertexModules_app_val]
  have hy : (dgPoints Y : SSet.{u + 1}).δ 1 e.edge.1 = y.1 := congrArg Subtype.val e.src_eq
  rw [IsNegatedBy, hy, (vertex_mem_fibre_iff _ _ _).1 y.2]

/-- **A product of sheaves on which a loop acts by scalars**: over a map of pointed sets to a single
position the loop acts by the product of the scalars of the sheaves that go there. -/
theorem loopClass_of_isCoCartesianEdge {n : ℕ} {s : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌}
    {A : Fin n → (QCoh Y : SSet.{u + 1}) _⦋0⦌} {B : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (ρ : ∀ i, Edge s (A i).1) (hρ : ∀ i, IsCoCartesianEdge (qcohProj Y) (ρ i).edge)
    (hρn : ∀ i, (qcohProj Y).app _ (ρ i).edge = (NFin.rho n i).edge) (θ : Edge s B.1)
    (hθ : IsCoCartesianEdge (qcohProj Y) θ.edge) {α : FinPtd.of.{u + 1} n ⟶ FinPtd.of 1}
    (hα : (qcohProj Y).app _ θ.edge = ComposableArrows.mk₁ α)
    {y : (pointsOver Y v : SSet.{u + 1}) _⦋0⦌} (e : Edge y y) (c : Fin n → k)
    (hc : ∀ i, loopClass v (A i) e =
      (moduleScaling v).scalarMap (moduleClass v (A i) y) fun _ => c i) :
    loopClass v B e = (moduleScaling v).scalarMap (moduleClass v B y)
      fun _ => pushScalars α c (0 : Fin 1) := by
  have := quasicategory_mod v
  have hv : IsSymmetricMonoidal (modProj v) := by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    exact isSymmetricMonoidal_modProj R
  have hs : (qcohProj Y).app _ s = NFin.pt n :=
    (θ.map (qcohProj Y)).src_eq.symm.trans ((congrArg ((NFin.{u + 1} : SSet.{u + 1}).δ 1) hα).trans
      (ComposableArrows.ext₀ rfl))
  exact (moduleScaling v).homMk_push (b := sheafModules v B)
    (Operators.isOperatorCategory_homotopyIndex ⟨Mod v, modProj v, hv⟩)
    (isTupleOf_points v hs ρ hρ hρn) (ι₀_edgeModules v θ) (ι₁_edgeModules v θ)
    (hα ▸ isCoCartesianTransformation_edgeModules v hθ) e c hc

/-- **The tensor product of sheaves on which a loop acts by scalars**: the loop acts on it by the
product of the scalars. -/
theorem loopClass_tensor {n : ℕ} {A : Fin n → (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {B : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : IsTensorOf (qcohProj Y) (fun i => (A i).1) B.1)
    {y : (pointsOver Y v : SSet.{u + 1}) _⦋0⦌} (e : Edge y y) (c : Fin n → k)
    (hc : ∀ i, loopClass v (A i) e =
      (moduleScaling v).scalarMap (moduleClass v (A i) y) fun _ => c i) :
    loopClass v B e = (moduleScaling v).scalarMap (moduleClass v B y) fun _ => ∏ i, c i := by
  obtain ⟨s, hρ, θ, hθ, hθn⟩ := h
  choose ρ hρ hρn using hρ
  exact (loopClass_of_isCoCartesianEdge v ρ hρ hρn θ hθ hθn e c hc).trans
    (congrArg (fun d => (moduleScaling v).scalarMap (moduleClass v B y) fun _ => d)
      (congrFun (pushScalars_fold c) (0 : Fin 1)))

/-- A loop that a sheaf sends to a degenerate edge acts on it by the identity. -/
theorem loopClass_eq_id {A : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {y : (pointsOver Y v : SSet.{u + 1}) _⦋0⦌} (e : Edge y y) {z : (moduleFamily k) _⦋0⦌}
    (he : (sectionMap Y A).app _ e.edge.1 = (moduleFamily k).σ 0 z) : loopClass v A e = 𝟙 _ := by
  have hz : z = (sectionMap Y A).app _ y.1 := by
    refine (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) z).symm.trans ((congrArg _ he.symm).trans
      ((SSet.δ_naturality_apply (sectionMap Y A) 1 e.edge.1).symm.trans ?_))
    exact congrArg ((sectionMap Y A).app _) (congrArg Subtype.val e.src_eq)
  have h : e.map (vertexModules v A.1) = Edge.id _ := Edge.ext (Subtype.ext
    ((vertexModules_app_val v A e.edge).trans (he.trans (congrArg ((moduleFamily k).σ 0)
      (hz.trans (vertexModules_app_val v A y).symm)))))
  rw [loopClass, h]
  exact HomotopyCategory.homMk_id _

/-- A loop that negates a sheaf is an edge of the points over one algebra. -/
theorem _root_.DerivedGeometry.Prestack.IsNegatedBy.exists_edge {A : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌} (h : IsNegatedBy Y A e)
    (he : (dgPoints Y : SSet.{u + 1}).δ 0 e = (dgPoints Y : SSet.{u + 1}).δ 1 e) :
    ∃ (v : (DGAlgebra k) _⦋0⦌) (y : (pointsOver Y v : SSet.{u + 1}) _⦋0⦌) (l : Edge y y),
      l.edge.1 = e :=
  let v := (dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e)
  have hm : e ∈ (pointsOver Y v).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, h.algebra_eq.symm⟩
  ⟨v, (pointsOver Y v : SSet.{u + 1}).δ 1 ⟨e, hm⟩, Edge.mk ⟨e, hm⟩ rfl (Subtype.ext he), rfl⟩

/-- A loop of dg points over one algebra: an edge from a point to itself over the identity. -/
def IsLoop (e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌) : Prop :=
  (dgPoints Y : SSet.{u + 1}).δ 0 e = (dgPoints Y : SSet.{u + 1}).δ 1 e ∧
    (dgPoints.algebra Y).app _ e =
      (DGAlgebra k).σ 0 ((dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e))

/-- The tensor product of a sheaf that a loop negates with one that it leaves alone is negated. -/
theorem _root_.DerivedGeometry.Prestack.IsNegatedBy.tensor {A C B : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorOf (qcohProj Y) ![A.1, C.1] B.1) {e : (dgPoints Y : SSet.{u + 1}) _⦋1⦌}
    (he : (dgPoints Y : SSet.{u + 1}).δ 0 e = (dgPoints Y : SSet.{u + 1}).δ 1 e)
    (hA : IsNegatedBy Y A e) {z : (moduleFamily k) _⦋0⦌}
    (hC : (sectionMap Y C).app _ e = (moduleFamily k).σ 0 z) : IsNegatedBy Y B e := by
  obtain ⟨v, y, l, rfl⟩ := hA.exists_edge he
  have h' : IsTensorOf (qcohProj Y) (fun i => (![A, C] i).1) B.1 := by
    rwa [show (fun i => (![A, C] i).1) = ![A.1, C.1] from funext fun i => by fin_cases i <;> rfl]
  refine (isNegatedBy_iff_scalarMap v B l).2
    ((loopClass_tensor v h' l ![-1, 1] (Fin.forall_fin_two.2 ⟨?_, ?_⟩)).trans (by simp))
  · exact (isNegatedBy_iff_scalarMap v A l).1 hA
  · exact (loopClass_eq_id v l hC).trans ((moduleScaling v).scalarMap_one _).symm

end DerivedGeometry.Prestack.LoopScalars

end
