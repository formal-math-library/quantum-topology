import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.EvalRestrict
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Points
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Value
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.FamilyTransportUnique

/-!
# The value of a sheaf at the trivial torsor

A point of a classifying stack that is the trivial torsor is joined, over the map from the ground
ring to its resolution, to the point of the trivial torsor over the field with its resolution.  So
pulling back to the point, evaluating at the ground ring and extending scalars to the resolution
is, over pointed finite sets, restricting to the trivial torsors and evaluating at the origin.

## Main results

* `DerivedGeometry.Prestack.areNaturallyEquivalentOver_eval_edge`: edges of dg points.
* `DerivedGeometry.areNaturallyEquivalentOver_evaluation_resolvedGroundPoint`: on the point.
* `DerivedGeometry.areNaturallyEquivalentOver_pullback_sectionsValue`: the trivial torsor.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- The ground ring maps bijectively on homology to the resolution of the field. -/
theorem TrivialTorsors.isHomologyBijective_toResolvedGround :
    IsHomologyBijective (TrivialTorsors.toResolvedGround k) := by
  have h : ∀ x, (fromGround (CommDGAlgCat.ofAlgebra k (CommAlgCat.of k k))).hom.toAlgHom x = x :=
    fun x => AlgHom.commutes _ x
  refine IsHomologyBijective.of_trans (g := resolutionProj _) ?_ ?_
  · exact isHomologyBijective_of_surjective _
      (surjective_resolutionProj _ fun _ hm _ ha =>
        CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne ha)
      (resolutionProj_exists_primitive _)
  · rw [groundAlgebra_hom_ext (TrivialTorsors.toResolvedGround k ≫ _) (fromGround _)]
    exact isHomologyBijective_of_surjective _ (fun y => ⟨y, h y⟩)
      fun a ha _ => ⟨0, map_zero _, (map_zero _).trans (ha.symm.trans (h a))⟩

/-- The resolution of the field is strongly initial among semifree algebras. -/
theorem TrivialTorsors.isStronglyInitial_resolvedGround :
    IsStronglyInitial (algebraVertex (TrivialTorsors.resolvedGround k)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨I⟩ := (TrivialTorsors.isHomologyBijective_toResolvedGround (k := k)
    ).isInvertibleEdge_algebraEdge (R := groundSemifree k)
      (S := TrivialTorsors.resolvedGround k) |>.nonempty_invStruct
  exact (isStronglyInitial_groundSemifree k).of_invStruct I

namespace Prestack

/-- The values of sheaves at the ends of an edge of dg points differ over pointed finite sets by
any symmetric monoidal functor associated to the edge of their algebras. -/
theorem areNaturallyEquivalentOver_eval_edge (Z : Prestack k)
    {y y' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (ε : SSet.Edge y y')
    {R S : (DGAlgebra k) _⦋0⦌} {f : SSet.Edge R S}
    (hf : (dgPoints.algebra Z).app _ ε.edge = f.edge) {F : (Mod R : SSet.{u + 1}) ⟶ Mod S}
    (hF : IsAssociatedFunctor (moduleFamilyToAlgebra k) f F)
    (hFm : IsSymMonFunctor (modProj R) (modProj S) F)
    {E : (QCohTensor Z : SSet.{u + 1}) ⟶ Mod R}
    (hE : E ≫ (Mod R).ι = coCartesianSectionsEval (moduleFamilyProj k)
      (dgPoints.algebra Z ▷ NFin.{u + 1}) y)
    {E' : (QCohTensor Z : SSet.{u + 1}) ⟶ Mod S}
    (hE' : E' ≫ (Mod S).ι = coCartesianSectionsEval (moduleFamilyProj k)
      (dgPoints.algebra Z ▷ NFin.{u + 1}) y') :
    AreNaturallyEquivalentOver (modProj S) (E ≫ F) E' := by
  have := quasicategory_dgAlgebra k
  exact (isCoCartesianFibration_moduleFamilyProj k).areNaturallyEquivalentOver_eval_edge ε hf hF
    hFm hE hE'

end Prestack

variable (k) in
/-- The resolution of the field, as a dg point of the point. -/
abbrev resolvedGroundPoint : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((toAnimated k).app _ (algebraVertex (TrivialTorsors.resolvedGround k)),
    algebraVertex (TrivialTorsors.resolvedGround k)), rfl⟩

variable (k) in
/-- The map from the ground ring to its resolution, as an edge of dg points of the point. -/
def resolvedGroundEdge :
    SSet.Edge (⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)),
        algebraVertex (groundSemifree k)), rfl⟩ :
      (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) (resolvedGroundPoint k) :=
  let φ : SSet.Edge (algebraVertex (groundSemifree k))
      (algebraVertex (TrivialTorsors.resolvedGround k)) :=
    algebraEdge (R := groundSemifree k) (S := TrivialTorsors.resolvedGround k)
      (TrivialTorsors.toResolvedGround k)
  SSet.Edge.mk ⟨((φ.map (toAnimated k)).edge, φ.edge), rfl⟩
    (Subtype.ext (Prod.ext (φ.map (toAnimated k)).src_eq φ.src_eq))
    (Subtype.ext (Prod.ext (φ.map (toAnimated k)).tgt_eq φ.tgt_eq))

variable {B : (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) ⟶
    Mod (algebraVertex (TrivialTorsors.resolvedGround k))}

/-- On the point, extension of scalars to the resolution carries the value at the ground ring to
the value at the resolution. -/
theorem areNaturallyEquivalentOver_evaluation_resolvedGroundPoint
    (hB : IsAssociatedFunctor (moduleFamilyToAlgebra k)
      (algebraEdge (R := groundSemifree k) (S := TrivialTorsors.resolvedGround k)
        (TrivialTorsors.toResolvedGround k)) B)
    (hBm : IsSymMonFunctor (modProj _) (modProj _) B) :
    AreNaturallyEquivalentOver (modProj (algebraVertex (TrivialTorsors.resolvedGround k)))
      (Prestack.evaluation (Prestack.point k)
        ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)),
          algebraVertex (groundSemifree k)), rfl⟩ ≫ B)
      (Prestack.evaluation (Prestack.point k) (resolvedGroundPoint k)) :=
  Prestack.areNaturallyEquivalentOver_eval_edge _ (resolvedGroundEdge k) rfl hB hBm
    (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _)

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- For a point that is the trivial torsor, pullback to it followed by evaluation at the ground
ring and extension of scalars to the resolution is, over pointed finite sets, restriction to the
trivial torsors followed by the value at the origin. -/
theorem areNaturallyEquivalentOver_pullback_sectionsValue
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {Z : Prestack k}
    {η : classifyingPoints k H ⟶ Z.obj} {π : Prestack.point k ⟶ Z}
    (hπ : IsTrivialTorsorPoint k H η π)
    {s : nerve (TrivialTorsors k H) ⟶ (Prestack.dgPoints Z : SSet.{u + 1})}
    (hs : s ≫ Prestack.dgPoints.algebra Z = TrivialTorsors.resolutionsMap k H)
    (hsη : AreNaturallyEquivalent (η.left : nerve (TrivialTorsors k H) ⟶ Z.points)
      (s ≫ (Prestack.dgPoints Z).ι ≫ fst _ _))
    (hB : IsAssociatedFunctor (moduleFamilyToAlgebra k)
      (algebraEdge (R := groundSemifree k) (S := TrivialTorsors.resolvedGround k)
        (TrivialTorsors.toResolvedGround k)) B)
    (hBm : IsSymMonFunctor (modProj _) (modProj _) B) :
    AreNaturallyEquivalentOver (modProj (algebraVertex (TrivialTorsors.resolvedGround k)))
      (Prestack.pullback π ≫ Prestack.evaluation (Prestack.point k)
        ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)),
          algebraVertex (groundSemifree k)), rfl⟩ ≫ B)
      (coCartesianSectionsRestrictTo (moduleFamilyProj k) s
          ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) hs)) ≫
        TrivialTorsors.sectionsValue k H) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hmod := hM.of_isPullback (isPullback_fibre_lift (moduleFamilyToAlgebra k)
    (moduleFamilyToNFin k) (algebraVertex (TrivialTorsors.resolvedGround k)))
  have : InnerFibration Z.proj := Z.2.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  -- the dg point of the trivial torsor and the edge of points from the value of `η`
  let b := s.app _ (TrivialTorsors.originVertex k H)
  have hb : (Prestack.dgPoints.algebra Z).app _ b =
      algebraVertex (TrivialTorsors.resolvedGround k) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) _).trans
      (TrivialTorsors.resolutionsMap_origin k H)
  obtain ⟨h, h₀, h₁, hh⟩ := hsη
  let i : SSet.Edge (η.left.app (op ⦋0⦌) (TrivialTorsors.originVertex k H)) b.1.1 :=
    (componentEdge h h₀ h₁ (TrivialTorsors.originVertex k H)).ofEq rfl rfl
  have hi : InfinityCat.IsInvertibleEdge i :=
    isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const (TrivialTorsors.originVertex k H)) (𝟙 Δ[1]) ≫ h)))
      (f' := i) (component_eq_app_σ h (TrivialTorsors.originVertex k H)) (hh _)
  obtain ⟨I⟩ := (hi.map Z.proj).nonempty_invStruct
  obtain ⟨e⟩ := hπ
  -- the base of that edge is strongly initial
  have hbase : Z.proj.app (op ⦋0⦌) b.1.1 =
      (toAnimated k).app (op ⦋0⦌) (algebraVertex (TrivialTorsors.resolvedGround k)) :=
    (show Z.proj.app (op ⦋0⦌) b.1.1 = (toAnimated k).app (op ⦋0⦌) b.1.2 from b.2).trans
      (congrArg ((toAnimated k).app (op ⦋0⦌)) hb)
  have hb' : IsStronglyInitial (Z.proj.app (op ⦋0⦌) b.1.1) := by
    rw [hbase]
    exact hT.isStronglyInitial_app TrivialTorsors.isStronglyInitial_resolvedGround
  have hc : IsStronglyInitial
      (Z.proj.app (op ⦋0⦌) (η.left.app (op ⦋0⦌) (TrivialTorsors.originVertex k H))) :=
    hb'.of_invStruct (Edge.InvStruct.invStructInv I)
  let ε₁ := (resolvedGroundEdge k).map (Prestack.dgPointsMap π)
  let a := (Prestack.dgPointsMap π).app _ (resolvedGroundPoint k)
  obtain ⟨m, -⟩ := InfinityCat.exists_compStruct
    (Edge.mk e.edge e.src_eq e.tgt_eq : SSet.Edge (η.left.app _ (TrivialTorsors.originVertex k H))
      ((Prestack.Hom.points π).app _ ((toAnimated k).app _ (algebraVertex (groundSemifree k)))))
    (ε₁.map ((Prestack.dgPoints Z).ι ≫ fst _ _))
  -- the vertical edge to the point of the trivial torsor
  have ha : Z.proj.app _ a.1.1 =
      (toAnimated k).app _ (algebraVertex (TrivialTorsors.resolvedGround k)) := a.2
  have hab : Z.proj.app _ a.1.1 = Z.proj.app _ b.1.1 := ha.trans hbase.symm
  obtain ⟨σ⟩ := hc.nonempty_compStruct (m.map Z.proj)
    ((Edge.id (Z.proj.app _ a.1.1)).ofEq rfl hab) (i.map Z.proj)
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := Z.2.exists_triangle m.edge i.edge σ.simplex
    (m.src_eq.trans i.src_eq.symm) σ.d₂ σ.d₁
  let A := algebraVertex (TrivialTorsors.resolvedGround k)
  have hτ₀ : (Z.proj).app _ (Z.points.δ 0 τ) = (toAnimated k).app _ ((DGAlgebra k).σ 0 A) := by
    rw [δ_naturality_apply, hτ, σ.d₀]
    exact (congrArg ((animatedAlgebras k : SSet.{u + 1}).σ 0) ha).trans
      (σ_naturality_apply (toAnimated k) 0 A).symm
  let ε₂ : SSet.Edge a b := SSet.Edge.mk ⟨(Z.points.δ 0 τ, (DGAlgebra k).σ 0 A), hτ₀⟩
    (Subtype.ext (Prod.ext
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
        ((congrArg (Z.points.δ 0) hτ₂).trans m.tgt_eq))
      (δ_comp_σ_succ_apply (i := (0 : Fin 1)) A)))
    (Subtype.ext (Prod.ext
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
        ((congrArg (Z.points.δ 0) hτ₁).trans i.tgt_eq))
      ((δ_comp_σ_self_apply (i := (0 : Fin 1)) A).trans hb.symm)))
  -- values along the two edges
  refine CatTransfer.areNaturallyEquivalentOver_trans hmod
    (G := Prestack.pullback π ≫ Prestack.evaluation (Prestack.point k) (resolvedGroundPoint k))
    ?_ ?_
  · have h₁ := Prestack.areNaturallyEquivalentOver_eval_edge Z ε₁ rfl hB hBm
      (E := Prestack.pullback π ≫ Prestack.evaluation (Prestack.point k)
        ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)),
          algebraVertex (groundSemifree k)), rfl⟩)
      (E' := Prestack.pullback π ≫ Prestack.evaluation (Prestack.point k) (resolvedGroundPoint k))
      ((Category.assoc _ _ _).trans ((Prestack.pullback_evaluation_ι π _).trans
        (Subcomplex.lift_ι _ _)))
      ((Category.assoc _ _ _).trans ((Prestack.pullback_evaluation_ι π _).trans
        (Subcomplex.lift_ι _ _)))
    exact (congrArg (fun r => AreNaturallyEquivalentOver (modProj _) r _)
      (Category.assoc _ _ _)).mp h₁
  · have h₂ := Prestack.areNaturallyEquivalentOver_eval_edge Z ε₂ (f := Edge.id A) rfl
      (InfinityCat.isAssociatedFunctor_id hM.of_lift_fst A)
      ⟨Category.id_comp _, fun _ he => he⟩
      (E := Prestack.pullback π ≫ Prestack.evaluation (Prestack.point k) (resolvedGroundPoint k))
      (E' := coCartesianSectionsRestrictTo (moduleFamilyProj k) s
          ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) hs)) ≫
        TrivialTorsors.sectionsValue k H)
      ((Category.assoc _ _ _).trans ((Prestack.pullback_evaluation_ι π _).trans
        (Subcomplex.lift_ι _ _)))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans
        (coCartesianSectionsRestrictTo_comp_eval _ s _ _)))
    exact (congrArg (fun r => AreNaturallyEquivalentOver (modProj _) r _)
      (Category.comp_id _)).mp h₂

end DerivedGeometry

end
