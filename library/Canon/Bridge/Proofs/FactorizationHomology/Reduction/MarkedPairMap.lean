/-
The universal action and the module category mapped to the attachments at a puncture and a point.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LabelPlanes
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LabelUnits
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedIntoMap
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftComap
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedValueLinear
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureLeftMap

/-!
# The map to the attachments at a puncture and a marked point

In a factorization homology of marked surfaces with coefficients in a balanced pair, the universal
looped action of a punctured surface and the braided module category map by equivalences to the
planes attached at the puncture and at the marked point, the products and the unit of discs being
those of labelled planes.

* `exists_planesCoord_relabel`: labelled planes multiply as the tensor product of the reading.
* `exists_markedPairMap`: the map of pairs of attachments.
-/

universe w

open CategoryTheory Limits MonoidalCategory Topology InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam
open Canon (DiscEmbeddings PresentableLinearCategory)
open scoped MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] Canon.MarkedInterval.BoundaryAction.monoidal
attribute [local instance] markedPreadditive markedLinear

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]

omit [BraidedCategory A.carrier] in
/-- A product after a change of labels is the product read at the new labels. -/
theorem relabelMul_hom_eq {D : (markedReading 𝔾).DiscOperations}
    {ℓ I : A.carrier ⥤ (markedReading 𝔾).obj D.disc} (η : ℓ ≅ I)
    (m : ∀ a b : A.carrier, (D.mul.obj (ℓ.obj a)).obj (ℓ.obj b) ≅ ℓ.obj (a ⊗ b))
    {a b : A.carrier}
    {x : (D.mul.obj (I.obj a)).obj (I.obj b) ⟶ I.obj (a ⊗ b)}
    (hx : (D.mul.map (η.hom.app a)).app (ℓ.obj b) ≫
        (D.mul.obj (I.obj a)).map (η.hom.app b) ≫ x =
      (m a b).hom ≫ η.hom.app (a ⊗ b)) :
    x = (D.relabelMul η m a b).hom := by
  rw [← cancel_epi ((D.mul.map (η.hom.app a)).app (ℓ.obj b) ≫
    (D.mul.obj (I.obj a)).map (η.hom.app b)), D.map_relabelMul η m a b, Category.assoc]
  exact hx

/-- Attaching in turn to the module is the associator. -/
theorem moduleAttachments_assocIn {E₀ : Type (w + 1)} [Category.{w} E₀]
    {act : A.carrier ⥤ E₀ ⥤ E₀} [act.Monoidal] (L : Canon.LoopedAction act)
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier) (m : M.carrier) (a b : A.carrier) :
    letI := leftActionOfRight A.carrier M.carrier
    letI := loopsOfRight E
    ((moduleAttachments M.carrier L).assocIn m a b).hom = (αᵣ m a b).inv := by
  change ((αᵣ m a b).inv ≫ m ⊴ᵣ (β_ b a).inv) ≫ m ⊴ᵣ (β_ b a).hom = _
  rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id,
    MonoidalRightAction.actionHomRight_id, Category.comp_id]

variable {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
  (hM : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E) [Canon.BalancedBraided A.carrier]
  {eA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A}
  {K : PlaneCoordinates (unmarkedPart 𝔾) A.carrier} {N : StripMultiplication K}

omit [Canon.BalancedBraided A.carrier] in
/-- The inclusion of the category at a plane is that of its only member. -/
theorem planeObjIn_eq_discIncl : planeObjIn hM = discIncl h hG eA :=
  eq_of_heq (singleIn_totalCast_heq_oneIncl (readObj_plane hM) eA)

omit [Canon.BalancedBraided A.carrier] in
/-- Labelled planes multiply as the tensor product of the reading. -/
theorem exists_planesCoord_relabel
    {I : A.carrier ⥤ (markedReading 𝔾).obj (planeDiscs h hG).disc}
    (hI : planeObjIn hM = I) (η₀ : K.one ≅ planeObjIn hM)
    (hdc : ∃ dc :
        (planeObjIn hM).prod (planeObjIn hM) ⋙ (pairPairing h hG plane plane).value ≅
          twoPlanesIn hM,
        ∀ a b : A.carrier,
          ((planeOperations h hG planesBraidPath).mul.map
                ((markedLabelIso h hG planesBraidPath K ≪≫ η₀).hom.app a)).app
                ((markedLabels h hG planesBraidPath K).label.obj b) ≫
              ((planeOperations h hG planesBraidPath).mul.obj ((planeObjIn hM).obj a)).map
                ((markedLabelIso h hG planesBraidPath K ≪≫ η₀).hom.app b) ≫
              ((markedReading 𝔾).app (X := twoPlanes) (Y := planeObj) planesMulHom).map
                (dc.hom.app (a, b)) ≫ (planesMulIso hM).hom.app (a, b) =
            ((markedLabels h hG planesBraidPath K).mulIso N a b).hom ≫
              (markedLabelIso h hG planesBraidPath K ≪≫ η₀).hom.app (a ⊗ b)) :
    ∃ dc :
        (planeObjIn hM).prod (planeObjIn hM) ⋙ (planeDiscs h hG).pair.value ≅ twoPlanesIn hM,
      ∀ a b : A.carrier,
        ((markedReading 𝔾).app (planeDiscs h hG).mulMap).map (dc.hom.app (a, b)) ≫
          (planesMulIso hM).hom.app (a, b) ≍
        ((planeOperations h hG planesBraidPath).relabelMul
          (markedLabelIso h hG planesBraidPath K ≪≫ η₀ ≪≫ eqToIso hI)
          ((markedLabels h hG planesBraidPath K).mulIso N) a b).hom := by
  subst hI
  obtain ⟨dc, hd⟩ := hdc
  refine ⟨dc, fun a b => heq_of_eq ((relabelMul_hom_eq _ _ (hd a b)).trans ?_)⟩
  exact congrArg (fun η => ((planeOperations h hG planesBraidPath).relabelMul η
    ((markedLabels h hG planesBraidPath K).mulIso N) a b).hom)
      (Iso.ext (congrArg (_ ≫ ·) (Category.comp_id _).symm))

variable (hθS : N.HasCells (fun a b c => α_ a b c) (fun a => λ_ a) (fun a => ρ_ a)
    (fun a b => β_ a b) fun a => Canon.BalancedBraided.twist a)
  (η₀ : K.one ≅ planeObjIn hM)
  {hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))}
  {hm : (⟨_, _, readHom (markedData 𝔾)
      (X := ⟨unmarkedFamilies.obj (Disk2Op.planes.{w + 1} 2), trivial⟩) (Y := planeObj)
      (unmarkedFamilies.map Disk2Op.mulMap.toHom)⟩ : Arr k) = ⟨_, _, tensorHom A hA⟩}
  {e₂ : readObj (markedData 𝔾) ⟨unmarkedFamilies.obj (Disk2Op.planes.{w + 1} 2), trivial⟩ =
    pair A A}
  (hT : N.IsProductOf (tensorIn hm e₂ (readObj_plane hM)) η₀)
  {S S' : Surface.{w + 1} false} [BoundarylessManifold S.corners S]
  [BoundarylessManifold S'.corners S'] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀]
  (hS₀ : S ≃ₜ M₀) {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{w + 1} false ⟶ S'} (hc : Surface.IsPlaneBesidePuncture e j c)
  (hp : Surface.IsProperAtEnd c) {D : Pr.{w, w, w + 1} k}
  (eD : readObj (markedData 𝔾) ⟨markedOne (unmarked S'), trivial⟩ = single D)
  (eA)

-- The fields of the map match the readings of both halves definitionally.
set_option maxHeartbeats 2000000 in
include hθS hT hp in
/-- **The map to the attachments at a puncture and a marked point.** -/
theorem exists_markedPairMap
    {ν : Canon.DiscCocone k A.carrier (asPresentable D).carrier
      (Puncture.punctured (chartDisc hS₀ e))}
    (hν : ν.IsFactorizationHomology)
    (κ : DiscSystem.Comparison
      (N.toPlane.surfaceOps (singleEquiv eD : D.carrier ≌
          (unmarkedPart 𝔾).obj ⟨Mfld2Op.single S', trivial⟩)
        (smoothModel S' K.mem))
      (⟨ν.relabel, ν.fuse, ν.unit⟩ : DiscSystem.Ops (S := DiscSystem.disc
        (Puncture.punctured (chartDisc hS₀ e))) ν.value)
      (Puncture.copyMap hS₀ hc) (𝟭 _))
    {E₀ : PresentableLinearCategory.{w, w, w + 1} k} [HasCoequalizers E₀.carrier]
    {σ₀ : Canon.DiscCocone k A.carrier E₀.carrier (Puncture.punctured (chartDisc hS₀ e))}
    (hσ₀ : σ₀.IsUniversal) (B : (chartDisc hS₀ e).punctureInterval.BoundaryAction σ₀)
    (L : Canon.LoopedAction B.act)
    (hL : ∀ {r : ℕ} (x : DiscEmbeddings (Puncture.punctured (chartDisc hS₀ e)) r)
      (a : A.carrier) (X : Fin r → A.carrier),
      (L.loop a).hom.app (σ₀.value.obj x X) = (B.insertion.loopIso x a X).hom)
    {Gr : E₀.carrier ⥤ A.carrier} (adj : B.act.flip.obj σ₀.distinguished ⊣ Gr)
    [Gr.ReflectsIsomorphisms] [PreservesColimitsOfShape WalkingParallelPair Gr] :
    letI := leftActionOfRight A.carrier M.carrier
    letI := loopsOfRight E
    ∃ φ : (moduleAttachments M.carrier L).Map (punctureAttachments h hG hc.1 eA),
      φ.left.IsEquivalence ∧ φ.right.IsEquivalence ∧
        Canon.IsCocontinuousLinear k φ.left ∧ Canon.IsCocontinuousLinear k φ.right ∧
        Nonempty ((φ.left ⋙ oneEval eD).obj σ₀.distinguished ≅ ν.distinguished) ∧
        φ.right = pointIn hM := by
  let := leftActionOfRight A.carrier M.carrier
  let := loopsOfRight E
  have hI : planeObjIn hM = discIncl h hG eA := planeObjIn_eq_discIncl h hG hM
  let η : K.one ≅ oneIncl eA := η₀ ≪≫ eqToIso hI
  have hequiv : (discIncl h hG eA).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (oneIncl eA) (oneEval eA)
      (eqToIso (oneIncl_comp_oneEval eA).symm)
      (eqToIso (oneEval_comp_oneIncl eA))).isEquivalence_functor
  obtain ⟨left, out, hle, hlin, hdist, ho₁, ho₂, ha, hu, hl⟩ :=
    Puncture.exists_punctureLeftMap h hG η N hθS hS₀ hc hp eD hν κ hσ₀ B L hL adj
      (N₀ := M.carrier)
  let m := (markedLabels h hG planesBraidPath K).mulIso N
  let lI : (markedLabels h hG planesBraidPath K).label ≅ discIncl h hG eA :=
    markedLabelIso h hG planesBraidPath K ≪≫ η
  let d₀ := attachmentPair (punctureSite h hG hc.1) (pointSite h hG)
  let eJ := eqToIso (oneEval_comp_oneIncl eA)
  let μ := labelMulIso d₀ (discIncl h hG eA) (oneEval eA) eJ (labelledPlanesMul h hG η N)
  let ι := labelOneIso d₀ (discIncl h hG eA) (oneEval eA) eJ (labelledPlanesOne h hG η N)
  obtain ⟨f, hf₁, hf₂, hf₃, hf₄, hf₅⟩ := exists_pointIntoIso h hG hM hI eJ
    (labelledPlanesMul h hG η N) (labelledPlanesOne h hG η N) μ ι
    (fun a b => (congrArg (eJ.inv.app _ ≫ ·) (map_labelMulIso_inv d₀
      (discIncl h hG eA) (oneEval eA)
      eJ (labelledPlanesMul h hG η N) a b)).trans (Iso.inv_hom_id_app_assoc eJ _ _))
    ((congrArg (eJ.inv.app _ ≫ ·) (Functor.map_preimage (discIncl h hG eA)
      (eJ.hom.app _ ≫ (labelledPlanesOne h hG η N).hom))).trans
        (Iso.inv_hom_id_app_assoc eJ _ _))
    (exists_planesCoord_relabel h hG hM hI η₀
      (exists_planesCoord hM h hG planesBraidPath N η₀ hm e₂ hT))
    (fun a => (pointLastNone h hG).unitDisc_relabel lI m
      (markedLabels_unitDisc_last h hG hθS a))
    (fun b => (pointFirstNone h hG).unitDisc_relabel lI m
      (markedLabels_unitDisc_first h hG hθS b))
  let φ : (moduleAttachments M.carrier L).Map (punctureAttachments h hG hc.1 eA) :=
    { left := left
      right := pointIn hM
      mulIso := μ
      braid_comm := fun a b => labelMulIso_braid d₀ (discIncl h hG eA) (oneEval eA) eJ _
        ((planeOperations h hG planesBraidPath).relabelMul_braid lI m
          (markedLabels_braid h hG hθS)) a b
      oneIso := ι
      outIso := out
      outIso_natural := fun g a => ho₁ g a
      outIso_natural_disc := fun P _ _ g => ho₂ P g
      intoIso := f
      intoIso_natural := fun g a => hf₁ g a
      intoIso_natural_disc := fun m _ _ g => hf₂ m g
      assocOut_comm := ha
      assocIn_comm := fun m a b => by
        rw [moduleAttachments_assocIn]
        exact hf₃ m a b
      unitOut_comm := hu
      unitIn_comm := fun m => hf₄ m
      loopOut_comm := hl
      loopIn_comm := fun m a => hf₅ m a }
  have hr' : pointIn hM = oneIncl (readObj_markedPlane hM) :=
    eq_of_heq (singleIn_totalCast_heq_oneIncl (readObj_markedPlane hM) (readObj_markedPlane hM))
  refine ⟨φ, hle, ?_, ?_, ?_, hdist, rfl⟩
  · have : (oneIncl (readObj_markedPlane hM)).IsEquivalence :=
      (CategoryTheory.Equivalence.mk (oneIncl (readObj_markedPlane hM))
        (oneEval (readObj_markedPlane hM)) (eqToIso (oneIncl_comp_oneEval _).symm)
        (eqToIso (oneEval_comp_oneIncl _))).isEquivalence_functor
    exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ (eqToIso hr'.symm) this
  · exact isCocontinuousLinear_of_iso
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft left (eqToIso (oneEval_comp_oneIncl eD)) ≪≫ left.rightUnitor)
      (hlin.comp (isCocontinuousLinear_oneIncl eD))
  · exact isCocontinuousLinear_toValue (readObj_markedPlane hM) (eqToIso hr')

end FactorizationHomology.Bridge

end
