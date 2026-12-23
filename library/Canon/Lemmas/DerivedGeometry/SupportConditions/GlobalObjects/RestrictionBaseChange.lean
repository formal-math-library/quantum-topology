import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSingleHomology
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Restriction of scalars and flat base change

In a square of single modules let two parallel sides be Cartesian, over maps of algebras that are
bijective on homology rings in degree zero, and let the other two lie over flat maps.  Then the
side between the starts of the Cartesian sides is coCartesian when that between their ends is:
both say that homology in each degree is a base change.

## Main results

* `DerivedGeometry.isCoCartesianEdge_of_restrictionSquare`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

open SemifreePair in
/-- The maps on homology in every degree of the edges of a two-simplex compose. -/
theorem homologyMapAlong_edgeMap_comp {a b c : (singleModules k : SSet.{u + 1}) _⦋0⦌}
    {e₀₁ : Edge a b} {e₁₂ : Edge b c} {e₀₂ : Edge a c} (h : Edge.CompStruct e₀₁ e₁₂ e₀₂) (n : ℤ)
    (x : (ofVertex a).module.toDGModule.homology n) :
    DGModule.homologyMapAlong (algMap (edgeMap e₁₂)) (DGModuleOver.Hom.map (edgeMap e₁₂)) n
        (DGModule.homologyMapAlong (algMap (edgeMap e₀₁))
          (DGModuleOver.Hom.map (edgeMap e₀₁)) n x) =
      DGModule.homologyMapAlong (algMap (edgeMap e₀₂)) (DGModuleOver.Hom.map (edgeMap e₀₂)) n
        x := by
  let D := triangleDiagram h.simplex
  let g : (⟨0⟩ : ULift.{u} (Fin 3)) ⟶ ⟨1⟩ := homOfLE (by decide : (0 : Fin 3) ≤ 1)
  let g' : (⟨1⟩ : ULift.{u} (Fin 3)) ⟶ ⟨2⟩ := homOfLE (by decide : (1 : Fin 3) ≤ 2)
  have hedge : ∀ {p q : ULift.{u} (Fin 3)} (m : p ⟶ q) (i : Fin 3),
      (∀ l : Fin 2, ((ComposableArrows.mk₁ m).obj l).down = Fin.succAbove i l) →
      edge (D.arrow m) = ((singleModules k : SSet.{u + 1}).δ i h.simplex).1 := fun m i hi =>
    (D.edge_arrow m).trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ =>
      ((singleModules k : SSet.{u + 1}).map φ.op h.simplex).1)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hi))))
  have h₂ := arrowMk_edgeMap e₀₁ (D.arrow g)
    ((hedge g 2 (fun l => by fin_cases l <;> rfl)).trans (congrArg Subtype.val h.d₂))
  have h₀ := arrowMk_edgeMap e₁₂ (D.arrow g')
    ((hedge g' 0 (fun l => by fin_cases l <;> rfl)).trans (congrArg Subtype.val h.d₀))
  have h₁ := arrowMk_edgeMap e₀₂ (D.arrow (g ≫ g'))
    ((hedge (g ≫ g') 1 (fun l => by fin_cases l <;> rfl)).trans (congrArg Subtype.val h.d₁))
  have transfer : ∀ {X Y Z X' Y' Z' : SemifreePair k} (f : X ⟶ Y) (f' : Y ⟶ Z) (f'' : X ⟶ Z)
      (p : X' ⟶ Y') (p' : Y' ⟶ Z') (p'' : X' ⟶ Z'), Arrow.mk f = Arrow.mk p →
      Arrow.mk f' = Arrow.mk p' → Arrow.mk f'' = Arrow.mk p'' →
      (∀ y, DGModule.homologyMapAlong (algMap p') (DGModuleOver.Hom.map p') n
        (DGModule.homologyMapAlong (algMap p) (DGModuleOver.Hom.map p) n y) =
          DGModule.homologyMapAlong (algMap p'') (DGModuleOver.Hom.map p'') n y) →
      ∀ y, DGModule.homologyMapAlong (algMap f') (DGModuleOver.Hom.map f') n
        (DGModule.homologyMapAlong (algMap f) (DGModuleOver.Hom.map f) n y) =
          DGModule.homologyMapAlong (algMap f'') (DGModuleOver.Hom.map f'') n y := by
    intro X Y Z X' Y' Z' f f' f'' p p' p'' e e' e'' H
    obtain rfl : X = X' := congrArg (fun a : Arrow (SemifreePair k) => a.left) e
    obtain rfl : Y = Y' := congrArg (fun a : Arrow (SemifreePair k) => a.right) e
    obtain rfl : Z = Z' := congrArg (fun a : Arrow (SemifreePair k) => a.right) e'
    obtain rfl := Arrow.mk_injective _ _ e
    obtain rfl := Arrow.mk_injective _ _ e'
    obtain rfl := Arrow.mk_injective _ _ e''
    exact H
  exact transfer _ _ _ _ _ _ h₂ h₀ h₁ (fun y => (D.homologyMap_comp g g' n y).symm) x

open SemifreePair in
/-- **Restriction of scalars commutes with flat base change** when it is bijective on homology
rings of degree zero. -/
theorem isCoCartesianEdge_of_restrictionSquare
    (z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (singleModules k : SSet.{u + 1}))
    (hflat : ∀ (j : Fin 2) {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1),
      (algebraEdge φ).edge = (z ≫ moduleOneProj k).app _
        (unitSquareEdge 0 j 1 j (Fin.zero_le _) le_rfl).edge → CommDGAlgCat.IsFlatMap φ)
    (hzero : ∀ (i : Fin 2) {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1),
      (algebraEdge φ).edge = (z ≫ moduleOneProj k).app _
        (unitSquareEdge i 0 i 1 le_rfl (Fin.zero_le _)).edge →
          Function.Bijective (CommDGAlgCat.zeroHomologyMap φ))
    (h₁ : IsCoCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 1 1 1).edge))
    (hl : SSet.IsCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 0 0 1).edge))
    (hr : SSet.IsCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 1 0 1 1).edge)) :
    IsCoCartesianEdge (moduleOneProj k) (z.app _ (unitSquareEdge 0 0 1 0).edge) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  let fT := edgeMap ((unitSquareEdge 0 0 1 0).map z)
  let fB := edgeMap ((unitSquareEdge 0 1 1 1).map z)
  let fL := edgeMap ((unitSquareEdge 0 0 0 1).map z)
  let fR := edgeMap ((unitSquareEdge 1 0 1 1).map z)
  have halg : ∀ {p q : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌} (e : Edge p q),
      (algebraEdge (algMap (edgeMap (e.map z)))).edge =
        (z ≫ moduleOneProj k).app _ e.edge := fun e =>
    (moduleFamilyToAlgebra_edge (edgeMap (e.map z))).symm.trans
      (congrArg ((moduleFamilyToAlgebra k).app _) (edge_edgeMap (e.map z)))
  have hTf := hflat 0 _ (halg (unitSquareEdge 0 0 1 0))
  have hBf := hflat 1 _ (halg (unitSquareEdge 0 1 1 1))
  have hρa := hzero 0 _ (halg (unitSquareEdge 0 0 0 1))
  have hρb := hzero 1 _ (halg (unitSquareEdge 1 0 1 1))
  -- Cartesian sides are bijective on homology
  have hbij : ∀ {a b : (singleModules k : SSet.{u + 1}) _⦋0⦌} (e : Edge a b),
      SSet.IsCartesianEdge (moduleOneProj k) e.edge → ∀ n, Function.Bijective
        (DGModule.homologyMapAlong (algMap (edgeMap e)) (DGModuleOver.Hom.map (edgeMap e)) n) :=
    fun e he n => by
      have h : SSet.IsCartesianEdge (moduleOneProj k) (edgeOne (edgeMap e)) :=
        (show edgeOne (edgeMap e) = e.edge from Subtype.ext (edge_edgeMap e)).symm ▸ he
      exact (DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree _).1
        ((isCartesianEdge_edgeOne_iff (edgeMap e)).1 h) n
  have hB : ∀ n, (DGModule.homologyMapAlong (algMap fB) (DGModuleOver.Hom.map fB)
      n).IsSemilinearBaseChange :=
    (isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange fB hBf).1
      ((congrArg (IsCoCartesianEdge _) (edge_edgeMap ((unitSquareEdge 0 1 1 1).map z))).mpr
        ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hM isPullback_moduleOneProj _).2
          h₁))
  refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hM isPullback_moduleOneProj _).1 ?_
  refine (congrArg (IsCoCartesianEdge _) (edge_edgeMap ((unitSquareEdge 0 0 1 0).map z))).mp
    ((isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange fT hTf).2 fun n => ?_)
  let ρa := RingEquiv.ofBijective (CommDGAlgCat.zeroHomologyMap (algMap fL)) hρa
  let ρb := RingEquiv.ofBijective (CommDGAlgCat.zeroHomologyMap (algMap fR)) hρb
  let μa := AddEquiv.ofBijective
    (DGModule.homologyMapAlong (algMap fL) (DGModuleOver.Hom.map fL) n).toAddMonoidHom
    (hbij ((unitSquareEdge 0 0 0 1).map z) hl n)
  let μb := AddEquiv.ofBijective
    (DGModule.homologyMapAlong (algMap fR) (DGModuleOver.Hom.map fR) n).toAddMonoidHom
    (hbij ((unitSquareEdge 1 0 1 1).map z) hr n)
  have hring : ∀ x, CommDGAlgCat.zeroHomologyMap (algMap fB) (ρa x) =
      ρb (CommDGAlgCat.zeroHomologyMap (algMap fT) x) := fun x =>
    congrArg (fun f : (ofVertex _).ringHomology ⟶ (ofVertex _).ringHomology => f.ring.hom x)
      ((ringHomologyMap_edgeMap_comp ((unitSquareTriangle 0 1).map z)).trans
        (ringHomologyMap_edgeMap_comp ((unitSquareTriangle 1 0).map z)).symm)
  have hmod : ∀ x, DGModule.homologyMapAlong (algMap fB) (DGModuleOver.Hom.map fB) n (μa x) =
      μb (DGModule.homologyMapAlong (algMap fT) (DGModuleOver.Hom.map fT) n x) := fun x =>
    (homologyMapAlong_edgeMap_comp ((unitSquareTriangle 0 1).map z) n x).trans
      (homologyMapAlong_edgeMap_comp ((unitSquareTriangle 1 0).map z) n x).symm
  refine (hB n).of_equiv _ ρa.symm.toRingHom ρb.symm.toRingHom μa.symm.toAddMonoidHom
    μb.symm.toAddMonoidHom ρb.symm.surjective μa.symm.surjective μb.symm.bijective
    (fun r => ρb.injective ?_) (fun r m => μa.injective ?_) (fun s x => μb.injective ?_)
    (fun m => μb.injective ?_)
  · refine (ρb.apply_symm_apply _).trans (Eq.trans ?_ (hring _))
    exact congrArg _ (ρa.apply_symm_apply r).symm
  · refine (μa.apply_symm_apply _).trans (Eq.symm ?_)
    refine ((DGModule.homologyMapAlong (algMap fL)
      (DGModuleOver.Hom.map fL) n).map_smulₛₗ _ _).trans ?_
    exact congrArg₂ (· • ·) (ρa.apply_symm_apply r) (μa.apply_symm_apply m)
  · refine (μb.apply_symm_apply _).trans (Eq.symm ?_)
    refine ((DGModule.homologyMapAlong (algMap fR)
      (DGModuleOver.Hom.map fR) n).map_smulₛₗ _ _).trans ?_
    exact congrArg₂ (· • ·) (ρb.apply_symm_apply s) (μb.apply_symm_apply x)
  · refine (μb.apply_symm_apply _).trans (Eq.trans ?_ (hmod _))
    exact congrArg _ (μa.apply_symm_apply m).symm

end DerivedGeometry
