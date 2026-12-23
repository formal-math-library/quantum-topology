import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.ChartInputs
import Canon.Lemmas.InfinityCat.SquarePointMap

/-!
# Restricting points at levels to charts

A map of sections with retractions and maps, such as the projection from a product of charts to
one of them, carries a point at the level that comes from the strict square to one at the level
of the target, along the map of levels.

## Main results

* `DerivedGeometry.SupportConditions.exists_restrictedLevelPoint`: the point and its edge.
-/

universe u

open CategoryTheory CommDGAlgCat Simplicial Opposite SSet InfinityCat MonoidalCategory
open CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k] {A B C A' B' C' : Type u} [CommRing A] [CommRing B]
  [CommRing C] [CommRing A'] [CommRing B'] [CommRing C'] [Algebra k A] [Algebra k B] [Algebra k C]
  [Algebra k A'] [Algebra k B'] [Algebra k C'] {σ : A →ₐ[k] B} {ε : B →ₐ[k] A} {γ : B →ₐ[k] C}
  {σ' : A' →ₐ[k] B'} {ε' : B' →ₐ[k] A'} {γ' : B' →ₐ[k] C'} {fA : A →ₐ[k] A'} {fB : B →ₐ[k] B'}
  {fC : C →ₐ[k] C'}

/-- The map of corners of a map of sections. -/
abbrev chartCornerMap (hε : ∀ b, ε' (fB b) = fA (ε b)) (hγ : ∀ b, γ' (fB b) = fC (γ b))
    (hfσ : ∀ a, σ' (fA a) = fB (σ a)) : chartCorner σ ε γ ⟶ chartCorner σ' ε' γ' :=
  fibreLift (fibreFst _ _ ≫ ofAlgebraMap fA) (fibreSnd _ _ ≫ PathForms.map (levelMap hε hγ))
    (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
      ((fromBase_levelMap hε hγ hfσ _).symm.trans
        (congrArg (levelMap hε hγ).hom.toAlgHom x.2)).trans
          (PathForms.eval_map (levelMap hε hγ) 1 _).symm)))

/-- **Points at levels restrict along maps of sections.** -/
theorem exists_restrictedLevelPoint (hσ : ∀ a, ε (σ a) = a) (hσ' : ∀ a, ε' (σ' a) = a)
    (hε : ∀ b, ε' (fB b) = fA (ε b)) (hγ : ∀ b, γ' (fB b) = fC (γ b))
    (hfσ : ∀ a, σ' (fA a) = fB (σ a)) {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)
    {x x' : X.points _⦋0⦌} {v v' : V.points _⦋0⦌} {w w' : U.points _⦋0⦌} (lx : Edge x x')
    (hlx : IsOverArrow (modelPoints k) X.proj ((modelFunctor k).map (ofAlgebraMap fA)) lx)
    (lv : Edge v v')
    (hlv : IsOverArrow (modelPoints k) V.proj ((modelFunctor k).map (ofAlgebraMap fB)) lv)
    (lw : Edge w w')
    (hlw : IsOverArrow (modelPoints k) U.proj ((modelFunctor k).map (ofAlgebraMap fC)) lw)
    {yd : (Prestack.dgPoints (Prestack.fibreProduct f g) : SSet.{u + 1}) _⦋0⦌}
    (hyA : (Prestack.dgPoints.algebra _).app _ yd = algebraVertex
      ⟨semifreeResolution (levelAlgebra k ε γ), isSemifree_semifreeResolution _⟩)
    {b : Edge w ((Prestack.Hom.points (Prestack.fibreProduct.snd f g)).app _
      ((Prestack.dgPoints.point (Prestack.fibreProduct f g)).app _ yd))}
    (hy : IsSquarePoint f.hom g.hom (modelPoints k)
      ((modelFunctor k).map (toChartCorner σ ε γ hσ)) ((modelFunctor k).map (fibreFst _ _))
      ((modelFunctor k).map (chartCornerEnd σ ε γ)) ((modelFunctor k).map (ofAlgebraMap γ))
      ((modelFunctor k).map (fromTarget ε γ)) (x := x) (w := w) v
      (pathFibreProduct.vertexPath f.hom g.hom
        ((Prestack.dgPoints.point (Prestack.fibreProduct f g)).app _ yd)) b) :
    ∃ (yd' : (Prestack.dgPoints (Prestack.fibreProduct f g) : SSet.{u + 1}) _⦋0⦌)
      (ly : Edge yd yd')
      (b' : Edge w' ((Prestack.Hom.points (Prestack.fibreProduct.snd f g)).app _
        ((Prestack.dgPoints.point (Prestack.fibreProduct f g)).app _ yd')))
      (bl : Edge w ((Prestack.Hom.points (Prestack.fibreProduct.snd f g)).app _
        ((Prestack.dgPoints.point (Prestack.fibreProduct f g)).app _ yd'))),
      (Prestack.dgPoints.algebra _).app _ yd' = algebraVertex
        ⟨semifreeResolution (levelAlgebra k ε' γ'), isSemifree_semifreeResolution _⟩ ∧
      (Prestack.dgPoints.algebra _).app _ ly.edge =
        (algebraEdge (R := ⟨_, isSemifree_semifreeResolution _⟩)
          (S := ⟨_, isSemifree_semifreeResolution _⟩) (resolutionMap (levelMap hε hγ))).edge ∧
      IsSquarePoint f.hom g.hom (modelPoints k)
        ((modelFunctor k).map (toChartCorner σ' ε' γ' hσ')) ((modelFunctor k).map (fibreFst _ _))
        ((modelFunctor k).map (chartCornerEnd σ' ε' γ')) ((modelFunctor k).map (ofAlgebraMap γ'))
        ((modelFunctor k).map (fromTarget ε' γ')) (x := x') (w := w') v'
        (pathFibreProduct.vertexPath f.hom g.hom
          ((Prestack.dgPoints.point (Prestack.fibreProduct f g)).app _ yd')) b' ∧
      IsOverComposite (modelPoints k) U.proj ((modelFunctor k).map (fromTarget ε γ))
        ((modelFunctor k).map (levelMap hε hγ)) b
        ((ly.map (Prestack.dgPoints.point (Prestack.fibreProduct f g))).map
          (Prestack.Hom.points (Prestack.fibreProduct.snd f g))) bl ∧
      IsOverComposite (modelPoints k) U.proj ((modelFunctor k).map (ofAlgebraMap fC))
        ((modelFunctor k).map (fromTarget ε' γ')) lw b' bl := by
  let P := Prestack.fibreProduct f g
  let R₀ : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    ⟨semifreeResolution (levelAlgebra k ε γ), isSemifree_semifreeResolution _⟩
  let R₁ : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    ⟨semifreeResolution (levelAlgebra k ε' γ'), isSemifree_semifreeResolution _⟩
  let qE := algebraEdge (R := R₀) (S := R₁) (resolutionMap (levelMap hε hγ))
  obtain ⟨l, hl, hlq⟩ := P.property.exists_lift_edge ((Prestack.dgPoints.point P).app _ yd)
    ((toAnimated k).app _ qE.edge) (by
      rw [← δ_naturality_apply, qE.src_eq, ← hyA]
      exact yd.2.symm)
  let E : (Prestack.dgPoints P : SSet.{u + 1}) _⦋1⦌ := ⟨(l, qE.edge), hlq⟩
  let ly : Edge yd ((Prestack.dgPoints P : SSet.{u + 1}).δ 0 E) := Edge.mk E
    (Subtype.ext (Prod.ext hl (qE.src_eq.trans hyA.symm))) rfl
  have hly : IsOverArrow (modelPoints k) P.proj ((modelFunctor k).map (levelMap hε hγ))
      (ly.map (Prestack.dgPoints.point P)) :=
    hlq.trans (congrArg ((toAnimated k).app (op ⦋1⦌))
      (semifreeDiagram_app_mk₁ ((modelFunctor k).map (levelMap hε hγ))))
  have hM : ∀ {Q R S T : CommDGAlgCat.{u} k} {a : Q ⟶ R} {b : R ⟶ S} {c : Q ⟶ T} {d : T ⟶ S},
      (∀ z, b.hom.toAlgHom (a.hom.toAlgHom z) = d.hom.toAlgHom (c.hom.toAlgHom z)) →
      (modelFunctor k).map a ≫ (modelFunctor k).map b =
        (modelFunctor k).map c ≫ (modelFunctor k).map d := fun h =>
    ((modelFunctor k).map_comp _ _).symm.trans ((congrArg (modelFunctor k).map
      (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext h)))).trans
        ((modelFunctor k).map_comp _ _))
  obtain ⟨b', bl, hy', t₁, t₂⟩ := IsSquarePoint.exists_map (f := f.hom) (g := g.hom) X.property
    U.property V.property ((modelFunctor k).map (ofAlgebraMap fB))
    ((modelFunctor k).map (chartCornerMap hε hγ hfσ)) ((modelFunctor k).map (ofAlgebraMap fA))
    ((modelFunctor k).map (ofAlgebraMap fC)) ((modelFunctor k).map (levelMap hε hγ))
    (ε := (modelFunctor k).map (toChartCorner σ ε γ hσ))
    (pr := (modelFunctor k).map (fibreFst _ _)) (α := (modelFunctor k).map (chartCornerEnd σ ε γ))
    (γ := (modelFunctor k).map (ofAlgebraMap γ)) (β := (modelFunctor k).map (fromTarget ε γ))
    (ε₁ := (modelFunctor k).map (toChartCorner σ' ε' γ' hσ'))
    (pr₁ := (modelFunctor k).map (fibreFst _ _))
    (α₁ := (modelFunctor k).map (chartCornerEnd σ' ε' γ'))
    (γ₁ := (modelFunctor k).map (ofAlgebraMap γ'))
    (β₁ := (modelFunctor k).map (fromTarget ε' γ'))
    (hM fun z => fibre_ext (hε z).symm (strictPath_levelMap hε hγ hσ hσ' hfσ z))
    (hM fun _ => rfl) (hM fun z => (PathForms.eval_map (levelMap hε hγ) 0 _).symm)
    (hM fun z => (hγ z).symm) (hM fun z => fromTarget_levelMap hε hγ z)
    (hM fun z => congrArg (fun m : ofAlgebra k B ⟶ _ => m.hom.toAlgHom z)
      (toChartCorner_end σ ε γ hσ))
    (hM fun z => congrArg (fun m : ofAlgebra k B' ⟶ _ => m.hom.toAlgHom z)
      (toChartCorner_end σ' ε' γ' hσ'))
    lx hlx lw hlw lv hlv (ly.map (Prestack.dgPoints.point P)) hly hy
  exact ⟨_, ly, b', bl, (δ_naturality_apply (Prestack.dgPoints.algebra P) 0 E).trans qE.tgt_eq,
    rfl, hy', t₁, t₂⟩

end DerivedGeometry.SupportConditions
