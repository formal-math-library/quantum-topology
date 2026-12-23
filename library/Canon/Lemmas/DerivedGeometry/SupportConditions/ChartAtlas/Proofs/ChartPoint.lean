import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FibreProduct
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.ChartSquare
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.PathCorner
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictLevelPoints
import Canon.Lemmas.InfinityCat.PathPointInitial
import Canon.Lemmas.InfinityCat.SquarePointUniversal

/-!
# The point of a chart

The fibre product of `A` with the paths of the level is the corner of the strict square at the
level: it receives the resolution of `B`.  The cells of a chart map to it by a quasi-isomorphism,
and the cobase change of this map is the Koszul chart.

## Main results

* `DerivedGeometry.SupportConditions.exists_chartCorner`: the maps of the cells.
* `DerivedGeometry.SupportConditions.exists_chartPoint`: the point of a chart and its edge to the
  point at the level.
-/

universe u

open CategoryTheory CommDGAlgCat RingTheory

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B C : Type u} [CommRing A] [CommRing B]
  [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] (σ : A →ₐ[k] B) (ε : B →ₐ[k] A)
  (γ : B →ₐ[k] C) (hσ : ∀ a, ε (σ a) = a) {n : ℕ} (b : Fin n → B)

/-- The corner of the strict square at a level. -/
abbrev chartCorner : CommDGAlgCat.{u} k :=
  CommDGAlgCat.fibreProduct (fromBase σ ε γ) (PathForms.eval (levelAlgebra k ε γ) 1)

omit [Algebra ℚ k] in
theorem ofAlgebraMap_fromBase :
    ofAlgebraMap ε ≫ fromBase σ ε γ = strictPath σ ε γ hσ ≫ PathForms.eval _ 1 := by
  rw [strictPath_eval]
  exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => fromBase_map σ ε γ hσ a))

/-- The map from `B` to the corner. -/
abbrev toChartCorner : ofAlgebra k B ⟶ chartCorner σ ε γ :=
  fibreLift (ofAlgebraMap ε) (strictPath σ ε γ hσ) (ofAlgebraMap_fromBase σ ε γ hσ)

/-- The map from the corner to the level. -/
abbrev chartCornerEnd : chartCorner σ ε γ ⟶ levelAlgebra k ε γ :=
  fibreSnd _ _ ≫ PathForms.eval _ 0

omit [Algebra ℚ k] in
theorem toChartCorner_end :
    toChartCorner σ ε γ hσ ≫ chartCornerEnd σ ε γ = ofAlgebraMap γ ≫ fromTarget ε γ :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a =>
    (congrArg (fun m : ofAlgebra k B ⟶ levelAlgebra k ε γ => m.hom.toAlgHom a)
      (strictPath_eval σ ε γ hσ 0)).trans (fromTarget_map ε γ a).symm))

/-- The projection of the corner is a quasi-isomorphism in the resolutions. -/
theorem isHomologyBijective_resolutionMap_chartCorner :
    IsHomologyBijective (resolutionMap (fibreFst (fromBase σ ε γ)
      (PathForms.eval (levelAlgebra k ε γ) 1))) :=
  isHomologyBijective_resolutionMap_fibreFst _ 1 fun _ hm _ ha =>
    eq_zero_of_mem_degreeZeroDeg hm.ne ha

/-- **The cells of a chart model the corner**, and their cobase change maps to the level by the
Koszul chart. -/
theorem exists_chartCorner (hker : RingHom.ker ε = Ideal.span (Set.range b))
    (hreg : Sequence.IsWeaklyRegular B (List.ofFn b)) :
    ∃ (s : Fin n → (algebraModel k B).zeroCycles)
      (φ : (chartCells s).total ⟶ semifreeResolution (chartCorner σ ε γ))
      (ρ : (chartCells fun j => zeroCyclesMap (algebraModelMap γ) (s j)).total ⟶
        semifreeResolution (levelAlgebra k ε γ)),
      (∀ j, cycleValue (resolutionProj (ofAlgebra k B)) (s j) = b j) ∧
      (chartCells s).incl ≫ φ = resolutionMap (toChartCorner σ ε γ hσ) ∧
      IsHomologyBijective φ ∧
      chartCellsMap (algebraModelMap γ) s ≫ ρ = φ ≫ resolutionMap (chartCornerEnd σ ε γ) ∧
      (chartCells fun j => zeroCyclesMap (algebraModelMap γ) (s j)).incl ≫ ρ =
        resolutionMap (fromTarget ε γ) ∧
      ∀ j, (resolutionProj (levelAlgebra k ε γ)).hom.toAlgHom
        (ρ.hom.toAlgHom ((chartCells fun j => zeroCyclesMap (algebraModelMap γ) (s j)).gen
          (ULift.up j))) = pathSpeed σ ε γ hσ (b j) := by
  have hpr := isHomologyBijective_resolutionMap_chartCorner σ ε γ
  obtain ⟨s, q, H, hs, hq₀, hq, hH₀, hH₁, hgen⟩ := exists_chartSquare σ ε γ hσ b hker hreg
  let φ' : (chartCells s).total ⟶ chartCorner σ ε γ :=
    fibreLift (q ≫ resolutionProj _) (H ≫ resolutionProj _) (by
      rw [Category.assoc, Category.assoc, ← resolutionMap_proj, ← resolutionMap_proj,
        reassoc_of% hH₁])
  have hφ'₀ : (chartCells s).incl ≫ φ' = resolutionProj _ ≫ toChartCorner σ ε γ hσ :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun z => fibre_ext
      (congrArg (fun m : algebraModel k B ⟶ ofAlgebra k A => m.hom.toAlgHom z)
        ((reassoc_of% hq₀) (resolutionProj _) ▸ resolutionMap_proj (ofAlgebraMap ε)))
      (congrArg (fun m : algebraModel k B ⟶ PathForms.obj (levelAlgebra k ε γ) => m.hom.toAlgHom z)
        ((reassoc_of% hH₀) (resolutionProj _) ▸ resolutionMap_proj (strictPath σ ε γ hσ)))))
  let h := resolutionMap (toChartCorner σ ε γ hσ)
  have hx : ∀ j, ∃ x ∈ (semifreeResolution (chartCorner σ ε γ)).obj.deg ((0 + 1 : ℕ) : ℤ),
      (resolutionProj (chartCorner σ ε γ)).hom.toAlgHom x =
          φ'.hom.toAlgHom ((chartCells s).gen (ULift.up j)) ∧
        (semifreeResolution (chartCorner σ ε γ)).obj.d x = h.hom.toAlgHom (s j).1 := fun j =>
    exists_resolution_primitive (h.hom.map_mem (s j).2.1)
      (by rw [← h.hom.map_d, (s j).2.2, map_zero])
      (φ'.hom.map_mem ((chartCells s).gen_mem (ULift.up j))) (by
        rw [← φ'.hom.map_d, CellExtension.ofCycles_d_gen]
        exact (congrArg (fun m : algebraModel k B ⟶ _ => m.hom.toAlgHom (s j).1) hφ'₀).trans
          (congrArg (fun m : algebraModel k B ⟶ _ => m.hom.toAlgHom (s j).1)
            (resolutionMap_proj (toChartCorner σ ε γ hσ))).symm)
  choose x hxm hxp hdx using hx
  let φ : (chartCells s).total ⟶ semifreeResolution (chartCorner σ ε γ) :=
    CellExtension.liftCycles _ _ _ _ h (y := fun j => x j.down)
      (fun j => hxm j.down) fun j => hdx j.down
  have hφ₀ : (chartCells s).incl ≫ φ = h := CellExtension.incl_liftCycles _ _ _ _ _ _ _
  have hφ : φ ≫ resolutionProj _ = φ' := by
    refine CellExtension.hom_ext ?_ fun ⟨j⟩ => ?_
    · rw [reassoc_of% hφ₀, resolutionMap_proj, hφ'₀]
    · show (resolutionProj (chartCorner σ ε γ)).hom.toAlgHom (φ.hom.toAlgHom _) = _
      rw [CellExtension.liftCycles_gen]
      exact hxp j
  let hA := isHomologyBijective_algebraModel (k := k) A
  have hφq : φ ≫ resolutionMap (fibreFst _ _) ≫ resolutionProj _ = q ≫ resolutionProj _ := by
    rw [resolutionMap_proj, reassoc_of% hφ]
    rfl
  have hG : (chartCells s).incl ≫ φ ≫ resolutionMap (chartCornerEnd σ ε γ) =
      algebraModelMap γ ≫ resolutionMap (fromTarget ε γ) := by
    rw [reassoc_of% hφ₀, ← resolutionMap_comp, ← resolutionMap_comp, toChartCorner_end]
  let P := isPushout_chartCellsMap (algebraModelMap γ) s
  refine ⟨s, φ, P.desc _ _ hG, hs, hφ₀,
    IsHomologyBijective.of_trans (hpr.trans hA) (hφq ▸ hq.trans hA), P.inl_desc _ _ _,
    P.inr_desc _ _ _, fun j => ?_⟩
  rw [← chartCellsMap_gen (algebraModelMap γ) s (ULift.up j), ← hgen j]
  have e₁ := congrArg (fun m : (chartCells s).total ⟶ semifreeResolution (levelAlgebra k ε γ) =>
    (resolutionProj (levelAlgebra k ε γ)).hom.toAlgHom (m.hom.toAlgHom
      ((chartCells s).gen (ULift.up j)))) (P.inl_desc _ _ hG)
  refine e₁.trans (congrArg (fun m : (chartCells s).total ⟶ levelAlgebra k ε γ =>
    m.hom.toAlgHom ((chartCells s).gen (ULift.up j)))
    (show φ ≫ resolutionMap (chartCornerEnd σ ε γ) ≫ resolutionProj _ =
      H ≫ resolutionMap (PathForms.eval _ 0) ≫ resolutionProj _ from ?_))
  rw [resolutionMap_proj, resolutionMap_proj, reassoc_of% hφ]
  rfl

section Points

open Simplicial Opposite SSet InfinityCat

variable {k : Type u} [Field k] [CharZero k] {A B C : Type u} [CommRing A] [CommRing B]
  [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] (σ : A →ₐ[k] B) (ε : B →ₐ[k] A)
  (γ : B →ₐ[k] C) (hσ : ∀ a, ε (σ a) = a) {n : ℕ} (b : Fin n → B)

/-- The cells of a chart, as a semifree algebra. -/
abbrev chartModel {U : CommDGAlgCat.{u} k} (t : Fin n → (semifreeResolution U).zeroCycles) :
    ULiftHom.{u + 1} (SemifreeAlgebraMaps k) :=
  ULiftHom.objUp (⟨(chartCells t).total,
    CellExtension.isSemifree_total _ (isSemifree_semifreeResolution U)⟩ : SemifreeAlgebraMaps k)

/-- A map of semifree algebras, between their lifted objects. -/
abbrev modelHom {R S : ULiftHom.{u + 1} (SemifreeAlgebraMaps k)}
    (φ : R.objDown.1 ⟶ S.objDown.1) : R ⟶ S :=
  ULift.up (InducedCategory.homMk φ)

omit [CharZero k] in
/-- A lifted map of semifree algebras is the edge of that map in dg algebras. -/
theorem semifreeDiagram_app_mk₁ {R S : ULiftHom.{u + 1} (SemifreeAlgebraMaps k)} (φ : R ⟶ S) :
    (algebraEdge φ.down.hom).edge =
      (semifreeDiagram k).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) :=
  congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ y))
    (ComposableArrows.ext₁ (F := ComposableArrows.mk₁ (algebraMapHom φ.down.hom))
      rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

omit [CharZero k] in
/-- A lifted semifree algebra is that algebra in dg algebras. -/
theorem semifreeDiagram_app_mk₀ (R : ULiftHom.{u + 1} (SemifreeAlgebraMaps k)) :
    algebraVertex R.objDown = (semifreeDiagram k).app (op ⦋0⦌) (ComposableArrows.mk₀ R) :=
  congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 0 ⋙ y))
    (ComposableArrows.ext₀ rfl)

/-- A map bijective on homology gives an invertible edge of animated algebras. -/
theorem isInvertibleEdge_modelPoints {R S : ULiftHom.{u + 1} (SemifreeAlgebraMaps k)} (φ : R ⟶ S)
    (h : IsHomologyBijective φ.down.hom) :
    (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge
      ((modelPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 h.isInvertibleEdge_algebraEdge
  refine ⟨(I.map (toAnimated k)).ofEq ?_⟩
  exact congrArg ((toAnimated k).app (op ⦋1⦌)) (semifreeDiagram_app_mk₁ φ)

/-- **The point of a chart.** A point at the level that comes from the strict square has an edge
from a point over the cells of the chart whose arrow to `U` is strongly initial, over the Koszul
chart. -/
theorem exists_chartPoint (hker : RingHom.ker ε = Ideal.span (Set.range b))
    (hreg : Sequence.IsWeaklyRegular B (List.ofFn b))
    {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V) {v : V.points _⦋0⦌} {x₀ x : X.points _⦋0⦌}
    {w : U.points _⦋0⦌} {e₀ : Edge v ((Prestack.Hom.points f).app _ x₀)}
    (he₀ : IsOverArrow (modelPoints k) V.proj ((modelFunctor k).map (ofAlgebraMap ε)) e₀)
    (huniv : IsUniversalArrow (Prestack.Hom.points f) e₀)
    {y : (Prestack.fibreProduct f g).points _⦋0⦌}
    {bL : Edge w ((Prestack.Hom.points (Prestack.fibreProduct.snd f g)).app _ y)}
    (hy : IsSquarePoint f.hom g.hom (modelPoints k)
      ((modelFunctor k).map (toChartCorner σ ε γ hσ)) ((modelFunctor k).map (fibreFst _ _))
      ((modelFunctor k).map (chartCornerEnd σ ε γ)) ((modelFunctor k).map (ofAlgebraMap γ))
      ((modelFunctor k).map (fromTarget ε γ)) (x := x) (w := w) v
      (pathFibreProduct.vertexPath f.hom g.hom y) bL) :
    ∃ (s : Fin n → (algebraModel k B).zeroCycles)
      (ρ : (chartCells fun j => zeroCyclesMap (algebraModelMap γ) (s j)).total ⟶
        semifreeResolution (levelAlgebra k ε γ))
      (z : (Prestack.fibreProduct f g).points _⦋0⦌)
      (bR : Edge w ((Prestack.Hom.points (Prestack.fibreProduct.snd f g)).app _ z))
      (e : Edge z y),
      (∀ j, cycleValue (resolutionProj (ofAlgebra k B)) (s j) = b j) ∧
      (chartCells fun j => zeroCyclesMap (algebraModelMap γ) (s j)).incl ≫ ρ =
        resolutionMap (fromTarget ε γ) ∧
      (∀ j, (resolutionProj (levelAlgebra k ε γ)).hom.toAlgHom
        (ρ.hom.toAlgHom ((chartCells fun j => zeroCyclesMap (algebraModelMap γ) (s j)).gen
          (ULift.up j))) = pathSpeed σ ε γ hσ (b j)) ∧
      (Prestack.fibreProduct f g).proj.app _ z = (modelPoints k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (chartModel fun j => zeroCyclesMap (algebraModelMap γ) (s j))) ∧
      IsOverArrow (modelPoints k) U.proj
        (modelHom (R := (modelFunctor k).obj (ofAlgebra k C))
          (S := chartModel fun j => zeroCyclesMap (algebraModelMap γ) (s j))
          (chartCells fun j => zeroCyclesMap (algebraModelMap γ) (s j)).incl) bR ∧
      IsStronglyInitial (underObjects.ofEdge
        (G := Prestack.Hom.points (Prestack.fibreProduct.snd f g)) bR) ∧
      IsOverArrow (modelPoints k) (Prestack.fibreProduct f g).proj
        (modelHom (R := chartModel fun j => zeroCyclesMap (algebraModelMap γ) (s j))
          (S := (modelFunctor k).obj (levelAlgebra k ε γ)) ρ) e ∧
      ∃ η : Edge ((Prestack.Hom.points (Prestack.fibreProduct.snd f g)).app _ z)
          ((Prestack.Hom.points (Prestack.fibreProduct.snd f g)).app _ y),
        (Prestack.Hom.points (Prestack.fibreProduct.snd f g)).app _ e.edge = η.edge ∧
        IsOverComposite (modelPoints k) U.proj
          (modelHom (R := (modelFunctor k).obj (ofAlgebra k C))
          (S := chartModel fun j => zeroCyclesMap (algebraModelMap γ) (s j))
          (chartCells fun j => zeroCyclesMap (algebraModelMap γ) (s j)).incl)
          (modelHom (R := chartModel fun j => zeroCyclesMap (algebraModelMap γ) (s j))
          (S := (modelFunctor k).obj (levelAlgebra k ε γ)) ρ) bR η bL := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations V.property
  have := quasicategory_of_leftFibrations X.property
  obtain ⟨s, φ, ρ, hs, hφ₀, hφ, hρ₁, hρ₀, hgen⟩ := exists_chartCorner σ ε γ hσ b hker hreg
  let t := fun j => zeroCyclesMap (algebraModelMap γ) (s j)
  let ι : (modelFunctor k).obj (ofAlgebra k B) ⟶ chartModel s :=
    modelHom (chartCells s).incl
  let φA : chartModel s ⟶ (modelFunctor k).obj (chartCorner σ ε γ) :=
    modelHom φ
  let σR : chartModel s ⟶ chartModel t :=
    modelHom (chartCellsMap (algebraModelMap γ) s)
  let jR : (modelFunctor k).obj (ofAlgebra k C) ⟶ chartModel t :=
    modelHom (chartCells t).incl
  let ρR : chartModel t ⟶ (modelFunctor k).obj (levelAlgebra k ε γ) :=
    modelHom ρ
  have hext : ∀ {R S : ULiftHom.{u + 1} (SemifreeAlgebraMaps k)} {a c : R ⟶ S},
      a.down.hom = c.down.hom → a = c := fun h => ULift.ext _ _ (InducedCategory.hom_ext h)
  obtain ⟨d₂, h₁₀, h₀₁, hu⟩ := exists_pushoutSquare_modelPoints (isEquivalence_toAnimated k)
    (ι := ι.down) (γ := ((modelFunctor k).map (ofAlgebraMap γ)).down) (σ := σR.down) (j := jR.down)
    (isPushout_chartCellsMap (algebraModelMap γ) s) fun T =>
      (chartCells s).fibration_mapsPrecomp_incl
        (eq_zero_of_isSemifree_of_neg (isSemifree_semifreeResolution _)) T.1
  have hcomp : ∀ {P Q R : CommDGAlgCat.{u} k} (a : P ⟶ Q) (c : Q ⟶ R),
      (modelFunctor k).map a ≫ (modelFunctor k).map c = (modelFunctor k).map (a ≫ c) :=
    fun a c => ((modelFunctor k).map_comp a c).symm
  obtain ⟨c, z, bR, d, e, η, -, hz, hbR, hd, htri, he, hη, htr⟩ :=
    IsSquarePoint.exists_universal_edge (f := f.hom) (g := g.hom) X.property U.property V.property
      (ι := ι) (φ := φA) (σ := σR) (j := jR) (ρ := ρR)
      (ε' := (modelFunctor k).map (toChartCorner σ ε γ hσ))
      (pr := (modelFunctor k).map (fibreFst _ _))
      (α := (modelFunctor k).map (chartCornerEnd σ ε γ))
      (β := (modelFunctor k).map (fromTarget ε γ)) (γ := (modelFunctor k).map (ofAlgebraMap γ))
      (s := (modelFunctor k).map (ofAlgebraMap σ))
      (ε := (modelFunctor k).map (ofAlgebraMap ε))
      (by
        rw [hcomp, ← (modelFunctor k).map_id]
        exact congrArg _ (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext hσ))))
      (hext hφ₀)
      (by
        rw [hcomp]
        exact congrArg _ (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl))))
      (hext (incl_chartCellsMap _ _))
      (by rw [hcomp, hcomp, toChartCorner_end])
      (hext hρ₁) (hext hρ₀) (isInvertibleEdge_modelPoints φA hφ)
      (isInvertibleEdge_modelPoints _ (hφ.trans (isHomologyBijective_resolutionMap_chartCorner σ ε γ))) d₂ h₁₀ h₀₁ hu he₀ huniv hy
  obtain ⟨tz, -⟩ := htri
  exact ⟨s, ρ, z, bR, e, hs, hρ₀, hgen, hz, hbR,
    pathFibreProduct.isStronglyInitial_ofEdge_snd f.hom g.hom X.property U.property V.property tz
      (underObjects.isStronglyInitial_of_isUniversalArrow hd), he, η, hη, htr⟩

end Points

end DerivedGeometry.SupportConditions
