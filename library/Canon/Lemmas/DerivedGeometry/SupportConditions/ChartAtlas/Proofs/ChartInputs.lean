import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.ChartPoint

/-!
# The data of a chart

A dg point at the level of a chart that comes from the strict square receives an edge from a dg
point over the cells of the chart.  This point is strongly initial over the point of `U`, its
algebra is a Koszul chart of the classical fibre, and the edge is the map of the chart to the
level.

## Main results

* `DerivedGeometry.SupportConditions.exists_chartInputs`: the data.
-/

universe u

open CategoryTheory CommDGAlgCat RingTheory Simplicial Opposite SSet InfinityCat MonoidalCategory
open CartesianMonoidalCategory
open DerivedGeometry.DGModule (homClass)

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k] {A B C : Type u} [CommRing A] [CommRing B]
  [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra.Smooth k C] (σ : A →ₐ[k] B)
  (ε : B →ₐ[k] A) (γ : B →ₐ[k] C) (hσ : ∀ a, ε (σ a) = a) {n : ℕ} (b : Fin n → B)

/-- **The data of a chart.** -/
theorem exists_chartInputs (hker : RingHom.ker ε = Ideal.span (Set.range b))
    (hreg : Sequence.IsWeaklyRegular B (List.ofFn b))
    {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V) {v : V.points _⦋0⦌} {x₀ x : X.points _⦋0⦌}
    {w : U.points _⦋0⦌} {e₀ : Edge v ((Prestack.Hom.points f).app _ x₀)}
    (he₀ : IsOverArrow (modelPoints k) V.proj ((modelFunctor k).map (ofAlgebraMap ε)) e₀)
    (huniv : IsUniversalArrow (Prestack.Hom.points f) e₀)
    {yd : (Prestack.dgPoints (Prestack.fibreProduct f g) : SSet.{u + 1}) _⦋0⦌}
    (hyA : (Prestack.dgPoints.algebra _).app _ yd = algebraVertex
      ⟨semifreeResolution (levelAlgebra k ε γ), isSemifree_semifreeResolution _⟩)
    {bL : Edge w ((Prestack.Hom.points (Prestack.fibreProduct.snd f g)).app _
      ((Prestack.dgPoints.point (Prestack.fibreProduct f g)).app _ yd))}
    (hy : IsSquarePoint f.hom g.hom (modelPoints k)
      ((modelFunctor k).map (toChartCorner σ ε γ hσ)) ((modelFunctor k).map (fibreFst _ _))
      ((modelFunctor k).map (chartCornerEnd σ ε γ)) ((modelFunctor k).map (ofAlgebraMap γ))
      ((modelFunctor k).map (fromTarget ε γ)) (x := x) (w := w) v
      (pathFibreProduct.vertexPath f.hom g.hom
        ((Prestack.dgPoints.point (Prestack.fibreProduct f g)).app _ yd)) bL) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (ρ : R.1 ⟶ semifreeResolution (levelAlgebra k ε γ))
      (j : semifreeResolution (ofAlgebra k C) ⟶ R.1)
      (c : (pointFibreProduct (Prestack.Hom.points (Prestack.fibreProduct.snd f g)) w :
        SSet.{u + 1}) _⦋0⦌)
      (zd : (Prestack.dgPoints (Prestack.fibreProduct f g) : SSet.{u + 1}) _⦋0⦌)
      (e : Edge zd yd)
      (ρ₀ : R.1 ⟶ exteriorDG k (ClassicalFibre ε γ) (Fin n → ClassicalFibre ε γ))
      (eC : R.1.zeroHomology ≃ₐ[k] ClassicalFibre ε γ)
      (ξ : Fin n → DGModule.homCycles (DG.differentials R.1) (DGModule.self R.1.obj) (-1)),
      IsStronglyInitial c ∧
      (Prestack.dgPoints.point (Prestack.fibreProduct f g)).app _ zd = c.1.1 ∧
      (Prestack.dgPoints.algebra _).app _ zd = algebraVertex R ∧
      (Prestack.dgPoints.algebra _).app _ e.edge =
        (algebraEdge (S := ⟨_, isSemifree_semifreeResolution _⟩) ρ).edge ∧
      ρ₀ ≫ chartLevelMap γ hker = ρ ≫ resolutionProj (levelAlgebra k ε γ) ∧
      (∀ a : R.1.zeroCycles, ρ₀.hom.toAlgHom a.1 =
        algebraMap (ClassicalFibre ε γ) (ExteriorAlgebra _ (Fin n → ClassicalFibre ε γ))
          (eC (CommDGAlgCat.toZeroHomology _ a))) ∧
      (∀ l a, ρ₀.hom.toAlgHom ((DG.derivationOfCycle (ξ l)).1 a) =
        (contractionDerivation k
          (LinearMap.proj l : (Fin n → ClassicalFibre ε γ) →ₗ[_] ClassicalFibre ε γ)).1
          (ρ₀.hom.toAlgHom a)) ∧
      Submodule.span R.1.zeroHomology (Set.range fun l => homClass (ξ l)) = ⊤ ∧
      j ≫ ρ = resolutionMap (fromTarget ε γ) ∧
      ∃ bR : Edge w ((Prestack.Hom.points (Prestack.fibreProduct.snd f g)).app _
          ((Prestack.dgPoints.point (Prestack.fibreProduct f g)).app _ zd)),
        bR.edge = pointFibreProduct.edge c ∧
        IsOverComposite (modelPoints k) U.proj
          (modelHom (R := (modelFunctor k).obj (ofAlgebra k C)) (S := ULiftHom.objUp R) j)
          (modelHom (R := ULiftHom.objUp R)
            (S := (modelFunctor k).obj (levelAlgebra k ε γ)) ρ) bR
          ((e.map (Prestack.dgPoints.point (Prestack.fibreProduct f g))).map
            (Prestack.Hom.points (Prestack.fibreProduct.snd f g))) bL := by
  obtain ⟨s, ρ, z, bR, e, hs, hρ, hgen, hz, hbR, hinit, he, η, hη, htr⟩ :=
    exists_chartPoint σ ε γ hσ b hker hreg f g he₀ huniv hy
  let t := fun j => zeroCyclesMap (algebraModelMap γ) (s j)
  let R : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    ⟨(chartCells t).total, CellExtension.isSemifree_total _ (isSemifree_semifreeResolution _)⟩
  obtain ⟨ρ₀, eC, ξ, h₁, h₂, h₃, h₄⟩ := exists_chartContraction σ ε γ hσ b hker t
    (fun j => (cycleValue_algebraModelMap γ (s j)).trans (congrArg γ (hs j))) ρ hρ hgen
  obtain ⟨c, hc, hcz, hce⟩ := underObjects.exists_isStronglyInitial_pointFibreProduct hinit
  let zd : (Prestack.dgPoints (Prestack.fibreProduct f g) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(z, algebraVertex R), hz.trans
      (congrArg ((toAnimated k).app (op ⦋0⦌)) (semifreeDiagram_app_mk₀ (chartModel t)).symm)⟩
  let E : (Prestack.dgPoints (Prestack.fibreProduct f g) : SSet.{u + 1}) _⦋1⦌ :=
    ⟨(e.edge, (algebraEdge (R := R) (S := ⟨_, isSemifree_semifreeResolution _⟩) ρ).edge), by
      exact he.trans (congrArg ((toAnimated k).app (op ⦋1⦌)) (semifreeDiagram_app_mk₁ _).symm)⟩
  let ed : Edge zd yd := Edge.mk E
    (Subtype.ext (Prod.ext e.src_eq
      (algebraEdge (R := R) (S := ⟨_, isSemifree_semifreeResolution _⟩) ρ).src_eq))
    (Subtype.ext (Prod.ext e.tgt_eq
      ((algebraEdge (R := R) (S := ⟨_, isSemifree_semifreeResolution _⟩) ρ).tgt_eq.trans hyA.symm)))
  refine ⟨R, ρ, (chartCells t).incl, c, zd, ed, ρ₀, eC, ξ, hc, hcz.symm, rfl, rfl, h₁, h₂, h₃, h₄,
    hρ, bR, hce.symm, ?_⟩
  have hη' : η = (ed.map (Prestack.dgPoints.point (Prestack.fibreProduct f g))).map
      (Prestack.Hom.points (Prestack.fibreProduct.snd f g)) := Edge.ext hη.symm
  exact hη' ▸ htr

end DerivedGeometry.SupportConditions
