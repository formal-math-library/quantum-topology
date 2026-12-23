import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaCalculus
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaMapPoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.ObjectSources
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.Ground

/-!
# The ground of a Segal diagram over Segal's category

The families of the ground calculus of a Segal diagram over the families of its calculus form a
ground with lifts of paths, functorially in maps of diagrams.

## Main definitions and results

* `HigherCat.GammaFibred.gammaGround`, `gammaGroundMap`
* `HigherCat.GammaFibred.gammaGroundMap_comp`, `gammaGroundMap_id`
* `HigherCat.PointedMorita.Ground.Duals.exists_of_sources`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace GammaFibred

open PointedMorita

variable {A B C : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hA : IsSegalDiagram A) (hB : IsSegalDiagram B) (hC : IsSegalDiagram C)

/-- Families of ground chains over families of chains. -/
noncomputable def gammaGround : Ground.{u} where
  base := (groundCalculus hA).squareCalculus
  cells := (weakCalculus hA).squareCalculus
  U := (groundHom hA).families
  paths := (groundCalculus hA).pathClass
  cellPaths := (weakCalculus hA).pathClass
  isPath_U {_ f} hf := (groundHom hA).isPath_familyHom (f := f) hf

/-- Paths of the ground have lifts. -/
theorem hasLifts_gammaGround : (gammaGround hA).paths.HasLifts :=
  WeakCalculus.hasLifts_pathClass (hasLifts_groundCalculus hA)

/-- The two maps of calculi of a map of diagrams commute on families. -/
theorem families_groundHom_comp (φ : A ⟶ B) :
    (groundHom hA).families.comp (weakCalculusMap hA hB φ).families =
      (groundCalculusMap hA hB φ).families.comp (groundHom hB).families := by
  rw [← WeakCalculus.Hom.families_comp, ← WeakCalculus.Hom.families_comp]
  have e := groundHom_comp_weakCalculusMap hA hB φ
  revert e
  generalize (groundHom hA).comp (weakCalculusMap hA hB φ) = F
  generalize (groundCalculusMap hA hB φ).comp (groundHom hB) = F'
  obtain ⟨F, _⟩ := F
  obtain ⟨F', _⟩ := F'
  rintro rfl
  rfl

/-- The map of grounds of a map of diagrams. -/
noncomputable def gammaGroundMap (φ : A ⟶ B) : (gammaGround hA).Hom (gammaGround hB) where
  base := (groundCalculusMap hA hB φ).families
  cells := (weakCalculusMap hA hB φ).families
  ob_U x := (congrArg (fun F : SquareData.Hom _ _ => F.ob x)
    (families_groundHom_comp hA hB φ)).symm
  mor_U f := (congrArg (fun F : SquareData.Hom _ _ => F.mor f)
    (families_groundHom_comp hA hB φ)).symm
  isPath_base {_ f} hf := (groundCalculusMap hA hB φ).isPath_familyHom (f := f) hf
  isPath_cells {_ f} hf := (weakCalculusMap hA hB φ).isPath_familyHom (f := f) hf

/-- Maps of ground calculi compose. -/
theorem gammaGroundMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    (gammaGroundMap hA hC (φ ≫ ψ)).base =
      (gammaGroundMap hA hB φ).base.comp (gammaGroundMap hB hC ψ).base := by
  refine Eq.trans ?_ (WeakCalculus.Hom.families_comp (groundCalculusMap hA hB φ)
    (groundCalculusMap hB hC ψ))
  refine congrArg WeakCalculus.Hom.families ?_
  have e : (groundCalculusMap hA hC (φ ≫ ψ)).toHom =
      ((groundCalculusMap hA hB φ).comp (groundCalculusMap hB hC ψ)).toHom :=
    chainsMap_comp _ _ _ (groundDiagramMap φ) (groundDiagramMap ψ)
  revert e
  generalize groundCalculusMap hA hC (φ ≫ ψ) = F
  generalize (groundCalculusMap hA hB φ).comp (groundCalculusMap hB hC ψ) = F'
  obtain ⟨F, _⟩ := F
  obtain ⟨F', _⟩ := F'
  rintro rfl
  rfl

/-- The map of chains of an identity is the identity. -/
theorem chainsMap_id_apply {n : ℕ} :
    (∀ x : (chains hA).Ob n, (chainsMap hA hA (𝟙 A)).ob x = x) ∧
      ∀ f : (chains hA).Mor n, (chainsMap hA hA (𝟙 A)).mor f = f := by
  have e : hoFunctorMap hA hA (𝟙 A) = 𝟙 _ :=
    NatTrans.ext (funext fun _ => Cat.Hom.ext HoPoint.map_id)
  rw [chainsMap, e]
  exact ⟨fun x => Fam.ext' rfl fun _ => rfl, fun f => squareDataHom_id_mor _ f⟩

/-- The map of an identity fixes chains. -/
theorem gammaGroundMap_id {n : ℕ} :
    (∀ x : (gammaGround hA).base.Ob n, (gammaGroundMap hA hA (𝟙 A)).base.ob x = x) ∧
      ∀ f : (gammaGround hA).base.Mor n, (gammaGroundMap hA hA (𝟙 A)).base.mor f = f := by
  have e : ∀ {m : ℕ}, (∀ x, (groundCalculusMap hA hA (𝟙 A)).ob (n := m) x = x) ∧
      ∀ f, (groundCalculusMap hA hA (𝟙 A)).mor (n := m) f = f :=
    chainsMap_id_apply (isSegalDiagram_ground hA)
  have hx : ∀ x : WeakCalculus.Family (groundCalculus hA) n,
      (groundCalculusMap hA hA (𝟙 A)).family x = x := fun x =>
    WeakCalculus.Family.ext (funext₂ fun _ _ => e.1 _)
      (funext fun _ => funext fun _ => funext fun _ => funext fun _ => e.2 _)
  refine ⟨fun x => hx x, fun (f : WeakCalculus.FamilyHom (groundCalculus hA) n) => ?_⟩
  exact WeakCalculus.FamilyHom.ext (hx f.dom) (hx f.cod) (funext₂ fun _ _ => e.2 _)

end GammaFibred

namespace PointedMorita.Ground

/-- Sources of the data of an object give its duals over a ground. -/
theorem Duals.exists_of_sources {G : Ground.{u}} {B : G.base.Ob 0}
    (L : ObjectSources G.U G.paths B) :
    ∃ D : G.Duals B, D.σB = L.σB ∧ D.duals.e = L.e := by
  obtain ⟨D, e₁, c₁, hσ, he, he₁, hc₁, e₁₀, -, -, c₁₁, hK⟩ :=
    L.exists_objectDuals (P := G.cellPaths) fun h => G.isPath_U h
  exact ⟨⟨D, L.σB, e₁, c₁, hσ.symm, he₁.symm, hc₁.symm, e₁₀, c₁₁, hK⟩, rfl, he⟩

end PointedMorita.Ground

end HigherCat
