import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Constructions
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HoPullbackLift

/-!
# Finite products of levels have countable support

The product of countably many levels of a diagram of simplicial sets, formed degreewise, is
canonically the product in simplicial sets, and as a construction in the diagram it has countable
support.

## Main definitions

* `CobordismLurie.AnyUniverse.piSpace K`: the degreewise product.
* `CobordismLurie.AnyUniverse.piLevels d`: the product of the levels at a family of indices.

## Main results

* `CobordismLurie.AnyUniverse.isCountablySupportedSpace_piLevels`
* `CobordismLurie.AnyUniverse.piSpaceIso`: the degreewise product is the product.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

/-- The product of a family of simplicial sets, formed in each degree. -/
def piSpace {ι : Type} (K : ι → SSet.{u}) : SSet.{u} where
  obj m := ∀ i, (K i).obj m
  map φ := ↾fun x i ↦ (K i).map φ (x i)
  map_id m := by
    ext x i
    exact Functor.map_id_apply (K i) m (x i)
  map_comp φ ψ := by
    ext x i
    exact Functor.map_comp_apply (K i) φ ψ (x i)

/-- A projection from the degreewise product. -/
def piSpace.proj {ι : Type} (K : ι → SSet.{u}) (i : ι) : piSpace K ⟶ K i where
  app _ := ↾fun x ↦ x i
  naturality _ _ _ := rfl

/-- The degreewise product is the product. -/
def piSpaceIso {ι : Type} (K : ι → SSet.{u}) : piSpace K ≅ ∏ᶜ K where
  hom := Pi.lift (piSpace.proj K)
  inv :=
    { app := fun m ↦ ↾fun x i ↦ (Pi.π K i).app m x
      naturality := fun _ _ φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        funext fun i ↦ NatTrans.naturality_apply (Pi.π K i) φ x }
  hom_inv_id := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ funext fun i ↦
    congrArg (fun g : piSpace K ⟶ K i ↦ g.app m x) (Pi.lift_π (piSpace.proj K) i)
  inv_hom_id := Pi.hom_ext _ _ fun i ↦ by
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    rfl

variable {D : Type} [SmallCategory D] {ι : Type}

/-- The product of the levels at a family of indices. -/
abbrev piLevels (d : ι → D) : (D ⥤ SSet.{u}) ⥤ SSet.{u} where
  obj X := piSpace fun i ↦ X.obj (d i)
  map f :=
    { app := fun m ↦ ↾fun x i ↦ (f.app (d i)).app m (x i)
      naturality := fun _ _ φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        funext fun i ↦ NatTrans.naturality_apply (f.app (d i)) φ (x i) }

/-- **A product of countably many levels has countable support.** -/
theorem isCountablySupportedSpace_piLevels [CountableCategory D] [Countable ι] (d : ι → D) :
    IsCountablySupportedSpace (piLevels.{u} d) := fun m ↦
  { exists_preimage := fun X a ↦ by
      choose W f b hW hb using fun i ↦
        (isCountablySupportedSpace_evaluation.{u} (d i) m).exists_preimage X (a i)
      obtain ⟨S, g, hS, hg⟩ := exists_common_cover hW f
      refine ⟨S.diagram, S.incl, fun i ↦ ((g i).app (d i)).app m (b i), hS, funext fun i ↦ ?_⟩
      rw [← hb i, ← hg i]
      rfl
    exists_map_eq := fun {W X} f hW a b h ↦ by
      obtain ⟨W', g, f', hW', hg, he⟩ := IsCountablySupported.exists_map_eq_forall
        (fun i ↦ isCountablySupportedSpace_evaluation.{u} (d i) m) f hW a b fun i ↦ congrFun h i
      exact ⟨W', g, f', hW', hg, funext he⟩ }

/-- A product of levels which are Kan complexes is a Kan complex. -/
theorem kanComplex_piLevels (d : ι → D) (X : D ⥤ SSet.{u})
    (h : ∀ i, SSet.KanComplex (X.obj (d i))) : SSet.KanComplex ((piLevels d).obj X) := by
  have := kanComplex_pi fun i ↦ X.obj (d i)
  exact kanComplex_of_isIso (piSpaceIso fun i ↦ X.obj (d i)).hom

end CobordismLurie.AnyUniverse
