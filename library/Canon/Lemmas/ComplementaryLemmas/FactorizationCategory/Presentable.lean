import Canon.InfinityCat.PrLModules
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.ExternalProduct
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# The infinity-categories of a lax factorization category are presentable

## Main results

* `ComplementaryLemmas.LaxFactorizationCategory.isPresentable_obj`: every `C_S` is presentable.
* `ComplementaryLemmas.LaxFactorizationCategory.exists_isEquivalence_vect`: in the constant family at `V`
  it is `V`.
-/

universe w u

open CategoryTheory SSet Simplicial InfinityCat Opposite

noncomputable section

namespace ComplementaryLemmas.LaxFactorizationCategory

variable {P : Type u} {V : PresentableBase.{w, u}}

/-- The product of a family with one member is this member. -/
theorem exists_isEquivalence_piSSet (X : PresentableFamily.{w, u}) (hX : X.1 = 1) :
    ∃ (C : PresentableObj.{w, u}) (F : C.carrier ⟶ piSSet fun i => (X.2 i).carrier),
      IsEquivalence F := by
  obtain ⟨_, C⟩ := X
  obtain rfl := hX
  let f : (C 0).carrier ⟶ piSSet (fun i : Fin 1 => (C i).carrier) :=
    piSSetLift fun i => eqToHom (congrArg (fun i => (C i).carrier) (Subsingleton.elim 0 i))
  have : IsIso f := ⟨piSSetProj (0 : Fin 1), rfl, piSSet_hom_ext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rfl⟩
  exact ⟨C 0, f, isEquivalence_of_isIso f⟩

/-- The infinity-category of a set is the value of the diagram at the family of this set. -/
theorem exists_isEquivalence_value (C : LaxFactorizationCategory P V) (S : Finset P) :
    ∃ F : (CatInfty.obj (C.diagram.app (op ⦋0⦌) ⟨(PointFamily.single S).pt⟩)).obj ⟶ (C.obj S).obj,
      IsEquivalence F :=
  let ⟨β, hβ, _⟩ := exists_fibre_equivalence C.diagram
  ⟨β _, hβ _⟩

/-- The infinity-category of a set is presentable. -/
theorem isPresentable_obj (C : LaxFactorizationCategory P V) (S : Finset P)
    [(C.obj S).obj.Quasicategory] : InfinityCat.IsPresentable.{w} (C.obj S).obj := by
  obtain ⟨F, hF⟩ := C.exists_isEquivalence_value S
  let x : (SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P))) _⦋0⦌ :=
    ⟨(PointFamily.single S).pt⟩
  let X : PresentableFamily.subcategory.{w, u}.Obj := EnrichedFunctor.obj (C.toPresentable.app _ x)
    ⟨⟨0⟩⟩
  have hX : X.1 = 1 :=
    congrArg (fun φ : _ ⟶ NFin.{u + 1} => (nerveEquiv (φ.app (op ⦋0⦌) x)).card) C.toPresentable_proj
  obtain ⟨Y, G, hG⟩ := exists_isEquivalence_piSSet X hX
  exact (hG.comp hF).isPresentable_iff.1 Y.isPresentable

/-- In the constant family at `V` the infinity-category of every set is `V`. -/
theorem exists_isEquivalence_vect (P : Type u) (V : PresentableBase.{w, u}) (S : Finset P) :
    ∃ F : PrLTensor.moduleCategory V (regularModule PrLTensor.proj V) ⟶ ((vect P V).obj S).obj,
      IsEquivalence F := by
  obtain ⟨F, hF⟩ := exists_isEquivalence_value (vect P V) S
  have e : PrLTensor.moduleCategory V (regularModule PrLTensor.proj V) =
      (CatInfty.obj ((vect P V).diagram.app (op ⦋0⦌) ⟨(PointFamily.single S).pt⟩)).obj := by
    have h : (PointFamily.toNFin P).app (op ⦋0⦌) (PointFamily.single S).pt = NFin.pt.{u} 1 :=
      ComposableArrows.ext₀ rfl
    exact congrArg (fun k => (CatInfty.obj ((PrLTensor.algebraDiagram V).app (op ⦋0⦌) ⟨k⟩)).obj)
      h.symm
  exact e ▸ ⟨F, hF⟩

end ComplementaryLemmas.LaxFactorizationCategory

end
