import Canon.Lemmas.ComplementaryLemmas.CommutativeModules.CoCartesianValues
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.OfPresentable

/-!
# Factorization categories whose products are tensor products

Let presentable infinity-categories `C_S` be given, as a map from the nerve of the finite families of
finite sets, which carries every morphism that joins disjoint sets without adding points to a
coCartesian edge: the infinity-category of a disjoint union is the tensor product.  Then that of the
empty set is the unit of the tensor product, and the products are tensor products over it.

## Main results

* `ComplementaryLemmas.isCoCartesianEdge_ofPresentable`
-/

universe w u

open CategoryTheory InfinityCat SSet Simplicial Opposite

namespace ComplementaryLemmas

open PointFamily

variable {P : Type u}

/-- Every arrow of an edge that adds no points adds no points. -/
theorem PointFamily.IsUnionEdge.map {e : (nerve (PointFamily P)) _⦋1⦌} (he : IsUnionEdge e)
    (θ : ⦋1⦌ ⟶ ⦋1⦌) : IsUnionEdge ((nerve (PointFamily P)).map θ.op e) := by
  have key : ∀ (x : ComposableArrows (PointFamily P) 1), Hom.IsUnion x.hom →
      ∀ {i j : Fin 2} (f : i ⟶ j), Hom.IsUnion (x.map f) := by
    intro x hx i j f
    match i, j with
    | 0, 0 =>
      rw [Subsingleton.elim f (𝟙 _), x.map_id]
      exact isUnion_id _
    | 0, 1 => exact hx
    | 1, 0 => exact absurd (leOfHom f) (by decide)
    | 1, 1 =>
      rw [Subsingleton.elim f (𝟙 _), x.map_id]
      exact isUnion_id _
  exact key e he _

/-- **Products that are tensor products**: if all edges that add no points go to coCartesian edges,
they do so over the infinity-category of the empty set. -/
theorem isCoCartesianEdge_ofPresentable (G : SSet.uliftFunctor.{u + 1, u}.obj
      (nerve (PointFamily P)) ⟶ PrLTensor.{w, u}) (hG : G ≫ PrLTensor.proj = toNFinSucc P)
    (hu : ∀ e : (nerve (PointFamily P)) _⦋1⦌, IsUnionEdge e →
      IsCoCartesianEdge PrLTensor.proj (G.app _ ⟨e⟩))
    (e : (nerve (PointFamily P)) _⦋1⦌) (he : IsUnionEdge e) :
    IsCoCartesianEdge (commutativeModulesOver.proj PrLTensor.proj
        (baseOfPresentable G hG fun e he _ => hu e he))
      ((ofPresentable G hG fun e he _ => hu e he).toMap.app _ ⟨e⟩) := by
  have := PrLTensor.innerFibration_proj.{w, u}
  refine IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj _ _)
    (ModuleEdges.isCoCartesianEdge_proj _ fun θ s h => ?_)
  let x : (SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P))) _⦋1⦌ :=
    ⟨(nerve (PointFamily P)).map θ.op e⟩
  have hx := congrArg Subtype.val
    (NatTrans.naturality_apply (ofPresentable G hG fun e he _ => hu e he).toMap θ.op ⟨e⟩)
  have h' : (toNFinSucc P).app _ x = semiInertArrows.source.app _ s :=
    (congrArg (fun φ => φ.app _ x) (ofPresentable G hG fun e he _ => hu e he).toMap_proj).symm.trans
      ((congrArg ((commutativeModules.toFinPointed PrLTensor.proj).app _) hx).trans h)
  have hv := (commutativeModules.value_congr hx.symm rfl h).trans
    (commutativeModules.value_ofValues (k := toNFinSucc P)
      (isOperadMap_ofNFinSucc G hG fun e he _ => hu e he) (pushPairs P ≫ G)
      (congrArg (pushPairs P ≫ ·) hG)
      (fun Δ p hp => congrArg (G.app Δ) (pushPairs_app_of_mem_null p hp))
      (isCoCartesianEdge_pushPairs G fun e he _ => hu e he) x s h' _)
  exact (congrArg (IsCoCartesianEdge _) hv).mpr
    (hu _ (isUnionEdge_pushPairs ⟨(x, s), h'⟩ (he.map θ)))

end ComplementaryLemmas
