/-
The coherent nerve of finitary manifolds as their underlying ∞-category.
-/
import Canon.HomologyTheories.Proofs.Descent.OpensDiagram
import Canon.HomologyTheories.Proofs.Descent.SlimCocone
import Canon.HomologyTheories.Proofs.Model.IsoUnderlying
import Canon.HomologyTheories.Proofs.Sifted.ManifoldSlices

/-!
# The coherent nerve of finitary manifolds as their underlying ∞-category

Through the operadic nerve, the coherent nerve of the topological category of finitary manifolds
is the underlying ∞-category of `MfldOp n`.  A chain of embeddings goes to its simplex of
one-member families, and the disks of the one correspond to the disks of the other.

## Main definitions

* `HomologyTheories.toObjsFunctor n`
* `HomologyTheories.simpToUnderlying n`, an isomorphism

## Main results

* `HomologyTheories.simpToUnderlying_ofNerve`, `HomologyTheories.simpToUnderlying_opens`
* `HomologyTheories.simpToUnderlying_mem_disksPart_iff`
* `HomologyTheories.preimage_disksPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat FactorizationHomology
open FactorizationHomology.IsFactorizationHomology (mfldVertex)

universe u

noncomputable section

namespace HomologyTheories

/-- The identity on objects from finitary manifolds to the simplicial category: `MfldCat.ofMfld`
with the simplicially enriched type of objects as target. -/
def toObjsFunctor (n : ℕ) : Mfld.{u} n ⥤ MfldCat.Objs.{u} n :=
  MfldCat.ofMfld n

/-- The coherent nerve of finitary manifolds into the underlying ∞-category of `MfldOp n`. -/
def simpToUnderlying (n : ℕ) :
    SimplicialNerve (MfldCat.Objs.{u} n) ⟶ (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) :=
  InfinityCat.OperadicNerve.toUnderlying (MfldCat.forget n)
      (fun f ↦ MfldCat.injective_forget_map f) ≫
    (underlyingIso n).inv

/-- The map to the underlying ∞-category is an isomorphism. -/
instance isIso_simpToUnderlying (n : ℕ) : IsIso (simpToUnderlying.{u} n) :=
  IsIso.comp_isIso' inferInstance (Iso.isIso_inv (underlyingIso n))

/-- Inside `MfldOp n` the map is that of one-member families followed by the isomorphism with
the operadic nerve. -/
theorem simpToUnderlying_ι (n : ℕ) :
    simpToUnderlying.{u} n ≫ (underlying (MfldOp.proj n)).ι =
      InfinityCat.OperadicNerve.singleMap (MfldCat.forget n)
        (fun f ↦ MfldCat.injective_forget_map f) ≫ (operadicIso n).inv := by
  rw [simpToUnderlying, Category.assoc, underlyingIso, underlyingMap_ι]
  rfl

/-- A chain of embeddings goes to its simplex of one-member families. -/
theorem simpToUnderlying_ofNerve {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (c : (nerve (Mfld.{u} n)).obj m) :
    ((simpToUnderlying n).app m
        ((CoherentNerve.ofNerve (MfldCat.Objs.{u} n)).app m (c ⋙ toObjsFunctor n))).1 =
      (MfldOp.ofNerve n).app m c := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (simpToUnderlying_ι n) m) _).trans ?_
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched
    (InfinityCat.OperadicNerve.single (hC := MfldCat.continuous_comp) (MfldCat.forget.{u} n)
      (fun f ↦ MfldCat.injective_forget_map f))) m) (c ⋙ toObjsFunctor n)
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_operadicIso_hom n) m)
    (c ⋙ MfldOp.Fam.single n)
  have hfun : toObjsFunctor.{u} n ⋙ CoherentNerve.underlying
      (InfinityCat.OperadicNerve.single (hC := MfldCat.continuous_comp) (MfldCat.forget.{u} n)
        (fun f ↦ MfldCat.injective_forget_map f)) = MfldOp.Fam.single n ⋙ toFam n := by
    refine Eq.trans ?_ (single_comp_toFam n).symm
    refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq ?_
    rw [Functor.comp_map, Functor.comp_map, CoherentNerve.underlying_map,
      InfinityCat.OperadicNerve.Objects.homEquiv'_eq]
    refine (InfinityCat.OperadicNerve.Fam.homEquiv'_symm_eq _).trans ?_
    exact Subtype.ext (funext fun i ↦ by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl)
  refine (congrArg ((operadicIso n).inv.app m) (e₁.trans (Eq.trans ?_ e₂.symm))).trans ?_
  · exact congrArg ((CoherentNerve.ofNerve (FamCat.{u} n)).app m)
      (congrArg (fun G : Mfld.{u} n ⥤ FamCat.{u} n ↦
        (show ComposableArrows (Mfld.{u} n) m.unop.len from c) ⋙ G) hfun)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (operadicIso n).hom_inv_id m) _

/-- The vertex of a manifold goes to the vertex of this manifold. -/
theorem simpToUnderlying_vertex {n : ℕ} (M : Mfld.{u} n) :
    (simpToUnderlying n).app (op ⦋0⦌) (MfldCat.nerveVertex M) = mfldVertex n M :=
  Subtype.ext <| Eq.trans (congrArg (fun c ↦ ((simpToUnderlying n).app (op ⦋0⦌)
    ((CoherentNerve.ofNerve (MfldCat.Objs.{u} n)).app _ c)).1) (ComposableArrows.ext₀ rfl))
      (simpToUnderlying_ofNerve (n := n) (m := op ⦋0⦌) (nerveEquiv.symm M))

/-- The finitary open subsets of a manifold followed by it, in the simplicial category. -/
abbrev opensCat {n : ℕ} (M : Mfld.{u} n) : OpensOver M ⥤ MfldCat.Objs.{u} n :=
  opensFunctor M ⋙ toObjsFunctor n

/-- A chain of finitary open subsets goes to its simplex in the diagram of open subsets. -/
theorem simpToUnderlying_opens {n : ℕ} (M : Mfld.{u} n) {m : SimplexCategoryᵒᵖ}
    (c : (nerve (OpensOver M)).obj m) :
    (simpToUnderlying n).app m
        ((CoherentNerve.ofNerve (MfldCat.Objs.{u} n)).app m (c ⋙ opensCat M)) =
      (opensMap M).app m c :=
  Subtype.ext (simpToUnderlying_ofNerve (c ⋙ opensFunctor M))

/-- The map keeps the manifold at a vertex. -/
theorem family_simpToUnderlying {n : ℕ} (z : (SimplicialNerve (MfldCat.Objs.{u} n)) _⦋0⦌) :
    MfldOp.family ((simpToUnderlying n).app _ z).1 =
      MfldOp.Fam.singleObj (MfldCat.manifoldAt z : Mfld.{u} n) := by
  refine (congrArg MfldOp.family (ConcreteCategory.congr_hom
    (NatTrans.congr_app (simpToUnderlying_ι n) _) z)).trans ?_
  exact family_operadicIso_inv_app _

/-- A simplex of manifolds consists of disks exactly if its image in the underlying ∞-category
does. -/
theorem simpToUnderlying_mem_disksPart_iff {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (σ : (SimplicialNerve (MfldCat.Objs.{u} n)).obj m) :
    (simpToUnderlying n).app m σ ∈ (disksPart n).obj m ↔
      σ ∈ ((SimplicialNerve (MfldCat.Objs.{u} n)).fullSubcomplex_o
        MfldCat.IsNerveDiskVertex).obj m := by
  have key : ∀ v : ⦋0⦌ ⟶ m.unop,
      ((MfldOp.{u} n).map v.op ((simpToUnderlying n).app m σ).1 ∈
        {S : (MfldOp.{u} n) _⦋0⦌ | ∀ i, ∃ k : ℕ,
          Nonempty (((MfldOp.family S).2 i) ≃ₜ Fin k × EuclideanSpace ℝ (Fin n))}) ↔
        MfldCat.IsNerveDiskVertex ((SimplicialNerve (MfldCat.Objs.{u} n)).map v.op σ) :=
      fun v ↦ by
    rw [show (MfldOp.{u} n).map v.op ((simpToUnderlying n).app m σ).1 =
      ((simpToUnderlying n).app _ ((SimplicialNerve (MfldCat.Objs.{u} n)).map v.op σ)).1 from
        (congrArg Subtype.val (NatTrans.naturality_apply (simpToUnderlying n) v.op σ).symm :)]
    show (∀ i, _) ↔ _
    rw [family_simpToUnderlying]
    exact ⟨fun h ↦ h (0 : Fin 1), fun h _ ↦ h⟩
  exact ⟨fun h i ↦ (key (SimplexCategory.const _ _ i)).1 (h _),
    fun h v ↦ SimplexCategory.eq_const_of_zero v ▸ (key _).2 (h (v.toOrderHom 0))⟩

/-- The disks correspond to the disks in the coherent nerve. -/
theorem preimage_disksPart (n : ℕ) :
    (disksPart.{u} n).preimage (simpToUnderlying n) =
      (SimplicialNerve (MfldCat.Objs.{u} n)).fullSubcomplex_o MfldCat.IsNerveDiskVertex :=
  Subfunctor.ext (funext fun _ ↦ Set.ext simpToUnderlying_mem_disksPart_iff)

end HomologyTheories

end
