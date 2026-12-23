import Canon.Lemmas.DerivedGeometry.CotangentSpace.FamiliesLoops
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveProducts

/-!
# Families of morphisms out of a direct sum

The morphisms out of a direct sum of complexes are the families of morphisms out of its summands,
so their relative nerve is a product.

## Main results

* `LanglandsSpectral.chainFamilies.existsUnique_of_product`: degreewise products.
* `MainEquivalence.nonempty_isLimit_familiesDiagram`: the relative nerves.
-/

universe u v

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat EnrichedDGCategory LanglandsSpectral
open FurtherNotions (familiesDiagram)
open InfinityCat.Monadicity (nonempty_isLimit_nerveOver)
open InfinityCat.RelativeLocalization (nerveDownIso)

noncomputable section

namespace LanglandsSpectral.chainFamilies

variable {I : Type v} {A : ChainComplex (ModuleCat.{u} ℤ) ℤ}
  {B : I → ChainComplex (ModuleCat.{u} ℤ) ℤ}

/-- **Degreewise products give products of families.** -/
theorem existsUnique_of_product (a : ∀ i, A ⟶ B i)
    (h : ∀ (m : ℤ) (y : ∀ i, (B i).X m), ∃! z, ∀ i, ((a i).f m).hom z = y i)
    {n : SimplexCategory} (y : ∀ i, familySubgroup (B i) n) :
    ∃! z : familySubgroup A n, ∀ i, mapFamily (a i) n z = y i := by
  choose z hz hu using fun (m : ℕ) k => h (m : ℤ) fun i => (y i).1 m k
  have key : ∀ (m : ℤ) (p q : A.X m), (∀ i, ((a i).f m).hom p = ((a i).f m).hom q) → p = q :=
    fun m p q hpq => by
      obtain ⟨r, -, hr⟩ := h m fun i => ((a i).f m).hom q
      exact (hr p hpq).trans (hr q fun i => rfl).symm
  have comm : ∀ (i : I) (l j : ℤ) (p : A.X l),
      ((a i).f j).hom ((A.d l j).hom p) = ((B i).d l j).hom (((a i).f l).hom p) := fun i l j p =>
    (ConcreteCategory.congr_hom ((a i).comm l j) p).symm
  refine ⟨⟨z, fun m k hk => key _ _ _ fun i => ?_, fun k => key _ _ _ fun i => ?_,
    fun m k => key _ _ _ fun i => ?_⟩, fun i => ?_, fun w hw => ?_⟩
  · rw [hz m k, (y i).2.1 m k hk, map_zero]
  · rw [comm, hz 0 k, (y i).2.2.1, map_zero]
  · rw [comm, hz (m + 1) k, (y i).2.2.2, facesSum, facesSum, map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_zsmul, hz m _]
  · exact Subtype.ext (funext fun m => funext fun k => hz m k i)
  · exact Subtype.ext (funext fun m => funext fun k => hu m k _ fun i =>
      congrFun (congrFun (congrArg Subtype.val (hw i)) m) k)

end LanglandsSpectral.chainFamilies

namespace MainEquivalence

open CochainComplex.HomComplex

variable {I : Type v} {R : Type u} [CommRing R] {L : I → ChainComplex (ModuleCat.{u} R) ℤ}
  {S : ChainComplex (ModuleCat.{u} R) ℤ} (j : ∀ i, L i ⟶ S)
  (h : ∀ n (T : ModuleCat.{u} R) (y : ∀ i, (L i).X n ⟶ T),
    ∃! z : S.X n ⟶ T, ∀ i, (j i).f n ≫ z = y i)

include h in
/-- Morphisms out of a direct sum are families of morphisms out of its summands. -/
theorem existsUnique_preCycle_family (E : ChainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    (y : ∀ i, (hom (k := ℤ) (L i) E).X m) :
    ∃! z, ∀ i, ((preCycle ((chainMapCycles (ModuleCat.{u} R)).map (j i)) E).f m).hom z = y i := by
  choose z hz hu using fun a b hab => h (-a) _ fun i => (asCochain (y i)).v a b hab
  refine ⟨Cochain.mk z, fun i => Cochain.ext _ _ fun a b hab => ?_, fun z' hz' =>
    Cochain.ext _ _ fun a b hab => ?_⟩
  · exact (preCycle_chainMapCycles_v (j i) E m _ a b hab).trans (hz a b hab i)
  · refine hu a b hab _ fun i => ?_
    exact (preCycle_chainMapCycles_v (j i) E m _ a b hab).symm.trans
      (Cochain.congr_v (hz' i) a b hab)

variable {A : Type (u + 1)} [Category.{u} A]
  (G : A ⥤ ZeroCycles ℤ (ChainComplex (ModuleCat.{u} R) ℤ))

include h in
/-- **The families of morphisms out of a direct sum are a product.** -/
theorem nonempty_isLimit_familiesDiagram :
    Nonempty (IsLimit (Fan.mk (diagramNerve (familiesDiagram S G)) fun i =>
      diagramNerveMap (familiesDiagramMap G ((chainMapCycles (ModuleCat.{u} R)).map (j i))))) := by
  refine nonempty_isLimit_nerveOver (fun i => familiesDiagramMap G
    ((chainMapCycles (ModuleCat.{u} R)).map (j i))) (fun X n => ?_) (nerveDownIso A)
  have key := fun y => chainFamilies.existsUnique_of_product (fun i => preCycle
    ((chainMapCycles (ModuleCat.{u} R)).map (j i)) (G.obj (ULiftHom.down.obj X)).as)
      (existsUnique_preCycle_family j h _) (n := n.unop) y
  refine ⟨fun x x' hx => ULift.ext _ _ ?_, fun y => ?_⟩
  · obtain ⟨z, -, hz⟩ := key fun i => mapFamily (preCycle _ _) n.unop x'.down
    exact (hz x.down fun i => congrArg ULift.down (congrFun hx i)).trans
      (hz x'.down fun i => rfl).symm
  · obtain ⟨z, hz, -⟩ := key fun i => (y i).down
    exact ⟨ULift.up z, funext fun i => ULift.ext _ _ (hz i)⟩

end MainEquivalence

end
