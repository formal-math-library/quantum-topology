/-
The values of symmetric monoidal functors to the locally presentable linear categories on
coCartesian edges.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.Components
import Canon.Bridge.Proofs.FactorizationHomology.Products.CoCartesian
import Canon.FactorizationHomology.SurfaceDisks

/-!
# Symmetric monoidal functors and universal functors of several variables

A symmetric monoidal functor with values in `PrOp k` sends coCartesian edges to morphisms with
universal coordinates.  So a disk algebra sends the planes that cover a disjoint union of planes
to a universal functor of several variables, from the values on the planes to the value on the
union.

## Main results

* `FactorizationHomology.Bridge.isUniversalHom_of_isSymMonFunctor`: the images of coCartesian
  edges.
* `FactorizationHomology.Bridge.IsUniversalHom.isUniversal_multi`: a morphism to a one-member
  family with universal coordinates.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite PrTensor PrTensor.PrOp.Fam
  InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

/-- A symmetric monoidal functor with values in `PrOp k` sends coCartesian edges to morphisms
with universal coordinates. -/
theorem isUniversalHom_of_isSymMonFunctor {k : Type w} [CommRing k] {C : SSet.{w + 2}}
    {p : C ⟶ NFin.{w + 2}} {F : C ⟶ PrOp.{w} k} (hF : IsSymMonFunctor p (PrOp.proj k) F)
    {e : C _⦋1⦌} (he : IsCoCartesianEdge p e) {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y)
    (h : F.app _ e = PrOp.edge f) : IsUniversalHom f :=
  isUniversalHom_of_isCoCartesianEdge f (h ▸ hF.2 e he)

/-- A morphism to a one-member family that uses every variable and has universal coordinates is
a universal functor of all the variables. -/
theorem IsUniversalHom.isUniversal_multi {k : Type w} [CommRing k] {X : PrOp.Fam.{w} k}
    {P : Pr.{w, w, w+1} k} {f : X ⟶ PrOp.Fam.single P} (hf : IsUniversalHom f)
    (hi : ∀ i, Hom.index f i = some 0) :
    IsUniversal (piTests fun i => idTests (X.2 i)) (idTests P) (Hom.multi f) := by
  obtain ⟨T, hT, hTeq⟩ := hf 0
  let e : {i : Fin X.1 // Hom.index f i = some 0} ≃ Fin X.1 := Equiv.subtypeUnivEquiv hi
  have h₁ : IsUniversal (piTests fun i => idTests (X.2 i))
      (piTests fun p : {i : Fin X.1 // Hom.index f i = some 0} => idTests (X.2 (e p)))
      (Pi.equivalenceOfEquiv (fun i => (X.2 i).carrier) e).symm.functor :=
    IsUniversal.of_equivalence _ fun D G => isTested_comap_iff e fun i => idTests (X.2 i)
  exact (h₁.comp hT).of_iso (eqToIso hTeq.symm)

end FactorizationHomology.Bridge
