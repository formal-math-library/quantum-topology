/-
Automorphisms of the central functor of a central algebra given on the second factor.
-/
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.PrTensor.RegularAlgebra

/-!
# Automorphisms of central functors from the second factor

* `BraidedDualizability.functorAutOfRight C τ`: the automorphism `F_C (𝟙_a, τ_b)` of the
  central functor of `C` given by a natural automorphism `τ` of the identity functor of the
  second braided tensor category; it is monoidal if `τ` is
  (`BraidedDualizability.isMonoidal_functorAutOfRight`).
* `BraidedDualizability.isMonoidal_regular_centralAutRight`: an element of a commutative group
  gives such an automorphism of the regular central algebra of its representations.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- The natural automorphism `F_C (𝟙_a, τ_b)` of the central functor of an `A`–`B`-central
algebra given by a natural automorphism `τ` of the identity functor of `B`. -/
def functorAutOfRight (C : CentralAlg A B) (τ : 𝟭 B.bop.carrier ≅ 𝟭 B.bop.carrier) :
    C.functor ≅ C.functor :=
  NatIso.ofComponents (fun p => C.functor.mapIso (Iso.prod (Iso.refl p.1) (τ.app p.2)))
    (fun {p q} f => by
      simp only [Functor.mapIso_hom, ← Functor.map_comp]
      congr 1
      ext
      · simp
      · exact τ.hom.naturality f.2)

/-- The component at `(a, b)` of the automorphism given on the second factor is the image of
`(𝟙_a, τ_b)`. -/
theorem functorAutOfRight_hom_app (C : CentralAlg A B)
    (τ : 𝟭 B.bop.carrier ≅ 𝟭 B.bop.carrier) (p : A.carrier × B.bop.carrier) :
    (functorAutOfRight C τ).hom.app p = C.functor.map (Prod.mkHom (𝟙 p.1) (τ.hom.app p.2)) :=
  rfl

/-- The automorphism of the central functor given by a monoidal automorphism of the identity
functor of the second category is monoidal. -/
theorem isMonoidal_functorAutOfRight (C : CentralAlg A B)
    (τ : 𝟭 B.bop.carrier ≅ 𝟭 B.bop.carrier) [NatTrans.IsMonoidal τ.hom] :
    NatTrans.IsMonoidal (functorAutOfRight C τ).hom where
  unit := by
    have h : τ.hom.app (𝟙_ B.bop.carrier) = 𝟙 _ := by
      simpa using NatTrans.IsMonoidal.unit (τ := τ.hom)
    have h' : Prod.mkHom (𝟙 (𝟙_ (A.carrier × B.bop.carrier)).1)
        (τ.hom.app (𝟙_ (A.carrier × B.bop.carrier)).2) = 𝟙 _ :=
      Prod.ext rfl h
    rw [functorAutOfRight_hom_app, h', CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  tensor p q := by
    have h : τ.hom.app (p.2 ⊗ q.2) = τ.hom.app p.2 ⊗ₘ τ.hom.app q.2 := by
      simpa using NatTrans.IsMonoidal.tensor (τ := τ.hom) p.2 q.2
    have h' : Prod.mkHom (𝟙 (p ⊗ q).1) (τ.hom.app (p ⊗ q).2) =
        (Prod.mkHom (𝟙 p.1) (τ.hom.app p.2) ⊗ₘ Prod.mkHom (𝟙 q.1) (τ.hom.app q.2)) :=
      Prod.ext (by simp) h
    rw [functorAutOfRight_hom_app, functorAutOfRight_hom_app, functorAutOfRight_hom_app, h']
    exact (Functor.LaxMonoidal.μ_natural C.functor _ _).symm

/-- The automorphism of the regular central functor of representations by which an element of
a commutative group acts on the second factor is monoidal. -/
theorem isMonoidal_regular_centralAutRight (k : Type u) [Field k] {G : Type} [CommGroup G]
    (g : G) :
    NatTrans.IsMonoidal (functorAutOfRight (CentralAlg.regular (repBrTensCat k G))
      (actionCentralAut (ModuleCat.{u} k) g)).hom :=
  @isMonoidal_functorAutOfRight k _ (repBrTensCat k G) (repBrTensCat k G)
    (CentralAlg.regular _) (actionCentralAut (ModuleCat.{u} k) g)
    (isMonoidal_actionCentralAut g)

end BraidedDualizability
