import Canon.DerivedGeometry.Etale
import Canon.DerivedGeometry.UnderAlgebras
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.NerveFullSubcategory

/-!
# Étale algebras over an animated algebra

The infinity-category of étale algebras over an animated algebra `A`, the category of étale
algebras over `π₀ A`, and the map between them that `π₀` induces.

## Main definitions

* `DerivedGeometry.animatedAlgebras.etaleAlgebrasUnder A`.
* `DerivedGeometry.animatedAlgebras.piZeroEtale A`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.animatedAlgebras

/-- The property of being an étale algebra over a commutative ring.

See more: lurie-ha p.1374 -/
abbrev isEtaleAlgebra (R : Type u) [CommRing R] : ObjectProperty (CommAlgCat.{u} R) :=
  fun B => Algebra.Etale R B

/-- The category of étale algebras over a commutative ring.

See more: lurie-ha p.1374 -/
abbrev etaleAlgebraCat (R : Type u) [CommRing R] : Type (u + 1) :=
  (isEtaleAlgebra R).FullSubcategory

variable {k : Type u} [CommRing k] (A : (animatedAlgebras k) _⦋0⦌)

/-- The map `A ⟶ B` of animated algebras of an algebra `B` over `A`, as an edge. -/
def structureEdge (s : (algebrasUnder A) _⦋0⦌) : (animatedAlgebras k) _⦋1⦌ :=
  (homotopyEdge (underCylinder A) s).edge

/-- The infinity-category of étale algebras over an animated algebra `A`: the full subcategory of
the algebras over `A` spanned by the étale maps out of `A`.

Animated algebras over a commutative ring `k` stand here in place of the source's `E_n`-algebras
over an `E_{n+1}`-ring.

See more: lurie-ha p.1374 -/
abbrev etaleAlgebrasUnder : SSet.{u + 1} :=
  InfinityCat.fullSubcomplex (algebrasUnder A) {s | IsEtale (structureEdge A s)}

/-- A property of maps of rings holds for `π₀` of the map of an algebra over `A` as soon as it
holds for the map of rings `π₀` of that edge. -/
theorem underStructure_of_piZeroMap
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (s : (algebrasUnder A) _⦋0⦌) (h : P (piZeroMap (structureEdge A s))) :
    P (underStructure A s).hom.toRingHom := by
  have aux : ∀ (c : ComposableArrows (CommAlgCat.{u} k) 1) {X Y : CommAlgCat.{u} k} (f : X ⟶ Y),
      c = ComposableArrows.mk₁ f →
        P (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom → P f.hom.toRingHom := by
    rintro c X Y f rfl hc
    exact hc
  refine aux (piZeroChain (structureEdge A s)) (underStructure A s) ?_ h
  refine Eq.trans ?_ ((ComposableArrows.mk₁_hom _).symm.trans (nerve.mk₁_homEquiv_apply _).symm)
  rfl

theorem etale_underToAlgebra {R : CommAlgCat.{u} k} (X : Under R)
    (h : X.hom.hom.toRingHom.Etale) :
    Algebra.Etale R ((underToAlgebra R).obj X) := by
  let := X.hom.hom.toRingHom.toAlgebra
  exact RingHom.etale_algebraMap.1 h

theorem etale_piZeroUnder (s : (etaleAlgebrasUnder A : SSet.{u + 1}) _⦋0⦌) :
    Algebra.Etale ((piZeroChain A).obj (0 : Fin 1))
      (nerveEquiv (C := CommAlgCat.{u} ((piZeroChain A).obj (0 : Fin 1)))
        ((piZeroUnder A).app _ s.1)) :=
  etale_underToAlgebra (underObj A (vertexOf s.1 (0 : Fin 1)))
    (underStructure_of_piZeroMap A _ (s.2 (SimplexCategory.const ⦋0⦌ _ 0)).2)

/-- The functor that takes an étale algebra `B` over `A` to the étale `π₀ A`-algebra `π₀ B`.  It is
an equivalence when the ground ring contains the rational numbers.

See more: lurie-ha p.1374
Convention: the source's functor for animated algebras over a commutative ring k, in place of E_n-algebras over an E_{n+1}-ring R; for k containing ℚ these are the connective E_∞-algebras over R = k. The source's theorem, that the functor is an equivalence, is stated apart. -/
def piZeroEtale :
    etaleAlgebrasUnder A ⟶ nerve (etaleAlgebraCat ((piZeroChain A).obj (0 : Fin 1))) :=
  toNerveFull _ (Subcomplex.ι _ ≫ piZeroUnder A) (etale_piZeroUnder A)

end DerivedGeometry.animatedAlgebras

end
