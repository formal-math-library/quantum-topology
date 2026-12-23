import Canon.Lemmas.DerivedGeometry.ToDeRham

/-!
# Ordinary algebras inside animated algebras

The components of the discrete animated algebra of an ordinary algebra are that algebra.  So
ordinary algebras with one discrete animated algebra are isomorphic, and maps of ordinary algebras
with one image are equal.

## Main results

* `DerivedGeometry.nonempty_iso_of_ofAlgebraFunctor_eq`
* `DerivedGeometry.eq_of_ofAlgebraFunctor_eq`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k}

/-- Ordinary algebras with one discrete animated algebra are isomorphic. -/
theorem nonempty_iso_of_ofAlgebraFunctor_eq
    (h : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ S)) :
    Nonempty (R ≅ S) := by
  obtain ⟨Φ, ⟨e⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have h' := congrArg ((animatedAlgebras.piZero k).app (op ⦋0⦌)) h
  have hR (A : CommAlgCat.{u} k) : (animatedAlgebras.piZero k).app (op ⦋0⦌)
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) =
      (nerveMap Φ).app (op ⦋0⦌) (ComposableArrows.mk₀ A) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋0⦌)) _
  have h₀ : Φ.obj R = Φ.obj S := congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0)
    ((hR R).symm.trans (h'.trans (hR S)))
  exact ⟨(e.app R).symm ≪≫ eqToIso h₀ ≪≫ e.app S⟩

/-- Maps of ordinary algebras with one map of discrete animated algebras are equal. -/
theorem eq_of_ofAlgebraFunctor_eq {f g : R ⟶ S}
    (h : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) : f = g := by
  obtain ⟨Φ, ⟨e⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have h' := congrArg ((animatedAlgebras.piZero k).app (op ⦋1⦌)) h
  have hR (f : R ⟶ S) : (animatedAlgebras.piZero k).app (op ⦋1⦌)
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (nerveMap Φ).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋1⦌)) _
  have h₀ := (hR f).symm.trans (h'.trans (hR g))
  have h₁ := congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 1 => Arrow.mk s.hom) h₀
  have : Φ.Faithful := Functor.Faithful.of_iso e.symm
  exact Φ.map_injective ((Arrow.mk_inj _ _).1 h₁)

end DerivedGeometry
