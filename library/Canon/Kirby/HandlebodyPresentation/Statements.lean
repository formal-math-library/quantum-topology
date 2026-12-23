/-
Algebraic presentations of 2-handlebodies and of relative cobordisms.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Factorizable
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.CategoryTheory.Monoidal.RibbonElement
import Canon.FurtherTheory.BobtchevaPiergallini
import Canon.FurtherTheory.CobordismBraiding
import Canon.Kirby.CobordismCategory
import Canon.Kirby.KerlerLyubashenko
import Canon.StatementNotions.FreeHabiroHopf
import Canon.StatementNotions.FrontBoundary
import Canon.StatementNotions.HabiroHopf.Functor
import Canon.TensorCat.ThreeModular

/-!
# Statements on algebraic presentations of 2-handlebodies and cobordisms

* `Kirby.exists_bpHopfObj_one_isRibbonElement`: the object `1` of 2-handlebodies is a BP Hopf
  algebra.
* `Kirby.exists_equivalence_freeBPHopfCat`: 2-handlebodies form the free braided monoidal
  category on a BP Hopf algebra.
* `Kirby.exists_equivalence_freeFactorizableBPHopfCat`: relative cobordisms form the free braided
  monoidal category on a factorizable, anomaly-free BP Hopf algebra.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace Kirby

open HandlebodyCat StatementNotions

/-- There are morphisms of 4-dimensional 2-handlebodies that make the object `1` a BP Hopf
algebra in which the integral element is two-sided, the self-braiding is expressed through the
copairing and the adjoint action, the copairing is a Hopf copairing, and the image of the unit under
the inverse ribbon morphism is a ribbon element for the copairing, its inverse being the image under
the ribbon morphism.  The inverse of the self-braiding is the self-braiding followed by the
copairing, whose two legs act on the two factors by the adjoint action.

Catalogue: qt-thm-w-the-one-1-handle-object-of-4hb-is-a-bp-hopf-alge
First proved or stated (we believe): Bobtcheva, Piergallini (2006), A universal invariant of four-dimensional 2-handlebodies and three-manifolds.
See more: bbrp-algebraic-presentation-4 p.24
Convention: the integral element is the source's cointegral and the integral form its integral; the source's ribbon element is the image of the unit under the inverse of the ribbon morphism; (r9) gives the braiding by the copairing, equivalent to its adjoint-action form (p. 24), from which the clause on the inverse braiding follows. -/
theorem exists_bpHopfObj_one_isRibbonElement :
    ∃ H : BPHopfObj one,
      letI := H.hopf
      letI ad : one ⊗ one ⟶ one := adjointAction one
      TensorCat.IsTwoSidedIntegral μ[one] ε[one] H.cointegral ∧
        (β_ one one).inv = (β_ one one).hom ≫ (λ_ (one ⊗ one)).inv ≫
          H.copairing ▷ (one ⊗ one) ≫ tensorμ one one one one ≫ (ad ⊗ₘ ad) ∧
        IsHopfCopairing H.copairing ∧
        IsRibbonElement H.copairing (η[one] ≫ H.ribbon.inv) (η[one] ≫ H.ribbon.hom) :=
  sorry

/-- The category of 4-dimensional 2-handlebodies is the free braided monoidal category on a BP
Hopf algebra: for the BP Hopf algebra of the handles on `1`, some braided monoidal functor from
the free category carries the generating BP Hopf algebra to it, any two such functors are
monoidally isomorphic, and each is an equivalence that is full and faithful.

Catalogue: qt-thm-w-bobtchevapiergallini-algebraic-presentation-of-4
First proved or stated (we believe): Bobtcheva, Piergallini (2011), On four-dimensional 2-handlebodies and three-manifolds. -/
theorem exists_equivalence_freeBPHopfCat :
    ∃ H : BPHopfObj one, H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle
      antipodeHandle ribbonHandle integralHandle cointegralHandle ∧
      (∃ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) (_ : Φ.Braided),
        BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H) ∧
      ∀ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) [Φ.Braided],
        BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H →
          (Φ.IsEquivalence ∧ Φ.Full ∧ Φ.Faithful) ∧
          ∀ (Ψ : FreeBPHopfCat ⥤ HandlebodyCat) [Ψ.Braided],
            BPHopfObj.IsMappedTo Ψ FreeBPHopfCat.bpHopfObj H →
              ∃ e : Φ ≅ Ψ, NatTrans.IsMonoidal e.hom :=
  sorry

/-- Connected relative 3-dimensional cobordisms are presented by a factorizable, anomaly-free BP
Hopf algebra, and as well by a Habiro Hopf algebra.

For the standard braiding of relative cobordisms, in which identity cobordisms cross, the front
boundary `B` of 4-dimensional relative 2-handlebodies is a full braided monoidal functor.  The
functor `Φ` of Bobtcheva and Piergallini, from the free category on a BP Hopf algebra to
2-handlebodies, is an equivalence, and it carries the generating BP Hopf algebra to that of the
handles on the solid torus.  The composite of `Φ` and `B` factors through the quotient by the
relations `(f)` and `(n)`, and the induced functor `Ψ` is an equivalence of braided monoidal
categories, sending the generating factorizable, anomaly-free BP Hopf algebra `K` to the punctured
torus.  The free category on a Habiro Hopf algebra is equivalent to this quotient by a braided
monoidal functor `Γ` that carries the generating Habiro Hopf algebra to `K`.

Catalogue: qt-thm-w-habiro-s-conjecture-algebraic-presentation-of-co
First proved or stated (we believe): Bobtcheva, Piergallini (2011), On four-dimensional 2-handlebodies and three-manifolds [first complete algebraic presentation]; Beliakova, Bobtcheva, De Renzi, Piergallini (2023), Algebraic Presentation of 4-Dimensional 2-Handlebodies and 3-Dimensional Cobordisms [equivalence with Habiro's presentation].
See more: bbrp-algebraic-presentation-4 p.8
See more: bbrp-algebraic-presentation-4 p.44
Convention: the braiding of relative cobordisms is the one that the front boundary carries over from 2-handlebodies, as in the source; as `B` is full and surjective on objects, there is only one; it is the standard one, which `FurtherTheory.IsCobordismBraiding` names. -/
theorem exists_equivalence_freeFactorizableBPHopfCat :
    ∃ (_ : BraidedCategory RelativeCobordismCat) (B : HandlebodyCat ⥤ RelativeCobordismCat)
      (_ : B.Braided), IsFrontBoundary B ∧ B.Full ∧
      (∀ s t : ℕ, FurtherTheory.IsCobordismBraiding s t
        (β_ (RelativeCobordismCat.of s) (RelativeCobordismCat.of t)).hom) ∧
      ∃ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) (_ : Φ.Braided),
        FurtherTheory.IsBobtchevaPiergallini Φ ∧ Φ.IsEquivalence ∧
        (∃ H : BPHopfObj one, H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle
          antipodeHandle ribbonHandle integralHandle cointegralHandle ∧
          FreeBPHopfCat.bpHopfObj.IsMappedTo Φ H) ∧
        ∃ (Ψ : FreeFactorizableBPHopfCat ⥤ RelativeCobordismCat) (_ : Ψ.Braided),
          (∃ e : FreeFactorizableBPHopfCat.quotientFunctor ⋙ Ψ ≅ Φ ⋙ B,
              NatTrans.IsMonoidal e.hom) ∧
            Nonempty (Ψ.obj FreeFactorizableBPHopfCat.gen ≅ RelativeCobordismCat.of 1) ∧
            Ψ.IsEquivalence ∧
          ∃ K : BPHopfObj FreeFactorizableBPHopfCat.gen,
            K.IsFactorizable ∧ K.IsAnomalyFree ∧
              FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K ∧
            ∃ (Γ : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat) (_ : Γ.Braided),
              FreeHabiroHopfCat.habiroHopfObj.IsMappedToBP Γ K ∧ Γ.IsEquivalence :=
  sorry

end Kirby
