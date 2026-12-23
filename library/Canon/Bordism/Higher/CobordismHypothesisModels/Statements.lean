import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine
import Canon.Bordism.Higher.BordFrGamma
import Canon.Bordism.Higher.FramedPoint
import Canon.HigherCat.ModelObject

/-!
# The cobordism hypothesis in every model of (∞,n)-categories

By the unicity theorem of Barwick and Schommer-Pries, the quasicategories that satisfy their
axioms for a theory of (∞,n)-categories are exactly those equivalent to the quasicategory of
complete n-fold Segal spaces.  The latter is the localisation of the nerve of the category of
complete n-fold Segal spaces at the levelwise weak homotopy equivalences.  So a model is an
arbitrary quasicategory with an equivalence from that localisation, and the framed bordisms
enter it as the image of a completion of their `Γ`-object.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherBord

open HigherCat

/-- **The cobordism hypothesis holds in all equivalent models of (∞,n)-categories** (Schommer-Pries,
corollary to Lurie's theorem). Let `n ≥ 1`, and let complete n-fold Segal spaces have levels in any
universe. Their quasicategory exists: it is a localisation of the nerve of their category at the
levelwise weak equivalences. Let `CSS` be one such localisation and let `C` be any model equivalent
to it: an arbitrary simplicial set with an equivalence of ∞-categories `e : CSS ⟶ C`, so that `C` is
a quasicategory and `CSS.loc ≫ e` carries a complete n-fold Segal space into the model. Let `D` be a
symmetric monoidal (∞,n)-category formed in `C`. The symmetric monoidal (∞,n)-category of `n`-framed
bordisms, `HigherBord.IsFramedBordismCategory`, exists, and for every such category `B`, evaluation
at the image of the positively framed point is defined on the ∞-groupoid of symmetric monoidal
functors from the image of `B` in `C` to `D`, with values in the ∞-groupoid of objects of `D`; every
such evaluation takes its values in the fully dualizable objects and is a weak homotopy equivalence
onto the ∞-groupoid of fully dualizable objects of `D`.

The fully dualizable objects of `D` are those in the essential image of its universal part with
duals, as in Lurie's definition: this is proved, together with the existence of that part, in
`FurtherNotions.nonempty_fullyDualizablePart_and_mem_iff`.

Catalogue: qt-cor-cobordism-hypothesis

First proved or stated (we believe): Schommer-Pries (2013), Dualizability in low-dimensional higher category theory [stated as a corollary]; Lurie (2009), On the classification of topological field theories [proof sketch of the cobordism hypothesis]; Barwick, Schommer-Pries (2011), On the unicity of the homotopy theory of higher categories.
See more: schommer-pries-dualizability-low-dimensional p.63

Convention: by the unicity theorem the models of (A1)–(A4) are the quasicategories equivalent to that of complete n-fold Segal spaces, the cells carried along; Bord_n^fr is the completion of Calaque–Scheimbauer's framed bordisms, lifted to the universe of the levels, and is carried into each model likewise. -/
theorem cobordism_hypothesis_framed_of_model (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (SSet.NerveLocalization (InftyNCat.{u} n) (levelwiseWeakEquivalences n)) ∧
    (∃ (B : SegalGamma ⥤ InftyNCat.{u} n)
        (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶
          B ⋙ ObjectProperty.ι _), IsFramedBordismCategory k) ∧
      ∀ (CSS : SSet.NerveLocalization (InftyNCat.{u} n) (levelwiseWeakEquivalences n))
        (C : SSet.{u + 1}) (e : CSS.obj ⟶ C) (he : InfinityCat.IsEquivalence e),
      ∀ (D : SymmMonoidalObject C) (B : SegalGamma ⥤ InftyNCat.{u} n)
        (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶
          B ⋙ ObjectProperty.ι _), IsFramedBordismCategory k →
        let b := ((k.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
          (ULift.up (PBordFrGamma.point n))
        let L := CSS.loc ≫ e
        (∃ φ, SymmMonoidalObject.IsEvaluation L ⟨CSS, e, he, rfl⟩ B D b φ) ∧
          ∀ φ, SymmMonoidalObject.IsEvaluation L ⟨CSS, e, he, rfl⟩ B D b φ →
            ∃ ψ : SymmMonoidalObject.funSpace L ⟨CSS, e, he, rfl⟩ B D ⟶
                (SymmMonoidalObject.fullyDualizableSpace L ⟨CSS, e, he, rfl⟩ D : SSet),
              ψ ≫ (SymmMonoidalObject.fullyDualizableSpace L ⟨CSS, e, he, rfl⟩ D).ι = φ ∧
                IsWeakEquivalence ψ :=
  sorry

end HigherBord
