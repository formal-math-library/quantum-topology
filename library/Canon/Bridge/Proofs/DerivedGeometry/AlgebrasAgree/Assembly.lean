import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.Extension
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses

/-!
# Ordinary algebras in a model of animated algebras

Let `G` be a conservative map from a quasicategory `B` with small sifted colimits to animated
algebras that preserves these colimits of polynomial algebras, is fully faithful out of the
images of polynomial algebras and carries a functor `j` of commutative algebras to the discrete
embedding.  Then `G` is an equivalence with inverse extending `j`, and `j` is fully faithful with
the objects that `G` makes discrete as essential image.

See more: Lurie, *Spectral algebraic geometry*, Section 25.1.1 and Proposition 25.1.2.2.

## Main results

* `DerivedGeometry.exists_equivalence_extending`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CobordismGeneral.Localisation
open InfinityCat.FunctorNerve (smallNerve)

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- **Animated algebras model any such quasicategory.** -/
theorem exists_equivalence_extending [Quasicategory (animatedAlgebras k)] {B : SSet.{u + 1}}
    [Quasicategory B] {j : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ B}
    {G : B ⟶ animatedAlgebras k} {S : Set (B _⦋0⦌)}
    (hB : InfinityCat.HasSiftedColimits.{u} B) (hGc : IsConservative G)
    (hG : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)), InfinityCat.IsSifted K →
      ∀ (q : K ⟶ smallNerve.{u} (PolynomialAlgebraCat k))
        (c : (SSet.coconeSpace (q ≫ polynomialIncl k ≫ j)) _⦋0⦌),
        SSet.IsColimitCocone c → SSet.MapsToColimit G c)
    (hff : ∀ (c : (smallNerve.{u} (PolynomialAlgebraCat k)) _⦋0⦌) (y : B _⦋0⦌),
      InfinityFoundations.IsHomotopyEquivalence
        (mapSpaceMap G ((polynomialIncl k ≫ j).app _ c) y))
    (hjG : AreNaturallyEquivalent (j ≫ G) (animatedAlgebras.ofAlgebraFunctor k))
    (hS : ∀ X, G.app _ X ∈ discreteAnimatedObjects k ↔ X ∈ S) :
    InfinityCat.IsFullyFaithful j ∧ essentialImage j = InfinityCat.fullSubcomplex B S ∧
      ∃ Φ : animatedAlgebras k ⟶ B, InfinityCat.PreservesSiftedColimits.{u} Φ ∧
        SSet.NatEquiv (polynomialIncl k ≫ animatedAlgebras.ofAlgebraFunctor k ≫ Φ)
          (polynomialIncl k ≫ j) ∧
        IsEquivalence Φ ∧
        (∀ Φ', InfinityCat.PreservesSiftedColimits.{u} Φ' →
          SSet.NatEquiv (polynomialIncl k ≫ animatedAlgebras.ofAlgebraFunctor k ≫ Φ')
            (polynomialIncl k ≫ j) → SSet.NatEquiv Φ Φ') ∧
        SSet.NatEquiv (animatedAlgebras.ofAlgebraFunctor k ≫ Φ) j ∧
        ∀ A, A ∈ discreteAnimatedObjects k ↔ Φ.app _ A ∈ S := by
  have hjG' := areNaturallyEquivalent_iff_natEquiv.1 hjG
  obtain ⟨Φ, hΦ, hext, hΦe, huniq, hΦG, hGΦ⟩ := exists_extension_polynomial k hB hGc hG hff
    (areNaturallyEquivalent_iff_natEquiv.2 (by
      rw [Category.assoc]
      exact natEquiv_comp_left _ hjG'))
  have hGe : IsEquivalence G := ⟨inferInstance, inferInstance, Φ,
    areNaturallyEquivalent_iff_natEquiv.2 (natEquiv_symm hGΦ),
    areNaturallyEquivalent_iff_natEquiv.2 hΦG⟩
  have hj : SSet.NatEquiv (animatedAlgebras.ofAlgebraFunctor k ≫ Φ) j := by
    have h₁ := natEquiv_comp_right hjG' Φ
    have h₂ := natEquiv_comp_left j hGΦ
    rw [Category.assoc] at h₁
    rw [Category.comp_id] at h₂
    exact natEquiv_trans (natEquiv_symm h₁) h₂
  have hdisc : ∀ A B : (animatedAlgebras k) _⦋0⦌, (animatedAlgebras k).VertexIso A B →
      A ∈ discreteAnimatedObjects k → B ∈ discreteAnimatedObjects k := by
    rintro A B ⟨i⟩ hA
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    exact mem_discreteAnimatedObjects_of_isInvertibleEdge k he hA
  refine ⟨isFullyFaithful_iff_isHomEquivalence.2 ((isFullyFaithful_iff_isHomEquivalence.1
    ((isFullyFaithful_ofAlgebraFunctor k).of_areNaturallyEquivalent
      (areNaturallyEquivalent_iff_natEquiv.2 (natEquiv_symm hjG')))).of_comp
        (isFullyFaithful_iff_isHomEquivalence.1 hGe.isFullyFaithful)), ?_,
    Φ, hΦ, hext, hΦe, huniq, hj, fun A => ?_⟩
  · refine congrArg (InfinityCat.fullSubcomplex B) (Set.ext fun X => ⟨?_, fun hX => ?_⟩)
    · rintro ⟨c, e, he⟩
      exact (hS X).1 (mem_discreteAnimatedObjects_of_isInvertibleEdge k (he.map G)
        (hdisc _ _ (vertexIso_app_of_areNaturallyEquivalent
          (areNaturallyEquivalent_iff_natEquiv.2 (natEquiv_symm hjG')) c)
          (ofAlgebraFunctor_mem_discreteAnimatedObjects k c)))
    · obtain ⟨c, e, he⟩ : G.app _ X ∈ {A | ∃ (c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)
          (e : Edge ((animatedAlgebras.ofAlgebraFunctor k).app _ c) A), IsInvertibleEdge e} := by
        have h := congrArg (fun T : (animatedAlgebras k).Subcomplex => G.app _ X ∈ T.obj _)
          (essentialImage_ofAlgebraFunctor k)
        exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
          (h.symm ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ((hS X).2 hX))
      obtain ⟨i₁⟩ := vertexIso_app_of_areNaturallyEquivalent
        (areNaturallyEquivalent_iff_natEquiv.2 hj) c
      obtain ⟨i₂⟩ := nonempty_hoIso_map Φ (nonempty_hoIso_of_edge e he)
      obtain ⟨i₃⟩ := vertexIso_app_of_areNaturallyEquivalent
        (areNaturallyEquivalent_iff_natEquiv.2 hGΦ) X
      obtain ⟨e', he'⟩ := exists_isInvertibleEdge_of_iso (i₁.symm ≪≫ i₂ ≪≫ i₃)
      exact ⟨c, e', he'⟩
  · obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent
      (areNaturallyEquivalent_iff_natEquiv.2 hΦG) A
    exact ⟨fun hA => (hS _).1 (hdisc _ _ ⟨i.symm⟩ hA), fun hA => hdisc _ _ ⟨i⟩ ((hS _).2 hA)⟩

end DerivedGeometry

end
