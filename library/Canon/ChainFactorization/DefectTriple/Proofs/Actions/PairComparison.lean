/-
The comparison with pairs of an object and a module with given algebra part.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.MonadicComparison
import Canon.InfinityCat.PreservedRealization
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Pairs of an object and a module with given algebra part

Let actions restrict to modules and algebra parts by an isofibration and let `g` give algebra
parts.  Suppose that the forgetful functors of the pairs of an object and an action with algebra
part its value, and of a further ∞-category over the same base, satisfy the hypotheses of the
monadicity theorem.  A comparison into the actions, commuting with the restrictions up to natural
equivalence, then lifts to one over the base, and it is an equivalence when it carries free
objects to free objects (Lurie, *Higher algebra*, Corollary 4.7.3.16).

## Main results

* `FieldTheoryResults.DefectTriple.pairsForget`: the forgetful functor of the pairs.
* `FieldTheoryResults.DefectTriple.exists_isEquivalence_pairs`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {An Ad A₁ Act : SSet.{u}} (fd : Act ⟶ Ad) (rA : Act ⟶ A₁) (g : An ⟶ A₁)

/-- The pairs of an object and an action with algebra part its value, sent to the object and the
module. -/
abbrev pairsForget : pullback rA g ⟶ An ⊗ Ad :=
  lift (pullback.snd rA g) (pullback.fst rA g ≫ fd)

/-- An object and a module, sent to the module and the algebra part. -/
abbrev pairsBase : An ⊗ Ad ⟶ Ad ⊗ A₁ :=
  lift (snd _ _) (fst _ _ ≫ g)

/-- The pairs are a base change of the restriction of actions. -/
theorem isPullback_pairsForget :
    IsPullback (pullback.fst rA g) (pairsForget fd rA g) (lift fd rA) (pairsBase g) := by
  have w : pullback.fst rA g ≫ lift fd rA = pairsForget fd rA g ≫ pairsBase g := by
    simp only [comp_lift, lift_snd, lift_fst_assoc, pullback.condition]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => pullback.lift s.fst (s.snd ≫ fst An Ad) ?_)
    (fun s => pullback.lift_fst _ _ _) (fun s => ?_) fun s m hm₁ hm₂ => ?_⟩⟩
  · have h := congrArg (· ≫ snd Ad A₁) s.condition
    simpa using h
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst]
      exact pullback.lift_snd _ _ _
    · simp only [Category.assoc, lift_snd]
      exact (pullback.lift_fst_assoc _ _ _ fd).trans
        (by simpa using congrArg (· ≫ fst Ad A₁) s.condition)
  · refine pullback.hom_ext (hm₁.trans (pullback.lift_fst _ _ _).symm) ?_
    refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
    simpa using congrArg (· ≫ fst An Ad) hm₂

variable {fd rA g}

/-- **A functor satisfying the hypotheses of the monadicity theorem, compared with actions by a
functor that keeps free objects, is equivalent to the pairs.** -/
theorem exists_isEquivalence_pairs {M : SSet.{u}} [Quasicategory M] [Quasicategory An]
    [Quasicategory Ad] (hI : InfinityCat.IsIsofibration (lift fd rA))
    (hc : IsConservative (pairsForget fd rA g))
    (hs : ∀ V : SimplicialObjectIn (pullback rA g), IsGSplit (pairsForget fd rA g) V →
      HasPreservedRealization (pairsForget fd rA g) V)
    {rn : M ⟶ An} {rd : M ⟶ Ad} (hM : IsConservative (lift rn rd))
    (hMs : ∀ V : SimplicialObjectIn M, IsGSplit (lift rn rd) V →
      HasPreservedRealization (lift rn rd) V)
    (Ψ : M ⟶ Act) (hΨd : AreNaturallyEquivalent (Ψ ≫ fd) rd)
    (hΨA : AreNaturallyEquivalent (Ψ ≫ rA) (rn ≫ g))
    (hfree : ∀ Φ : M ⟶ pullback rA g, Φ ≫ pairsForget fd rA g = lift rn rd →
      AreNaturallyEquivalent Ψ (Φ ≫ pullback.fst rA g) →
      ∀ x : (An ⊗ Ad : SSet.{u}) _⦋0⦌, ∃ (d : M _⦋0⦌)
        (e : Edge x ((Φ ≫ pairsForget fd rA g).app _ d)),
        IsUniversalArrow (Φ ≫ pairsForget fd rA g) e ∧
          IsUniversalArrow (pairsForget fd rA g) (d := Φ.app _ d) e) :
    ∃ Φ : M ⟶ pullback rA g, IsEquivalence Φ ∧ Φ ≫ pairsForget fd rA g = lift rn rd ∧
      AreNaturallyEquivalent Ψ (Φ ≫ pullback.fst rA g) := by
  have := hI.1
  have : Quasicategory (An ⊗ Ad : SSet.{u}) := quasicategory_tensorObj _ _
  have : Quasicategory (Ad ⊗ A₁ : SSet.{u}) := hI.2.1
  have sq := isPullback_pairsForget fd rA g
  obtain ⟨v, hv₀, hv₁, hv⟩ :
      AreNaturallyEquivalent (Ψ ≫ lift fd rA) (lift rn rd ≫ pairsBase g) := by
    rw [comp_lift, comp_lift, lift_snd, lift_fst_assoc]
    exact hΨd.prod_lift hΨA
  obtain ⟨H, hH₀, hHr, hH⟩ := hI.exists_lift_transformation Ψ v hv₀.symm hv
  have hw : (ι₁ ≫ H) ≫ lift fd rA = lift rn rd ≫ pairsBase g := by
    rw [Category.assoc, hHr, hv₁]
  let Φ : M ⟶ pullback rA g := sq.lift (ι₁ ≫ H) (lift rn rd) hw
  have hΦU : Φ ≫ pairsForget fd rA g = lift rn rd := sq.lift_snd _ _ _
  have hΦA : AreNaturallyEquivalent Ψ (Φ ≫ pullback.fst rA g) :=
    ⟨H, hH₀, (sq.lift_fst _ _ _).symm, hH⟩
  have hX : InfinityCat.IsIsofibration (pairsForget fd rA g) := hI.of_isPullback sq
  let C : SSet.QCat.{u} := ⟨An ⊗ Ad, inferInstance⟩
  let X : SSet.QCat.{u} := ⟨pullback rA g, hX.1⟩
  let U : X ⟶ C := ObjectProperty.homMk (pairsForget fd rA g)
  have := hX.1
  obtain ⟨F, hF⟩ := exists_isLeftAdjoint_of_underObjects U fun x => by
    obtain ⟨d, e, -, he⟩ := hfree Φ hΦU hΦA x
    exact ⟨_, underObjects.isStronglyInitial_of_isUniversalArrow he⟩
  obtain ⟨adj⟩ := hF.nonempty_adjunction
  refine ⟨Φ, isEquivalence_of_monadic_comparison adj hc hs Φ ?_ ?_ (hfree Φ hΦU hΦA), hΦU, hΦA⟩
  · exact (hΦU.symm ▸ hM :)
  · exact (hΦU.symm ▸ hMs :)

end FieldTheoryResults.DefectTriple

end
