/-
The type D structure of a collection determines its curves and local systems.
-/
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Parallel
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Simple

/-!
# Curves with one type D structure

Changes of parametrisation of the torus act on free homotopy classes and keep proper powers.  Hence
two collections of curves, none a proper power and no two parallel, with one type D structure in
some parametrisation consist of the same free homotopy classes with conjugate local systems.

## Main statements

* `BorderedFloer.CurveUniqueness.exists_equiv_of_isTypeDOfCurves`: uniqueness of the curves.
-/

noncomputable section

namespace BorderedFloer.CurveUniqueness

open PuncturedTorus

/-- A change of parametrisation can be taken off two freely homotopic curves. -/
theorem isFreelyHomotopic_of_symm_comp {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H)
    {γ γ' : ℝ → ℝ × ℝ}
    (h : IsFreelyHomotopic (fun t => H.symm (γ t)) fun t => H.symm (γ' t)) :
    IsFreelyHomotopic γ γ' := by
  simpa using isFreelyHomotopic_torusChange hH h

/-- The word of a curve whose class is no proper power, read after a change of parametrisation, is
no proper power. -/
theorem not_pow_of_isFreelyHomotopic_symm_comp {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H)
    {c : DecoratedCurve} (hc : ¬ c.IsProperPower) {k : ℕ} {w : Fin (k + 1) → ZMod 4}
    (hw : IsFreelyHomotopic (fun t => H.symm (c.curve t)) (wordCurve w))
    (g : FreeGroup (Fin 2)) {n : ℕ} (hn : 2 ≤ n) :
    FreeGroup.mk (wordLetters w) ≠ g ^ n := by
  intro e
  obtain ⟨δ, hδ, hδg⟩ := exists_isImmersedCurve_holonomy (ConjClasses.mk g)
  have hpow : IsFreelyHomotopic (wordCurve w) fun t => δ (n * t) := by
    refine (isFreelyHomotopic_iff_holonomy_eq (isClosedCurve_wordCurve w)
      (isClosedCurve_comp_mul hδ.1 n)).2 ?_
    obtain ⟨v, hv⟩ := exists_isSheet_of_isClosedCurve hδ.1
    rw [holonomy_eq hv hδ.1, ConjClasses.mk_eq_mk_iff_isConj] at hδg
    rw [holonomy_wordCurve, e, holonomy_comp_mul hv hδ.1, ConjClasses.mk_eq_mk_iff_isConj]
    obtain ⟨a, ha⟩ := isConj_iff.1 hδg.symm
    exact isConj_iff.2 ⟨a, by rw [← ha, conj_pow]⟩
  have hback : IsFreelyHomotopic c.curve fun t => H (δ (n * t)) := by
    simpa using isFreelyHomotopic_torusChange hH
      (isFreelyHomotopic_trans hw hpow)
  have hclosed : IsClosedCurve fun t => H (δ t) := by
    simpa using (isClosedCurve_of_isFreelyHomotopic
      (isFreelyHomotopic_torusChange hH (isFreelyHomotopic_refl hδ.1))).1
  obtain ⟨δ', hδ', hδδ'⟩ := exists_isImmersedCurve_isFreelyHomotopic hclosed
  exact hc ⟨δ', n, hn, hδ',
    isFreelyHomotopic_trans hback (isFreelyHomotopic_comp_mul hδδ' n)⟩

/-- The words of a collection without proper powers and parallel curves form a simple
family. -/
theorem isSimpleFamily_of_collection {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) {r : ℕ}
    {C : Fin r → DecoratedCurve} (hper : ∀ c, ¬ (C c).IsProperPower)
    (hne : Pairwise fun a b => ¬ IsParallel (C a).curve (C b).curve) {k : Fin r → ℕ}
    {w : ∀ c, Fin (k c + 1) → ZMod 4}
    (hw : ∀ c, IsReducedWord (w c) ∧
      IsFreelyHomotopic (fun t => H.symm ((C c).curve t)) (wordCurve (w c))) :
    IsSimpleFamily w := by
  refine isSimpleFamily_of_not_isFreelyHomotopic w (fun c => (hw c).1)
    (fun c g n hn => not_pow_of_isFreelyHomotopic_symm_comp hH (hper c) (hw c).2 g hn)
    fun a b hab => ⟨fun h => hne hab (Or.inl (isFreelyHomotopic_of_symm_comp hH ?_)),
      fun h => hne hab (Or.inr (isFreelyHomotopic_of_symm_comp hH ?_))⟩
  · exact isFreelyHomotopic_trans (hw a).2
      (isFreelyHomotopic_trans h (isFreelyHomotopic_symm (hw b).2))
  · exact isFreelyHomotopic_trans (hw a).2
      (isFreelyHomotopic_trans h (isFreelyHomotopic_reverse (isFreelyHomotopic_symm (hw b).2)))

/-- **Uniqueness of the curves**: two collections without proper powers and parallel curves
that have one type D structure in some parametrisation match, each curve being freely homotopic to
its partner, possibly reversed, with the local systems conjugate, one of them inverted then. -/
theorem exists_equiv_of_isTypeDOfCurves {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G}
    {H : ℝ × ℝ ≃ₜ ℝ × ℝ} {r r' : ℕ} {C : Fin r → DecoratedCurve} {C' : Fin r' → DecoratedCurve}
    (hper : ∀ c, ¬ (C c).IsProperPower)
    (hne : Pairwise fun a b => ¬ IsParallel (C a).curve (C b).curve)
    (hper' : ∀ c, ¬ (C' c).IsProperPower)
    (hne' : Pairwise fun a b => ¬ IsParallel (C' a).curve (C' b).curve)
    (h : IsTypeDOfCurves N C H) (h' : IsTypeDOfCurves N C' H) :
    ∃ σ : Fin r ≃ Fin r', ∀ c,
      ∃ Λ : (Fin (C c).rank → ZMod 2) ≃ₗ[ZMod 2] (Fin (C' (σ c)).rank → ZMod 2),
        (IsFreelyHomotopic (C c).curve (C' (σ c)).curve ∧ ∀ v,
            Λ ((C c).monodromy.val.mulVec v) = (C' (σ c)).monodromy.val.mulVec (Λ v)) ∨
          (IsFreelyHomotopic (C c).curve (fun t => (C' (σ c)).curve (-t)) ∧ ∀ v,
            Λ ((C c).monodromy.val.mulVec v) =
              ((C' (σ c)).monodromy⁻¹).val.mulVec (Λ v)) := by
  obtain ⟨hH, k, w, N₁, hw, hidem, hδ, heq⟩ := h
  obtain ⟨-, k', w', N₂, hw', hidem', hδ', heq'⟩ := h'
  obtain ⟨σ, hσ⟩ := exists_equiv_of_isHomotopyEquivalent w (fun c => (C c).monodromy) N₁
    w' (fun c => (hw' c).1) (fun c => (C' c).monodromy) N₂ hidem' hδ'
    (isSimpleFamily_of_collection hH hper hne hw)
    (isSimpleFamily_of_collection hH hper' hne' hw')
    (fun c => (C c).rank_pos) (fun c => (C' c).rank_pos) hidem hδ (fun c => (hw c).1)
    (CurveExistence.isHomotopyEquivalent_trans (CurveExistence.isHomotopyEquivalent_symm heq) heq')
  refine ⟨σ, fun c => ?_⟩
  obtain ⟨hk, i, Λ, ⟨hword, hconj⟩ | ⟨hword, hconj⟩⟩ := hσ c <;> refine ⟨Λ, ?_⟩
  · exact Or.inl ⟨isFreelyHomotopic_of_symm_comp hH (isFreelyHomotopic_trans (hw c).2
      (isFreelyHomotopic_trans (isFreelyHomotopic_of_iterate_eq hk.symm hword)
        (isFreelyHomotopic_symm (hw' _).2))), hconj⟩
  · exact Or.inr ⟨isFreelyHomotopic_of_symm_comp hH (isFreelyHomotopic_trans (hw c).2
      (isFreelyHomotopic_trans (isFreelyHomotopic_of_iterate_eq_sub hk.symm hword)
        (isFreelyHomotopic_reverse (isFreelyHomotopic_symm (hw' _).2)))), hconj⟩

end BorderedFloer.CurveUniqueness
