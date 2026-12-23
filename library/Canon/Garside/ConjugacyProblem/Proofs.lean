import Canon.Garside.ConjugacyProblem.Statements
import Canon.Lemmas.Garside.Computable
import Canon.Lemmas.Garside.SummitRepresentative

/-!
# Proof: the conjugacy problem of the braid groups through super summit sets

The band generators and the element `δ_n` satisfy the hypotheses `Garside.Summit.Hyp`
(`Braid.dualSummitHyp`), so the general theory of cycling, decycling and super summit sets
applies, and the word problem for band words is primitive recursive
(`Braid.primrecPred_bandWord_eq`), which makes the steps computable.
-/

namespace Braid

open Garside Garside.Summit

/-- **Decidability of the conjugacy problem through super summit sets** (Birman, Ko and Lee,
Theorems 5.1 and 5.2 with the algorithm that follows them), proved.

Route: as in Birman, Ko and Lee, section 5, which transfers the argument of ElRifai and Morton to
the band generators. Cycling and decycling are read off the left-canonical form
(`Garside.Summit.Hyp.isCycling_iff_isCyclingStep`,
`Garside.Summit.Hyp.isDecycling_iff_isDecyclingStep`); iterated cycling and decycling repeat
because the braids between two powers of `δ` are finitely many
(`Garside.Summit.Hyp.exists_iterate_cycling_repeat`); a repeat of cycling shows that the infimum
is greatest and a repeat of decycling that the supremum is least
(`Garside.Summit.Hyp.iterate_mem_superSummitSet`); the super summit set is finite
(`Garside.Summit.Hyp.superSummitSet_finite`), is swept out from any of its elements by
conjugations with canonical factors, by its convexity
(`Garside.Summit.Hyp.superSummitSet_eq_sInter`), and is an invariant of the conjugacy class
(`Garside.isConj_iff_mem_superSummitSet`, `Garside.not_isConj_of_inf_ne_or_sup_ne`). The
decision procedure (`Braid.computablePred_bandWord_conj`, which is even primitive recursive)
saturates a summit word of one braid under conjugation by a table of words of the canonical
factors, keeping the conjugates with the same infimum and supremum, and looks for a summit word
of the other braid in the list, as in the source. Departures: the hypotheses
`Garside.Summit.Hyp` for the band generators rest on the embedding of the monoid of positive
band words (`Braid.dualSummitHyp`); the word problem is decided through the Artin generators and
Garside's solution (`Braid.primrecPred_bandWord_eq`) instead of the left-canonical form of band
words; cycling, decycling, infimum and supremum are computed on words by bounded searches
through greatest lower bounds (`Braid.exists_primrec_bandWord_cycling`,
`Braid.exists_primrec_bandWord_decycling`, `Braid.primrec_bandWord_inf`,
`Braid.primrec_bandWord_sup`), not by the source's rewriting of the left-canonical form, so no
polynomial bound on the running time is proved; and the decision procedure does not watch for a
repeat: it cycles, and then decycles, a number of times that bounds the number of braids between
the two powers of `δ`, after which the braid reached repeats, and it conjugates for a number of
rounds that bounds the size of the super summit set. -/
theorem conjugacy_problem_decidable_proved (n : ℕ) (hn : 2 ≤ n) :
    ∃ c d : BraidGroup n → BraidGroup n,
      (∀ W W' : BraidGroup n,
        Garside.IsCycling (bandGenerators n) (dualGarside n) W W' ↔ W' = c W) ∧
      (∀ W W' : BraidGroup n,
        Garside.IsDecycling (bandGenerators n) (dualGarside n) W W' ↔ W' = d W) ∧
      (∃ cw dw : List ((Fin n × Fin n) × Bool) → List ((Fin n × Fin n) × Bool),
        Computable cw ∧ Computable dw ∧
          ∀ w : List ((Fin n × Fin n) × Bool),
            bandMk n (FreeGroup.mk (cw w)) = c (bandMk n (FreeGroup.mk w)) ∧
              bandMk n (FreeGroup.mk (dw w)) = d (bandMk n (FreeGroup.mk w))) ∧
      (∃ infw supw : List ((Fin n × Fin n) × Bool) → ℤ,
        Computable infw ∧ Computable supw ∧
          ∀ w : List ((Fin n × Fin n) × Bool),
            infw w =
                Garside.inf (bandGenerators n) (dualGarside n) (bandMk n (FreeGroup.mk w)) ∧
              supw w =
                Garside.sup (bandGenerators n) (dualGarside n) (bandMk n (FreeGroup.mk w))) ∧
      ComputablePred (fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
        bandMk n (FreeGroup.mk p.1) = bandMk n (FreeGroup.mk p.2)) ∧
      (Garside.simples (bandGenerators n) (dualGarside n)).Finite ∧
      (∀ W : BraidGroup n,
        (∃ i j : ℕ, i < j ∧ c^[i] W = c^[j] W) ∧ ∃ k l : ℕ, k < l ∧ d^[k] W = d^[l] W) ∧
      (∀ (W V W' V' : BraidGroup n) (i j k l i' j' k' l' : ℕ),
        i < j → c^[i] W = c^[j] W → k < l → d^[k] (c^[j] W) = d^[l] (c^[j] W) →
        W' = d^[l] (c^[j] W) →
        i' < j' → c^[i'] V = c^[j'] V → k' < l' → d^[k'] (c^[j'] V) = d^[l'] (c^[j'] V) →
        V' = d^[l'] (c^[j'] V) →
          W' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) W ∧
          V' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) V ∧
          ((Garside.inf (bandGenerators n) (dualGarside n) W' ≠
                Garside.inf (bandGenerators n) (dualGarside n) V' ∨
              Garside.sup (bandGenerators n) (dualGarside n) W' ≠
                Garside.sup (bandGenerators n) (dualGarside n) V') →
            ¬∃ X : BraidGroup n, X⁻¹ * W * X = V) ∧
          (Garside.superSummitSet (bandGenerators n) (dualGarside n) V).Finite ∧
          Garside.superSummitSet (bandGenerators n) (dualGarside n) V =
            ⋂₀ {T : Set (BraidGroup n) | V' ∈ T ∧
              ∀ X ∈ T, ∀ A ∈ Garside.simples (bandGenerators n) (dualGarside n),
                Garside.inf (bandGenerators n) (dualGarside n) (A⁻¹ * X * A) =
                    Garside.inf (bandGenerators n) (dualGarside n) V' →
                  Garside.sup (bandGenerators n) (dualGarside n) (A⁻¹ * X * A) =
                      Garside.sup (bandGenerators n) (dualGarside n) V' →
                    A⁻¹ * X * A ∈ T} ∧
          ((∃ X : BraidGroup n, X⁻¹ * W * X = V) ↔
            W' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) V)) ∧
      ComputablePred (fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
        ∃ X : BraidGroup n,
          X⁻¹ * bandMk n (FreeGroup.mk p.1) * X = bandMk n (FreeGroup.mk p.2)) := by
  have h := dualSummitHyp n hn
  obtain ⟨c, hc⟩ := h.exists_forall_isCycling_iff
  obtain ⟨d, hd⟩ := h.exists_forall_isDecycling_iff
  have hcs : ∀ W, IsCyclingStep (bandGenerators n) (dualGarside n) W (c W) :=
    fun W => h.isCycling_iff_isCyclingStep.1 ((hc W (c W)).2 rfl)
  have hds : ∀ W, IsDecyclingStep (bandGenerators n) (dualGarside n) W (d W) :=
    fun W => h.isDecycling_iff_isDecyclingStep.1 ((hd W (d W)).2 rfl)
  obtain ⟨cw, hcw, hcws⟩ := exists_primrec_bandWord_cycling hn
  obtain ⟨dw, hdw, hdws⟩ := exists_primrec_bandWord_decycling hn
  refine ⟨c, d, hc, hd,
    ⟨cw, dw, hcw.to_comp, hdw.to_comp, fun w =>
      ⟨h.isCyclingStep_unique (hcws w) (hcs _), h.isDecyclingStep_unique (hdws w) (hds _)⟩⟩,
    ⟨_, _, (primrec_bandWord_inf hn).to_comp, (primrec_bandWord_sup hn).to_comp,
      fun w => ⟨rfl, rfl⟩⟩,
    (primrecPred_bandWord_eq n).computablePred, h.finite_simples,
    fun W => ⟨h.exists_iterate_cycling_repeat hcs W, h.exists_iterate_decycling_repeat hds W⟩,
    ?_, ?_⟩
  · intro W V W' V' i j k l i' j' k' l' hij hrep hkl hrep' hW' hij' hrepV hkl' hrepV' hV'
    have hWm : W' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) W := by
      rw [hW']
      exact h.iterate_mem_superSummitSet hcs hds hij hrep hkl hrep'
    have hVm : V' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) V := by
      rw [hV']
      exact h.iterate_mem_superSummitSet hcs hds hij' hrepV hkl' hrepV'
    refine ⟨hWm, hVm, fun hne => ?_, h.superSummitSet_finite V, h.superSummitSet_eq_sInter hVm,
      ?_⟩
    · rw [exists_inv_mul_mul_eq_iff_isConj]
      exact not_isConj_of_inf_ne_or_sup_ne hWm hVm hne
    · rw [exists_inv_mul_mul_eq_iff_isConj]
      exact isConj_iff_mem_superSummitSet hWm
  · exact computablePred_bandWord_conj hn

end Braid
