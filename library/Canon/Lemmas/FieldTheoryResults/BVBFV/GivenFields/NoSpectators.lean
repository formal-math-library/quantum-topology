/-
BV pushforwards next to a piece without residual fields.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Spectators
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualFrame
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.FramePairing

/-!
# Pushforwards next to a piece without residual fields

If one of two pieces has no residual fields, the residual fields of both are those of the other one,
and so are their BV pushforwards.

## Main definitions

* `FieldTheoryResults.BVBFV.GivenFields.dropEmpty`: a variable of both pieces as one of the first piece.

## Main results

* `FieldTheoryResults.BVBFV.GivenFields.isSeriesPushforward_dropEmpty`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.GivenFields

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ τ : Type} [IsEmpty τ] {deg : ρ → ℕ} {degτ : τ → ℕ}

/-- A variable of two pieces, the second one without residual fields, as one of the first piece. -/
def dropEmpty : (compositeSpace n P.N ι (ρ ⊕ τ) P.aPart (Sum.elim deg degτ)).Point →
    (compositeSpace n P.N ι ρ P.aPart deg).Point
  | ⟨Sum.inl (b, i, Sum.inl r), t⟩ => ⟨Sum.inl (b, i, r), t⟩
  | ⟨Sum.inl (_, _, Sum.inr r), _⟩ => isEmptyElim r
  | ⟨Sum.inr c, α⟩ => ⟨Sum.inr c, α⟩

variable {Ψ : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}

/-- A formal functional stays one. -/
theorem comp_dropEmpty_mem (hΨ : Ψ ∈ formalFunctionals _ StateRing) :
    (fun l : List (compositeSpace n P.N ι (ρ ⊕ τ) P.aPart (Sum.elim deg degτ)).Point =>
      Ψ (l.map dropEmpty)) ∈ formalFunctionals _ StateRing := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i r v => ?_, fun pre post x y => ?_⟩
  · simp only [List.map_append, List.map_cons]
    obtain ⟨b, i, r | r⟩ | c := i
    · exact hΨ.1 (pre.map dropEmpty) (post.map dropEmpty) (Sum.inl (b, i, r)) v v'
    · exact isEmptyElim r
    · exact hΨ.1 (pre.map dropEmpty) (post.map dropEmpty) (Sum.inr c) v v'
  · simp only [List.map_append, List.map_cons]
    obtain ⟨b, i, s | s⟩ | c := i
    · exact hΨ.2.1 (pre.map dropEmpty) (post.map dropEmpty) (Sum.inl (b, i, s)) r v
    · exact isEmptyElim s
    · exact hΨ.2.1 (pre.map dropEmpty) (post.map dropEmpty) (Sum.inr c) r v
  · simp only [List.map_append, List.map_cons]
    refine (hΨ.2.2 (pre.map dropEmpty) (post.map dropEmpty) (dropEmpty x) (dropEmpty y)).trans ?_
    have hd : ∀ x : (compositeSpace n P.N ι (ρ ⊕ τ) P.aPart (Sum.elim deg degτ)).Point,
        GradedSpace.degree _ (dropEmpty x).1 = GradedSpace.degree _ x.1 := fun x => by
      obtain ⟨⟨b, i, r | r⟩ | c, α⟩ := x
      exacts [rfl, isEmptyElim r, rfl]
    rw [hd, hd]

variable {ρ' : Type} [Fintype ι] [Fintype τ] [Fintype ρ] [Fintype ρ'] {deg' : ρ' → ℕ}
  {A : Bool × ι × ρ' → Bool × ι × ρ → ℝ}

omit [Fintype ρ'] in
/-- The restriction to a frame is the same. -/
theorem comap_frameMap_dropEmpty (hΨ : Ψ ∈ formalFunctionals _ StateRing) {m : ℕ} (de : Fin m → ℤ)
    (e : Fin m → Bool × ι × ρ → ℝ) :
    (frameMap n P.aPart (Sum.elim deg degτ) deg'
      (extendMatrix (Equiv.refl _) (Equiv.sumEmpty ρ' τ) A) de
        fun r => extendVector (Equiv.refl _) (e r)).comap (fun l => Ψ (l.map dropEmpty)) =
      (frameMap n P.aPart deg deg' A de e).comap Ψ := by
  rw [comap_frameMap _ _ _ hΨ, comap_frameMap _ _ _ (comp_dropEmpty_mem hΨ)]
  funext l
  induction l generalizing Ψ with
  | nil => rfl
  | cons x l ih =>
    rw [comap_cons, comap_cons]
    refine (congrArg List.sum (List.map_congr_left fun y _ =>
      ih (insertion_mem hΨ (dropEmpty y)))).trans ?_
    have key : ∀ (v : Bool × ι × ρ → ℝ) (d : ℤ) (t : ℝ),
        ∑ y ∈ Finset.univ.filter (fun y => coordinateDegree (Sum.elim deg degτ) y = d),
          comap (fibreMap n P.aPart deg deg' de e A) (insertion (dropEmpty (deg := deg)
            (degτ := degτ) ⟨Sum.inl y, extendVector (Equiv.refl _) v y * t⟩) Ψ) l =
        ∑ y ∈ Finset.univ.filter (fun y => coordinateDegree deg y = d),
          comap (fibreMap n P.aPart deg deg' de e A) (insertion ⟨Sum.inl y, v y * t⟩ Ψ) l :=
      fun v d t => Finset.sum_equiv ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
        (Equiv.sumEmpty ρ τ))) (by
          rintro ⟨b, i, s | s⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Iff.rfl
          · exact isEmptyElim s) (by
          rintro ⟨b, i, s | s⟩ -
          exacts [rfl, isEmptyElim s])
    obtain ⟨(x | c) | r, t⟩ := x
    · refine (sum_residual_apply (P := P) _ _ t _).trans
        (Eq.trans ?_ (sum_residual_apply (P := P) _ _ t _).symm)
      exact key (A x) _ t
    · rfl
    · refine (sum_residual_apply (P := P) _ _ t _).trans
        (Eq.trans ?_ (sum_residual_apply (P := P) _ _ t _).symm)
      exact key (e r) _ t

/-- **The BV pushforward next to a piece without residual fields is the same.** -/
theorem isSeriesPushforward_dropEmpty {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
    {Φ : List (compositeSpace n P.N ι ρ' P.aPart deg').Point → StateRing} {p : ℕ}
    (h : IsSeriesPushforward n P.aPart deg deg' A L Ψ Φ p) :
    IsSeriesPushforward n P.aPart (Sum.elim deg degτ) deg'
      (extendMatrix (Equiv.refl _) (Equiv.sumEmpty ρ' τ) A) (L.map (extendVector (Equiv.refl _)))
        (fun l => Ψ (l.map dropEmpty)) Φ p := by
  obtain ⟨hΨ, hA, m, de, e, f, σ, q, g, z, d, Ψ', hf, hσ, hq, hg, hg₂, hFg, hz, hΨ', rfl⟩ := h
  exact isSeriesPushforward_extendMatrix (fun t => isEmptyElim t) (comp_dropEmpty_mem hΨ) hA hf hσ
    hq hg hg₂ ((comap_frameMap_dropEmpty hΨ de e).trans hFg) hz hΨ'

end FieldTheoryResults.BVBFV.GivenFields
