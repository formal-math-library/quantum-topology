/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.Higher.Bord
import Canon.Bordism.Higher.BordFr
import Canon.Bordism.Higher.BordStrGamma
import Canon.Bridge.Proofs.HigherBord.Completion.Invariance
import Canon.Bridge.Proofs.HigherBord.FieldTheory.Setup
import Canon.Lemmas.HigherCat.Proofs.CompletionZigzag

/-!
# Existence and uniqueness of the bordism categories

A higher category of bordisms is a completion of the space of bordisms, after its levels are
replaced up to weak homotopy equivalence.  There is one, and any two are joined by a zigzag of
natural weak homotopy equivalences.  This holds for bordisms without a structure, for framed
bordisms and for bordisms with a structure in a vector bundle with inner product, and with the
`Γ`-objects that carry the disjoint union.

## Main results

* `HigherBord.nonempty_bord_and_areWeaklyEquivalent`: the bordisms.
* `HigherBord.nonempty_bordFr_and_areWeaklyEquivalent`: the framed bordisms.
* `HigherBord.nonempty_bordGamma_and_areWeaklyEquivalent`: the bordisms with the disjoint union.
* `HigherBord.nonempty_bordStrGamma_and_areWeaklyEquivalent`: the structured bordisms with the
  disjoint union.
-/

open CategoryTheory HigherCat CobordismProgram Bundle

namespace HigherBord

variable {n : ℕ}

/-- Completions of replacements of one space are joined by a zigzag of natural weak homotopy
equivalences. -/
theorem areWeaklyEquivalent_of_isCompletion {A P B P' B' : NUpleSimplicialSpace.{0} n} (j : A ⟶ P)
    (i : P ⟶ B) (j' : A ⟶ P') (i' : P' ⟶ B') (hj : ∀ K, IsWeakEquivalence (j.app K))
    (hi : IsCompletion i) (hj' : ∀ K, IsWeakEquivalence (j'.app K)) (hi' : IsCompletion i') :
    AreWeaklyEquivalent B B' := by
  let c := Functor.const (Discrete PUnit.{1}) (C := NUpleSimplicialSpace.{0} n)
  refine (Bridge.iff_of_isCompletion (J := Discrete PUnit.{1})
    (H := fun X => AreWeaklyEquivalent B (X.obj ⟨⟨⟩⟩)) (fun {X Y} f _ _ hf => ?_)
    (c.map j) (c.map i) (c.map j') (c.map i') (fun _ => hj) (fun _ => hi) (fun _ => hj')
    fun _ => hi').1 (.refl _)
  have h : AreWeaklyEquivalent (X.obj ⟨⟨⟩⟩) (Y.obj ⟨⟨⟩⟩) := .rel _ _ ⟨f.app _, hf _⟩
  exact ⟨fun h' => h'.trans _ _ _ h, fun h' => h'.trans _ _ _ (h.symm _ _)⟩

/-- **The bordism category**: there is one in every dimension, and any two are joined by a zigzag of
natural weak homotopy equivalences. -/
theorem nonempty_bord_and_areWeaklyEquivalent (n : ℕ) :
    Nonempty (Bord n) ∧ ∀ B B' : Bord n, AreWeaklyEquivalent B.obj B'.obj := by
  refine ⟨?_, fun ⟨_, _, P, j, c, _, hj, hc⟩ ⟨_, _, P', j', c', _, hj', hc'⟩ =>
    areWeaklyEquivalent_of_isCompletion j c j' c' hj hc hj' hc'⟩
  obtain ⟨B, -, P, j, c, -, hj, hc⟩ := nonempty_bordGamma (le_refl n)
  obtain ⟨e⟩ := nonempty_pBordGamma_one_iso n n
  exact ⟨⟨B.obj (1 : ℕ), (e.inv ≫ j.app _) ≫ c.app _, P.obj _, e.inv ≫ j.app _, c.app _, rfl,
    fun K => (isWeakEquivalence_of_isIso (e.inv.app K)).comp (hj _ K), hc _⟩⟩

/-- **The framed bordism category**: there is one in every dimension, and any two are joined by a
zigzag of natural weak homotopy equivalences. -/
theorem nonempty_bordFr_and_areWeaklyEquivalent (n : ℕ) :
    Nonempty (BordFr n) ∧ ∀ B B' : BordFr n, AreWeaklyEquivalent B.obj B'.obj := by
  refine ⟨?_, fun ⟨_, _, P, j, c, _, hj, hc⟩ ⟨_, _, P', j', c', _, hj', hc'⟩ =>
    areWeaklyEquivalent_of_isCompletion j c j' c' hj hc hj' hc'⟩
  obtain ⟨P, B, j, c, hj, hc⟩ := exists_completion_pBordFrGamma n
  obtain ⟨e⟩ := nonempty_pBordFrGamma_one_iso n n
  exact ⟨⟨B.obj (1 : ℕ), (e.inv ≫ j.app _) ≫ c.app _, P.obj _, e.inv ≫ j.app _, c.app _, rfl,
    fun K => (isWeakEquivalence_of_isIso (e.inv.app K)).comp (hj _ K), hc _⟩⟩

/-- **The bordism category with the disjoint union**: there is one for every number of directions up
to the dimension, and any two are joined by a zigzag of maps of `Γ`-objects that are weak homotopy
equivalences at every level. -/
theorem nonempty_bordGamma_and_areWeaklyEquivalent {d : ℕ} (hd : d ≤ n) :
    Nonempty (BordGamma n d) ∧ ∀ B B' : BordGamma n d,
      AreWeaklyEquivalent (Functor.uncurry.obj B.obj) (Functor.uncurry.obj B'.obj) :=
  ⟨nonempty_bordGamma hd, fun ⟨_, _, _, j, c, _, hj, hc⟩ ⟨_, _, _, j', c', _, hj', hc'⟩ =>
    areWeaklyEquivalent_uncurry_of_isCompletion j c j' c' hj hc hj' hc'⟩

/-- **The structured bordism category with the disjoint union**: for a vector bundle with inner
product whose rank is the dimension of the bordisms there is one, and any two are joined by a zigzag
of maps of `Γ`-objects that are weak homotopy equivalences at every level. -/
theorem nonempty_bordStrGamma_and_areWeaklyEquivalent {X : Type} [TopologicalSpace X]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    Nonempty (BordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) ∧
      ∀ B B' : BordStrGamma (EuclideanSpace ℝ (Fin n)) E n n,
        AreWeaklyEquivalent (Functor.uncurry.obj B.obj) (Functor.uncurry.obj B'.obj) := by
  refine ⟨?_, fun ⟨_, _, _, j, c, _, hj, hc⟩ ⟨_, _, _, j', c', _, hj', hc'⟩ =>
    areWeaklyEquivalent_uncurry_of_isCompletion j c j' c' hj hc hj' hc'⟩
  obtain ⟨P, B, j, c, hj, hc⟩ := exists_isCompletion_pBordStrGamma (n := n) E
  exact ⟨⟨B, j ≫ c, P, j, c, rfl, hj, hc⟩⟩

end HigherBord
