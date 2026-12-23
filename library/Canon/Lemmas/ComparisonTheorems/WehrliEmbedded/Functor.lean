/-
The functor that forgets how a decorated cobordism is embedded.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Evaluation
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordsCurtain
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordsIsotopy
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordsRelations
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfaceStack

/-!
# The functor that forgets the embedding

Taking every curve to a smoothing that records it, and every decorated cobordism to its record, is a
functor from Wehrli's category of embedded decorated cobordisms to his category of abstract ones.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_forgetsEmbedding_linear`: the functor exists.
-/

open Set CategoryTheory BarNatan KhovanovB.Wehrli

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {p : Fin k → ℂ}

/-- The records of decorated cobordisms as morphisms, for given records of the curves. -/
def recordEvaluation {X : EmbeddedCobEll (range p) → Smoothing k} {γ : ∀ O, (X O).Loop → Set ℂ}
    (hp : Function.Injective p) (hX : ∀ O, RecordsCurve p O.curve (X O) (γ O)) :
    Evaluation (range p) (CobEll k) :=
  have key {O O' : EmbeddedCobEll (range p)} (A : DecoratedCobordism (range p) O.curve O'.curve) :=
    (exists_records (hX O) (hX O') A).choose_spec
  { obj := fun O => CobEll.of (X O)
    map := fun {O O'} A => CobEll.homMk (exists_records (hX O) (hX O') A).choose
    map_eq_of_isotopic := fun {O O' A B} h => congrArg CobEll.homMk
      (((key A).of_isotopic (hX O) (hX O') h).unique (hX O) (hX O') (key B))
    map_id := fun O => (congrArg CobEll.homMk ((key _).unique (hX O) (hX O)
      (records_curtain hp O.isSmoothing_curve (hX O)))).trans (CobEll.homMk_id (X O))
    map_comp := fun {O₁ O₂ O₃} A B => (congrArg CobEll.homMk ((key _).unique (hX O₁) (hX O₃)
      ((key A).comp hp (hX O₁) (hX O₂) (hX O₃) (key B)))).trans (CobEll.homMk_comp _ _).symm
    map_eq_zero := fun {O O' _ A} he h => (key A).homMk_eq_zero (hX O) (hX O') he h
    map_eq_of_sphere := fun {O O' _ _ A B} he h h' ho =>
      (key A).homMk_eq (hX O) (hX O') (key B) he h h' ho
    map_eq_add := fun {O O' _ _ _ A B B'} he ha hb h h₁ h₂ ho₁ ho₂ =>
      (key A).homMk_eq_add hp (hX O) (hX O') (key B) (key B') he ha hb h h₁ h₂ ho₁ ho₂ }

/-- **The functor that forgets the embedding.** -/
theorem exists_forgetsEmbedding_linear (hp : Function.Injective p)
    (h : ∀ i j l, i < j → j < l → 0 < side (p i) (p j) (p l)) :
    ∃ F : EmbeddedCobEll (range p) ⥤ CobEll k, ForgetsEmbedding p F ∧ F.Linear (ZMod 2) := by
  have key : ∀ O : EmbeddedCobEll (range p), ∃ (X : Smoothing k) (γ : X.Loop → Set ℂ),
      RecordsCurve p O.curve X γ := fun O => by
    obtain ⟨X, γ, h1, h2, -⟩ := exists_smoothing hp h O.isSmoothing_curve
    exact ⟨X, γ, O.isSmoothing_curve, fun i => (h1 i).1.right_mem, h2⟩
  choose X γ hX using key
  exact ⟨(recordEvaluation hp hX).functor, ⟨inferInstance, γ, hX, fun O O' A =>
    ⟨_, (exists_records (hX O) (hX O') A).choose_spec,
      (recordEvaluation hp hX).functor_map_homMk A⟩⟩, inferInstance⟩

end ComparisonTheorems.WehrliEmbedded
