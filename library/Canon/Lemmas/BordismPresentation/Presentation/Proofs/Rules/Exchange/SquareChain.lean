/-
The square of two edges in a chain.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.BehindHandle
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HandleSquare
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.NeckApart
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquareCells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquarePatterns
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardExchange

/-!
# Two edges in a chain

The first two components joined and then the third, and the last two joined and then the first
two, are a square over the edges between the first and the second and between the second and the
third component: the circles are the two necks of the component which results.

## Main results

* `BordismPresentation.StandardSquare.chain_split`, `chain_join_split`, `chain_join_split'`: the
  equations of cells besides `edges_chain`.
* `BordismPresentation.StandardPiece.hasLeadingSquares_chain`: the squares.
-/

open CategoryTheory Bicategory

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardSquare

open BordismPresentation.StandardHandle BordismPresentation.MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (a b c : ℕ) (hs : List ℕ)

/-- The splits of a chain. -/
theorem chain_split :
    splitFirst D (b + a) c hs ≫ splitFirst D a b (c :: hs) =
      (eqToHom (congrArg (fun n => closed D (n :: hs)) (Nat.add_assoc c b a).symm) ≫
        splitFirst D a (c + b) hs) ≫ surface D a ◁ splitFirst D b c hs := by
  have e := congrArg (fun z => z ▷ closed D hs) (StandardHandle.split_assoc D a b c)
  simp only [comp_whiskerRight, eqToHom_whiskerRight] at e
  dsimp only [splitFirst, closed]
  calc _ = 𝟙 _ ⊗≫ (split D (b + a) c ▷ closed D hs ≫
        split D a b ▷ surface D c ▷ closed D hs) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
        rw [e]
        bicategory

/-- A join of a chain and a split of it. -/
theorem chain_join_split :
    joinFirst D (b + a) c hs ≫
        eqToHom (congrArg (fun n => closed D (n :: hs)) (Nat.add_assoc c b a).symm) ≫
          splitFirst D a (c + b) hs =
      splitFirst D a b (c :: hs) ≫ surface D a ◁ joinFirst D b c hs := by
  have e := congrArg (fun z => z ▷ closed D hs) (StandardHandle.join_split' D a b c)
  simp only [comp_whiskerRight, eqToHom_whiskerRight] at e
  dsimp only [joinFirst, splitFirst, closed]
  calc _ = 𝟙 _ ⊗≫ (join D (b + a) c ▷ closed D hs ≫
        eqToHom (congrArg (fun n => closed D (n :: hs)) (Nat.add_assoc c b a).symm) ≫
          split D a (c + b) ▷ closed D hs) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
        erw [e]
        bicategory

/-- The other join of a chain and the other split. -/
theorem chain_join_split' :
    (joinFirst D a (c + b) hs ≫
        eqToHom (congrArg (fun n => closed D (n :: hs)) (Nat.add_assoc c b a))) ≫
          splitFirst D (b + a) c hs =
      surface D a ◁ splitFirst D b c hs ≫ joinFirst D a b (c :: hs) := by
  have e := congrArg (fun z => z ▷ closed D hs) (StandardHandle.join_split D a b c)
  simp only [comp_whiskerRight, eqToHom_whiskerRight] at e
  dsimp only [joinFirst, splitFirst, closed]
  calc _ = 𝟙 _ ⊗≫ (join D a (c + b) ▷ closed D hs ≫
        eqToHom (congrArg (fun n => closed D (n :: hs)) (Nat.add_assoc c b a)) ≫
          split D (b + a) c ▷ closed D hs) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
        erw [e]
        bicategory

end BordismPresentation.StandardSquare

namespace BordismPresentation.StandardPiece

open scoped Manifold ContDiff
open BordismB Generation Surgery Model
open StandardAction (IsComponentAction componentMod)
open StandardHandle (closed joinFirst splitFirst)

variable {J : BuildInput} {hI : J.IsCircleInput} {hA : J.data.IsAnomalyFree}
  {ι : J.mul.carrier → ℂ}
  {hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod (builtModel hA) h →* Aut (φ.sentence (closedComponentSentence h))}
  {H : IsComponentAction (builtModel hA) φ ρ} {cover exists_translate natural}

/-- Two components joined, the number of their handles written in another way. -/
theorem exists_joinCast (a b : ℕ) (hs : List ℕ) {n : ℕ} (e : b + a = n) :
    ∃ (y : standardSurface (builtModel hA) (a :: b :: hs) ⟶
        standardSurface (builtModel hA) (n :: hs))
      (γ : C(Circle, (standardSurface (builtModel hA) (n :: hs)).carrier)),
      IsHandleValue hI hι H y γ
        (joinFirst (dataOfModel φ) a b hs ≫
          eqToHom (congrArg (fun k => closed (dataOfModel φ) (k :: hs)) e))
        (eqToHom (congrArg (fun k => closed (dataOfModel φ) (k :: hs)) e.symm) ≫
          splitFirst (dataOfModel φ) a b hs) ∧
      SameCircle γ (inHead hA hs (neckLoop hA n ⟨a, by omega⟩)) ∧
      ∀ j : Fin (b + 1), Carried y
        (some (inTail hA (b :: hs) a (inNext hA hs b (neckLoop hA b j))))
        (some (inHead hA hs (neckLoop hA n ⟨j + a, by omega⟩))) := by
  subst e
  refine ⟨_, _, ?_, sameCircle_joinBelt hA hs hI a b, carried_join_snd_neckLoop hA a b hs⟩
  rw [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact .join a b hs

/-- **Squares over two edges in a chain.** -/
theorem hasLeadingSquares_chain :
    HasLeadingSquares (builtModel hA) (builtPieces hI hι H cover exists_translate natural) 3
      (fun i => if i then 1 else 0) fun i => if i then 2 else 1 := by
  intro hs hl P Q hP hQ
  obtain ⟨a, hs, rfl⟩ : ∃ a l, hs = a :: l := by
    cases hs with
    | nil => simp at hl
    | cons a l => exact ⟨a, l, rfl⟩
  obtain ⟨b, hs, rfl⟩ : ∃ b l, hs = b :: l := by
    cases hs with
    | nil => simp at hl
    | cons b l => exact ⟨b, l, rfl⟩
  obtain ⟨c, hs, rfl⟩ : ∃ c l, hs = c :: l := by
    cases hs with
    | nil => simp at hl
    | cons c l => exact ⟨c, l, rfl⟩
  obtain ⟨v, hv⟩ := hP false
  obtain ⟨y, ⟨w, hy⟩, hw⟩ := hP true
  subst hy
  obtain ⟨q, ⟨v', hv'⟩, hq⟩ := hQ false
  obtain ⟨q', ⟨q'', ⟨w', hw'⟩, hq''⟩, hq'⟩ := hQ true
  subst hv' hw' hq''
  obtain ⟨y₁, β₁, hy₁, hβ₁, hs₁, -⟩ := exists_behind_join hI hι H a b c hs
  have hβ : SameCircle β₁
      (inTail hA ((c + b) :: hs) a (inNext hA hs (c + b) (neckLoop hA (c + b) ⟨b, by omega⟩))) := by
    refine hβ₁.trans (((sameCircle_joinBelt hA hs hI b c).map _).trans (Eq.subst
      (motive := fun d => SameCircle d _) (ContinuousMap.ext fun u => ?_) (SameCircle.refl _)))
    exact (behindMap_surfaceEquiv a _ _).symm
  have hQ₁ : StandsOn y₁ β₁ fun i =>
      surfaceEquiv (closedValue (builtModel hA) (a :: b :: c :: hs)) (Q i) := by
    refine fun z => (hs₁ _ (standsOn_joinBelt hA hs hI b c v' w') z).trans
      (exists_congr fun i => ?_)
    cases i
    · exact iff_of_eq (congrArg (fun p => z ∈ connectedComponent p)
        ((behindMap_surfaceEquiv a _ _).trans (congrArg _ hq)))
    · exact iff_of_eq (congrArg (fun p => z ∈ connectedComponent p)
        ((behindMap_surfaceEquiv a _ _).trans (congrArg _ hq')))
  obtain ⟨y₂, β₂, hy₂, hβ₂, hc₂⟩ :=
    exists_joinCast (hI := hI) (hι := hι) (H := H) a (c + b) hs (Nat.add_assoc c b a)
  refine hasSquareOver_of_cells (.join a b (c :: hs)) (.join (b + a) c hs) hy₁ hy₂
    (StandardSquare.edges_chain _ a b c hs) (StandardSquare.chain_split _ a b c hs)
    (StandardSquare.chain_join_split _ a b c hs) (StandardSquare.chain_join_split' _ a b c hs)
    (a := inHead hA hs (neckLoop hA (c + (b + a)) ⟨b + a, by omega⟩))
    (b := inHead hA hs (neckLoop hA (c + (b + a)) ⟨a, by omega⟩))
    (sameCircle_joinBelt hA hs hI (b + a) c).symm hβ₂.symm ?_ ?_
    (apart_neckLoop hA hs _ _) ?_ hQ₁
  · exact (carried_join_neckLoop hA (b + a) c hs ⟨a, by omega⟩).congr
      (sameCircle_joinBelt hA (c :: hs) hI a b).symm (.refl _)
  · exact (hc₂ ⟨b, by omega⟩).congr hβ.symm (.refl _)
  · refine fun z => (standsOn_joinBelt hA (c :: hs) hI a b v w z).trans (exists_congr fun i => ?_)
    cases i
    · show z ∈ connectedComponent _ ↔ z ∈ connectedComponent (surfaceEquiv _ (P false))
      rw [← hv]
      rfl
    · show z ∈ connectedComponent _ ↔ z ∈ connectedComponent (surfaceEquiv _ (P true))
      rw [← hw]
      rfl

end BordismPresentation.StandardPiece
