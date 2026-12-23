/-
Turnbacks stacked on the complexes of long words of crossings lie deep.
-/
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.BarNatan.JonesWenzl.StackEntries
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.BarNatan.JonesWenzl.SlotSplitting
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexAssoc
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexUnits
import Canon.Lemmas.BarNatan.JonesWenzl.StackDiagrams
import Canon.Lemmas.TemperleyLieb.PairSum

/-!
# Depth

A crossing family gives every neighbouring pair of strands a complex which is an extension of two
shifted smoothings, both within the bounds `Within σ 0 0`.  For a word of crossings,
`HasDepth W A B` says that a turnback `X` in degree `r` stacked on the complex of `W` has a model
within the bounds `A - r` and `B + σ s - #Loop`, where `s` is the shift of `X`.

## Main results

* `BarNatan.CrossingFamily.hasDepth_of_caps`: depth from models for the caps.
* `BarNatan.CrossingFamily.HasDepth.cons`: a crossing on top keeps `A` and costs `n` in `B`.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

open TwistedSum

section Preliminaries

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b c : ℕ} (hc : StepsByOne sh)

/-- A complex with summands in finitely many degrees is bounded above. -/
theorem boundedAbove_of_finite_support {k : ℕ}
    {K : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh}
    (h : {i | Nonempty (K.X i).ι}.Finite) : boundedAbove K := by
  obtain ⟨a, ha⟩ := h.bddAbove
  refine ⟨a, fun i hi => ?_⟩
  have : IsEmpty (K.X i).ι := ⟨fun x => absurd (ha ⟨x⟩) (not_le.2 hi)⟩
  exact isZero_mat_of_isEmpty _

/-- A summand of a stack is the stack of summands of the two factors. -/
theorem exists_summand_stackComplex
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y) (r : ℤ) (z : ((stackComplex hc X Y hX hY).X r).ι) :
    ∃ (p : ℤ) (x : (X.X p).ι) (q : ℤ) (y : (Y.X q).ι), r = p + q ∧
      ((stackComplex hc X Y hX hY).X r).X z = stackObj ((X.X p).X x) ((Y.X q).X y) := by
  obtain ⟨z, hz⟩ := z
  refine ⟨(z 0).1, (z 0).2, (z 1).1, (z 1).2, by rw [← hz, Fin.sum_univ_two], ?_⟩
  exact congrArg (stackOp a b c R).obj (funext fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl)

/-- **A fixed complex stacked on a complex with a model has a model.** -/
theorem HasModel.stackBot {G : ℤ → ShiftedDotted R (a + b) → Prop}
    {G' : ℤ → ShiftedDotted R (a + c) → Prop}
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y) (hXf : {i | Nonempty (X.X i).ι}.Finite)
    (hG : ∀ i x j Z, G j Z → G' (i + j) (stackObj ((X.X i).X x) Z)) (h : HasModel G Y) :
    HasModel G' (stackComplex hc X Y hX hY) := by
  obtain ⟨Y', ⟨e⟩, hf, hb⟩ := h
  have hY' := boundedAbove_of_finite_support hf
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc hX hY
      hX hY' ⟨HomotopyEquiv.refl X⟩ ⟨e⟩
  refine (HasModel.self (finite_support_stackComplex hc hX hY' hXf hf)
    fun r z => ?_).of_homotopyEquiv E.symm
  obtain ⟨i, x, j, y, hr, hz⟩ := exists_summand_stackComplex hc hX hY' r z
  rw [hz, hr]
  exact hG i x j _ (hb j y)

end Preliminaries

variable {R : Type} [CommRing R]

/-- A diagram with more bottom than top points has an arc between two bottom points. -/
theorem exists_inl_inl_of_lt {m p : ℕ} (D : TemperleyLiebB.Diagram m p) (h : p < m) :
    ∃ i j, D.1 (Sum.inl i) = Sum.inl j := by
  by_contra hno
  push Not at hno
  have hg : ∀ i, ∃ j, D.1 (Sum.inl i) = Sum.inr j := fun i => by
    rcases hi : D.1 (Sum.inl i) with j | j
    · exact absurd hi (hno i j)
    · exact ⟨j, rfl⟩
  choose g hg using hg
  have : Function.Injective g := fun i i' e => by
    have : D.1 (D.1 (Sum.inl i)) = D.1 (D.1 (Sum.inl i')) := by rw [hg, hg, e]
    rwa [D.2.1, D.2.1, Sum.inl.injEq] at this
  have := Fintype.card_le_of_injective g this
  simp only [Fintype.card_fin] at this
  omega

/-- A smoothing within the bounds `A` and `B` that turns back. -/
def Deep (σ A B : ℤ) {n : ℕ} (r : ℤ) (X : ShiftedDotted R (n + n)) : Prop :=
  Within σ A B r X ∧ HasTurnback (Smoothing.toDiagram (m := n) (n := n) X.smoothing)

/-- Weaker bounds. -/
theorem Deep.mono {σ A B A' B' r : ℤ} {n : ℕ} {X : ShiftedDotted R (n + n)}
    (h : Deep σ A B r X) (hA : A' ≤ A) (hB : B' ≤ B) : Deep σ A' B' r X :=
  ⟨h.1.mono hA hB, h.2⟩

/-- A shifted smoothing `O{s}` in degree `r ≤ 0` is light: `σ s` covers its circles and those it
closes on top of any diagram. -/
def Light (σ : ℤ) {n : ℕ} (r : ℤ) (X : ShiftedDotted R (n + n)) : Prop :=
  r ≤ 0 ∧ ∀ {m : ℕ} (D : TemperleyLiebB.Diagram m n),
    (D.loops X.smoothing.toDiagram : ℤ) + X.smoothing.loopCount ≤ σ * X.shift

/-- A light smoothing is within the bounds `0`, `0`. -/
theorem Light.within {σ : ℤ} {n : ℕ} {r : ℤ} {X : ShiftedDotted R (n + n)} (h : Light σ r X) :
    Within σ 0 0 r X :=
  ⟨by have := h.1; omega, by have := h.2 (TemperleyLiebB.Diagram.id n); omega⟩

/-- A light smoothing on a smoothing within the bounds `0`, `0` is within them. -/
theorem Light.within_stackObj {σ : ℤ} {a n : ℕ} {r r' : ℤ} {U : ShiftedDotted R (n + n)}
    {Y : ShiftedDotted R (a + n)} (h : Light σ r U) (hY : Within σ 0 0 r' Y) :
    Within σ 0 0 (r + r') (stackObj U Y) := by
  refine ⟨by have := h.1; have := hY.1; omega, ?_⟩
  rw [shift_stackObj, loopCount_stackObj, mul_add]
  have := h.2 (Smoothing.toDiagram (m := a) (n := n) Y.smoothing)
  have := hY.2
  omega

/-- A generator closes at most one loop on top of a diagram. -/
theorem loops_cupCap_le {m n i : ℕ} (h : i + 1 < n) (D : TemperleyLiebB.Diagram m n) :
    D.loops (TemperleyLiebB.Diagram.cupCap i h) ≤ 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  have hj : i ≤ p := by omega
  obtain ⟨h₁, h₂⟩ := TemperleyLiebB.Diagram.capAt_comp_cupAt i hj
  have h₃ := TemperleyLiebB.Diagram.loops_assoc D (TemperleyLiebB.Diagram.capAt i hj)
    (TemperleyLiebB.Diagram.cupAt i hj)
  have h₄ : (D.comp (TemperleyLiebB.Diagram.capAt i hj)).loops
      (TemperleyLiebB.Diagram.cupAt i hj) = 0 := by
    rw [← TemperleyLiebB.Diagram.loops_flip, TemperleyLiebB.Diagram.cupAt,
      TemperleyLiebB.Diagram.flip_flip]
    exact (TemperleyLiebB.capAtPartner_stack_spec hj (TemperleyLiebB.Diagram.isPairing _)).2.2
  have h₅ : D.loops (TemperleyLiebB.Diagram.capAt i hj) ≤ 1 := by
    obtain ⟨g, -, hg⟩ := TemperleyLiebB.exists_stack_capAtPartner hj D.isPairing
    refine le_of_eq_of_le (congrArg Prod.snd hg) ?_
    dsimp only
    split_ifs <;> simp
  rw [h₁, h₂, h₄, zero_add] at h₃
  omega

/-- The complexes of the crossings of neighbouring strands, each an extension of two light
shifted smoothings. -/
structure CrossingFamily (R : Type) [CommRing R] (sh : ComplexShape ℤ) (σ : ℤ) (n : ℕ) where
  /-- The complex of the crossing. -/
  cx : Fin (n - 1) → HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh
  /-- It is bounded above. -/
  bdd : ∀ i, boundedAbove (cx i)
  /-- It is an extension of two shifted smoothings. -/
  ext : ∀ i, ∃ (r₀ r₁ : ℤ) (U₀ U₁ : ShiftedDotted R (n + n)), Light σ r₀ U₀ ∧
    Light σ r₁ U₁ ∧ Nonempty (Splitting (oneSummand sh r₀ U₀) (oneSummand sh r₁ U₁) (cx i))

namespace CrossingFamily

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {σ : ℤ} {n : ℕ}
  (K : CrossingFamily R sh σ n) (hc : StepsByOne sh)

/-- The complex of a word, with the fact that it is bounded above. -/
def wordData : List (Fin (n - 1)) →
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh // boundedAbove C}
  | [] => ⟨diagramComplex R sh (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)),
      boundedAbove_diagramComplex R sh _⟩
  | i :: w => ⟨stackComplex hc (K.cx i) (wordData w).1 (K.bdd i) (wordData w).2,
      boundedAbove_stackComplex hc _ _⟩

/-- The complex of a word of crossings, the first letter on top. -/
def word (w : List (Fin (n - 1))) : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh :=
  (K.wordData hc w).1

/-- The complex of a word is bounded above. -/
theorem boundedAbove_word (w : List (Fin (n - 1))) : boundedAbove (K.word hc w) :=
  (K.wordData hc w).2

/-- A turnback in degree `r` with shift `s` on the complex of `W` has a model of turnbacks within
`A - r` and `B + σ s - #Loop`. -/
def HasDepth (W : List (Fin (n - 1))) (A B : ℤ) : Prop :=
  ∀ (r : ℤ) (X : ShiftedDotted R (n + n)),
    HasTurnback (Smoothing.toDiagram (m := n) (n := n) X.smoothing) →
    HasModel (Deep σ (A - r) (B + (σ * X.shift - X.smoothing.loopCount)))
      (stackComplex hc (oneSummand sh r X) (K.word hc W) (boundedAbove_oneSummand r X)
        (K.boundedAbove_word hc W))

/-- **Depth from the caps.**  If every cap on the complex of `W` has a model within `A` and `B`,
the word has depth `A`, `B - n`. -/
theorem hasDepth_of_caps {W : List (Fin (n - 1))} {A B : ℤ}
    (h : ∀ (i : ℕ) (hi : i + 1 < n), HasModel (Within σ A B)
      (stackComplex hc (diagramComplex R sh (Smoothing.ofDiagram (capDiagram n i hi)))
        (K.word hc W) (boundedAbove_diagramComplex R sh _) (K.boundedAbove_word hc W))) :
    K.HasDepth hc W A (B - n) := by
  intro r X hX
  obtain ⟨i, hi, Z, hs, hl, ⟨e⟩⟩ := exists_iso_stack_capDiagram X hX.both.1
  obtain ⟨f⟩ := nonempty_stack_oneSummand hc r 0 Z
    (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) 0)
  let f' := f ≪≫ (eqToIso (by rw [add_zero]) : _ ≅ oneSummand sh r _) ≪≫ oneSummandMapIso r e
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_stackComplex hc
      (boundedAbove_oneSummand r Z) (boundedAbove_oneSummand 0 _)) (K.boundedAbove_word hc W)
      (boundedAbove_oneSummand r X) (K.boundedAbove_word hc W) ⟨(HomotopyEquiv.ofIso f')⟩
          ⟨HomotopyEquiv.refl _⟩
  obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := hc) (boundedAbove_oneSummand r Z)
    (boundedAbove_oneSummand 0 (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) 0))
    (K.boundedAbove_word hc W)
  obtain ⟨E₂⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_diagramComplex R sh
      (Smoothing.ofDiagram (capDiagram n i hi))) (K.boundedAbove_word hc W)
      (boundedAbove_oneSummand 0 (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) 0))
          (K.boundedAbove_word hc W) ⟨HomotopyEquiv.ofIso (diagramIsoOneSummand _)⟩
          ⟨HomotopyEquiv.refl _⟩
  have hZ : Within σ (-r) (σ * X.shift - X.smoothing.loopCount) r Z :=
    ⟨le_of_eq (neg_neg r).symm, le_of_eq (by rw [hs, hl])⟩
  refine ((HasModel.stackBot hc (boundedAbove_oneSummand r Z)
    (boundedAbove_stackComplex hc (boundedAbove_oneSummand 0 _) (K.boundedAbove_word hc W))
    (finite_support_oneSummand r Z) (fun p x j Y hY => ?_)
    ((h i hi).of_homotopyEquiv E₂)).of_homotopyEquiv
      (HomotopyEquiv.ofIso α.symm)).of_homotopyEquiv E
  obtain rfl : p = r := x.down
  refine ⟨(within_stackObj hZ hY).mono (le_of_eq (by ring)) ?_, ?_⟩
  · have : ((n - 2 : ℕ) : ℤ) ≤ n := Int.ofNat_le.2 (Nat.sub_le n 2)
    omega
  · obtain ⟨u, v, huv⟩ := exists_inl_inl_of_lt
      (Smoothing.toDiagram (m := n) (n := n - 2) Y.smoothing) (by omega)
    rw [toDiagram_stackObj]
    exact Or.inl ⟨u, v, TemperleyLiebB.stack_inl_of_inl _ _ huv⟩

/-- **A crossing on top** keeps the first bound and costs `n` in the second. -/
theorem HasDepth.cons {W : List (Fin (n - 1))} {A B : ℤ} (h : K.HasDepth hc W A B)
    (i : Fin (n - 1)) : K.HasDepth hc (i :: W) A (B - n) := by
  intro r X hX
  obtain ⟨r₀, r₁, U₀, U₁, h₀, h₁, ⟨s⟩⟩ := K.ext i
  have hend : ∀ (p : ℤ) (U : ShiftedDotted R (n + n)), Within σ 0 0 p U →
      HasModel (Deep σ (A - r) (B - n + (σ * X.shift - X.smoothing.loopCount)))
        (stackComplex hc
          (stackComplex hc (oneSummand sh r X) (oneSummand sh p U)
            (boundedAbove_oneSummand r X) (boundedAbove_oneSummand p U))
          (K.word hc W) (boundedAbove_stackComplex hc _ _) (K.boundedAbove_word hc W)) := by
    intro p U hU
    obtain ⟨f⟩ := nonempty_stack_oneSummand hc r p X U
    obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc (boundedAbove_stackComplex hc
        (boundedAbove_oneSummand r X) (boundedAbove_oneSummand p U)) (K.boundedAbove_word hc W)
      (boundedAbove_oneSummand (r + p) (stackObj X U)) (K.boundedAbove_word hc W)
          ⟨(HomotopyEquiv.ofIso f)⟩ ⟨HomotopyEquiv.refl _⟩
    refine ((h (r + p) (stackObj X U) (hasTurnback_stackObj_of_left X U hX)).of_homotopyEquiv
      E.symm).mono fun j Y hY => hY.mono ?_ ?_
    · have := hU.1
      omega
    · have hXs : Within σ (-r) (σ * X.shift - X.smoothing.loopCount) r X :=
        ⟨le_of_eq (neg_neg r).symm, le_rfl⟩
      have := (within_stackObj hXs hU).2
      omega
  obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := hc) (boundedAbove_oneSummand r X) (K.bdd i)
    (K.boundedAbove_word hc W)
  exact (HasModel.of_splitting (stackSplittingTop hc
    (stackSplittingBot hc s (boundedAbove_oneSummand r₀ U₀) (boundedAbove_oneSummand r₁ U₁)
      (K.bdd i) (boundedAbove_oneSummand r X))
    (boundedAbove_stackComplex hc _ _) (boundedAbove_stackComplex hc _ _)
    (boundedAbove_stackComplex hc _ _) (K.boundedAbove_word hc W))
    (hend r₀ U₀ h₀.within) (hend r₁ U₁ h₁.within)).of_homotopyEquiv (HomotopyEquiv.ofIso α)

/-- Crossings on top of a word: `n` is lost for each. -/
theorem HasDepth.append {W : List (Fin (n - 1))} {A B : ℤ} (h : K.HasDepth hc W A B) :
    ∀ v : List (Fin (n - 1)), K.HasDepth hc (v ++ W) A (B - n * v.length)
  | [] => by simpa using h
  | i :: v => by
    have := (HasDepth.append h v).cons K hc i
    rwa [List.cons_append, List.length_cons, Nat.cast_succ, mul_add, mul_one,
      sub_add_eq_sub_sub]

end CrossingFamily

end BarNatan

end
