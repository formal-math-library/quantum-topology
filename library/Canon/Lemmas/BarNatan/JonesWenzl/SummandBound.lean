/-
Degrees, shifts and circle numbers of the summands of stacked complexes.
-/
import Canon.Khovanov.JonesWenzlProjector.Decategorification
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.StackCurves
import Canon.Lemmas.BarNatan.JonesWenzl.StackFunctors

/-!
# The summands of a stack

Stacking adds the degrees and the shifts of summands, and creates at most as many new circles as
there are points on the seam.  `BarNatan.Within σ A B` is the condition on a summand `O{s}` in
degree `r` that `r ≤ -A` and `σ s - #Loop O ≥ B`.

## Main results

* `BarNatan.loopCount_stack_le`: the circles of a stack.
* `BarNatan.within_stackComplex`: the bounds add up, less the points on the seam.
-/

open CategoryTheory

namespace BarNatan

/-- Joining the pairs of a list closes at most one loop a pair. -/
theorem foldl_joinStep_snd_le {W : Type*} [DecidableEq W] :
    ∀ (L : List (W × W)) (s : (W → W) × ℕ),
      (L.foldl TemperleyLiebB.joinStep s).2 ≤ s.2 + L.length
  | [], _ => le_rfl
  | y :: L, s => by
    refine (foldl_joinStep_snd_le L _).trans ?_
    simp only [TemperleyLiebB.joinStep, List.length_cons]
    split_ifs <;> omega

/-- Stacking two pairings closes at most as many loops as there are points on the seam. -/
theorem stack_snd_le {l m p : ℕ} (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m)
    (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p) : (TemperleyLiebB.stack σ τ).2 ≤ m := by
  have h := foldl_joinStep_snd_le ((List.finRange m).map fun j =>
    ((Sum.inl (Sum.inr j) : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)), Sum.inr (Sum.inl j)))
    (Sum.map σ τ, 0)
  simp only [List.length_map, List.length_finRange, Nat.zero_add] at h
  exact h

variable {a b c : ℕ}

/-- The arcs of a smoothing of a square, as a pairing of the points of its two edges. -/
theorem isPairing_toDiagram (O : Smoothing (a + b)) :
    TemperleyLiebB.IsPairing O.toDiagram.1 ∅ :=
  ⟨O.toDiagram.2.1, fun w => ⟨fun h => absurd h (O.toDiagram.2.2.1 w), fun h => h.elim⟩⟩

/-- **The circles of a stack**: those of the two factors and at most one for every point of the
seam. -/
theorem loopCount_stack_le (O : ∀ i, Smoothing (stackSizes a b c i)) :
    ((stackArcs a b c).smoothing O).loopCount ≤
      (O 0).loopCount + (O 1).loopCount + b := by
  have h := (ArcDiagram.stacking_smoothing (stackArcs a b c) O
    (isPairing_toDiagram (a := a) (b := b) (O 1)) (isPairing_toDiagram (a := b) (b := c) (O 0))
    (boundaryEquiv b c) (boundaryEquiv a b) (boundaryEquiv a c)
    (stackArcs_pair_outer_bottom a b c) (stackArcs_pair_outer_top a b c)
    (stackArcs_pair_lower_top a b c)
    (fun x => ((boundaryEquiv b c).apply_symm_apply _).symm)
    (fun x => ((boundaryEquiv a b).apply_symm_apply _).symm)).1
  have hle := h.trans_le (stack_snd_le _ _)
  simp only [Smoothing.loopCount, ← Nat.card_eq_fintype_card] at hle ⊢
  change Nat.card (Fin 0 ⊕ (Σ i, (O i).Loop) ⊕
    (stackArcs a b c).SubstLoop fun i => (O i).toArcDiagram) ≤ _
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_sigma, Fin.sum_univ_two]
  omega

variable {R : Type} [CommRing R]

/-- A shifted smoothing `O{s}` in degree `r` is within the bounds `A` and `B`: `r ≤ -A` and
`σ s - #Loop O ≥ B`. -/
def Within (σ A B : ℤ) {k : ℕ} (r : ℤ) (X : ShiftedDotted R k) : Prop :=
  r ≤ -A ∧ B ≤ σ * X.shift - (X.smoothing.loopCount : ℤ)

/-- Weaker bounds. -/
theorem Within.mono {σ A B A' B' r : ℤ} {k : ℕ} {X : ShiftedDotted R k}
    (h : Within σ A B r X) (hA : A' ≤ A) (hB : B' ≤ B) : Within σ A' B' r X :=
  ⟨by have := h.1; omega, hB.trans h.2⟩

/-- The bounds of a stack of two shifted smoothings. -/
theorem within_stackObj {σ A A' B B' r r' : ℤ} {X : ShiftedDotted R (b + c)}
    {Y : ShiftedDotted R (a + b)} (hX : Within σ A B r X) (hY : Within σ A' B' r' Y) :
    Within σ (A + A') (B + B' - b) (r + r') (stackObj X Y) := by
  obtain ⟨h₁, h₂⟩ := hX
  obtain ⟨h₁', h₂'⟩ := hY
  refine ⟨by omega, ?_⟩
  have hs : (stackObj X Y).shift = X.shift + Y.shift :=
    Fin.sum_univ_two fun i => (stackSlots X Y i).obj.shift
  have hl : (stackObj X Y).smoothing.loopCount ≤
      X.smoothing.loopCount + Y.smoothing.loopCount + b := loopCount_stack_le _
  rw [hs, mul_add]
  omega

variable {sh : ComplexShape ℤ} (hc : StepsByOne sh)

/-- **The bounds of a stacked complex** are the sums of those of the factors, less the points on
the seam. -/
theorem within_stackComplex {σ A A' B B' : ℤ}
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y) (hXb : ∀ i x, Within σ A B i ((X.X i).X x))
    (hYb : ∀ i y, Within σ A' B' i ((Y.X i).X y)) :
    ∀ r z, Within σ (A + A') (B + B' - b) r (((stackComplex hc X Y hX hY).X r).X z) := by
  rintro r ⟨z, hz⟩
  change Within σ _ _ r ((stackOp a b c R).obj _)
  have e : (stackOp a b c R).obj (fun i => ((stackFamily X Y i).X (z i).1).X (z i).2) =
      stackObj ((X.X (z 0).1).X (z 0).2) ((Y.X (z 1).1).X (z 1).2) :=
    congrArg (stackOp a b c R).obj (funext fun i => match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl)
  rw [e, ← hz, Fin.sum_univ_two]
  exact within_stackObj (hXb _ _) (hYb _ _)

/-- Summands of finitely many degrees stack to summands of finitely many degrees. -/
theorem finite_support_stackComplex
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y) (hXf : {i | Nonempty (X.X i).ι}.Finite)
    (hYf : {i | Nonempty (Y.X i).ι}.Finite) :
    {r | Nonempty ((stackComplex hc X Y hX hY).X r).ι}.Finite := by
  refine ((hXf.prod hYf).image fun p => p.1 + p.2).subset ?_
  rintro r ⟨⟨z, hz⟩⟩
  exact ⟨((z 0).1, (z 1).1), ⟨⟨(z 0).2⟩, ⟨(z 1).2⟩⟩, (Fin.sum_univ_two _).symm.trans hz⟩

end BarNatan
