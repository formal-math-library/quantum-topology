/-
The bimodule of a minimum is a graded type DA bimodule.
-/
import Canon.Lemmas.BorderedKnot.MinimumCancellation
import Canon.Lemmas.BorderedKnot.MinimumFirstBimodule

/-!
# The bimodule of a minimum

By induction on the position: the minimum at `c + 1` is, up to the names of the generators, what
remains of the minimum at `c` with two crossings above it after the pairs are cancelled.  Flatness
and the swap operation go along.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.minimum_isDABimodule`: the laws.
* `BorderedKnot.minimum_isGradedBy`: the grading by the arcs.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations MinimumStack

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S S₂ : Finset ℕ}

namespace DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {T₂ T₁ : Finset ℕ}

/-- A renaming of the generators keeps the laws of a type DA bimodule. -/
theorem IsDABimodule.of_equiv {X Y : DAOperations m₂ k₂ T₂ m₁ k₁ T₁} (hX : X.IsDABimodule)
    (e : X.Gen ≃ Y.Gen) (hleft : ∀ g, Y.left (e g) = X.left g)
    (hright : ∀ g, Y.right (e g) = X.right g) (hmas : ∀ g, Y.maslov (e g) = X.maslov g)
    (halex : ∀ g, Y.alexander (e g) = X.alexander g)
    (hop : ∀ g as h, Y.op (e g) as (e h) = X.op g as h) : Y.IsDABimodule := by
  have hrel : ∀ g as h, Y.relation (e g) as (e h) = X.relation g as h := fun g as h => by
    simp only [relation, hop]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e.sum_comp]
    simp only [hop]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x as y b hb
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hop] at hb
    rw [hleft, hleft]
    exact hX.outgoing x as y b hb
  · intro x as y hne
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hop] at hne
    rw [hright, hright]
    exact hX.incoming x as y hne
  · intro x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [hop, hright, hleft]
    exact hX.unit_self x
  · intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hop, hright]
    exact hX.unit_other x y fun h => hxy (congrArg e h)
  · intro x as y hl hs
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hop]
    exact hX.unit_among x as y hl hs
  · intro x as y b hb
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hop] at hb
    rw [hmas, hmas]
    exact hX.maslov_op x as y b hb
  · intro x as y b hb
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hop] at hb
    rw [halex, halex]
    exact hX.alexander_op x as y b hb
  · intro x as y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hrel]
    exact hX.structure_eq x as y

end DAOperations

/-- The points below a minimum come from those above it by moving up. -/
theorem mem_minimumPoints {c t : ℕ} : t ∈ minimumPoints c S ↔ shiftUp c t ∈ S := by
  simp only [minimumPoints_eq_image, Finset.mem_image, Finset.mem_erase, shiftUp]
  constructor
  · rintro ⟨s, ⟨h1, h2, hs⟩, rfl⟩
    split_ifs at * <;> first
      | exact hs
      | (exfalso; omega)
      | rwa [show s - 2 + 2 = s by omega]
  · intro h
    split_ifs at h with ht
    · exact ⟨t, ⟨by omega, by omega, h⟩, if_pos ht⟩
    · exact ⟨t + 2, ⟨by omega, by omega, h⟩, by rw [if_neg (by omega)]; omega⟩

/-- The points below do not change on the way up through the two crossings. -/
theorem minimumPoints_innerPoints (p : ℕ) :
    minimumPoints p (innerPoints p S) = minimumPoints (p + 1) S := by
  ext t
  simp only [mem_minimumPoints, mem_image_swap, shiftUp]
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> first
    | exact Iff.rfl
    | (exfalso; omega)
    | (rw [show t = p by omega])

/-- The two crossings keep the upward points among those of the slice. -/
theorem innerPoints_subset {p : ℕ} (hS : S ⊆ Finset.Icc 1 m) (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) :
    innerPoints p S ⊆ Finset.Icc 1 m := fun t ht => by
  rw [mem_image_swap, mem_image_swap] at ht
  have := swap_mem_Icc (by omega) hm (swap_mem_Icc (i := p) hp (by omega) (hS ht))
  simpa [Equiv.swap_apply_self] using this

/-- One leg of the minimum before the two crossings points up. -/
theorem innerPoints_legs {p : ℕ} (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S) :
    p ∈ innerPoints p S ↔ p + 1 ∉ innerPoints p S := by
  rw [mem_image_swap, mem_image_swap, mem_image_swap, mem_image_swap,
    Equiv.swap_apply_of_ne_of_ne (show p ≠ p + 1 by omega) (show p ≠ p + 1 + 1 by omega),
    Equiv.swap_apply_left, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (show p + 1 + 1 ≠ p by omega) (show p + 1 + 1 ≠ p + 1 by omega)]
  exact hone

namespace MinimumStack

/-- The next minimum: the generators that remain, named by their preferred states. -/
noncomputable abbrev nextMinimum {p : ℕ}
    (M : DAOperations (m - 2) (k - 1) S₂ m k (innerPoints p S)) :
    DAOperations (m - 2) (k - 1) S₂ m k S :=
  let X := (stack M).cancel (minimumPair (i := p) (S := S) M)
  minimumOf m k S S₂ (p + 1) fun x as y =>
    ∑ g : X.Gen, ∑ h : X.Gen, if X.right g = x.1 ∧ X.right h = y.1 then X.op g as h else 0

variable {p : ℕ}
variable {f : {z : IdemState m k // IsPreferred m p z.1} →
  List (PureElement m k (innerPoints p S)) →
    {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂}

/-- A remaining generator as a generator of the next minimum. -/
def nextGen (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (g : ((stack (inner S f)).cancel Pairs).Gen) :
    (nextMinimum (inner S f)).Gen :=
  ⟨top g.1, isPreferred_top hm ((isUnpaired_iff hp hm g.1).1 g.2)⟩

/-- The remaining generators are the preferred states. -/
theorem nextGen_bijective (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) :
    Function.Bijective (nextGen (f := f) hp hm) := by
  refine ⟨fun g h e => Subtype.ext ?_, fun y => ?_⟩
  · exact unpaired_ext ((isUnpaired_iff hp hm g.1).1 g.2) ((isUnpaired_iff hp hm h.1).1 h.2)
      (congrArg Subtype.val e)
  · obtain ⟨g, hg, ht⟩ := exists_unpaired (f := f) hp y.1 y.2
    exact ⟨⟨g, (isUnpaired_iff hp hm g).2 hg⟩, Subtype.ext ht⟩

/-- The operations of the next minimum as sums. -/
theorem nextMinimum_op_eq (M : DAOperations (m - 2) (k - 1) S₂ m k (innerPoints p S))
    (x : (nextMinimum M).Gen) (as : List (PureElement m k S)) (y : (nextMinimum M).Gen) :
    (nextMinimum M).op x as y =
      ∑ g : ((stack M).cancel (minimumPair (i := p) (S := S) M)).Gen,
        ∑ h : ((stack M).cancel (minimumPair (i := p) (S := S) M)).Gen,
          if ((stack M).cancel (minimumPair (i := p) (S := S) M)).right g = x.1 ∧
              ((stack M).cancel (minimumPair (i := p) (S := S) M)).right h = y.1
          then ((stack M).cancel (minimumPair (i := p) (S := S) M)).op g as h else 0 :=
  rfl

/-- The remaining generators are fixed by their states above. -/
theorem cancel_right_injective (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) :
    Function.Injective ((stack (inner S f)).cancel Pairs).right := fun _ _ e =>
  (nextGen_bijective (f := f) hp hm).1 (Subtype.ext e)

/-- The operations of the next minimum are those that remain. -/
theorem nextMinimum_op (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m)
    (g h : ((stack (inner S f)).cancel Pairs).Gen) (as : List (PureElement m k S)) :
    (nextMinimum (inner S f)).op (nextGen hp hm g) as (nextGen hp hm h) =
      ((stack (inner S f)).cancel Pairs).op g as h := by
  rw [nextMinimum_op_eq]
  refine (Finset.sum_eq_single g (fun g' _ hne => Finset.sum_eq_zero fun h' _ =>
    if_neg fun hh => hne (cancel_right_injective hp hm hh.1)) (fun hn => ?_)).trans ?_
  · exact absurd (Finset.mem_univ g) hn
  refine (Finset.sum_eq_single h (fun h' _ hne =>
    if_neg fun hh => hne (cancel_right_injective hp hm hh.2)) (fun hn => ?_)).trans ?_
  · exact absurd (Finset.mem_univ h) hn
  exact if_pos ⟨rfl, rfl⟩

/-- The recursion of the definition: the model at `p + 1` is what remains of the model at `p`
below the two crossings. -/
theorem minimum_succ (p : ℕ) (hp : 1 ≤ p) :
    reducedMinimumOver m k S₂ (p + 1) S =
      nextMinimum (reducedMinimumOver m k S₂ p (innerPoints p S)) := by
  obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
  have e : reducedMinimumOp m k S₂ (i + 1 + 1) S = fun x as y =>
      ((stack (inner S (reducedMinimumOp m k S₂ (i + 1) (innerPoints (i + 1) S)))).cancel Pairs).op
        ⟨remainingGen x, remainingGen_unpaired x⟩ as
        ⟨remainingGen y, remainingGen_unpaired y⟩ := by
    rw [reducedMinimumOp]
  show minimumOf m k S S₂ (i + 1 + 1) (reducedMinimumOp m k S₂ (i + 1 + 1) S) = _
  rw [e]
  have eta : ∀ M : DAOperations (m - 2) (k - 1) S₂ m k (innerPoints (i + 1) S),
      nextMinimum M = minimumOf m k S S₂ (i + 1 + 1) (nextMinimum M).op := fun _ => rfl
  refine Eq.trans ?_ (eta _).symm
  refine congrArg (minimumOf m k S S₂ (i + 1 + 1))
    (funext fun x => funext fun as => funext fun y => ?_)
  have key := nextMinimum_op (f := reducedMinimumOp m k S₂ (i + 1) (innerPoints (i + 1) S))
    hp x.2.1.2 ⟨remainingGen x, remainingGen_unpaired x⟩
    ⟨remainingGen y, remainingGen_unpaired y⟩ as
  have hx : ∀ (z : {z : IdemState m k // IsPreferred m (i + 1 + 1) z.1}) (hm : i + 1 + 1 + 1 ≤ m),
      nextGen (f := reducedMinimumOp m k S₂ (i + 1) (innerPoints (i + 1) S)) hp hm
        ⟨remainingGen z, remainingGen_unpaired z⟩ = z :=
    fun _ _ => Subtype.ext rfl
  rw [hx, hx] at key
  show _ = (nextMinimum (inner S (reducedMinimumOp m k S₂ (i + 1)
    (innerPoints (i + 1) S)))).op x as y
  exact key.symm

/-- The step of the induction. -/
theorem nextMinimum_laws (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (hone : p + 1 ∈ S ↔ p + 1 + 1 ∉ S)
    (hA : (positiveCrossing m k (betweenPoints p S) (p + 1)).IsDABimodule)
    (hB : (positiveCrossing m k S p).IsDABimodule) (hM : (inner S f).IsDABimodule)
    (hflat : IsFlatMinimum p (inner S f)) (hswap : HasSwap p (inner S f)) :
    (nextMinimum (inner S f)).IsDABimodule ∧
      IsFlatMinimum (p + 1) (nextMinimum (inner S f)) ∧
        HasSwap (p + 1) (nextMinimum (inner S f)) := by
  have hX := stack_isDABimodule hp hm hA hB hM
  have hP := isCancellable hp hm hM hX hflat hswap
  let e := Equiv.ofBijective _ (nextGen_bijective (f := f) (S := S) hp hm)
  refine ⟨(hP.isDABimodule_cancel hX).of_equiv e (fun g => ?_) (fun g => rfl) (fun g => ?_)
    (fun g => ?_) (fun g as h => nextMinimum_op hp hm g h as), fun x as y b hb => ?_, ?_⟩
  · exact (left_unpaired hp hm ((isUnpaired_iff hp hm g.1).1 g.2)).symm
  · exact (unpaired_gradings hone ((isUnpaired_iff hp hm g.1).1 g.2)).1.symm
  · exact (unpaired_gradings hone ((isUnpaired_iff hp hm g.1).1 g.2)).2.symm
  · obtain ⟨g, rfl⟩ := e.surjective x
    obtain ⟨h, rfl⟩ := e.surjective y
    rw [show (nextMinimum (inner S f)).op (e g) as (e h) = _ from nextMinimum_op hp hm g h as]
      at hb
    exact cancel_flat hp hm hflat hP g as h b hb
  · intro x y h1 h2 h3 e₁ e₂ he₁ he₂ h4 h5 h6 h7
    obtain ⟨g, rfl⟩ := e.surjective x
    obtain ⟨h, rfl⟩ := e.surjective y
    rw [show (nextMinimum (inner S f)).op (e g) [e₁, e₂] (e h) = _ from
      nextMinimum_op hp hm g h _,
      show (nextMinimum (inner S f)).left (e g) = ((stack (inner S f)).cancel Pairs).left g from
        (left_unpaired hp hm ((isUnpaired_iff hp hm g.1).1 g.2)).symm]
    exact cancel_swap hp hm hM hX hflat hswap g h h1 h2 h3 e₁ e₂ he₁ he₂ h4 h5 h6 h7

end MinimumStack

open MinimumQuotient MinimumVertex in
/-- A leftmost minimum is flat. -/
theorem minimum_one_flat (h12 : 1 ∈ S ↔ 1 + 1 ∉ S) :
    IsFlatMinimum 1 (reducedMinimumOver m k (minimumPoints 1 S) 1 S) := fun x as y b hb => by
  obtain ⟨a, l, rfl, hf, -, hs, -, -, hw, hg⟩ := firstMinimum_coeff (x := x) (y := y) hb
  obtain ⟨hleg, -⟩ := spells_balance (dn_notMem h12) (values_ofState _ x.1.1).2 hs
  refine ⟨?_, fun t ht => ?_⟩
  · rcases legs (decide (2 ∈ S)) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at hleg <;>
      first | exact hleg | exact hleg.symm
  · have h1 := (Finset.mem_Icc.1 ht).1
    rw [totalWeight_out hf hw hg h1, show shiftUp 1 t = t + 2 by simp [shiftUp]; omega]

open MinimumQuotient MinimumVertex in
/-- A leftmost minimum has the swap operation. -/
theorem minimum_one_swap : HasSwap 1 (reducedMinimumOver m k (minimumPoints 1 S) 1 S) := by
  intro x y h1 h2 h3 e₁ e₂ he₁ he₂ h4 h5 h6 h7
  change coeff ((firstMinimum m k (minimumPoints 1 S) S).op x (e₁ :: [e₂]) y) _ = 1
  have hx : 2 ∈ x.1.1 ∧ 0 ∉ x.1.1 := ⟨h1, h2⟩
  have hy : y.1.1 = insert 0 (x.1.1.erase 2) := h3
  have hbelow : belowMinimum y.1 y.2 = belowMinimum x.1 x.2 := by
    refine Subtype.ext (congrArg (Finset.image (mergeInterval 1)) ?_)
    rw [if_pos (show (1 : ℕ) + 1 ∈ x.1.1 from hx.1),
      if_neg (show (1 : ℕ) + 1 ∉ y.1.1 by rw [hy]; simp), hy]
    ext v
    simp
    grind
  have hspell : Spells (decide (2 ∈ S)) (ofState (decide (2 ∈ S)) x.1.1) [e₁, e₂] := by
    by_cases hr : 2 ∈ S
    · exact ⟨.boundaryLC, Or.inr ⟨.innerC, by simp [edgeOf, edge, ofState, hr, hx.2, he₁.1, he₁.2],
        by simp [IsBoundary], by simp [edgeOf, edge, hr, he₂.1, he₂.2], trivial⟩⟩
    · exact ⟨.boundaryR, Or.inr ⟨.power 0,
        by simp [edgeOf, edge, ofState, hr, hx.2, he₁.1, he₁.2],
        by simp [IsBoundary], by simp [edgeOf, edge, hr, he₂.1, he₂.2], trivial⟩⟩
  refine (congrArg (coeff · _) ((firstMinimum_op_cons x y e₁ [e₂]).trans
    (if_pos ⟨⟨⟨h4, h6.symm, rfl⟩, by simp [he₁.2, he₂.2], by simp⟩, h7.symm, hspell⟩))).trans ?_
  have hW : outWeight [e₁, e₂] = fun _ => 0 := by
    funext t
    simp [outWeight, he₁.1, he₂.1]
  have hG : outGens [e₁, e₂] = ∅ := by simp [outGens, he₁.2, he₂.2]
  rw [hbelow]
  refine (congrArg (fun o => coeff (ofOption o) _) ((congrArg₂ (PureElement.ofData _ _) hW hG).trans
    (PureElement.ofData_self (PureElement.idem (belowMinimum x.1 x.2))))).trans ?_
  exact Finsupp.single_eq_same

/-- The laws of a minimum, flatness and the swap operation. -/
theorem minimum_laws
    (hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule) :
    ∀ c, 1 ≤ c → c + 1 ≤ m → ∀ S, S ⊆ Finset.Icc 1 m → (c ∈ S ↔ c + 1 ∉ S) →
      (reducedMinimumOver m k (minimumPoints c S) c S).IsDABimodule ∧
        IsFlatMinimum c (reducedMinimumOver m k (minimumPoints c S) c S) ∧
          HasSwap c (reducedMinimumOver m k (minimumPoints c S) c S) := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ p ih =>
    intro _ hm S hS hone
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact ⟨minimum_one_isDABimodule hS hm hone, minimum_one_flat hone, minimum_one_swap⟩
    · obtain ⟨h1, h2, h3⟩ := ih hp (by omega) (innerPoints p S) (innerPoints_subset hS hp hm)
        (innerPoints_legs hone)
      rw [minimumPoints_innerPoints] at h1 h2 h3
      rw [minimum_succ p hp]
      obtain ⟨f, hf⟩ := exists_eq_minimumOf m k (minimumPoints (p + 1) S) p (innerPoints p S)
      rw [hf] at h1 h2 h3 ⊢
      exact nextMinimum_laws hp hm hone (hcross _ _ (by omega) hm)
        (hcross _ _ hp (by omega)) h1 h2 h3

/-- The two ends of a minimum are joined, the other points go straight through. -/
theorem minimum_isOrientedMatching {c : ℕ} (hc : 1 ≤ c) (hm : c + 1 ≤ m)
    (hone : c ∈ S ↔ c + 1 ∉ S) :
    IsOrientedMatching (m - 2) (minimumPoints c S) m S (minimumArcs c) := by
  rintro (t | t) hp
  · simp only [boundaryPoints, Finset.inl_mem_disjSum, Finset.mem_Icc] at hp
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [minimumArcs, Sum.elim_inl, Sum.elim_inr, boundaryPoints, Finset.inr_mem_disjSum,
        Finset.mem_Icc, IsUpward, mem_minimumPoints, shiftUp]
    · split_ifs <;> omega
    · split_ifs <;> first | (exfalso; omega) | simp
    · exact fun h => nomatch h
    · simp
  · simp only [boundaryPoints, Finset.inr_mem_disjSum, Finset.mem_Icc] at hp
    by_cases h1 : t = c
    · subst h1
      simp [minimumArcs, boundaryPoints, IsUpward, hone]
      omega
    by_cases h2 : t = c + 1
    · subst h2
      simp [minimumArcs, boundaryPoints, IsUpward, hone]
      omega
    have e : shiftUp c (if t < c then t else t - 2) = t := by
      simp only [shiftUp]; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [minimumArcs, Sum.elim_inr, Sum.elim_inl, h1, h2, if_false, e, boundaryPoints,
        Finset.inl_mem_disjSum, Finset.mem_Icc, IsUpward, mem_minimumPoints]
    · split_ifs <;> omega
    · exact fun h => nomatch h
    · simp

/-- The bimodule of a minimum is a type DA bimodule. -/
theorem minimum_isDABimodule
    (hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule)
    {c : ℕ} (hc : 1 ≤ c) (hm : c + 1 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (hone : c ∈ S ↔ c + 1 ∉ S) : (reducedMinimumOver m k (minimumPoints c S) c S).IsDABimodule :=
  (minimum_laws hcross c hc hm S hS hone).1

/-- The bimodule of a minimum is flat. -/
theorem minimum_flat
    (hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule)
    {c : ℕ} (hc : 1 ≤ c) (hm : c + 1 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (hone : c ∈ S ↔ c + 1 ∉ S) : IsFlatMinimum c (reducedMinimumOver m k (minimumPoints c S) c S) :=
  (minimum_laws hcross c hc hm S hS hone).2.1

/-- The bimodule of a minimum is graded by its one-manifold. -/
theorem minimum_isGradedBy
    (hcross : ∀ (T : Finset ℕ) (i : ℕ), 1 ≤ i → i + 1 ≤ m →
      (positiveCrossing m k T i).IsDABimodule)
    {c : ℕ} (hc : 1 ≤ c) (hm : c + 1 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (hone : c ∈ S ↔ c + 1 ∉ S) :
    (reducedMinimumOver m k (minimumPoints c S) c S).IsGradedBy (minimumArcs c) := by
  refine ⟨minimum_isOrientedMatching hc hm hone,
    (minimum_isDABimodule hcross hc hm hS hone).maslov_op, fun _ _ => 0, fun _ _ _ => rfl,
    fun g => ?_, fun g as h b hb p hp => ?_⟩
  · obtain ⟨f, hf⟩ := exists_eq_minimumOf m k (minimumPoints c S) c S
    have : (reducedMinimumOver m k (minimumPoints c S) c S).alexander g = 0 := by
      revert g
      rw [hf]
      exact fun _ => rfl
    simpa using this
  obtain ⟨hcap, hthrough⟩ := minimum_flat hcross hc hm hS hone g as h b hb
  rcases p with t | t
  · have ht := Finset.inl_mem_disjSum.1 hp
    simp only [minimumArcs, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add, add_zero,
      hthrough t ht, if_congr (mem_minimumPoints (S := S) (c := c) (t := t)) rfl rfl]
  · simp only [boundaryPoints, Finset.inr_mem_disjSum, Finset.mem_Icc] at hp
    by_cases h1 : t = c
    · subst h1
      simp only [minimumArcs, Sum.elim_inr, if_true, mul_zero, zero_add, add_zero, ← hcap]
      by_cases hm' : t ∈ S
      · simp [hm', hone.1 hm']
      · simp [hm', show t + 1 ∈ S from not_not.1 fun hn => hm' (hone.2 hn)]
    by_cases h2 : t = c + 1
    · subst h2
      simp only [minimumArcs, Sum.elim_inr, h1, if_false, if_true, mul_zero, zero_add, add_zero,
        ← hcap]
      by_cases hm' : c ∈ S
      · simp [hm', hone.1 hm']
      · simp [hm', show c + 1 ∈ S from not_not.1 fun hn => hm' (hone.2 hn)]
    have e : shiftUp c (if t < c then t else t - 2) = t := by
      simp only [shiftUp]; split_ifs <;> omega
    simp only [minimumArcs, Sum.elim_inl, Sum.elim_inr, h1, h2, if_false, mul_zero, zero_add,
      add_zero, hthrough (if t < c then t else t - 2)
        (Finset.mem_Icc.2 (by split_ifs <;> omega)), e,
      if_congr (mem_minimumPoints (S := S) (c := c) (t := if t < c then t else t - 2)) rfl rfl]

end BorderedKnot
