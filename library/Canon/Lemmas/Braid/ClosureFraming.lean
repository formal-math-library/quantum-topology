/-
The framings of the closures of braid words: a kink on a chosen component.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraid.WordMoves
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.Braid.LabelledExponent
import Canon.Lemmas.Braid.LabelledMarkov
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.ReshetikhinTuraev.LabelledLinking

/-!
# Every framed link is a closed braid with its blackboard framing

The closure of a braid word carries the blackboard framing, whose integer on a component is the
signed number of the crossings of the component with itself.  A stabilisation of the word adds
a kink to the component of the last strand and so changes its framing by `1` or by `-1`, and a
conjugation of the word by a generator is an isotopy of the closure that keeps the framings and
exchanges two neighbouring slots.  Conjugating until a strand of a chosen component is the last
one, and stabilising there, changes the framing of that component alone.  Hence a link that is
the closure of a braid word is, with any integer framings, the closure of a braid word with its
blackboard framing.  By Alexander's theorem every link is the closure of a braid word, so every
framed link in the 3-sphere is the closure of a braid word with its blackboard framing.

The slots of a word are labelled by the components of its closure, and the framing of a
component is read as a weighted exponent sum of the word (`Braid.weightedExponent`): the signed
number of the letters both of whose strands carry the label of the component.

## Main results

* `Braid.linkingMatrix_self_eq_weightedExponent`: the framing of a component of a closed braid
  as a weighted exponent sum.
* `Braid.IsClosedBraidFrom.exists_isotopic_conj`: conjugation by a generator, with the base
  slots of the components.
* `Braid.IsClosedBraidFrom.exists_last_slot`: a slot of a component moved to the last place.
* `Braid.IsClosedBraidFrom.exists_stabilised_labelled`: a kink on the component of the last
  slot.
* `Braid.IsFramedClosure.exists_update_framing`: a framed closure with the framing of one
  component changed by `1` or `-1` is a framed closure.
* `Braid.IsFramedClosure.exists_framing`: a framed closure with any other framings is a framed
  closure.
* `Knot.IntFramedLink.exists_isFramedClosure`: every framed link in the 3-sphere is the closure
  of a braid word with its blackboard framing.
-/

open scoped Manifold

namespace Braid

open ReshetikhinTuraev

variable {n m : ℕ}

/-- The transposition of a letter sends its left slot to its right slot. -/
theorem adjSwap_mk_left (i : Fin (n - 1)) :
    BraidGroup.adjSwap n i ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
  Equiv.swap_apply_left _ _

/-- The transposition of a letter sends its right slot to its left slot. -/
theorem adjSwap_mk_right (i : Fin (n - 1)) :
    BraidGroup.adjSwap n i ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ :=
  Equiv.swap_apply_right _ _

/-- A labelling that is constant on the cycles of a permutation is unchanged by the inverse of
the permutation. -/
theorem labelling_comp_inv {ι : Type*} {p : Equiv.Perm (Fin n)} {lab : Fin n → ι}
    (hlab : ∀ k, lab (p k) = lab k) : lab ∘ ⇑p⁻¹ = lab := by
  funext k
  have h := hlab (p⁻¹ k)
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
  exact h.symm

/-- A labelling that is constant on the cycles of a permutation takes the same value on two
points of one cycle. -/
theorem labelling_eq_of_sameCycle {ι : Type*} {p : Equiv.Perm (Fin n)} {lab : Fin n → ι}
    (hlab : ∀ k, lab (p k) = lab k) {a b : Fin n} (h : p.SameCycle a b) : lab a = lab b := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  rw [← hi]
  clear hi h
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hlab, ← ih]

/-- **The framing of a component of a closed braid as a weighted exponent sum.** Let the slots
of a word be labelled by the components of its closure: the labelling is constant on the cycles
of the permutation of the word and gives the base slot of every component its number. Then
the diagonal entry of the linking matrix of the word at the component `c` is the signed number
of the letters both of whose strands have the label `c`. -/
theorem linkingMatrix_self_eq_weightedExponent {w : List (Fin (n - 1) × Bool)}
    {f : Fin m → Fin n} (hf : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k)
    {lab : Fin n → Fin m} (hlab : ∀ k, lab (strandPerm w k) = lab k) (hlf : ∀ c, lab (f c) = c)
    (c : Fin m) :
    linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)) =
      weightedExponent (fun x y => if x = c ∧ y = c then 1 else 0) w lab := by
  classical
  set ω : Component w → Fin m :=
    Quotient.lift lab fun a b (h : (strandPerm w).SameCycle a b) => labelling_eq_of_sameCycle hlab h
    with hω
  have hωmk : ω ∘ Component.mk w = lab := rfl
  have hiff : ∀ k : Component w, ω k = c ↔ k = Component.mk w (f c) := by
    intro k
    obtain ⟨a, rfl⟩ := Component.mk_surjective w k
    constructor
    · intro h
      obtain ⟨c', hc', -⟩ := hf a
      have h1 : lab a = c' := by rw [← labelling_eq_of_sameCycle hlab hc', hlf]
      have h2 : c' = c := h1.symm.trans h
      rw [h2] at hc'
      exact ((Component.mk_eq_mk_iff w _ _).2 hc').symm
    · intro h
      rw [h]
      exact hlf c
  rw [← hωmk, weightedExponent_eq_sum_linkingMatrix c w ω]
  symm
  refine (Finset.sum_eq_single (Component.mk w (f c))
    (fun k _ hk => Finset.sum_eq_zero fun l _ => if_neg fun h => hk ((hiff k).1 h.1))
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  refine (Finset.sum_eq_single (Component.mk w (f c))
    (fun l _ hl => if_neg fun h => hl ((hiff l).1 h.2))
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  exact if_pos ⟨(hiff _).2 rfl, (hiff _).2 rfl⟩

variable {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **Conjugation by a generator, with the base slots.** The closed braid of a word `w` whose
components start in the slots `f c` is isotopic to the closed braid of the word
`σ j⁻¹ w σ j` whose components start in the slots that the transposition of the letter `j`
exchanges with the slots `f c`. -/
theorem IsClosedBraidFrom.exists_isotopic_conj (h : IsClosedBraidFrom w f L) (j : Fin (n - 1)) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      IsClosedBraidFrom ((j, false) :: (w ++ [(j, true)]))
        (fun c => BraidGroup.adjSwap n j (f c)) L' ∧ L.IsotopicB L' := by
  have h0 : IsClosedBraidFrom (w ++ []) f L := by rwa [List.append_nil]
  obtain ⟨L₁, h1, i1⟩ := h0.exists_isotopic_append (strictLayered_nil _)
    (strictLayered_cancel j true) (strandPerm_cancel j true).symm
  have h1' : IsClosedBraidFrom ((w ++ [(j, true)]) ++ [(j, false)]) f L₁ := by
    rw [List.append_assoc]
    exact h1
  obtain ⟨L₂, h2, i2⟩ := h1'.exists_isotopic_rotate (j, false) (w ++ [(j, true)])
  exact ⟨L₂, h2, i1.trans i2.symm⟩

/-- The permutation of the strands of the word `σ j⁻¹ w σ j`. -/
theorem strandPerm_conj (w : List (Fin (n - 1) × Bool)) (j : Fin (n - 1)) (k : Fin n) :
    strandPerm ((j, false) :: (w ++ [(j, true)])) k =
      BraidGroup.adjSwap n j (strandPerm w (BraidGroup.adjSwap n j k)) := by
  rw [strandPerm_cons, strandPerm_append_singleton]
  rfl

/-- The weighted exponent sum of the word `σ j⁻¹ w σ j`, with the labels carried along the
letter `j`, is that of the word `w`, for a labelling that is constant on the cycles of the
permutation of `w`. -/
theorem weightedExponent_conj {ι : Type*} (φ : ι → ι → ℤ) (w : List (Fin (n - 1) × Bool))
    (j : Fin (n - 1)) {lab : Fin n → ι} (hlab : ∀ k, lab (strandPerm w k) = lab k) :
    weightedExponent φ ((j, false) :: (w ++ [(j, true)])) (lab ∘ BraidGroup.adjSwap n j) =
      weightedExponent φ w lab := by
  have h1 : (lab ∘ BraidGroup.adjSwap n j) ∘ BraidGroup.adjSwap n j = lab := by
    funext k
    simp only [Function.comp_apply, adjSwap_adjSwap]
  rw [weightedExponent_cons, h1, weightedExponent_append, labelling_comp_inv hlab,
    weightedExponent_cons, weightedExponent_nil]
  simp only [Function.comp_apply, adjSwap_mk_left, adjSwap_mk_right, Bool.false_eq_true,
    if_false, if_true]
  ring

/-- **A slot of a component moved to the last place.** Let the slots of a closed braid be
labelled by its components.  If a slot `k` lies `d` places before the last one, the closed
braid is isotopic to the closed braid of a word on the same number of strands, with a labelling
of its slots by the components for which the last slot has the label of `k`, and with the same
weighted exponent sums: the word is conjugated by the generators that carry the slot `k` to the
last place. -/
theorem IsClosedBraidFrom.exists_last_slot (d : ℕ) :
    ∀ {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
      {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
      {lab : Fin n → Fin m}, IsClosedBraidFrom w f L → (∀ k, lab (strandPerm w k) = lab k) →
      (∀ c, lab (f c) = c) → ∀ k : Fin n, k.val + d + 1 = n →
      ∃ (w' : List (Fin (n - 1) × Bool)) (f' : Fin m → Fin n)
        (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
        (lab' : Fin n → Fin m) (k' : Fin n),
        IsClosedBraidFrom w' f' L' ∧ L.IsotopicB L' ∧ (∀ k, lab' (strandPerm w' k) = lab' k) ∧
          (∀ c, lab' (f' c) = c) ∧
          (∀ φ : Fin m → Fin m → ℤ, weightedExponent φ w' lab' = weightedExponent φ w lab) ∧
          lab' k' = lab k ∧ k'.val + 1 = n := by
  induction d with
  | zero =>
    intro w f L lab h hlab hlf k hk
    exact ⟨w, f, L, lab, k, h, Knot.Link.IsotopicB.refl L, hlab, hlf, fun _ => rfl, rfl, hk⟩
  | succ d ih =>
    intro w f L lab h hlab hlf k hk
    obtain ⟨L₁, h1, i1⟩ := h.exists_isotopic_conj (⟨k.val, by omega⟩ : Fin (n - 1))
    have hlab₁ : ∀ x, (lab ∘ BraidGroup.adjSwap n (⟨k.val, by omega⟩ : Fin (n - 1)))
        (strandPerm ((⟨k.val, by omega⟩, false) :: (w ++ [(⟨k.val, by omega⟩, true)])) x) =
        (lab ∘ BraidGroup.adjSwap n (⟨k.val, by omega⟩ : Fin (n - 1))) x := by
      intro x
      rw [Function.comp_apply, strandPerm_conj, adjSwap_adjSwap, hlab]
      rfl
    have hlf₁ : ∀ c, (lab ∘ BraidGroup.adjSwap n (⟨k.val, by omega⟩ : Fin (n - 1)))
        (BraidGroup.adjSwap n (⟨k.val, by omega⟩ : Fin (n - 1)) (f c)) = c := by
      intro c
      rw [Function.comp_apply, adjSwap_adjSwap, hlf]
    obtain ⟨w', f', L', lab', k', h', i', hlab', hlf', hφ, hk', hk'n⟩ :=
      ih h1 hlab₁ hlf₁ (⟨k.val + 1, by omega⟩ : Fin n) (by simp only; omega)
    refine ⟨w', f', L', lab', k', h', i1.trans i', hlab', hlf', fun φ => ?_, ?_, hk'n⟩
    · rw [hφ, weightedExponent_conj φ w _ hlab]
    · rw [hk', Function.comp_apply]
      exact congrArg lab (adjSwap_mk_right (⟨k.val, by omega⟩ : Fin (n - 1)))

/-- **A kink on the component of the last slot.** Let the slots of a closed braid be labelled
by its components.  The closed braid is isotopic to the closed braid of the stabilised word,
on one more strand, with a labelling of its slots by the components for which every weighted
exponent sum has changed by the weight of the pair of labels of the last slot, or by its
opposite for the negative stabilisation. -/
theorem IsClosedBraidFrom.exists_stabilised_labelled {lab : Fin n → Fin m}
    (h : IsClosedBraidFrom w f L) (hlab : ∀ k, lab (strandPerm w k) = lab k)
    (hlf : ∀ c, lab (f c) = c) (k : Fin n) (hk : k.val + 1 = n) (b : Bool) :
    ∃ (w' : List (Fin (n + 1 - 1) × Bool)) (f' : Fin m → Fin (n + 1))
      (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (lab' : Fin (n + 1) → Fin m),
      IsClosedBraidFrom w' f' L' ∧ L.IsotopicB L' ∧ (∀ x, lab' (strandPerm w' x) = lab' x) ∧
        (∀ c, lab' (f' c) = c) ∧
        ∀ φ : Fin m → Fin m → ℤ, weightedExponent φ w' lab' =
          weightedExponent φ w lab + (if b then 1 else -1) * φ (lab k) (lab k) := by
  obtain ⟨L', h', i'⟩ := h.exists_isotopic_stabilised (⟨k.val, by omega⟩ : Fin (n + 1 - 1)) hk b
  set lab' : Fin (n + 1) → Fin m := Fin.snoc (α := fun _ => Fin m) lab (lab k) with hlab'
  have hc : ∀ x : Fin n, lab' x.castSucc = lab x := fun x =>
    Fin.snoc_castSucc (α := fun _ => Fin m) _ _ x
  have hl : lab' (Fin.last n) = lab k := Fin.snoc_last (α := fun _ => Fin m) _ _
  -- the labelling is constant on the cycles of the word with the same letters
  have hlift : ∀ x, lab' (strandPerm (w.map liftLetter) x) = lab' x := by
    rw [forall_strandPerm_iff, BraidGroup.mk_map_liftLetter]
    intro x
    induction x using Fin.lastCases with
    | last => rw [BraidGroup.toPerm_inclSucc_last]
    | cast x =>
      rw [BraidGroup.toPerm_inclSucc_castSucc, hc, hc]
      exact (forall_strandPerm_iff w lab).1 hlab x
  -- and on the cycles of the stabilised word
  have hswap : ∀ y, lab' (BraidGroup.adjSwap (n + 1) (⟨k.val, by omega⟩ : Fin (n + 1 - 1)) y) =
      lab' y := fun y => congrFun (snoc_comp_adjSwap lab k hk) y
  have hstab : ∀ x, lab' (strandPerm (w.map liftLetter ++
      [((⟨k.val, by omega⟩ : Fin (n + 1 - 1)), b)]) x) = lab' x := by
    intro x
    rw [strandPerm_append_singleton, Equiv.Perm.mul_apply, hswap, hlift]
  refine ⟨_, _, L', lab', h', i', hstab, fun c => (hc (f c)).trans (hlf c), fun φ => ?_⟩
  have h1 : weightedExponent φ (w.map liftLetter) lab' = weightedExponent φ w lab :=
    weightedExponent_map_castSucc φ w lab lab' hc
  have e0 : lab' ⟨k.val, by omega⟩ = lab k := hc k
  have e1 : lab' ⟨k.val + 1, by omega⟩ = lab k := by
    rw [← hl]
    exact congrArg lab' (Fin.ext hk)
  rw [weightedExponent_append, labelling_comp_inv hlift, weightedExponent_cons,
    weightedExponent_nil, h1]
  simp only [e0, e1]
  cases b <;> simp

/-- **A kink on a component of a framed closure.** If a framed link in the 3-sphere is the
closure of a braid word with its blackboard framing, so is the framed link with the framing of
one component changed by `1` or by `-1`: the word is conjugated until a strand of the component
is the last one, and stabilised there. -/
theorem IsFramedClosure.exists_update_framing {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} (h : IsFramedClosure w L e) (c₀ : Fin m) (b : Bool) :
    ∃ (n' : ℕ) (w' : List (Fin (n' - 1) × Bool)) (e' : Fin m → Component w'),
      IsFramedClosure w'
        ⟨L.toLink, Function.update L.framing c₀ (L.framing c₀ + if b then 1 else -1)⟩ e' := by
  classical
  obtain ⟨f, L₀, hcb, hL₀, he, hfr⟩ := id h
  set lab : Fin n → Fin m := fun j =>
    (Equiv.ofBijective e h.bijective).symm (Component.mk w j) with hlabdef
  have hlab : ∀ k, lab (strandPerm w k) = lab k := fun k => by
    simp only [hlabdef]
    rw [Component.mk_strandPerm]
  have hlf : ∀ c, lab (f c) = c := fun c => by
    simp only [hlabdef]
    rw [← he c]
    exact (Equiv.ofBijective e h.bijective).symm_apply_apply c
  obtain ⟨w₁, f₁, L₁, lab₁, k₁, h₁, i₁, hlab₁, hlf₁, hφ₁, hk₁, hk₁n⟩ :=
    hcb.exists_last_slot (n - 1 - (f c₀).val) hlab hlf (f c₀) (by have := (f c₀).isLt; omega)
  obtain ⟨w₂, f₂, L₂, lab₂, h₂, i₂, hlab₂, hlf₂, hφ₂⟩ :=
    h₁.exists_stabilised_labelled hlab₁ hlf₁ k₁ hk₁n b
  refine ⟨n + 1, w₂, fun c => Component.mk w₂ (f₂ c), f₂, L₂, h₂,
    hL₀.trans (Knot.Link.IsotopicB.toSphere (i₁.trans i₂)), fun c => rfl, fun c => ?_⟩
  show Function.update L.framing c₀ (L.framing c₀ + if b then 1 else -1) c = _
  rw [linkingMatrix_self_eq_weightedExponent h₂.1 hlab₂ hlf₂ c, hφ₂, hφ₁,
    ← linkingMatrix_self_eq_weightedExponent hcb.1 hlab hlf c, ← he c, ← hfr c, hk₁, hlf c₀]
  by_cases hc : c = c₀
  · subst hc
    rw [Function.update_self, if_pos (⟨rfl, rfl⟩ : c = c ∧ c = c), mul_one]
  · rw [Function.update_of_ne hc, if_neg (fun h' => hc h'.1.symm : ¬ (c₀ = c ∧ c₀ = c)),
      mul_zero, add_zero]

/-- **Every framing of a closed braid.** If a framed link in the 3-sphere is the closure of a
braid word with its blackboard framing, then the same link with any other integer framings is
the closure of a braid word with its blackboard framing. -/
theorem IsFramedClosure.exists_framing {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} (h : IsFramedClosure w L e) (fr : Fin m → ℤ) :
    ∃ (n' : ℕ) (w' : List (Fin (n' - 1) × Bool)) (e' : Fin m → Component w'),
      IsFramedClosure w' ⟨L.toLink, fr⟩ e' := by
  obtain ⟨K, g⟩ := L
  suffices H : ∀ (N : ℕ) (g : Fin m → ℤ) (n : ℕ) (w : List (Fin (n - 1) × Bool))
      (e : Fin m → Component w), IsFramedClosure w ⟨K, g⟩ e →
      ∑ c, (fr c - g c).natAbs = N →
      ∃ (n' : ℕ) (w' : List (Fin (n' - 1) × Bool)) (e' : Fin m → Component w'),
        IsFramedClosure w' ⟨K, fr⟩ e' from H _ g n w e h rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g n w e h hN
    by_cases hg : g = fr
    · subst hg
      exact ⟨n, w, e, h⟩
    · obtain ⟨c, hc⟩ : ∃ c, g c ≠ fr c := by
        by_contra h'
        exact hg (funext fun c => not_not.1 fun hc => h' ⟨c, hc⟩)
      obtain ⟨b, hb⟩ : ∃ b : Bool,
          (fr c - (g c + if b then 1 else -1)).natAbs < (fr c - g c).natAbs := by
        rcases lt_or_gt_of_ne hc with h1 | h1
        · exact ⟨true, by simp only [if_true]; omega⟩
        · exact ⟨false, by simp only [Bool.false_eq_true, if_false]; omega⟩
      obtain ⟨n', w', e', h'⟩ := h.exists_update_framing c b
      refine ih _ ?_ _ n' w' e' h' rfl
      rw [← hN]
      refine Finset.sum_lt_sum (fun d _ => ?_) ⟨c, Finset.mem_univ _, ?_⟩
      · by_cases hd : d = c
        · subst hd
          rw [Function.update_self]
          exact hb.le
        · rw [Function.update_of_ne hd]
      · rw [Function.update_self]
        exact hb

/-- **Every framed link in the 3-sphere is the closure of a braid word with its blackboard
framing**: by Alexander's theorem the link is isotopic to a closed braid, and kinks on the
components give the framings. -/
theorem _root_.Knot.IntFramedLink.exists_isFramedClosure
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → Component w),
      IsFramedClosure w L e := by
  obtain ⟨κ, hκ⟩ := L.toLink.exists_isotopic_toSphere
  obtain ⟨κ₁, h01, hbr⟩ := κ.exists_isotopic_braided
  obtain ⟨n, β, w, L₀, -, ⟨f, hf⟩, hiso⟩ := IsBraided.exists_isClosure hbr
  have h0 : IsFramedClosure w
      (⟨L.toLink, fun c => linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c))⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (fun c => Component.mk w (f c)) :=
    ⟨f, L₀, hf, hκ.trans ((hiso.trans h01.symm).toSphere).symm, fun _ => rfl, fun _ => rfl⟩
  exact h0.exists_framing L.framing

end Braid
