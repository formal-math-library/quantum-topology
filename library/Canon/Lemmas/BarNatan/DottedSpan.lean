/-
Dotted cobordisms are combinations of dotted disks.
-/
import Canon.BarNatan.DottedKob
import Canon.Lemmas.BarNatan.DottedRelations

/-!
# Dotted cobordisms are combinations of dotted disks

In the category `BarNatan.Cob3Dotl R k` of dotted cobordisms modulo the local relations, every
morphism is an `R`-linear combination of dotted cobordisms all of whose components are disks
that carry at most one dot (`BarNatan.Cob3Dotl.mem_span_isDisks`).

The proof cuts necks.  For a port `x` of a dotted cobordism `C` whose component is not a disk,
the neck-cutting relation along a curve parallel to the boundary circle through `x` writes `C`
as the sum of two dotted cobordisms in which that circle bounds a disk of its own, the rest of
the component keeping its genus and its dots (`BarNatan.DottedCobordism.cutCircle`); when nothing
else bounds the rest, it is a closed component, which evaluates to a scalar
(`BarNatan.Cob3Dotl.homMk_addClosed`).  Each step lowers twice the number of ports that do not
lie on a disk plus the number of closed components.
-/

namespace BarNatan

open Finset
open Cobordism (oldPort newPort portExt)

variable {k : ℕ}

/-! ### The circles of the boundary curve -/

/-- A port lies on the same circle as itself. -/
theorem Smoothing.onCircle_refl (O O' : Smoothing k) (x : Port O O') : O.OnCircle O' x x := by
  rcases x with i | l
  · exact (Smoothing.sameCircle_equivalence O O').refl i
  · exact rfl

/-- Lying on the same circle of the boundary curve is symmetric. -/
theorem Smoothing.onCircle_symm (O O' : Smoothing k) {x y : Port O O'} (h : O.OnCircle O' x y) :
    O.OnCircle O' y x := by
  rcases x with i | l <;> rcases y with j | m
  · exact (Smoothing.sameCircle_equivalence O O').symm h
  · exact h
  · exact h
  · exact Eq.symm h

/-- Lying on the same circle of the boundary curve is transitive. -/
theorem Smoothing.onCircle_trans (O O' : Smoothing k) {x y z : Port O O'}
    (h₁ : O.OnCircle O' x y) (h₂ : O.OnCircle O' y z) : O.OnCircle O' x z := by
  rcases x with i | l <;> rcases y with j | m <;> rcases z with j' | m'
  · exact (Smoothing.sameCircle_equivalence O O').trans h₁ h₂
  · exact h₂
  · exact h₁.elim
  · exact h₁.elim
  · exact h₁.elim
  · exact h₁.elim
  · exact h₂
  · exact Eq.trans h₁ h₂

namespace DottedCobordism

variable {O O' : Smoothing k}

/-- Ports on one circle of the boundary curve lie on one component. -/
theorem rel_of_onCircle (C : DottedCobordism O O') {x y : Port O O'} (h : O.OnCircle O' x y) :
    C.rel.r x y := by
  rcases x with i | l <;> rcases y with j | m
  · exact C.toCobordism.rel_of_sameCircle h
  · exact h.elim
  · exact h.elim
  · have h' : l = m := h
    rw [h']

/-! ### Cutting the neck next to a boundary circle -/

/-- The name of the piece of `C` through the port `y` when the component of `C` through `x` is
cut along a curve parallel to the boundary circle through `x`: the disk bounded by that circle,
the rest of that component, or another component of `C`. -/
def splitLabel (C : DottedCobordism O O') (x y : Port O O') : Bool ⊕ Finset (Port O O') :=
  if C.rel.r x y then Sum.inl (decide (O.OnCircle O' x y)) else Sum.inr (C.toCobordism.cls y)

/-- The port `x` lies on the disk that is cut off. -/
theorem splitLabel_self (C : DottedCobordism O O') (x : Port O O') :
    C.splitLabel x x = Sum.inl true := by
  unfold splitLabel
  rw [if_pos (C.rel.refl x), decide_eq_true (O.onCircle_refl O' x)]

/-- The ports on the two pieces of the cut component lie on the component of `C` through
`x`. -/
theorem rel_of_splitLabel_eq_inl (C : DottedCobordism O O') {x y : Port O O'} {b : Bool}
    (h : C.splitLabel x y = Sum.inl b) : C.rel.r x y := by
  unfold splitLabel at h
  by_contra hn
  rw [if_neg hn] at h
  exact Sum.inr_ne_inl h

/-- The ports on the disk that is cut off lie on the circle through `x`. -/
theorem onCircle_of_splitLabel_eq_inl_true (C : DottedCobordism O O') {x y : Port O O'}
    (h : C.splitLabel x y = Sum.inl true) : O.OnCircle O' x y := by
  have hr := C.rel_of_splitLabel_eq_inl h
  unfold splitLabel at h
  rw [if_pos hr] at h
  exact of_decide_eq_true (Sum.inl.inj h)

/-- Ports on one piece lie on one component. -/
theorem rel_of_splitLabel_eq (C : DottedCobordism O O') {x y z : Port O O'}
    (h : C.splitLabel x y = C.splitLabel x z) : C.rel.r y z := by
  by_cases hy : C.rel.r x y
  · have hz : C.rel.r x z := by
      have h' : C.splitLabel x z = Sum.inl (decide (O.OnCircle O' x y)) := by
        rw [← h]
        exact if_pos hy
      exact C.rel_of_splitLabel_eq_inl h'
    exact C.rel.trans (C.rel.symm hy) hz
  · have h1 : C.splitLabel x y = Sum.inr (C.toCobordism.cls y) := if_neg hy
    have hz : ¬ C.rel.r x z := fun hz => by
      have h2 : C.splitLabel x z = Sum.inl (decide (O.OnCircle O' x z)) := if_pos hz
      rw [h1, h2] at h
      exact Sum.inr_ne_inl h
    have h2 : C.splitLabel x z = Sum.inr (C.toCobordism.cls z) := if_neg hz
    rw [h1, h2] at h
    exact C.rel.symm ((Cobordism.mem_cls _).1
      ((Cobordism.cls_eq_iff_mem C.toCobordism).1 (Sum.inr.inj h)))

/-- Ports on one component other than that of `x` lie on one piece. -/
theorem splitLabel_eq_of_not_rel (C : DottedCobordism O O') {x y z : Port O O'}
    (hy : ¬ C.rel.r x y) (h : C.rel.r y z) : C.splitLabel x y = C.splitLabel x z := by
  have hz : ¬ C.rel.r x z := fun hz => hy (C.rel.trans hz (C.rel.symm h))
  unfold splitLabel
  rw [if_neg hy, if_neg hz, C.toCobordism.cls_eq_of_rel h]

/-- Ports on one circle of the boundary curve lie on one piece. -/
theorem splitLabel_eq_of_onCircle (C : DottedCobordism O O') (x : Port O O') {y z : Port O O'}
    (h : O.OnCircle O' y z) : C.splitLabel x y = C.splitLabel x z := by
  have hr := C.rel_of_onCircle h
  by_cases hy : C.rel.r x y
  · have hz : C.rel.r x z := C.rel.trans hy hr
    unfold splitLabel
    rw [if_pos hy, if_pos hz]
    exact congrArg Sum.inl (decide_eq_decide.2
      ⟨fun h' => O.onCircle_trans O' h' h, fun h' => O.onCircle_trans O' h' (O.onCircle_symm O' h)⟩)
  · exact C.splitLabel_eq_of_not_rel hy hr

/-- The genus of a piece: `0` for the disk, the genus of the component of `x` for the rest of
it, and the genus of the component for another component. -/
def cutGenus (C : DottedCobordism O O') (x : Port O O') : Bool ⊕ Finset (Port O O') → ℕ :=
  Sum.elim (fun b => if b then 0 else C.genus x) fun K => K.sup C.genus

/-- The number of dots of a piece: none for the disk, those of the component of `x` for the rest
of it, and those of the component for another component. -/
def cutDots (C : DottedCobordism O O') (x : Port O O') : Bool ⊕ Finset (Port O O') → ℕ :=
  Sum.elim (fun b => if b then 0 else C.dots x) fun K => K.sup C.dots

/-- The piece through a port of the cut surface: the first new loop bounds the disk, the second
new loop the rest of the component of `x`. -/
def cutLabel (C : DottedCobordism O O') (x : Port O O') :
    Port (O.addLoops 2) O' → Bool ⊕ Finset (Port O O') :=
  portExt (C.splitLabel x) fun j => Sum.inl (decide (j = 0))

/-- The dotted cobordism `C` cut along a curve parallel to the boundary circle through the port
`x`, with two further loops in its bottom boundary, the two sides of the cut: the first new loop
bounds, together with the circle through `x`, a surface of genus `0` without dots; the second
new loop lies on the rest of the component of `x`, which keeps its genus and its dots. -/
def cutCircle (C : DottedCobordism O O') (x : Port O O') : DottedCobordism (O.addLoops 2) O' where
  rel := Setoid.ker (C.cutLabel x)
  decRel := fun p q => inferInstanceAs (Decidable (C.cutLabel x p = C.cutLabel x q))
  rel_pair := fun i => C.splitLabel_eq_of_onCircle x (y := Sum.inl i) (z := Sum.inl (O.pair i))
    (O.sameCircle_pair O' i)
  rel_pair' := fun i => C.splitLabel_eq_of_onCircle x (y := Sum.inl i) (z := Sum.inl (O'.pair i))
    (O.sameCircle_pair' O' i)
  genus := fun p => C.cutGenus x (C.cutLabel x p)
  genus_congr := fun _ _ h => congrArg (C.cutGenus x) h
  dots := fun p => C.cutDots x (C.cutLabel x p)
  dots_congr := fun _ _ h => congrArg (C.cutDots x) h
  closed := C.closed

/-- A port of `C` keeps its piece in the cut cobordism. -/
theorem cutLabel_oldPort (C : DottedCobordism O O') (x y : Port O O') :
    C.cutLabel x (oldPort 2 y) = C.splitLabel x y :=
  Cobordism.portExt_oldPort _ _ y

/-- The first new loop bounds the disk that is cut off, the second the rest of the
component. -/
theorem cutLabel_newPort (C : DottedCobordism O O') (x : Port O O') (j : Fin 2) :
    C.cutLabel x (newPort O O' j) = Sum.inl (decide (j = 0)) :=
  rfl

/-- Two ports of the cut cobordism lie on one component when they lie on the same piece. -/
theorem cutCircle_rel (C : DottedCobordism O O') (x : Port O O') (p q : Port (O.addLoops 2) O') :
    (C.cutCircle x).rel.r p q ↔ C.cutLabel x p = C.cutLabel x q :=
  Iff.rfl

/-- The old ports on the two sides of the cut are the ports of the component of `x`. -/
theorem onNeck_cutCircle_iff (C : DottedCobordism O O') (x y : Port O O') :
    (C.cutCircle x).toCobordism.OnNeck (oldPort 2 y) ↔ C.rel.r x y := by
  change C.cutLabel x (newPort O O' 0) = C.cutLabel x (oldPort 2 y) ∨
    C.cutLabel x (newPort O O' 1) = C.cutLabel x (oldPort 2 y) ↔ _
  rw [cutLabel_oldPort, cutLabel_newPort, cutLabel_newPort]
  constructor
  · rintro (h | h)
    · exact C.rel_of_splitLabel_eq_inl h.symm
    · exact C.rel_of_splitLabel_eq_inl h.symm
  · intro h
    have h' : C.splitLabel x y = Sum.inl (decide (O.OnCircle O' x y)) := if_pos h
    rw [h']
    by_cases hc : O.OnCircle O' x y
    · exact Or.inl (congrArg Sum.inl ((decide_eq_true hc).trans (decide_eq_true rfl).symm).symm)
    · exact Or.inr (congrArg Sum.inl
        ((decide_eq_false hc).trans (decide_eq_false (by decide)).symm).symm)

/-- Gluing a tube back to the two sides of the cut gives the dotted cobordism back. -/
theorem neckOff_cutCircle (C : DottedCobordism O O') (x : Port O O') :
    (C.cutCircle x).neckOff = C := by
  have hnot : ¬ (C.cutCircle x).rel.r (newPort O O' 0) (newPort O O' 1) := by
    change ¬ C.cutLabel x (newPort O O' 0) = C.cutLabel x (newPort O O' 1)
    rw [cutLabel_newPort, cutLabel_newPort]
    exact fun h => absurd (Sum.inl.inj h) (by decide)
  have hg : (C.cutCircle x).toCobordism.neckGenus = C.genus x := by
    change C.cutGenus x (C.cutLabel x (newPort O O' 0)) +
      (if (C.cutCircle x).rel.r (newPort O O' 0) (newPort O O' 1) then 1
        else C.cutGenus x (C.cutLabel x (newPort O O' 1))) = C.genus x
    rw [if_neg hnot, cutLabel_newPort, cutLabel_newPort]
    exact zero_add _
  have hd : (C.cutCircle x).neckDots = C.dots x := by
    change C.cutDots x (C.cutLabel x (newPort O O' 0)) +
      (if (C.cutCircle x).rel.r (newPort O O' 0) (newPort O O' 1) then 0
        else C.cutDots x (C.cutLabel x (newPort O O' 1))) = C.dots x
    rw [if_neg hnot, cutLabel_newPort, cutLabel_newPort]
    exact zero_add _
  refine ext' (fun y z => ?_) (fun y => ?_) (fun y => ?_) ?_
  · change (C.cutCircle x).rel.r (oldPort 2 y) (oldPort 2 z) ∨
      ((C.cutCircle x).toCobordism.OnNeck (oldPort 2 y) ∧
        (C.cutCircle x).toCobordism.OnNeck (oldPort 2 z)) ↔ C.rel.r y z
    rw [onNeck_cutCircle_iff, onNeck_cutCircle_iff, cutCircle_rel, cutLabel_oldPort,
      cutLabel_oldPort]
    constructor
    · rintro (h | ⟨hy, hz⟩)
      · exact C.rel_of_splitLabel_eq h
      · exact C.rel.trans (C.rel.symm hy) hz
    · intro h
      by_cases hy : C.rel.r x y
      · exact Or.inr ⟨hy, C.rel.trans hy h⟩
      · exact Or.inl (C.splitLabel_eq_of_not_rel hy h)
  · change (if (C.cutCircle x).toCobordism.OnNeck (oldPort 2 y) then
      (C.cutCircle x).toCobordism.neckGenus else C.cutGenus x (C.cutLabel x (oldPort 2 y))) =
      C.genus y
    by_cases hy : C.rel.r x y
    · rw [if_pos ((C.onNeck_cutCircle_iff x y).2 hy), hg]
      exact C.genus_congr x y hy
    · rw [if_neg fun h => hy ((C.onNeck_cutCircle_iff x y).1 h), cutLabel_oldPort]
      have h1 : C.splitLabel x y = Sum.inr (C.toCobordism.cls y) := if_neg hy
      rw [h1]
      exact Cobordism.sup_genus_cls C.toCobordism y
  · change (if (C.cutCircle x).toCobordism.OnNeck (oldPort 2 y) then (C.cutCircle x).neckDots
      else C.cutDots x (C.cutLabel x (oldPort 2 y))) = C.dots y
    by_cases hy : C.rel.r x y
    · rw [if_pos ((C.onNeck_cutCircle_iff x y).2 hy), hd]
      exact C.dots_congr x y hy
    · rw [if_neg fun h => hy ((C.onNeck_cutCircle_iff x y).1 h), cutLabel_oldPort]
      have h1 : C.splitLabel x y = Sum.inr (C.toCobordism.cls y) := if_neg hy
      rw [h1]
      exact sup_dots_cls C y
  · change C.closed + (if ∀ y, ¬ (C.cutCircle x).toCobordism.OnNeck (oldPort 2 y) then _ else 0) =
      C.closed
    rw [if_neg fun h => h x ((C.onNeck_cutCircle_iff x x).2 (C.rel.refl x)), add_zero]

/-! ### Components that are disks -/

/-- Capping off the two sides of the cut keeps the disks of `C`. -/
theorem isDiskAt_capOff_cutCircle (C : DottedCobordism O O') (x : Port O O') (e : Fin 2 → ℕ)
    {y : Port O O'} (h : C.IsDiskAt y) : ((C.cutCircle x).capOff e).IsDiskAt y := by
  refine ⟨?_, fun z hz => h.2 z ?_⟩
  · change C.cutGenus x (C.cutLabel x (oldPort 2 y)) = 0
    rw [cutLabel_oldPort]
    by_cases hy : C.rel.r x y
    · have h1 : C.splitLabel x y = Sum.inl (decide (O.OnCircle O' x y)) := if_pos hy
      rw [h1]
      change (if decide (O.OnCircle O' x y) = true then 0 else C.genus x) = 0
      split_ifs
      · rfl
      · rw [C.genus_congr x y hy]
        exact h.1
    · have h1 : C.splitLabel x y = Sum.inr (C.toCobordism.cls y) := if_neg hy
      rw [h1]
      exact (Cobordism.sup_genus_cls C.toCobordism y).trans h.1
  · have hz' : C.cutLabel x (oldPort 2 y) = C.cutLabel x (oldPort 2 z) := hz
    rw [cutLabel_oldPort, cutLabel_oldPort] at hz'
    exact C.rel_of_splitLabel_eq hz'

/-- Capping off the two sides of the cut makes the component through `x` a disk. -/
theorem isDiskAt_capOff_cutCircle_self (C : DottedCobordism O O') (x : Port O O')
    (e : Fin 2 → ℕ) : ((C.cutCircle x).capOff e).IsDiskAt x := by
  refine ⟨?_, fun z hz => ?_⟩
  · change C.cutGenus x (C.cutLabel x (oldPort 2 x)) = 0
    rw [cutLabel_oldPort, splitLabel_self]
    rfl
  · have hz' : C.cutLabel x (oldPort 2 x) = C.cutLabel x (oldPort 2 z) := hz
    rw [cutLabel_oldPort, cutLabel_oldPort, splitLabel_self] at hz'
    exact C.onCircle_of_splitLabel_eq_inl_true hz'.symm

/-- Capping off the two sides of the cut makes at most one new closed component. -/
theorem card_closed_capOff_cutCircle_le (C : DottedCobordism O O') (x : Port O O')
    (e : Fin 2 → ℕ) :
    Multiset.card ((C.cutCircle x).capOff e).closed ≤ Multiset.card C.closed + 1 := by
  have hsub : ((univ.image (C.cutCircle x).toCobordism.cls).filter
      fun K => ∀ y, oldPort 2 y ∉ K) ⊆ {(C.cutCircle x).toCobordism.cls (newPort O O' 1)} := by
    intro K hK
    rw [mem_filter, mem_image] at hK
    obtain ⟨⟨p, -, rfl⟩, hp⟩ := hK
    rw [mem_singleton]
    rcases Cobordism.exists_oldPort_or_newPort p with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · exact absurd ((Cobordism.mem_cls _).2 ((C.cutCircle x).rel.refl _)) (hp y)
    · fin_cases j
      · refine absurd ((Cobordism.mem_cls _).2 ?_) (hp x)
        change C.cutLabel x (newPort O O' 0) = C.cutLabel x (oldPort 2 x)
        rw [cutLabel_oldPort, splitLabel_self]
        rfl
      · rfl
  change Multiset.card (C.closed + Multiset.map _ (Finset.val _)) ≤ _
  rw [Multiset.card_add, Multiset.card_map]
  exact Nat.add_le_add_left ((card_le_card hsub).trans (card_singleton _).le) _

/-- The dotted cobordism from `O` to `O'` made of disks, one bounded by each circle of the
boundary curve, the disk through the port `x` carrying `δ x` dots. -/
def disks (O O' : Smoothing k) (δ : Port O O' → ℕ)
    (hδ : ∀ x y, O.OnCircle O' x y → δ x = δ y) : DottedCobordism O O' where
  rel := ⟨O.OnCircle O', O.onCircle_refl O', fun h => O.onCircle_symm O' h,
    fun h₁ h₂ => O.onCircle_trans O' h₁ h₂⟩
  decRel := O.instDecidableRelOnCircle O'
  rel_pair := fun i => O.sameCircle_pair O' i
  rel_pair' := fun i => O.sameCircle_pair' O' i
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := δ
  dots_congr := hδ
  closed := 0

/-- The dotted cobordisms made of disks with at most one dot each have only disks with at most
one dot as components. -/
theorem isDisks_disks (δ : Port O O' → ℕ) (hδ : ∀ x y, O.OnCircle O' x y → δ x = δ y)
    (h1 : ∀ x, δ x ≤ 1) : (disks O O' δ hδ).IsDisks :=
  ⟨rfl, fun y => ⟨⟨rfl, fun _ hz => hz⟩, h1 y⟩⟩

/-- A dotted cobordism all of whose components are disks is made of disks, one bounded by each
circle of the boundary curve. -/
theorem IsDisks.eq_disks {C : DottedCobordism O O'} (h : C.IsDisks) :
    C = disks O O' C.dots fun x y hxy => C.dots_congr x y (C.rel_of_onCircle hxy) :=
  ext' (fun x y => ⟨(h.2 x).1.2 y, C.rel_of_onCircle⟩) (fun x => (h.2 x).1.1) (fun _ => rfl) h.1

/-- The dotted cobordisms all of whose components are disks with at most one dot are the
cobordisms `disks O O' δ` with `δ` at most `1`. -/
theorem isDisks_iff (C : DottedCobordism O O') :
    C.IsDisks ↔ ∃ (δ : Port O O' → ℕ) (hδ : ∀ x y, O.OnCircle O' x y → δ x = δ y),
      (∀ x, δ x ≤ 1) ∧ C = disks O O' δ hδ :=
  ⟨fun h => ⟨C.dots, _, fun x => (h.2 x).2, h.eq_disks⟩,
    fun ⟨δ, hδ, h1, hC⟩ => hC ▸ isDisks_disks δ hδ h1⟩

/-! ### The induction -/

/-- The dotted cobordism `C` with its closed components replaced by those listed in `t`. -/
def withClosed (C : DottedCobordism O O') (t : Multiset (ℕ × ℕ)) : DottedCobordism O O' :=
  { C with closed := t }

open Classical in
/-- The number of ports of `C` whose component is not a disk. -/
noncomputable def excess (C : DottedCobordism O O') : ℕ :=
  (univ.filter fun y => ¬ C.IsDiskAt y).card

/-- Replacing the closed components does not change the components with boundary. -/
theorem excess_withClosed (C : DottedCobordism O O') (t : Multiset (ℕ × ℕ)) :
    (C.withClosed t).excess = C.excess :=
  rfl

/-- Cutting the neck next to the circle through a port whose component is not a disk lowers
the number of ports whose component is not a disk. -/
theorem excess_capOff_cutCircle_lt (C : DottedCobordism O O') {x : Port O O'}
    (hx : ¬ C.IsDiskAt x) (e : Fin 2 → ℕ) : ((C.cutCircle x).capOff e).excess < C.excess := by
  classical
  refine card_lt_card ⟨fun y hy => ?_, fun h => ?_⟩
  · rw [mem_filter] at hy ⊢
    exact ⟨mem_univ _, fun h => hy.2 (C.isDiskAt_capOff_cutCircle x e h)⟩
  · have hx' := h (mem_filter.2 ⟨mem_univ x, hx⟩)
    exact (mem_filter.1 hx').2 (C.isDiskAt_capOff_cutCircle_self x e)

end DottedCobordism

namespace Cob3Dotl

variable (R : Type) [CommRing R] {O O' : Smoothing k}

/-- In `Cob3Dotl R k`, every dotted cobordism is an `R`-linear combination of dotted cobordisms
all of whose components are disks that carry at most one dot. -/
theorem homMk_mem_span_isDisks (C : DottedCobordism O O') :
    Cob3Dotl.homMk R C ∈ Submodule.span R
      {f | ∃ C' : DottedCobordism O O', C'.IsDisks ∧ f = Cob3Dotl.homMk R C'} := by
  suffices H : ∀ (n : ℕ) (C : DottedCobordism O O'),
      2 * C.excess + Multiset.card C.closed = n → Cob3Dotl.homMk R C ∈ Submodule.span R
        {f | ∃ C' : DottedCobordism O O', C'.IsDisks ∧ f = Cob3Dotl.homMk R C'} from
    H _ C rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hn
    by_cases hcl : C.closed = 0
    · by_cases hex : ∃ x, ¬ C.IsDiskAt x
      · obtain ⟨x, hx⟩ := hex
        have hlt : ∀ e : Fin 2 → ℕ, 2 * ((C.cutCircle x).capOff e).excess +
            Multiset.card ((C.cutCircle x).capOff e).closed < n := by
          intro e
          have h1 := C.excess_capOff_cutCircle_lt hx e
          have h2 := C.card_closed_capOff_cutCircle_le x e
          rw [hcl, Multiset.card_zero] at h2 hn
          omega
        rw [← C.neckOff_cutCircle x, homMk_neckOff]
        exact add_mem (ih _ (hlt _) _ rfl) (ih _ (hlt _) _ rfl)
      · have hall : ∀ y, C.IsDiskAt y := fun y => not_not.1 (not_exists.1 hex y)
        by_cases hd : ∃ y, 2 ≤ C.dots y
        · obtain ⟨y, hy⟩ := hd
          rw [homMk_eq_zero_of_two_le_dots R C y hy]
          exact zero_mem _
        · exact Submodule.subset_span ⟨C, ⟨hcl, fun y => ⟨hall y, by
            have := not_exists.1 hd y
            omega⟩⟩, rfl⟩
    · obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hcl
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hc
      have hC : C = (C.withClosed t).addClosed c.1 c.2 :=
        DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) ht
      have hlt : 2 * (C.withClosed t).excess + Multiset.card (C.withClosed t).closed < n := by
        have h1 : Multiset.card C.closed = Multiset.card t + 1 := by
          rw [ht, Multiset.card_cons]
        have h2 : Multiset.card (C.withClosed t).closed = Multiset.card t := rfl
        rw [C.excess_withClosed t, h2]
        omega
      rw [hC, homMk_addClosed]
      exact Submodule.smul_mem _ _ (ih _ hlt _ rfl)

/-- **Every morphism of `Cob3Dotl R k` is an `R`-linear combination of dotted cobordisms all of
whose components are disks that carry at most one dot.** -/
theorem mem_span_isDisks (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :
    f ∈ Submodule.span R
      {f | ∃ C' : DottedCobordism O O', C'.IsDisks ∧ f = Cob3Dotl.homMk R C'} :=
  hom_induction R (zero_mem _) (homMk_mem_span_isDisks R) (fun _ _ hf hg => add_mem hf hg)
    (fun r _ hf => Submodule.smul_mem _ r hf) f

/-- The dotted cobordisms all of whose components are disks that carry at most one dot span the
morphisms of `Cob3Dotl R k` between two smoothings. -/
theorem span_isDisks (O O' : Smoothing k) :
    Submodule.span R {x : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O' |
      ∃ C : DottedCobordism O O', C.IsDisks ∧ x = Cob3Dotl.homMk R C} = ⊤ :=
  top_unique fun f _ => mem_span_isDisks R f

end Cob3Dotl

end BarNatan
