/-
Turnings of the maps of genus zero: the combinatorics of turning numbers in the plane.
-/
import Canon.Lemmas.CombinatorialMap.PieceEuler
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Turnings of maps of genus zero

Let `σ`, `α` be a map: the cycles of `σ` are the vertices, the involution `α` has the edges as
cycles, and the cycles of `σ * α` are the faces.  An angle `γ e` is attached to the corner from
the dart `e` to `σ e`, in quarter turns, so that the angles at a vertex of degree `k` add up to
`4 - 2 k`, as the exterior angles of the curves around a point do.  A turning `τ` is odd on the
edges and makes the walk around every face turn by four quarter turns to one side or the other:
the sum over a face of `τ y + γ (α y)` is `4` or `-4`.  By Euler's formula exactly one face of
every piece has the value `4`, the outer one.

A map with angles has a turning (`CombinatorialMapB.exists_isTurning`), and a turning stays one
when a vertex is cut in two and the new angles add up correctly at the two new vertices
(`CombinatorialMapB.IsTurning.split`).  Cutting every crossing of a link diagram in two gives the
circles of a state, so each of them turns once: this is the combinatorial theorem of turning
tangents.

## Main definitions

* `CombinatorialMapB.cycleSum`: the sum of a function over the cycle of a point.
* `CombinatorialMapB.IsAngled`, `CombinatorialMapB.IsTurning`: maps of genus zero with angles,
  and turnings of them.

## Main results

* `CombinatorialMapB.IsAngled.sum_piece`: the total turning of the faces of a piece.
* `CombinatorialMapB.IsTurning.split`: cutting a vertex in two.
* `CombinatorialMapB.exists_isTurning`: turnings exist.
-/

open Equiv Finset

namespace CombinatorialMapB

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The sum of a function over the cycle of a permutation through a point. -/
def cycleSum (f : Perm X) (g : X → ℤ) (x : X) : ℤ :=
  ∑ y with f.SameCycle x y, g y

/-- Points of one cycle have one cycle sum. -/
theorem cycleSum_eq_of_sameCycle {f : Perm X} (g : X → ℤ) {x y : X} (h : f.SameCycle x y) :
    cycleSum f g x = cycleSum f g y :=
  sum_congr (filter_congr fun _ _ => ⟨h.symm.trans, h.trans⟩) fun _ _ => rfl

omit [Fintype X] [DecidableEq X] in
/-- The chosen point of a cycle lies on it. -/
theorem sameCycle_out (f : Perm X) (x : X) :
    f.SameCycle (Quotient.mk (Perm.SameCycle.setoid f) x).out x :=
  Quotient.mk_out (s := Perm.SameCycle.setoid f) x

omit [DecidableEq X] in
/-- The cycle of a point under a permutation only depends on the values on that cycle. -/
theorem sameCycle_iff_of_eqOn {f g : Perm X} {x : X} (h : ∀ y, f.SameCycle x y → g y = f y)
    {y : X} : g.SameCycle x y ↔ f.SameCycle x y := by
  have key : ∀ k : ℕ, (g ^ k) x = (f ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact h _ (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl f x))
  constructor
  · intro hy
    obtain ⟨k, rfl⟩ := hy.exists_nat_pow_eq
    exact key k ▸ Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl f x)
  · intro hy
    obtain ⟨k, rfl⟩ := hy.exists_nat_pow_eq
    exact key k ▸ Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl g x)

/-- **The cycle sum of a first-return map.**  If `g` is the first return of `f` to the points
`ι y`, after `len y` steps, the sum of `w` over a cycle of `f` through such a point is the sum
over the cycle of `g` of the sums of `w` over the returns. -/
theorem cycleSum_of_firstReturn {Y : Type*} [Fintype Y] [DecidableEq Y] {f : Perm X} {g : Perm Y}
    {ι : Y → X} (hι : Function.Injective ι) {len : Y → ℕ} (hpos : ∀ y, 0 < len y)
    (hret : ∀ y, (f ^ len y) (ι y) = ι (g y))
    (hmid : ∀ y k, 0 < k → k < len y → (f ^ k) (ι y) ∉ Set.range ι) (w : X → ℤ) (y : Y) :
    cycleSum f w (ι y) = cycleSum g (fun z => ∑ k ∈ range (len z), w ((f ^ k) (ι z))) y := by
  symm
  rw [cycleSum, cycleSum, sum_sigma']
  have hall : ∀ z, g.SameCycle y z → f.SameCycle (ι y) (ι z) := fun z hz =>
    Perm.SameCycle.rel_of_forall_rel_apply (r := fun a b => f.SameCycle (ι a) (ι b))
      ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩
      (fun a => by
        rw [← hret]
        exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)) hz
  have huniq : ∀ a b : Y, ∀ k l, k ≤ l → l < len b → (f ^ k) (ι a) = (f ^ l) (ι b) →
      a = b ∧ k = l := by
    intro a b k l hkl hl he
    have h1 : ι a = (f ^ (l - k)) (ι b) := by
      apply (f ^ k).injective
      rw [he, ← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hkl]
    rcases Nat.eq_zero_or_pos (l - k) with h0 | h0
    · rw [h0, pow_zero, Perm.one_apply] at h1
      exact ⟨hι h1, by omega⟩
    · exact absurd ⟨a, h1⟩ (hmid b _ h0 (by omega))
  have hsur : ∀ n : ℕ, ∃ z k, g.SameCycle y z ∧ k < len z ∧
      (f ^ k) (ι z) = (f ^ n) (ι y) := by
    intro n
    induction n with
    | zero => exact ⟨y, 0, Perm.SameCycle.refl _ _, hpos y, rfl⟩
    | succ n ih =>
      obtain ⟨z, k, hz, hk, he⟩ := ih
      rw [pow_succ', Perm.mul_apply, ← he, ← Perm.mul_apply, ← pow_succ']
      rcases Nat.lt_or_ge (k + 1) (len z) with h | h
      · exact ⟨z, k + 1, hz, h, rfl⟩
      · refine ⟨g z, 0, Perm.sameCycle_apply_right.2 hz, hpos _, ?_⟩
        rw [show k + 1 = len z by omega, hret]
        rfl
  refine sum_bij (fun p _ => (f ^ p.2) (ι p.1)) (fun p hp => ?_) (fun p hp q hq he => ?_)
    (fun x hx => ?_) fun _ _ => rfl
  · simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp ⊢
    exact Perm.sameCycle_pow_right.2 (hall _ hp.1)
  · simp only [mem_sigma, mem_range] at hp hq
    rcases le_total p.2 q.2 with h | h
    · obtain ⟨h1, h2⟩ := huniq _ _ _ _ h hq.2 he
      exact Sigma.ext h1 (heq_of_eq h2)
    · obtain ⟨h1, h2⟩ := huniq _ _ _ _ h hp.2 he.symm
      exact Sigma.ext h1.symm (heq_of_eq h2.symm)
  · simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
    obtain ⟨z, k, hz, hk, he⟩ := hsur n
    exact ⟨⟨z, k⟩, by simp [hz, hk], he⟩

/-- The cycle sum transported along an injection that commutes with the permutations. -/
theorem cycleSum_of_semiconj {Y : Type*} [Fintype Y] [DecidableEq Y] {f : Perm X} {g : Perm Y}
    {ι : Y → X} (hι : Function.Injective ι) (h : ∀ y, f (ι y) = ι (g y)) (w : X → ℤ) (y : Y) :
    cycleSum f w (ι y) = cycleSum g (fun z => w (ι z)) y := by
  rw [cycleSum_of_firstReturn hι (len := fun _ => 1) (fun _ => Nat.one_pos)
    (fun z => by rw [pow_one, h]) fun z k h0 h1 => absurd h1 (by omega)]
  simp

/-- The turning of the step that leaves at the dart `y`: along its edge and through the corner
after `α y`. -/
def stepTurn (α : Perm X) (γ τ : X → ℤ) (y : X) : ℤ :=
  τ y + γ (α y)

/-- A map of genus zero with angles at its corners that add up to `4 - 2 k` at a vertex of
degree `k`, and a function odd on its edges. -/
structure IsAngled (σ α : Perm X) (γ τ : X → ℤ) : Prop where
  involutive : ∀ x, α (α x) = x
  ne : ∀ x, α x ≠ x
  genusZero : IsGenusZero σ α
  vertex : ∀ x, cycleSum σ (fun y => γ y + 2) x = 4
  odd : ∀ x, τ (α x) = -τ x

/-- A turning: every face turns by four quarter turns to one side or the other. -/
structure IsTurning (σ α : Perm X) (γ τ : X → ℤ) : Prop extends IsAngled σ α γ τ where
  face : ∀ x, cycleSum (σ * α) (stepTurn α γ τ) x = 4 ∨
    cycleSum (σ * α) (stepTurn α γ τ) x = -4

open Classical in
/-- The darts of the piece of a dart. -/
noncomputable def pieceDarts (σ α : Perm X) (x : X) : Finset X :=
  univ.filter fun y => (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x y

omit [DecidableEq X] in
/-- Membership in a piece. -/
theorem mem_pieceDarts {σ α : Perm X} {x y : X} :
    y ∈ pieceDarts σ α x ↔ (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x y := by
  simp [pieceDarts]

omit [DecidableEq X] in
/-- A piece is closed under the relations of lying on one vertex, edge or face. -/
theorem mem_pieceDarts_of_sameCycle {σ α : Perm X} {x y z : X} (hy : y ∈ pieceDarts σ α x)
    (h : σ.SameCycle y z ∨ α.SameCycle y z ∨ (σ * α).SameCycle y z) :
    z ∈ pieceDarts σ α x := by
  refine mem_pieceDarts.2 (Setoid.trans' _ (mem_pieceDarts.1 hy) ?_)
  rcases h with h | h | h
  · exact (le_sup_left : Perm.SameCycle.setoid σ ≤ _) h
  · exact (le_sup_right : Perm.SameCycle.setoid α ≤ _) h
  · exact Perm.sameCycle_setoid_mul_le σ α h

open Classical in
/-- A sum over a union of cycles is the sum of the cycle sums. -/
theorem sum_eq_sum_cycleSum (f : Perm X) {P : Finset X}
    (hP : ∀ y ∈ P, ∀ z, f.SameCycle y z → z ∈ P) (g : X → ℤ) :
    ∑ y ∈ P, g y = ∑ q ∈ P.image (Quotient.mk (Perm.SameCycle.setoid f)), cycleSum f g q.out := by
  rw [← sum_fiberwise_of_maps_to (g := Quotient.mk (Perm.SameCycle.setoid f))
    fun y hy => mem_image_of_mem _ hy]
  refine sum_congr rfl fun q hq => sum_congr ?_ fun _ _ => rfl
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
  have hout := sameCycle_out f y
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨-, hz⟩
    exact hout.trans (Quotient.exact hz).symm
  · intro hz
    exact ⟨hP y hy z (hout.symm.trans hz), Quotient.sound (hz.symm.trans hout)⟩

omit [DecidableEq X] in
open Classical in
/-- The classes that meet a set. -/
theorem card_quotient_comap (r : Setoid X) (P : X → Prop) :
    Nat.card (Quotient (r.comap (Subtype.val : {y // P y} → X))) =
      ((univ.filter P).image (Quotient.mk r)).card := by
  rw [Nat.card_congr (Setoid.comapQuotientEquiv _ r), ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.setCongr ?_)
  ext q
  simp [Quotient.mk'']

/-- An edge has two darts. -/
theorem cycleSum_edge {α : Perm X} (hα : ∀ x, α (α x) = x) (hne : ∀ x, α x ≠ x) (x : X) :
    cycleSum α (fun _ => (1 : ℤ)) x = 2 := by
  have h : (univ.filter fun y => α.SameCycle x y) = {x, α x} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hy
      refine (iff_of_sameCycle (P := fun z => z = x ∨ z = α x) (fun z => ?_) hy).1 (Or.inl rfl)
      constructor
      · rintro (h | h)
        · exact Or.inr (by rw [← h, hα])
        · exact Or.inl (α.injective h)
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl (hα _)
    · rintro (rfl | rfl)
      · exact Perm.SameCycle.refl _ _
      · exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  rw [cycleSum, h, sum_pair (hne x).symm]
  rfl

omit [DecidableEq X] in
open Classical in
/-- **Euler's formula for a piece of a map of genus zero.** -/
theorem IsGenusZero.card_piece {σ α : Perm X} (h : IsGenusZero σ α) (x : X) :
    ((pieceDarts σ α x).image (Quotient.mk (Perm.SameCycle.setoid σ))).card +
        ((pieceDarts σ α x).image (Quotient.mk (Perm.SameCycle.setoid α))).card +
        ((pieceDarts σ α x).image (Quotient.mk (Perm.SameCycle.setoid (σ * α)))).card =
      (pieceDarts σ α x).card + 2 := by
  set P : X → Prop := fun y => (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x y
  have hσ : ∀ y, P (σ y) ↔ P y := fun y =>
    have hy : (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) y (σ y) :=
      (le_sup_left : Perm.SameCycle.setoid σ ≤ _) ⟨1, by rw [zpow_one]⟩
    ⟨fun h' => Setoid.trans' _ h' (Setoid.symm' _ hy), fun h' => Setoid.trans' _ h' hy⟩
  have hα : ∀ y, P (α y) ↔ P y := fun y =>
    have hy := sup_rel_apply_right σ α y
    ⟨fun h' => Setoid.trans' _ h' (Setoid.symm' _ hy), fun h' => Setoid.trans' _ h' hy⟩
  have hφ : ∀ y, P ((σ * α) y) ↔ P y := fun y => (hσ _).trans (hα y)
  have h0 := (isGenusZero_iff _ _).1 (h.subtypePerm_of_closed hσ hα)
  have hm : σ.subtypePerm hσ * α.subtypePerm hα = (σ * α).subtypePerm hφ := by ext; rfl
  have h1 : Nat.card (Quotient (Perm.SameCycle.setoid (σ.subtypePerm hσ) ⊔
      Perm.SameCycle.setoid (α.subtypePerm hα))) = 1 := by
    refine Nat.card_eq_one_iff_exists.2 ⟨Quotient.mk _ ⟨x, Setoid.refl' _ x⟩, fun q => ?_⟩
    induction q using Quotient.inductionOn with
    | h u => exact Quotient.sound ((sup_subtypePerm_iff hσ hα _ _).2 (Setoid.symm' _ u.2))
  have h2 : Nat.card {y // P y} = (pieceDarts σ α x).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [h1, hm, h2, sameCycle_setoid_subtypePerm, sameCycle_setoid_subtypePerm,
    sameCycle_setoid_subtypePerm, card_quotient_comap, card_quotient_comap,
    card_quotient_comap] at h0
  simpa [pieceDarts, P] using h0

namespace IsAngled

variable {σ α : Perm X} {γ τ : X → ℤ}

open Classical in
/-- **Euler's formula for a piece.** -/
theorem card_piece (h : IsAngled σ α γ τ) (x : X) :
    ((pieceDarts σ α x).image (Quotient.mk (Perm.SameCycle.setoid σ))).card +
        ((pieceDarts σ α x).image (Quotient.mk (Perm.SameCycle.setoid α))).card +
        ((pieceDarts σ α x).image (Quotient.mk (Perm.SameCycle.setoid (σ * α)))).card =
      (pieceDarts σ α x).card + 2 :=
  h.genusZero.card_piece x

open Classical in
/-- **The total turning of the faces of a piece.** -/
theorem sum_piece (h : IsAngled σ α γ τ) (x : X) :
    ∑ y ∈ pieceDarts σ α x, stepTurn α γ τ y =
      8 - 4 * (((pieceDarts σ α x).image (Quotient.mk (Perm.SameCycle.setoid (σ * α)))).card :
        ℤ) := by
  set P := pieceDarts σ α x with hP
  have hmem : ∀ y ∈ P, α y ∈ P := fun y hy =>
    mem_pieceDarts_of_sameCycle hy (Or.inr (Or.inl ⟨1, by rw [zpow_one]⟩))
  have hflip : ∀ g : X → ℤ, ∑ y ∈ P, g (α y) = ∑ y ∈ P, g y := fun g =>
    sum_nbij' α α hmem hmem (fun y _ => h.involutive y) (fun y _ => h.involutive y)
      fun _ _ => rfl
  have h1 : ∑ y ∈ P, τ y = 0 := by
    have h1 := hflip τ
    simp only [h.odd, sum_neg_distrib] at h1
    omega
  have hv := sum_eq_sum_cycleSum σ (P := P)
    (fun y hy z hz => mem_pieceDarts_of_sameCycle hy (Or.inl hz)) fun y => γ y + 2
  have he := sum_eq_sum_cycleSum α (P := P)
    (fun y hy z hz => mem_pieceDarts_of_sameCycle hy (Or.inr (Or.inl hz))) fun _ => (1 : ℤ)
  simp only [h.vertex, cycleSum_edge h.involutive h.ne, sum_const, nsmul_eq_mul, sum_add_distrib,
    mul_one] at hv he
  simp only [stepTurn, sum_add_distrib, h1, hflip γ]
  have hc := h.card_piece x
  rw [← hP] at hc
  omega

open Classical in
/-- The sum over the faces of a piece of their turning plus four is eight. -/
theorem sum_faces (h : IsAngled σ α γ τ) (x : X) :
    ∑ q ∈ (pieceDarts σ α x).image (Quotient.mk (Perm.SameCycle.setoid (σ * α))),
      (cycleSum (σ * α) (stepTurn α γ τ) q.out + 4) = 8 := by
  rw [sum_add_distrib, ← sum_eq_sum_cycleSum (σ * α)
    (fun y hy z hz => mem_pieceDarts_of_sameCycle hy (Or.inr (Or.inr hz))), h.sum_piece, sum_const,
    nsmul_eq_mul]
  ring

open Classical in
/-- If all faces of a piece but that of `x` turn by `±4`, and at most one of them by `4`, then so
does the face of `x`. -/
theorem face_of_others (h : IsAngled σ α γ τ) (x : X)
    (hothers : ∀ z, (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x z →
      ¬ (σ * α).SameCycle x z → cycleSum (σ * α) (stepTurn α γ τ) z = 4 ∨
        cycleSum (σ * α) (stepTurn α γ τ) z = -4)
    (hone : ∀ u v, (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x u →
      (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x v →
      ¬ (σ * α).SameCycle x u → ¬ (σ * α).SameCycle x v →
      cycleSum (σ * α) (stepTurn α γ τ) u = 4 → cycleSum (σ * α) (stepTurn α γ τ) v = 4 →
      (σ * α).SameCycle u v) :
    cycleSum (σ * α) (stepTurn α γ τ) x = 4 ∨ cycleSum (σ * α) (stepTurn α γ τ) x = -4 := by
  have h8 := h.sum_faces x
  set S := (pieceDarts σ α x).image (Quotient.mk (Perm.SameCycle.setoid (σ * α)))
  set T := cycleSum (σ * α) (stepTurn α γ τ)
  have hq : Quotient.mk (Perm.SameCycle.setoid (σ * α)) x ∈ S :=
    mem_image_of_mem _ (mem_pieceDarts.2 (Setoid.refl' _ x))
  have hout : T (Quotient.mk (Perm.SameCycle.setoid (σ * α)) x).out = T x :=
    cycleSum_eq_of_sameCycle _ (sameCycle_out _ x)
  have hmem : ∀ q ∈ S.erase (Quotient.mk _ x),
      (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x q.out ∧
        ¬ (σ * α).SameCycle x q.out := by
    intro q hq'
    obtain ⟨hne, hqS⟩ := mem_erase.1 hq'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hqS
    refine ⟨mem_pieceDarts.1 (mem_pieceDarts_of_sameCycle hy
      (Or.inr (Or.inr (sameCycle_out _ y).symm))), fun hxy => hne ?_⟩
    rw [← Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid (σ * α)) y)]
    exact Quotient.sound hxy.symm
  rw [← add_sum_erase _ _ hq, hout] at h8
  by_cases hex : ∃ q ∈ S.erase (Quotient.mk _ x), T q.out = 4
  · obtain ⟨q₁, hq₁, hT⟩ := hex
    rw [sum_eq_single_of_mem q₁ hq₁, hT] at h8
    · right
      omega
    intro q hq' hne
    obtain ⟨hr, hn⟩ := hmem q hq'
    rcases hothers _ hr hn with h4 | h4
    · refine absurd ?_ hne
      rw [← Quotient.out_eq q, ← Quotient.out_eq q₁]
      exact Quotient.sound (hone _ _ hr (hmem q₁ hq₁).1 hn (hmem q₁ hq₁).2 h4 hT)
    · omega
  · push Not at hex
    rw [sum_eq_zero fun q hq' => ?_] at h8
    · left
      omega
    obtain ⟨hr, hn⟩ := hmem q hq'
    rcases hothers _ hr hn with h4 | h4
    · exact absurd h4 (hex q hq')
    · exact add_eq_zero_iff_eq_neg.2 h4

end IsAngled

namespace IsTurning

variable {σ α : Perm X} {γ τ : X → ℤ}

open Classical in
/-- A piece has only one outer face. -/
theorem sameCycle_of_eq_four (h : IsTurning σ α γ τ) {x y : X}
    (hxy : (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x y)
    (hx : cycleSum (σ * α) (stepTurn α γ τ) x = 4)
    (hy : cycleSum (σ * α) (stepTurn α γ τ) y = 4) : (σ * α).SameCycle x y := by
  by_contra hne
  have h8 := h.sum_faces x
  set T := cycleSum (σ * α) (stepTurn α γ τ)
  have hnn : ∀ q : Quotient (Perm.SameCycle.setoid (σ * α)), 0 ≤ T q.out + 4 := fun q => by
    rcases h.face q.out with h4 | h4 <;> change T q.out = _ at h4 <;> omega
  have hval : ∀ z, T (Quotient.mk (Perm.SameCycle.setoid (σ * α)) z).out = T z := fun z =>
    cycleSum_eq_of_sameCycle _ (sameCycle_out _ z)
  have hle := sum_le_sum_of_subset_of_nonneg
    (f := fun q : Quotient (Perm.SameCycle.setoid (σ * α)) => T q.out + 4)
    (s := {Quotient.mk _ x, Quotient.mk _ y}) (t := (pieceDarts σ α x).image (Quotient.mk _))
    (by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_image_of_mem _ (mem_pieceDarts.2 (Setoid.refl' _ x)),
        mem_image_of_mem _ (mem_pieceDarts.2 hxy)⟩) fun q _ _ => hnn q
  rw [sum_pair fun h' => hne (Quotient.exact h'), hval, hval, hx, hy, h8] at hle
  omega

/-- Cutting a vertex between two darts whose partners lie on one face cuts a piece in two. -/
theorem split_face {σ α : Perm X} (hα : ∀ z, α (α z) = z) (h : IsGenusZero σ α) {x y : X}
    (hxy : x ≠ y) (hσ : σ.SameCycle x y) (hφ : (σ * α).SameCycle (α x) (α y)) :
    IsGenusZero (σ * swap x y) α ∧
      ¬ (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) x y := by
  rw [isGenusZero_iff] at h ⊢
  have h1 := Perm.card_cycles_mul_swap_of_sameCycle σ hσ hxy
  have h2 := Perm.card_cycles_mul_swap_of_sameCycle (σ * α) hφ fun hh => hxy (α.injective hh)
  rw [← mul_swap_mul_eq σ α hα] at h2
  have h3 := Perm.card_cycles_add_le (σ * swap x y) α
  have hrs : Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α ≤
      Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α :=
    sup_le (fun u v huv => (le_sup_left : Perm.SameCycle.setoid σ ≤ _)
      (Perm.SameCycle.of_mul_swap_of_sameCycle hxy hσ huv)) le_sup_right
  have hmerge : ∀ u v, (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) u v →
      (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) u v ∨
      ((Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) u x ∧
        (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) v y) ∨
      ((Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) u y ∧
        (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) v x) := by
    intro u v huv
    let m : Setoid X := ⟨_, Setoid.merge_equivalence
      (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) x y⟩
    have hm1 : Perm.SameCycle.setoid σ ≤ m := fun u v huv => by
      have huv' : (σ * swap x y * swap x y).SameCycle u v := by
        rw [Perm.mul_swap_mul_swap]
        exact huv
      exact sameCycle_mul_swap_merge _ le_sup_left huv'
    have hm2 : Perm.SameCycle.setoid α ≤ m := fun u v huv =>
      Or.inl ((le_sup_right : Perm.SameCycle.setoid α ≤ _) huv)
    exact (sup_le hm1 hm2) huv
  by_cases hS : (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) x y
  · exfalso
    have hSeq : Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α =
        Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α := by
      refine le_antisymm hrs fun u v huv => ?_
      rcases hmerge u v huv with h3 | ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact h3
      · exact Setoid.trans' _ h4 (Setoid.trans' _ hS (Setoid.symm' _ h5))
      · exact Setoid.trans' _ h4 (Setoid.trans' _ (Setoid.symm' _ hS) (Setoid.symm' _ h5))
    rw [hSeq] at h3
    omega
  · have hk := Setoid.card_quotient_eq_add_one_of_merge
      (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α)
      (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x y hrs
      ((le_sup_left : Perm.SameCycle.setoid σ ≤ _) hσ) hS hmerge
    exact ⟨by omega, hS⟩

/-- **Cutting a vertex in two.**  If the angles away from the darts `x` and `y` of one vertex are
kept and the angles at the two new vertices add up correctly, the turning is a turning of the new
map. -/
theorem split (h : IsTurning σ α γ τ) {x y : X} (hxy : x ≠ y) (hσ : σ.SameCycle x y)
    {γ' : X → ℤ} (hγ : ∀ z, z ≠ x → z ≠ y → γ' z = γ z)
    (hv : ∀ z, cycleSum (σ * swap x y) (fun w => γ' w + 2) z = 4) :
    IsTurning (σ * swap x y) α γ' τ := by
  have hα := h.involutive
  have hφ' : σ * swap x y * α = σ * α * swap (α x) (α y) := mul_swap_mul_eq σ α hα x y
  have hα' : ∀ {z w : X}, z ≠ α w → α z ≠ w := fun hzw he => hzw (by rw [← he, hα])
  have hrs : Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α ≤
      Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α :=
    sup_le (fun u v huv => (le_sup_left : Perm.SameCycle.setoid σ ≤ _)
      (Perm.SameCycle.of_mul_swap_of_sameCycle hxy hσ huv)) le_sup_right
  have hgenus : IsGenusZero (σ * swap x y) α ∧ ((σ * swap x y * α).SameCycle (α x) (α y) ∨
      ¬ (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) x y) := by
    by_cases hc : (σ * α).SameCycle (α x) (α y)
    · exact ⟨(split_face hα h.genusZero hxy hσ hc).1,
        Or.inr (split_face hα h.genusZero hxy hσ hc).2⟩
    · refine ⟨h.genusZero.mul_swap_left_of_sameCycle hα hxy hσ hc, Or.inl ?_⟩
      rw [hφ']
      exact Perm.sameCycle_mul_swap_self_of_not_sameCycle hc
  have hang : IsAngled (σ * swap x y) α γ' τ := ⟨hα, h.ne, hgenus.1, hv, h.odd⟩
  -- A face that passes through neither `α x` nor `α y` is an old face with the old turning.
  have hold : ∀ z, ¬ (σ * swap x y * α).SameCycle z (α x) →
      ¬ (σ * swap x y * α).SameCycle z (α y) →
      (∀ w, (σ * α).SameCycle z w ↔ (σ * swap x y * α).SameCycle z w) ∧
        cycleSum (σ * swap x y * α) (stepTurn α γ' τ) z =
          cycleSum (σ * α) (stepTurn α γ τ) z := by
    intro z hzx hzy
    have hw : ∀ w, (σ * α).SameCycle z w ↔ (σ * swap x y * α).SameCycle z w := fun w =>
      sameCycle_iff_of_eqOn fun v hv' => by
        rw [hφ', Perm.mul_swap_apply_of_ne_of_ne]
        · rintro rfl
          exact hzx hv'
        · rintro rfl
          exact hzy hv'
    refine ⟨hw, ?_⟩
    unfold cycleSum
    refine sum_congr (filter_congr fun w _ => (hw w).symm) fun w hw' => ?_
    have hwc := (hw w).1 (mem_filter.1 hw').2
    rw [stepTurn, stepTurn, hγ _ (hα' fun he => hzx (he ▸ hwc)) (hα' fun he => hzy (he ▸ hwc))]
  refine ⟨hang, fun z₀ => ?_⟩
  by_cases hnew : (σ * swap x y * α).SameCycle z₀ (α x) ∨ (σ * swap x y * α).SameCycle z₀ (α y)
  · -- The other faces in the piece of a new face are old faces.
    have hsep : ∀ z, (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) z₀ z →
        ¬ (σ * swap x y * α).SameCycle z₀ z →
        ¬ (σ * swap x y * α).SameCycle z (α x) ∧ ¬ (σ * swap x y * α).SameCycle z (α y) := by
      intro z hz hnz
      have key : ∀ a b, (σ * swap x y * α).SameCycle z₀ a →
          (σ * swap x y * α).SameCycle z b → ((σ * swap x y * α).SameCycle a b ∨
            ¬ (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) a b) → False := by
        rintro a b ha hb (hab | hab)
        · exact hnz (ha.trans (hab.trans hb.symm))
        · exact hab (Setoid.trans' _ (Setoid.symm' _ (Perm.sameCycle_setoid_mul_le _ α ha))
            (Setoid.trans' _ hz (Perm.sameCycle_setoid_mul_le _ α hb)))
      have hxy' : (σ * swap x y * α).SameCycle (α x) (α y) ∨
          ¬ (Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α) (α x) (α y) :=
        hgenus.2.imp_right fun h' hh => h' (sup_rel_of_apply hh)
      have hyx' := hxy'.imp Perm.SameCycle.symm fun h' hh => h' (Setoid.symm' _ hh)
      rcases hnew with hz₀ | hz₀
      · exact ⟨fun hb => key _ _ hz₀ hb (Or.inl (Perm.SameCycle.refl _ _)),
          fun hb => key _ _ hz₀ hb hxy'⟩
      · exact ⟨fun hb => key _ _ hz₀ hb hyx',
          fun hb => key _ _ hz₀ hb (Or.inl (Perm.SameCycle.refl _ _))⟩
    refine hang.face_of_others z₀ (fun z hz hnz => ?_) fun u v hu hv' hnu hnv hu4 hv4 => ?_
    · rw [(hold z (hsep z hz hnz).1 (hsep z hz hnz).2).2]
      exact h.face z
    · obtain ⟨hwu, heu⟩ := hold u (hsep u hu hnu).1 (hsep u hu hnu).2
      rw [heu] at hu4
      rw [(hold v (hsep v hv' hnv).1 (hsep v hv' hnv).2).2] at hv4
      exact (hwu v).1 (h.sameCycle_of_eq_four
        (Setoid.trans' _ (Setoid.symm' _ (hrs hu)) (hrs hv')) hu4 hv4)
  · push Not at hnew
    rw [(hold z₀ hnew.1 hnew.2).2]
    exact h.face z₀

end IsTurning

open Classical in
/-- On each piece, an invariant of the cycles of `f` with total zero is the cycle sum of a
function odd on the edges. -/
theorem exists_odd_cycleSum {f α : Perm X} (hα : ∀ x, α (α x) = x) (c : X → ℤ)
    (hc : ∀ {x y}, f.SameCycle x y → c x = c y)
    (h0 : ∀ x, ∑ q ∈ (pieceDarts f α x).image (Quotient.mk (Perm.SameCycle.setoid f)),
      c q.out = 0) :
    ∃ τ : X → ℤ, (∀ x, τ (α x) = -τ x) ∧ ∀ x, cycleSum f τ x = c x := by
  let M : AddSubgroup (X → ℤ) :=
    { carrier := {g | ∃ τ : X → ℤ, (∀ x, τ (α x) = -τ x) ∧ ∀ x, cycleSum f τ x = g x}
      zero_mem' := ⟨0, by simp, by simp [cycleSum]⟩
      add_mem' := by
        rintro a b ⟨τ, h1, h2⟩ ⟨τ', h1', h2'⟩
        refine ⟨τ + τ', fun x => ?_, fun x => ?_⟩
        · simp [h1, h1']
          ring
        · simp [cycleSum, sum_add_distrib, ← h2, ← h2']
      neg_mem' := by
        rintro a ⟨τ, h1, h2⟩
        exact ⟨-τ, fun x => by simp [h1], fun x => by simp [cycleSum, ← h2]⟩ }
  let ind : X → X → ℤ := fun a z => if f.SameCycle z a then 1 else 0
  let R : Setoid X :=
    { r := fun a b => ind a - ind b ∈ M
      iseqv :=
        { refl := fun a => by simp
          symm := fun {a b} h => by simpa using M.neg_mem h
          trans := fun {a b d} h h' => by simpa using M.add_mem h h' } }
  have hR : Perm.SameCycle.setoid f ⊔ Perm.SameCycle.setoid α ≤ R := by
    refine sup_le (fun a b hab => ?_) fun a b hab => ?_
    · have : ind a = ind b := funext fun z => if_congr
        ⟨fun h => h.trans hab, fun h => h.trans hab.symm⟩ rfl rfl
      change ind a - ind b ∈ M
      simp [this]
    · refine Perm.SameCycle.rel_of_forall_rel_apply R.iseqv (fun a => ?_) hab
      refine ⟨fun z => (if a = z then 1 else 0) - if α a = z then 1 else 0, fun z => ?_,
        fun z => ?_⟩
      · have e1 : a = α z ↔ α a = z :=
          ⟨fun h => by rw [h, hα], fun h => by rw [← h, hα]⟩
        have e2 : α a = α z ↔ a = z := α.injective.eq_iff
        simp only [e1, e2]
        ring
      · simp [cycleSum, sum_sub_distrib, sum_ite_eq, ind]
  let rep : X → X := fun a =>
    (Quotient.mk (Perm.SameCycle.setoid f ⊔ Perm.SameCycle.setoid α) a).out
  have hrep : ∀ a, (Perm.SameCycle.setoid f ⊔ Perm.SameCycle.setoid α) (rep a) a := fun a =>
    Quotient.mk_out a
  have key : (c : X → ℤ) = ∑ q : Quotient (Perm.SameCycle.setoid f),
      c q.out • (ind q.out - ind (rep q.out)) := by
    funext z
    simp only [sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
    have h1 : ∑ q : Quotient (Perm.SameCycle.setoid f), c q.out * ind q.out z = c z := by
      rw [sum_eq_single (Quotient.mk _ z)]
      · have hz : f.SameCycle z (Quotient.mk (Perm.SameCycle.setoid f) z).out :=
          (sameCycle_out f z).symm
        simp [ind, hz, hc hz.symm]
      · intro q _ hq
        have hn : ¬ f.SameCycle z q.out := fun h => hq (by
          rw [← Quotient.out_eq q]
          exact Quotient.sound h.symm)
        simp [ind, hn]
      · simp
    have h2 : ∑ q : Quotient (Perm.SameCycle.setoid f), c q.out * ind (rep q.out) z = 0 := by
      by_cases hz : f.SameCycle z (rep z)
      · rw [← h0 z]
        refine (sum_subset (subset_univ _) fun q _ hq => ?_).symm.trans (sum_congr rfl fun q hq => ?_)
        · have hn : ¬ f.SameCycle z (rep q.out) := fun h => hq <| mem_image.2
            ⟨q.out, mem_pieceDarts.2 (Setoid.trans' _ ((le_sup_left :
              Perm.SameCycle.setoid f ≤ _) h) (hrep q.out)), Quotient.out_eq q⟩
          simp [ind, hn]
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
          have he : rep (Quotient.mk (Perm.SameCycle.setoid f) y).out = rep z :=
            congrArg Quotient.out (Quotient.sound (Setoid.trans' _
              ((le_sup_left : Perm.SameCycle.setoid f ≤ _) (sameCycle_out f y))
              (Setoid.symm' _ (mem_pieceDarts.1 hy))))
          simp [ind, he, hz]
      · refine sum_eq_zero fun q _ => ?_
        have hn : ¬ f.SameCycle z (rep q.out) := fun h => hz (by
          have he : rep z = rep q.out := congrArg Quotient.out (Quotient.sound (Setoid.trans' _
            ((le_sup_left : Perm.SameCycle.setoid f ≤ _) h) (hrep q.out)))
          rwa [he])
        simp [ind, hn]
    rw [h1, h2, sub_zero]
  have hmem : c ∈ M := by
    rw [key]
    exact sum_mem fun q _ => zsmul_mem (hR (Setoid.symm' _ (hrep q.out))) _
  exact hmem

open Classical in
/-- **Turnings exist**: a map of genus zero with angles has one with any choice of the outer
faces, one in each piece. -/
theorem exists_isTurning_outer {σ α : Perm X} {γ : X → ℤ} (h : IsAngled σ α γ fun _ => 0)
    (O : Quotient (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) → X)
    (hO : ∀ q, Quotient.mk _ (O q) = q) :
    ∃ τ, IsTurning σ α γ τ ∧ ∀ q, cycleSum (σ * α) (stepTurn α γ τ) (O q) = 4 := by
  set φ := σ * α
  set P := fun x => Quotient.mk (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x
  set T := cycleSum φ (stepTurn α γ fun _ => 0)
  let e : X → ℤ := fun x => if φ.SameCycle (O (P x)) x then 4 else -4
  have hP : ∀ {x y}, φ.SameCycle x y → P x = P y := fun hxy =>
    Quotient.sound (Perm.sameCycle_setoid_mul_le σ α hxy)
  have he : ∀ {x y}, φ.SameCycle x y → e x = e y := fun {x y} hxy =>
    if_congr (by rw [hP hxy]; exact ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩) rfl rfl
  have hsup : Perm.SameCycle.setoid φ ⊔ Perm.SameCycle.setoid α =
      Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α := by
    refine le_antisymm (sup_le (Perm.sameCycle_setoid_mul_le σ α) le_sup_right)
      (sup_le ?_ le_sup_right)
    have hσα : σ = φ * α := Perm.ext fun z => (congrArg σ (h.involutive z)).symm
    rw [hσα]
    exact Perm.sameCycle_setoid_mul_le φ α
  obtain ⟨τ, hodd, hτ⟩ := exists_odd_cycleSum (f := φ) h.involutive (fun x => e x - T x)
    (fun hxy => by rw [he hxy, show T _ = T _ from cycleSum_eq_of_sameCycle _ hxy]) fun x => by
    have hp : pieceDarts φ α x = pieceDarts σ α x := by
      ext z
      rw [mem_pieceDarts, mem_pieceDarts, hsup]
    rw [hp, sum_sub_distrib]
    have h8 := h.sum_faces x
    set S := (pieceDarts σ α x).image (Quotient.mk (Perm.SameCycle.setoid φ))
    have hOP : O (P x) ∈ pieceDarts σ α x :=
      mem_pieceDarts.2 (Setoid.symm' _ (Quotient.exact (hO (P x))))
    have hPS : ∀ q ∈ S, P q.out = P x := by
      intro q hq
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
      exact (hP (sameCycle_out φ y)).trans (Quotient.sound (mem_pieceDarts.1 hy)).symm
    have h4 : ∑ q ∈ S, (e q.out + 4) = 8 := by
      rw [sum_eq_single_of_mem _ (mem_image_of_mem _ hOP) fun q hq hne => ?_]
      · have hm := hPS _ (mem_image_of_mem _ hOP)
        have ho : φ.SameCycle (O (P x)) (Quotient.mk (Perm.SameCycle.setoid φ) (O (P x))).out :=
          (sameCycle_out φ _).symm
        simp only [e]
        rw [if_pos (by rw [hm]; exact ho)]
        rfl
      · have hn : ¬ φ.SameCycle (O (P q.out)) q.out := by
          rw [hPS q hq]
          intro hq'
          exact hne (by rw [← Quotient.out_eq q]; exact Quotient.sound hq'.symm)
        simp [e, hn]
    change ∑ q ∈ S, (T q.out + 4) = 8 at h8
    rw [sum_add_distrib] at h4 h8
    linarith
  have hT : ∀ x, cycleSum φ (stepTurn α γ τ) x = e x := fun x => by
    have h1 := hτ x
    simp only [T, cycleSum, stepTurn, zero_add, sum_add_distrib] at h1 ⊢
    linarith
  refine ⟨τ, ⟨⟨h.involutive, h.ne, h.genusZero, h.vertex, hodd⟩, fun x => ?_⟩, fun q => ?_⟩
  · rw [hT]
    by_cases hx : φ.SameCycle (O (P x)) x <;> simp [e, hx]
  · rw [hT, show e (O q) = 4 from if_pos (by rw [show P (O q) = q from hO q])]

/-- Every map of genus zero with angles has a turning. -/
theorem exists_isTurning {σ α : Perm X} {γ : X → ℤ} (h : IsAngled σ α γ fun _ => 0) :
    ∃ τ, IsTurning σ α γ τ :=
  let ⟨τ, hτ, _⟩ := exists_isTurning_outer h Quotient.out Quotient.out_eq
  ⟨τ, hτ⟩

/-- Where the rotation is an involution that reverses the angles, the two directions of a face
turn oppositely. -/
theorem cycleSum_stepTurn_apply {σ α : Perm X} {γ τ : X → ℤ} (hσ : ∀ x, σ (σ x) = x)
    (hα : ∀ x, α (α x) = x) (hγ : ∀ x, γ (σ x) = -γ x) (hτ : ∀ x, τ (α x) = -τ x) (x : X) :
    cycleSum (σ * α) (stepTurn α γ τ) (α x) = -cycleSum (σ * α) (stepTurn α γ τ) x := by
  have hinv : (σ * α)⁻¹ = α * σ := Perm.ext fun z => by
    rw [Perm.inv_eq_iff_eq]
    simp [hα, hσ]
  have hcyc : ∀ y z, (σ * α).SameCycle (α y) z ↔ (σ * α).SameCycle y (α z) := by
    have hαinv : α⁻¹ = α := Perm.ext fun z => Perm.inv_eq_iff_eq.2 (hα z).symm
    have hconj : α * (σ * α) * α⁻¹ = (σ * α)⁻¹ := by
      rw [hinv, hαinv]
      ext z
      simp [hα]
    intro y z
    conv_rhs => rw [← Perm.sameCycle_inv, ← hconj, Perm.sameCycle_conj, hαinv, hα]
  unfold cycleSum
  rw [← sum_neg_distrib]
  have hmap : ∑ y with (σ * α).SameCycle (α x) y, stepTurn α γ τ y =
      ∑ y with (σ * α).SameCycle x y, (-τ y + γ y) := by
    refine sum_nbij' α α (fun y hy => ?_) (fun y hy => ?_) (fun y _ => hα y) (fun y _ => hα y)
      fun y _ => ?_
    · simpa [← hcyc] using hy
    · simpa [hcyc, hα] using hy
    · simp [stepTurn, hτ]
  have hstep : ∑ y with (σ * α).SameCycle x y, γ y =
      ∑ y with (σ * α).SameCycle x y, -γ (α y) := by
    refine sum_nbij' (fun z => (σ * α)⁻¹ z) (fun z => (σ * α) z) (fun y hy => ?_) (fun y hy => ?_)
      (fun y _ => (σ * α).apply_symm_apply y) (fun y _ => (σ * α).symm_apply_apply y) fun y _ => ?_
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact Perm.sameCycle_symm_apply_right.2 hy
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact Perm.sameCycle_apply_right.2 hy
    · rw [← hγ, hinv]
      simp [hσ, hα]
  rw [hmap, sum_add_distrib, hstep, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by simp [stepTurn]; ring

end CombinatorialMapB
