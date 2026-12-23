/-
The box tensor product of bimodules whose one-manifolds have no closed component in their union.
-/
import Canon.Lemmas.BorderedKnot.GradingLaws
import Canon.Lemmas.BorderedKnot.PairingChains

/-!
# Tensor products of adapted bimodules

The weights at two points of one component of the union of two one-manifolds differ by a number that
the generators determine.  So when the union has no closed component, all weights between two
bimodules that are graded by the one-manifolds are bounded, the sums in their box tensor product are
finite, and the product is graded by the union.

## Main definition

* `BorderedKnot.DAOperations.SameComponent`: the components of the union of two one-manifolds.

## Main results

* `BorderedKnot.DAOperations.settled_of_union`: the sums are finite.
* `BorderedKnot.DAOperations.isDABimodule_box_of_union`: the tensor product is a type DA bimodule,
  graded by the union.
-/

namespace BorderedKnot.DAOperations

open SliceAlgebra

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}

/-- The sign with which the weight at a boundary point enters the balance on its arc. -/
def pointSign (S₂ S₁ : Finset ℕ) : ℕ ⊕ ℕ → ℚ :=
  Sum.elim (fun t => if t ∈ S₂ then 1 else -1) fun t => if t ∈ S₁ then -1 else 1

/-- The signs are `1` and `-1`, so they can be moved to the other side. -/
theorem eq_pointSign_mul_sub {p : ℕ ⊕ ℕ} {a b d : ℚ} (h : b - a = pointSign S₂ S₁ p * d) :
    d = pointSign S₂ S₁ p * b - pointSign S₂ S₁ p * a := by
  have hs : pointSign S₂ S₁ p * pointSign S₂ S₁ p = 1 := by
    rcases p with t | t <;> simp only [pointSign, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp
  rw [← mul_sub, h, ← mul_assoc, hs, one_mul]

/-- The two ends of an arc have opposite signs. -/
theorem pointSign_partner (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W) {p : ℕ ⊕ ℕ}
    (hp : p ∈ boundaryPoints m₂ m₁) : pointSign S₂ S₁ (W p) = -pointSign S₂ S₁ p := by
  obtain ⟨-, -, -, h⟩ := hW p hp
  generalize W p = q at h ⊢
  rcases p with t | t <;> rcases q with u | u <;>
    simp only [IsUpward, pointSign, Sum.elim_inl, Sum.elim_inr, Sum.isLeft_inl, Sum.isLeft_inr,
      ne_eq, not_true_eq_false, iff_false, reduceCtorEq, not_false_eq_true, iff_true] at h ⊢ <;>
    split_ifs <;> first | (exfalso; tauto) | simp

/-- The balance on an arc says that the grading changes by the difference of the weights at the two
ends of the arc. -/
theorem balance_iff (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W) {p : ℕ ⊕ ℕ}
    (hp : p ∈ boundaryPoints m₂ m₁) (o i : ℕ → ℚ) (a b : ℚ) :
    (let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
        (fun t => if t ∈ S₁ then -1 else 1)
      let out : ℕ ⊕ ℕ → ℚ := Sum.elim o (fun _ => 0)
      let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) i
      a + (σ p * inp p + σ (W p) * inp (W p)) = b + (σ p * out p + σ (W p) * out (W p))) ↔
    b - a = pointSign S₂ S₁ p * (Sum.elim o i p - Sum.elim o i (W p)) := by
  obtain ⟨-, -, -, h⟩ := hW p hp
  generalize W p = q at h ⊢
  rcases p with t | t <;> rcases q with u | u <;>
    simp only [IsUpward, pointSign, Sum.elim_inl, Sum.elim_inr, Sum.isLeft_inl, Sum.isLeft_inr,
      ne_eq, not_true_eq_false, iff_false, reduceCtorEq, not_false_eq_true, iff_true] at h ⊢ <;>
    split_ifs <;> first | (exfalso; tauto) | (constructor <;> intro e <;> linarith)

variable {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
  {WX WY : ℕ ⊕ ℕ → ℕ ⊕ ℕ}

/-- The balance on the arcs holds for the iterated operations. -/
theorem path_balance (hW : IsOrientedMatching m₂ S₂ m₁ S₁ W) {gr : Y.Gen → ℕ ⊕ ℕ → ℚ}
    (hgr : ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (Y.op x as y) b ≠ 0 →
      ∀ p ∈ boundaryPoints m₂ m₁,
        let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S₂ then -1 else 1)
          (fun t => if t ∈ S₁ then -1 else 1)
        let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0)
        let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2)
        gr x p + (σ p * inp p + σ (W p) * inp (W p)) =
          gr y p + (σ p * out p + σ (W p) * out (W p)))
    {p : ℕ ⊕ ℕ} (hp : p ∈ boundaryPoints m₂ m₁) (steps : List Y.Step) (h h' : Y.Gen)
    (hc : open Classical in Y.pathCoeff h steps h' ≠ 0) :
    let w : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => inputWeight (Y.outputsOf steps) t / 2)
      fun t => inputWeight (steps.map fun s => s.1).flatten t / 2
    gr h' p - gr h p = pointSign S₂ S₁ p * (w p - w (W p)) := by
  classical
  refine path_induction (fun h u l h' => gr h' p - gr h p = pointSign S₂ S₁ p *
    (Sum.elim (fun t => (inputWeight l t : ℚ) / 2) (fun t => (inputWeight u t : ℚ) / 2) p -
      Sum.elim (fun t => (inputWeight l t : ℚ) / 2) (fun t => (inputWeight u t : ℚ) / 2) (W p)))
    (fun h => ?_) (fun h u b z v l h' hb hv => ?_) steps h h' hc
  · rcases p with t | t <;> rcases W _ with s | s <;> simp [inputWeight]
  · have e := (balance_iff hW hp _ _ _ _).1 (hgr h u z b hb p hp)
    generalize W p = q at e hv ⊢
    rcases p with t | t <;> rcases q with s | s <;>
      simp only [Sum.elim_inl, Sum.elim_inr, inputWeight, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, Nat.cast_add] at e hv ⊢ <;> linarith

/-- Two points of the three lines of a tensor product lie on the same component of the union of the
one-manifolds `WX` and `WY`: they are joined by arcs. -/
def SameComponent (m₃ m₂ m₁ : ℕ) (WX WY : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : ℕ ⊕ ℕ ⊕ ℕ → ℕ ⊕ ℕ ⊕ ℕ → Prop :=
  Relation.EqvGen fun a b =>
    (∃ p ∈ boundaryPoints m₃ m₂, Sum.map id Sum.inl p = a ∧ Sum.map id Sum.inl (WX p) = b) ∨
      ∃ p ∈ boundaryPoints m₂ m₁, Sum.inr p = a ∧ Sum.inr (WY p) = b

/-- The difference of the weights at two points of the same component is the change of a function
of the generators. -/
theorem exists_potential (hX : X.IsGradedBy WX) (hY : Y.IsGradedBy WY) {a b : ℕ ⊕ ℕ ⊕ ℕ}
    (h : SameComponent m₃ m₂ m₁ WX WY a b) : ∃ R : X.Gen × Y.Gen → ℚ,
      ∀ (g g' : X.Gen) (h h' : Y.Gen) (steps : List Y.Step) (l : List (PureElement m₂ k₂ S₂))
        (c : PureElement m₃ k₃ S₃), (open Classical in Y.pathCoeff h steps h' ≠ 0) →
        (∀ t, inputWeight l t = inputWeight (Y.outputsOf steps) t) → coeff (X.op g l g') c ≠ 0 →
        let w : ℕ ⊕ ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => c.totalWeight t / 2)
          (Sum.elim (fun t => inputWeight (Y.outputsOf steps) t / 2)
            fun t => inputWeight (steps.map fun s => s.1).flatten t / 2)
        w a - w b = R (g', h') - R (g, h) := by
  obtain ⟨hWX, -, grX, -, -, hgrX⟩ := hX
  obtain ⟨hWY, -, grY, -, -, hgrY⟩ := hY
  induction h with
  | rel a b hab =>
    rcases hab with ⟨p, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩
    · refine ⟨fun z => pointSign S₃ S₂ p * grX z.1 p, fun g g' h h' steps l c hc hl hx => ?_⟩
      have e := (balance_iff hWX hp _ _ _ _).1 (hgrX g l g' c hx p hp)
      have hw (q : ℕ ⊕ ℕ) : Sum.elim (fun t => (c.totalWeight t : ℚ) / 2)
          (fun t => (inputWeight l t : ℚ) / 2) q = Sum.elim (fun t => (c.totalWeight t : ℚ) / 2)
            (Sum.elim (fun t => (inputWeight (Y.outputsOf steps) t : ℚ) / 2)
              fun t => (inputWeight (steps.map fun s => s.1).flatten t : ℚ) / 2)
            (Sum.map id Sum.inl q) := by
        rcases q with t | t <;> simp [hl]
      rw [hw, hw] at e
      exact eq_pointSign_mul_sub e
    · refine ⟨fun z => pointSign S₂ S₁ p * grY z.2 p, fun g g' h h' steps l c hc hl hx => ?_⟩
      exact eq_pointSign_mul_sub (path_balance hWY hgrY hp steps h h' hc)
  | refl a => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ => by simp⟩
  | symm a b _ ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨-R, fun g g' h h' steps l c hc hl hx => ?_⟩
    have := hR g g' h h' steps l c hc hl hx
    simp only [Pi.neg_apply] at this ⊢
    linarith
  | trans a b c _ _ ih ih' =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨R', hR'⟩ := ih'
    refine ⟨R + R', fun g g' h h' steps l c hc hl hx => ?_⟩
    have e := hR g g' h h' steps l c hc hl hx
    have e' := hR' g g' h h' steps l c hc hl hx
    simp only [Pi.add_apply] at e e' ⊢
    linarith

/-- When the union of the one-manifolds has no closed component, every point between the two
bimodules lies on a component with a point of the incoming line or an upward outgoing one. -/
theorem exists_end_of_union (hW : IsOrientedMatching m₃ S₃ m₁ S₁ W)
    (hjoin : ∀ p ∈ boundaryPoints m₃ m₁, SameComponent m₃ m₂ m₁ WX WY (Sum.map id Sum.inr p)
      (Sum.map id Sum.inr (W p)))
    (hopen : ∀ t ∈ Finset.Icc 1 m₂, ∃ p ∈ boundaryPoints m₃ m₁,
      SameComponent m₃ m₂ m₁ WX WY (Sum.inr (Sum.inl t)) (Sum.map id Sum.inr p))
    {t : ℕ} (ht : t ∈ Finset.Icc 1 m₂) : ∃ p ∈ boundaryPoints m₃ m₁,
      SameComponent m₃ m₂ m₁ WX WY (Sum.inr (Sum.inl t)) (Sum.map id Sum.inr p) ∧
        ∀ u, p = Sum.inl u → u ∈ S₃ := by
  obtain ⟨p, hp, htp⟩ := hopen t ht
  by_cases h : ∀ u, p = Sum.inl u → u ∈ S₃
  · exact ⟨p, hp, htp, h⟩
  · push Not at h
    obtain ⟨u, rfl, hu⟩ := h
    obtain ⟨h1, -, -, h2⟩ := hW _ hp
    refine ⟨_, h1, htp.trans _ _ _ (hjoin _ hp), fun v hv => ?_⟩
    simpa [IsUpward, hv, hu] using h2

open Classical in
/-- When the union of the one-manifolds has no closed component, the pair is settled. -/
theorem settled_of_union (hX : X.IsGradedBy WX) (hY : Y.IsDABimodule) (hYW : Y.IsGradedBy WY)
    (hW : IsOrientedMatching m₃ S₃ m₁ S₁ W)
    (hjoin : ∀ p ∈ boundaryPoints m₃ m₁, SameComponent m₃ m₂ m₁ WX WY (Sum.map id Sum.inr p)
      (Sum.map id Sum.inr (W p)))
    (hopen : ∀ t ∈ Finset.Icc 1 m₂, ∃ p ∈ boundaryPoints m₃ m₁,
      SameComponent m₃ m₂ m₁ WX WY (Sum.inr (Sum.inl t)) (Sum.map id Sum.inr p)) :
    Settled X Y := by
  refine settled_of_bound hY fun g h as => ?_
  have key (z : X.Gen × Y.Gen) (t : ℕ) (ht : t ∈ Finset.Icc 1 m₂) : ∃ B : ℕ,
      ∀ steps : List Y.Step, (steps.map fun s => s.1).flatten = as →
        Y.pathCoeff h steps z.2 ≠ 0 → ∀ l : List (PureElement m₂ k₂ S₂),
          (∀ t, inputWeight l t = inputWeight (Y.outputsOf steps) t) →
          (l.map PureElement.maslov).sum = ((Y.outputsOf steps).map PureElement.maslov).sum →
            steps.length ≤ l.length + 1 → X.op g l z.1 ≠ 0 →
              inputWeight (Y.outputsOf steps) t ≤ B := by
    obtain ⟨p, hp, htp, hu⟩ := exists_end_of_union hW hjoin hopen ht
    obtain ⟨R, hR⟩ := exists_potential hX hYW htp
    rcases p with u | s
    · obtain ⟨K, hK⟩ : ∃ K : ℤ, K = m₃ + 2 - (X.maslov g - X.maslov z.1 + (Y.maslov h -
          Y.maslov z.2 + (as.map PureElement.maslov).sum + as.length)) := ⟨_, rfl⟩
      refine ⟨⌈(K : ℚ) + 2 * (R z - R (g, h))⌉₊, fun steps hfl hc l hw hl hlen hne => ?_⟩
      obtain ⟨c, hc'⟩ := exists_coeff_ne_zero hne
      have e := hR g z.1 h z.2 steps l c hc hw hc'
      have e' : (c.totalWeight u : ℤ) ≤ K := by
        have h1 := hX.2.1 g l z.1 c hc'
        have h2 : c.gens.card ≤ m₃ :=
          (Finset.card_le_card (c.gens_subset.trans Finset.inter_subset_right)).trans (by simp)
        have h3 := Finset.single_le_sum (f := fun s => (c.totalWeight s : ℤ))
          (fun s _ => Int.natCast_nonneg _)
          (Finset.mem_inter.2 ⟨hu u rfl, Finset.inl_mem_disjSum.1 hp⟩)
        have h4 := path_maslov hY steps _ _ hc
        rw [hfl, show (Y.outputsOf steps).length = steps.length from List.length_map ..] at h4
        simp only [PureElement.maslov] at *
        omega
      replace e' : (c.totalWeight u : ℚ) ≤ K := by exact_mod_cast e'
      have : (inputWeight (Y.outputsOf steps) t : ℚ) ≤ K + 2 * (R z - R (g, h)) := by
        simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, id] at e
        linarith
      exact_mod_cast this.trans (Nat.le_ceil _)
    · refine ⟨⌈(inputWeight as s : ℚ) + 2 * (R z - R (g, h))⌉₊,
        fun steps hfl hc l hw hl hlen hne => ?_⟩
      obtain ⟨c, hc'⟩ := exists_coeff_ne_zero hne
      have e := hR g z.1 h z.2 steps l c hc hw hc'
      have : (inputWeight (Y.outputsOf steps) t : ℚ) ≤
          inputWeight as s + 2 * (R z - R (g, h)) := by
        simp only [hfl, Sum.elim_inl, Sum.elim_inr, Sum.map_inr] at e
        linarith
      exact_mod_cast this.trans (Nat.le_ceil _)
  choose B hB using key
  refine ⟨Finset.univ.sup fun z => ∑ t ∈ (S₂ ∩ Finset.Icc 1 m₂).attach,
    B z t.1 (Finset.mem_inter.1 t.2).2, fun g' h' steps hfl hc l hw hl hlen hne => ?_⟩
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (g', h')))
  rw [← Finset.sum_attach]
  exact Finset.sum_le_sum fun t _ => hB (g', h') t.1 _ steps hfl hc l hw hl hlen hne

/-- **The tensor product of adapted bimodules.**  Let `X` and `Y` be type DA bimodules that are
graded by the one-manifolds `WX` and `WY`, and let the union of the two have no closed component:
every point of the line between them lies on a component with an outer point.  Then the box tensor
product is defined, it is a type DA bimodule, and it is graded by the union, that is by the `W` that
joins the two outer points of each component. -/
theorem isDABimodule_box_of_union (hX : X.IsDABimodule) (hXW : X.IsGradedBy WX)
    (hY : Y.IsDABimodule) (hYW : Y.IsGradedBy WY) (hW : IsOrientedMatching m₃ S₃ m₁ S₁ W)
    (hjoin : ∀ p ∈ boundaryPoints m₃ m₁, SameComponent m₃ m₂ m₁ WX WY (Sum.map id Sum.inr p)
      (Sum.map id Sum.inr (W p)))
    (hopen : ∀ t ∈ Finset.Icc 1 m₂, ∃ p ∈ boundaryPoints m₃ m₁,
      SameComponent m₃ m₂ m₁ WX WY (Sum.inr (Sum.inl t)) (Sum.map id Sum.inr p)) :
    X.IsBoxDefined Y ∧ (X.box Y).IsDABimodule ∧ (X.box Y).IsGradedBy W := by
  have hs := settled_of_union hXW hY hYW hW hjoin hopen
  have hB := hs.isDABimodule_box hX hY
  refine ⟨hs.isBoxDefined, hB, hW, hB.maslov_op, ?_⟩
  choose R hR using fun p : {p // p ∈ boundaryPoints m₃ m₁} =>
    exists_potential hXW hYW (hjoin p.1 p.2)
  let P (x : (X.box Y).Gen) (p : ℕ ⊕ ℕ) : ℚ :=
    if hp : p ∈ boundaryPoints m₃ m₁ then pointSign S₃ S₁ p * R ⟨p, hp⟩ x.1 else 0
  let H (x : (X.box Y).Gen) (p : ℕ ⊕ ℕ) : ℚ := (P x p + P x (W p)) / 2
  let D (x : (X.box Y).Gen) : ℚ :=
    (2 * (X.box Y).alexander x - ∑ p ∈ boundaryPoints m₃ m₁, H x p) / (boundaryPoints m₃ m₁).card
  have hH : ∀ x as y, ∀ c : PureElement m₃ k₃ S₃, coeff ((X.box Y).op x as y) c ≠ 0 →
      ∀ p ∈ boundaryPoints m₃ m₁,
        let w : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => c.totalWeight t / 2) fun t => inputWeight as t / 2
        H y p - H x p = pointSign S₃ S₁ p * (w p - w (W p)) := by
    intro x as y c hc p hp w
    obtain ⟨steps, hfl, hpath, hx⟩ := exists_steps_of_box hc
    have hP (q : ℕ ⊕ ℕ) (hq : q ∈ boundaryPoints m₃ m₁) :
        P y q - P x q = pointSign S₃ S₁ q * (w q - w (W q)) := by
      have e := hR ⟨q, hq⟩ x.1.1 y.1.1 x.1.2 y.1.2 steps _ c hpath (fun _ => rfl) hx
      have hw (r : ℕ ⊕ ℕ) : Sum.elim (fun t => (c.totalWeight t : ℚ) / 2)
          (Sum.elim (fun t => (inputWeight (Y.outputsOf steps) t : ℚ) / 2)
            fun t => (inputWeight (steps.map fun s => s.1).flatten t : ℚ) / 2)
          (Sum.map id Sum.inr r) = w r := by
        rcases r with t | t <;> simp [w, hfl]
      rw [← hw, ← hw, e]
      simp only [P, dif_pos hq, mul_sub]
    obtain ⟨h1, h2, -⟩ := hW p hp
    have e := hP p hp
    have e' := hP (W p) h1
    rw [h2, pointSign_partner hW hp] at e'
    simp only [H]
    linarith
  refine ⟨fun x p => H x p + D x, fun x p hp => ?_, fun x => ?_, fun x as y c hc p hp => ?_⟩
  · simp only [H, (hW p hp).2.1, add_comm]
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rcases (boundaryPoints m₃ m₁).eq_empty_or_nonempty with h | h
    · obtain ⟨h₃, h₁⟩ := Finset.disjSum_eq_empty.1 h
      have h₂ : Finset.Icc 1 m₂ = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => by
        obtain ⟨p, hp, -⟩ := hopen t ht
        simp [h] at hp
      obtain ⟨-, -, _, -, hX', -⟩ := hXW
      obtain ⟨-, -, _, -, hY', -⟩ := hYW
      show X.alexander x.1.1 + Y.alexander x.1.2 = _
      simp [hX', hY', boundaryPoints, h₁, h₂, h₃]
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h.card_ne_zero)]
      ring
  · refine (balance_iff hW hp _ _ _ _).2 ?_
    have hD : D y = D x := by
      let w : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => c.totalWeight t / 2) fun t => inputWeight as t / 2
      have h1 : ∑ p ∈ boundaryPoints m₃ m₁, pointSign S₃ S₁ p * w p =
          (as.map PureElement.alexander).sum - c.alexander := by
        rw [sum_alexander_eq, PureElement.alexander, boundaryPoints, Finset.sum_disjSum, add_comm,
          sub_eq_add_neg, ← Finset.sum_neg_distrib]
        refine congrArg₂ _ rfl (Finset.sum_congr rfl fun t _ => ?_)
        simp only [pointSign, w, Sum.elim_inl]
        split_ifs <;> ring
      have h2 := sum_boundaryPoints_comp hW fun q => pointSign S₃ S₁ q * w q
      rw [Finset.sum_congr rfl fun p hp => by rw [pointSign_partner hW hp, neg_mul],
        Finset.sum_neg_distrib] at h2
      have h3 := Finset.sum_congr rfl (hH x as y c hc)
      simp only [mul_sub, Finset.sum_sub_distrib] at h3
      have h4 := hB.alexander_op x as y c hc
      exact congrArg (· / ((boundaryPoints m₃ m₁).card : ℚ)) (by linarith)
    show H y p + D y - (H x p + D x) = _
    rw [hD, add_sub_add_right_eq_sub]
    exact hH x as y c hc p hp

end BorderedKnot.DAOperations
