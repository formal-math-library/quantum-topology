/-
A family of bracket words shaped like necklaces, and the sums over indices that they give.
-/
import Canon.Lemmas.FiniteTypeBound.BracketValue
import Canon.Lemmas.FiniteTypeBound.BridgeOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Necklaces

A necklace is a cycle of segments. A segment with no parts is a leg on the cycle, a segment with
one part `r` is a bubble with `r` legs and a segment with two parts is a bridge with `r` and `s`
legs on two successive edges. It is written as a list of bracket trees over chord ends, one tree
for each segment and one for each leg inside a bubble or bridge. The sum over indices of the
chords of the products of the diagonal forms of these trees is computed exactly: the segments act
on off-diagonal matrix units by scalars.

## Main definitions

* `FiniteTypeBound.necklaceSlots`: the bracket trees of a necklace.
* `FiniteTypeBound.segmentEigen`: the scalar of a segment.
-/

noncomputable section

namespace FiniteTypeBound

open MvPolynomial

/-! ### Sums over the indices of chains -/

/-- A sum over the states along a chain that can only stay in one state. -/
theorem sum_chain {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] (w : V → R) (r : ℕ)
    (G : V → V → R) :
    ∑ c : Fin (r + 1) → V, G (c 0) (c (Fin.last r))
        * ∏ k : Fin r, (if c k.succ = c k.castSucc then w (c k.castSucc) else 0)
      = ∑ u, G u u * w u ^ r := by
  induction r generalizing G with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _ _ fun c => rfl
  | succ r ih =>
    rw [← (Fin.consEquiv fun _ : Fin (r + 2) => V).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) ((ih fun u v => G u v * w u).trans ?_)
    · simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.castSucc_zero,
        Fin.cons_succ, ← Fin.succ_last, ← Fin.succ_castSucc]
      rw [Finset.sum_eq_single (c 0)]
      · rw [if_pos rfl]
        ring
      · intro v _ hv
        rw [if_neg (Ne.symm hv), zero_mul, mul_zero]
      · simp
    · exact Finset.sum_congr rfl fun u _ => by ring

/-- A sum over the states along several chains. -/
theorem sum_chains {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] (w : V → R) :
    ∀ {n : ℕ} (r : Fin n → ℕ) (G : (Fin n → V) → (Fin n → V) → R),
      ∑ ψ : ∀ i, Fin (r i + 1) → V, G (fun i => ψ i 0) (fun i => ψ i (Fin.last (r i)))
          * ∏ i, ∏ k : Fin (r i),
            (if ψ i k.succ = ψ i k.castSucc then w (ψ i k.castSucc) else 0)
        = ∑ u : Fin n → V, G u u * ∏ i, w (u i) ^ r i
  | 0, r, G => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fintype.sum_unique]
    congr 1 <;> exact funext fun i => i.elim0
  | n + 1, r, G => by
    have hG : ∀ a b : Fin (n + 1) → V,
        G a b = G (Fin.cons (a 0) (Fin.tail a)) (Fin.cons (b 0) (Fin.tail b)) := by simp
    rw [← (Fin.consEquiv fun i => Fin (r i + 1) → V).sum_comp,
      ← (Fin.consEquiv fun _ : Fin (n + 1) => V).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have hrec := fun c : Fin (r 0 + 1) → V => sum_chains w (fun i => r i.succ)
      (fun a b => G (Fin.cons (c 0) a) (Fin.cons (c (Fin.last _)) b))
    have hchain := sum_chain w (r 0) fun x y =>
      ∑ a : Fin n → V, G (Fin.cons x a) (Fin.cons y a) * ∏ i, w (a i) ^ r i.succ
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (hchain.trans ?_)
    · rw [← hrec c, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [hG]
      simp only [Fin.cons_zero, Fin.tail_def, Fin.cons_succ]
      ring
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring

open Fin.NatCast in
/-- In a cycle of steps of which one can only stay in a good state and the others can only stay
at good states, the sum over the paths is the sum over the constant paths. -/
theorem sum_prod_cycle {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] {m : ℕ}
    (K : Fin (m + 1) → V → V → R) (good : V → Prop)
    (hK : ∀ l u v, good u → v ≠ u → K l u v = 0) (l₀ : Fin (m + 1))
    (h₀ : ∀ u v, ¬ good u ∨ v ≠ u → K l₀ u v = 0) :
    ∑ u : Fin (m + 1) → V, ∏ l, K l (u (l - 1)) (u l) = ∑ v, ∏ l, K l v v := by
  symm
  rw [← Finset.sum_image (s := Finset.univ) (g := fun v : V => fun _ : Fin (m + 1) => v)
    (f := fun u => ∏ l, K l (u (l - 1)) (u l)) fun v _ v' _ h => congrFun h 0]
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
  by_contra hne
  have hne' : ∀ l, K l (u (l - 1)) (u l) ≠ 0 := fun l h =>
    hne (Finset.prod_eq_zero (Finset.mem_univ l) h)
  have hgood : good (u (l₀ - 1)) := by_contra fun h => hne' l₀ (h₀ _ _ (Or.inl h))
  have hstep : ∀ k : ℕ, u (l₀ + (k : Fin (m + 1))) = u (l₀ - 1) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact by_contra fun h => hne' l₀ (h₀ _ _ (Or.inr h))
    | succ k ih =>
      have hl : l₀ + ((k + 1 : ℕ) : Fin (m + 1)) - 1 = l₀ + (k : Fin (m + 1)) := by
        rw [Nat.cast_succ, ← add_assoc, add_sub_cancel_right]
      refine by_contra fun h => hne' (l₀ + ((k + 1 : ℕ) : Fin (m + 1))) ?_
      rw [hl]
      exact hK _ _ _ (ih ▸ hgood) (by rwa [ih])
  refine hu (Finset.mem_image.mpr ⟨u (l₀ - 1), Finset.mem_univ _, funext fun l => ?_⟩)
  rw [← hstep (l - l₀).val, Fin.cast_val_eq_self, add_sub_cancel]

/-- A word that has every end among its letters and has only as many letters as there are ends
has every end once. -/
theorem count_eq_one_of_length {κ : Type*} [Fintype κ] [DecidableEq κ] {u : List (κ × Bool)}
    (hmem : ∀ x, x ∈ u) (hlen : u.length = 2 * Fintype.card κ) (x : κ × Bool) :
    u.count x = 1 := by
  have hperm := List.subperm_of_subset (Finset.nodup_toList (Finset.univ : Finset (κ × Bool)))
    fun y _ => hmem y
  have := hperm.perm_of_length_le (by
    rw [hlen, Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    omega)
  rw [← this.count_eq, List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]

/-! ### The trees of a necklace -/

variable {m : ℕ} (ν : Fin (m + 1) → List ℕ)

/-- The tree `T` extended by the last end `p` of a chain of legs and the first and last ends of
the chains after it: the last end of a chain is bracketed with the first end of the next. -/
def extendChains {α : Type*} (T : FreeMagma α) (p : α) : List (α × α) → FreeMagma α
  | [] => T * .of p
  | (d₀, d₁) :: es => extendChains (T * (.of p * .of d₀)) d₁ es

/-- The tree of a segment over the incoming end `x`, the outgoing end `y` and the first and last
ends of the chains of legs. -/
def junction {α : Type*} (x y : α) : List (α × α) → FreeMagma α
  | [] => .of x * .of y
  | (c₀, c₁) :: es => extendChains (.of x * .of c₀) c₁ es * .of y

/-- The positions of the chords inside the segments. -/
abbrev InnerChord : Type :=
  (l : Fin (m + 1)) × (i : Fin (ν l).length) × Fin ((ν l)[i] + 1)

/-- The chords of a necklace: one leaving each segment, and those inside the segments. -/
abbrev NecklaceChord : Type := Fin (m + 1) ⊕ InnerChord ν

/-- The positions of the legs inside the segments. -/
abbrev InnerLeg : Type := (l : Fin (m + 1)) × (i : Fin (ν l).length) × Fin (ν l)[i]

/-- The chord before a leg inside a segment. -/
def beforeLeg (p : InnerLeg ν) : NecklaceChord ν := .inr ⟨p.1, p.2.1, p.2.2.castSucc⟩

/-- The chord after a leg inside a segment. -/
def afterLeg (p : InnerLeg ν) : NecklaceChord ν := .inr ⟨p.1, p.2.1, p.2.2.succ⟩

/-- The first and last ends of the chains of a segment. -/
def segmentEnds (l : Fin (m + 1)) : List ((NecklaceChord ν × Bool) × (NecklaceChord ν × Bool)) :=
  List.ofFn fun i => ((.inr ⟨l, i, 0⟩, false), (.inr ⟨l, i, Fin.last _⟩, true))

/-- The tree of a segment in a necklace. -/
def segmentSlot (l : Fin (m + 1)) : FreeMagma (NecklaceChord ν × Bool) :=
  junction (.inl (l - 1), true) (.inl l, false) (segmentEnds ν l)

/-- The tree of a leg inside a segment. -/
def legSlot (p : InnerLeg ν) : FreeMagma (NecklaceChord ν × Bool) :=
  .of (beforeLeg ν p, true) * .of (afterLeg ν p, false)

/-- The bracket trees of a necklace. -/
def necklaceSlots : List (FreeMagma (NecklaceChord ν × Bool)) :=
  List.ofFn (segmentSlot ν) ++ (Finset.univ : Finset (InnerLeg ν)).toList.map (legSlot ν)

/-- The number of trees of a necklace. -/
theorem length_necklaceSlots :
    (necklaceSlots ν).length = m + 1 + ∑ l, (ν l).sum := by
  simp [necklaceSlots, Fintype.card_sigma, ← List.sum_ofFn]
  ring

/-- The number of chords of a necklace. -/
theorem card_necklaceChord :
    Fintype.card (NecklaceChord ν) = m + 1 + ∑ l, ((ν l).sum + (ν l).length) := by
  simp [Fintype.card_sigma, Finset.sum_add_distrib, ← List.sum_ofFn]

/-- All trees of a necklace are brackets. -/
theorem isBracket_necklaceSlots : ∀ T ∈ necklaceSlots ν, IsBracket T := by
  intro T hT
  rcases List.mem_append.mp hT with h | h
  · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp h
    unfold segmentSlot
    rcases segmentEnds ν l with - | ⟨c, t⟩ <;> exact trivial
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp h
    trivial

/-- The ends in the tree of a segment. -/
theorem perm_leaves_segmentSlot (l : Fin (m + 1)) :
    (leaves (segmentSlot ν l)).Perm ((.inl (l - 1), true) :: (.inl l, false) ::
      (List.finRange (ν l).length).flatMap fun i =>
        [(.inr ⟨l, i, 0⟩, false), (.inr ⟨l, i, Fin.last _⟩, true)]) := by
  have hext : ∀ {α : Type} (es : List (α × α)) (T : FreeMagma α) (p : α),
      leaves (extendChains T p es) = leaves T ++ p :: es.flatMap fun e => [e.1, e.2] := by
    intro α es
    induction es with
    | nil => exact fun T p => rfl
    | cons d es ih =>
      intro T p
      rw [extendChains, ih]
      exact List.append_assoc _ [p, d.1] _
  have key : ∀ {α : Type} (x y : α) (es : List (α × α)),
      (leaves (junction x y es)).Perm (x :: y :: es.flatMap fun e => [e.1, e.2]) := by
    rintro α x y (- | ⟨⟨c₀, c₁⟩, es⟩)
    · exact List.Perm.refl _
    · show (leaves (extendChains (.of x * .of c₀) c₁ es) ++ [y]).Perm _
      rw [hext]
      exact List.Perm.cons _ (List.perm_append_singleton _ (c₀ :: c₁ :: _))
  refine (key _ _ _).trans (List.Perm.of_eq ?_)
  simp [segmentEnds, List.ofFn_eq_map, List.flatMap_map]

/-- The trees of a necklace name every end once. -/
theorem isPaired_necklaceSlots : IsPaired (necklaceSlots ν) := by
  have hmem : ∀ x, x ∈ allLeaves (necklaceSlots ν) := by
    have hseg : ∀ l x, x ∈ leaves (segmentSlot ν l) → x ∈ allLeaves (necklaceSlots ν) :=
      fun l x hx => List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_append_left _
        (List.mem_ofFn.mpr ⟨l, rfl⟩), rfl⟩, hx⟩
    have hleg : ∀ p x, x ∈ leaves (legSlot ν p) → x ∈ allLeaves (necklaceSlots ν) :=
      fun p x hx => List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_append_right _
        (List.mem_map.mpr ⟨p, by simp, rfl⟩), rfl⟩, hx⟩
    rintro ⟨l | ⟨l, i, k⟩, s⟩
    · cases s
      · exact hseg l _ ((perm_leaves_segmentSlot ν l).mem_iff.mpr (by simp))
      · exact hseg (l + 1) _ ((perm_leaves_segmentSlot ν _).mem_iff.mpr (by simp))
    · cases s
      · induction k using Fin.cases with
        | zero =>
          exact hseg l _ ((perm_leaves_segmentSlot ν l).mem_iff.mpr (by simp))
        | succ k => exact hleg ⟨l, i, k⟩ _ (by simp [legSlot, leaves, beforeLeg, afterLeg])
      · induction k using Fin.lastCases with
        | last => exact hseg l _ ((perm_leaves_segmentSlot ν l).mem_iff.mpr (by simp))
        | cast k => exact hleg ⟨l, i, k⟩ _ (by simp [legSlot, leaves, beforeLeg, afterLeg])
  have hlen : (allLeaves (necklaceSlots ν)).length
      = 2 * Fintype.card (NecklaceChord ν) := by
    have h₁ : ∀ l, (leaves (segmentSlot ν l)).length = 2 + 2 * (ν l).length := fun l => by
      rw [(perm_leaves_segmentSlot ν l).length_eq]
      simp [List.length_flatMap]
      ring
    rw [card_necklaceChord ν]
    simp [allLeaves, necklaceSlots, List.length_flatten, List.sum_ofFn, Function.comp_def, h₁,
      legSlot, leaves, Fintype.card_sigma, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [← List.sum_ofFn]
    ring
  exact count_eq_one_of_length hmem hlen

open Fin.NatCast in
/-- The trees of a necklace link all its chords. -/
theorem isLinked_necklaceSlots : IsLinked (necklaceSlots ν) := by
  intro J hne huniv
  by_contra hcon
  push Not at hcon
  have hsame : ∀ T ∈ necklaceSlots ν, ∀ a ∈ leaves T, ∀ b ∈ leaves T, a.1 ∈ J → b.1 ∈ J :=
    fun T hT a ha b hb haJ => by
      obtain ⟨c, hc⟩ : ∃ c, c = b := ⟨b, rfl⟩
      exact hcon T hT ⟨a, ha, haJ⟩ b hb
  have hiff : ∀ T ∈ necklaceSlots ν, ∀ a ∈ leaves T, ∀ b ∈ leaves T, (a.1 ∈ J ↔ b.1 ∈ J) :=
    fun T hT a ha b hb => ⟨hsame T hT a ha b hb, hsame T hT b hb a ha⟩
  have hseg : ∀ l, segmentSlot ν l ∈ necklaceSlots ν := fun l =>
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨l, rfl⟩)
  have hm := fun (l : Fin (m + 1)) (x : NecklaceChord ν × Bool) =>
    (perm_leaves_segmentSlot ν l).mem_iff (a := x)
  have hmain : ∀ k : ℕ, (Sum.inl (k : Fin (m + 1)) : NecklaceChord ν) ∈ J ↔
      (Sum.inl (0 : Fin (m + 1)) : NecklaceChord ν) ∈ J := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih =>
      refine Iff.trans ?_ ih
      refine hiff _ (hseg ((k + 1 : ℕ) : Fin (m + 1))) (.inl _, false) ?_ (.inl _, true) ?_
      · exact (hm _ _).mpr (by simp)
      · exact (hm _ _).mpr (by simp)
  have hall : ∀ c : NecklaceChord ν, c ∈ J ↔
      (Sum.inl (0 : Fin (m + 1)) : NecklaceChord ν) ∈ J := by
    rintro (l | ⟨l, i, k⟩)
    · simpa using hmain l.val
    · induction k using Fin.induction with
      | zero =>
        refine Iff.trans ?_ (by simpa using hmain l.val)
        exact hiff _ (hseg l) (.inr ⟨l, i, 0⟩, false) ((hm l _).mpr (by simp)) (.inl l, false)
          ((hm l _).mpr (by simp))
      | succ k ih =>
        refine Iff.trans ?_ ih
        exact hiff _ (List.mem_append_right _ (List.mem_map.mpr ⟨⟨l, i, k⟩, by simp, rfl⟩))
          (.inr ⟨l, i, k.succ⟩, false) (by simp [legSlot, leaves, beforeLeg, afterLeg])
          (.inr ⟨l, i, k.castSucc⟩, true) (by simp [legSlot, leaves, beforeLeg, afterLeg])
  obtain ⟨c, hc⟩ := hne
  exact huniv (Finset.eq_univ_of_forall fun d => (hall d).mpr ((hall c).mp hc))

/-! ### The sum over indices -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear form of the diagonal of a matrix of polynomials. -/
def diagForm (M : Matrix ι ι (MvPolynomial ι ℚ)) : MvPolynomial ι ℚ := ∑ b, M b b * X b

/-- The diagonal form of a commutator with a matrix unit reads one entry. -/
theorem diagForm_lie_single (M : Matrix ι ι (MvPolynomial ι ℚ)) (k l : ι) :
    diagForm (M * Matrix.single k l 1 - Matrix.single k l 1 * M) = M l k * (X l - X k) := by
  simp only [diagForm, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  · rw [Finset.sum_eq_single l] <;> simp +contextual [Matrix.mul_single_apply_of_ne]
  · rw [Finset.sum_eq_single k] <;> simp +contextual [Matrix.single_mul_apply_of_ne]

/-- A matrix unit over polynomials. -/
def polyUnit (v : ι × ι) : Matrix ι ι (MvPolynomial ι ℚ) := Matrix.single v.1 v.2 1

/-- The weight of a pair of indices at a leg. -/
def legWeight (c : ι × ι) : MvPolynomial ι ℚ := X c.2 - X c.1

/-- The value of the tree of a segment with given pairs of indices on its incoming and outgoing
chords and on the ends of its chains. -/
def junctionValue (u v : ι × ι) (es : List ((ι × ι) × (ι × ι))) : MvPolynomial ι ℚ :=
  diagForm (bracketEval polyUnit
    (junction u.swap v (es.map fun e => (e.1, e.2.swap))))

/-- The weight of a segment between two pairs of indices, summed over the pairs inside it. -/
def segmentWeight (r : List ℕ) (u v : ι × ι) : MvPolynomial ι ℚ :=
  ∑ w : Fin r.length → ι × ι,
    junctionValue u v (List.ofFn fun i => (w i, w i)) * ∏ i, legWeight (w i) ^ r[i]

/-- The scalar by which a segment with at most two parts acts on an off-diagonal pair of indices.
The parts after the second are not read. -/
def segmentEigen : List ℕ → ι × ι → MvPolynomial ι ℚ
  | [], _ => 1
  | [r], u => (∑ f, (X f - X u.1) ^ r) + ∑ f, (X u.2 - X f) ^ r
  | r :: s :: _, u => (∑ f, (X f - X u.1) ^ r) * (∑ f, (X f - X u.1) ^ s)
      + (∑ f, (X u.2 - X f) ^ r) * (∑ f, (X u.2 - X f) ^ s)
      - 2 * ((X u.2 - X u.1) ^ r * (X u.2 - X u.1) ^ s)

/-- The diagonal form of the commutator of a multiple of a matrix unit with another one. -/
theorem diagForm_smul_lie (κ : MvPolynomial ι ℚ) (u v : ι × ι) :
    diagForm ((κ • polyUnit u.swap) * polyUnit v - polyUnit v * (κ • polyUnit u.swap))
      = if v = u then legWeight u * κ else 0 := by
  rw [show polyUnit v = Matrix.single v.1 v.2 1 from rfl, diagForm_lie_single]
  by_cases h : v = u
  · subst h
    simp [polyUnit, legWeight]
    ring
  · rw [if_neg h]
    have : ¬ (u.2 = v.2 ∧ u.1 = v.1) := fun h' => h (Prod.ext h'.2.symm h'.1.symm)
    simp [polyUnit, Matrix.single, this]

/-- The diagonal form of a commutator with a combination is the combination of the forms. -/
theorem diagForm_sum_smul {γ : Type*} [Fintype γ] (f : γ → MvPolynomial ι ℚ)
    (M : γ → Matrix ι ι (MvPolynomial ι ℚ)) (U : Matrix ι ι (MvPolynomial ι ℚ)) :
    diagForm ((∑ c, f c • M c) * U - U * ∑ c, f c • M c)
      = ∑ c, f c * diagForm (M c * U - U * M c) := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc,
    mul_smul_comm, ← smul_sub, diagForm, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => mul_assoc _ _ _

/-- A leg of the cycle keeps the pair of indices. -/
theorem segmentWeight_nil (u v : ι × ι) :
    segmentWeight [] u v = if v = u then legWeight u else 0 := by
  have h := diagForm_smul_lie 1 u v
  rw [one_smul, mul_one] at h
  simpa [segmentWeight, junctionValue, junction, bracketEval] using h

/-- A bubble keeps an off-diagonal pair of indices and multiplies by its scalar. -/
theorem segmentWeight_singleton (r : ℕ) {u : ι × ι} (hu : u.1 ≠ u.2) (v : ι × ι) :
    segmentWeight [r] u v = if v = u then legWeight u * segmentEigen [r] u else 0 := by
  have e := sum_bubble (R := MvPolynomial ι ℚ) hu.symm fun c => legWeight c ^ r
  have hsum : segmentWeight [r] u v = diagForm
      ((∑ c, legWeight c ^ r • ⁅⁅polyUnit u.swap, polyUnit c⁆, polyUnit c.swap⁆) * polyUnit v
        - polyUnit v * ∑ c, legWeight c ^ r • ⁅⁅polyUnit u.swap, polyUnit c⁆, polyUnit c.swap⁆) := by
    rw [diagForm_sum_smul]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ι × ι)) _ _ fun w => ?_
    exact (congrArg (junctionValue u v _ * ·) (Fin.prod_univ_one _)).trans (mul_comm _ _)
  rw [hsum]
  have e' : ∑ c, legWeight c ^ r • ⁅⁅polyUnit u.swap, polyUnit c⁆, polyUnit c.swap⁆
      = segmentEigen [r] u • polyUnit u.swap := e
  rw [e', diagForm_smul_lie]

/-- A bridge keeps an off-diagonal pair of indices and multiplies by its scalar. -/
theorem segmentWeight_pair {r s : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) {u : ι × ι} (hu : u.1 ≠ u.2)
    (v : ι × ι) :
    segmentWeight [r, s] u v = if v = u then legWeight u * segmentEigen [r, s] u else 0 := by
  have e := sum_bridge (R := MvPolynomial ι ℚ) hu.symm (fun c => legWeight c ^ r)
    (fun c => legWeight c ^ s) (fun p => by simp [legWeight, hr]) fun p => by simp [legWeight, hs]
  have hsum : segmentWeight [r, s] u v = diagForm
      ((∑ c, ∑ d, (legWeight c ^ r * legWeight d ^ s) •
          ⁅⁅⁅polyUnit u.swap, polyUnit c⁆, ⁅polyUnit c.swap, polyUnit d⁆⁆, polyUnit d.swap⁆)
          * polyUnit v
        - polyUnit v * ∑ c, ∑ d, (legWeight c ^ r * legWeight d ^ s) •
          ⁅⁅⁅polyUnit u.swap, polyUnit c⁆, ⁅polyUnit c.swap, polyUnit d⁆⁆, polyUnit d.swap⁆) := by
    rw [← Fintype.sum_prod_type' (f := fun c d => (legWeight c ^ r * legWeight d ^ s) •
      ⁅⁅⁅polyUnit u.swap, polyUnit c⁆, ⁅polyUnit c.swap, polyUnit d⁆⁆, polyUnit d.swap⁆),
      diagForm_sum_smul]
    refine Fintype.sum_equiv (finTwoArrowEquiv (ι × ι)) _ _ fun w => ?_
    exact (congrArg (junctionValue u v _ * ·) (Fin.prod_univ_two _)).trans (mul_comm _ _)
  rw [hsum]
  have e' : (∑ c, ∑ d, (legWeight c ^ r * legWeight d ^ s) •
      ⁅⁅⁅polyUnit u.swap, polyUnit c⁆, ⁅polyUnit c.swap, polyUnit d⁆⁆, polyUnit d.swap⁆)
      = segmentEigen [r, s] u • polyUnit u.swap := e
  rw [e', diagForm_smul_lie]

/-- The diagonal form of a commutator of matrix units, as a polynomial. -/
theorem sum_C_bracketEval (φ : NecklaceChord ν → ι × ι)
    (T : FreeMagma (NecklaceChord ν × Bool)) :
    ∑ b, C (bracketEval (endMatrix φ) T b b) * X b
      = diagForm (bracketEval (fun x => polyUnit (endValue φ x)) T) := by
  have h : (C : ℚ →+* MvPolynomial ι ℚ).mapMatrix (bracketEval (endMatrix φ) T)
      = bracketEval (fun x => polyUnit (endValue φ x)) T := by
    rw [map_bracketEval]
    congr 1
    funext x
    simp [endMatrix, unitMatrix, polyUnit]
  rw [diagForm, ← h]
  rfl

/-- A change of the values of the leaves commutes with the tree of a segment. -/
theorem bracketEval_junction {α β A : Type*} [Ring A] (g : α → β) (ev : β → A) (x y : α)
    (es : List (α × α)) :
    bracketEval (fun a => ev (g a)) (junction x y es)
      = bracketEval ev (junction (g x) (g y) (es.map fun e => (g e.1, g e.2))) := by
  have hext : ∀ (es : List (α × α)) (T : FreeMagma α) (T' : FreeMagma β) (p : α),
      bracketEval (fun a => ev (g a)) T = bracketEval ev T' →
        bracketEval (fun a => ev (g a)) (extendChains T p es)
          = bracketEval ev (extendChains T' (g p) (es.map fun e => (g e.1, g e.2))) := by
    intro es
    induction es with
    | nil =>
      intro T T' p h
      show bracketEval _ T * ev (g p) - ev (g p) * bracketEval _ T = _
      rw [h]
      rfl
    | cons d es ih =>
      intro T T' p h
      refine ih _ _ _ ?_
      show bracketEval _ T * (ev (g p) * ev (g d.1) - ev (g d.1) * ev (g p))
        - (ev (g p) * ev (g d.1) - ev (g d.1) * ev (g p)) * bracketEval _ T = _
      rw [h]
      rfl
  rcases es with - | ⟨⟨c₀, c₁⟩, es⟩
  · rfl
  · have h := hext es (.of x * .of c₀) (.of (g x) * .of (g c₀)) c₁ rfl
    show bracketEval _ (extendChains _ c₁ es) * ev (g y)
      - ev (g y) * bracketEval _ (extendChains _ c₁ es) = _
    rw [h]
    rfl

/-- The pairs of indices of the chords of a necklace, sorted by segments. -/
def chordStates (V : Type*) :
    (NecklaceChord ν → V) ≃
      (Fin (m + 1) → V) × (∀ l, ∀ i : Fin (ν l).length, Fin ((ν l)[i] + 1) → V) :=
  (Equiv.sumArrowEquivProdArrow _ _ V).trans <| Equiv.prodCongr (Equiv.refl _) <|
    (Equiv.piCurry fun _ _ => V).trans <| Equiv.piCongrRight fun _ => Equiv.piCurry fun _ _ => V

/-- The sum over indices of a necklace is the sum over the pairs of indices of the products of
the scalars of its segments, provided the segments have at most two parts, one segment is a leg and
bridges have nonzero parts. -/
theorem sum_necklace (hν : ∀ l, (ν l).length ≤ 2)
    (hpos : ∀ l, (ν l).length = 2 → ∀ r ∈ ν l, r ≠ 0) (l₀ : Fin (m + 1)) (h₀ : ν l₀ = []) :
    ∑ φ : NecklaceChord ν → ι × ι, ((necklaceSlots ν).map fun T =>
        ∑ b, C (bracketEval (endMatrix φ) T b b) * X b).prod
      = ∑ i, ∑ j, (X j - X i) ^ (m + 1) * ∏ l, segmentEigen (ν l) (i, j) := by
  have hterm : ∀ φ : NecklaceChord ν → ι × ι, ((necklaceSlots ν).map fun T =>
      ∑ b, C (bracketEval (endMatrix φ) T b b) * X b).prod
      = ∏ l, junctionValue ((chordStates ν _ φ).1 (l - 1)) ((chordStates ν _ φ).1 l)
          (List.ofFn fun i => ((chordStates ν _ φ).2 l i 0,
            (chordStates ν _ φ).2 l i (Fin.last _)))
        * ∏ i, ∏ k : Fin (ν l)[i],
          (if (chordStates ν _ φ).2 l i k.succ = (chordStates ν _ φ).2 l i k.castSucc
            then legWeight ((chordStates ν _ φ).2 l i k.castSucc) else 0) := by
    intro φ
    simp only [necklaceSlots, sum_C_bracketEval, List.map_append, List.prod_append, List.map_ofFn,
      List.prod_ofFn, List.map_map, Finset.prod_map_toList, Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun l _ => ?_
      simp only [Function.comp_apply, segmentSlot, bracketEval_junction, junctionValue,
        segmentEnds, List.map_ofFn]
      rfl
    · refine (Fintype.prod_sigma _).trans (Finset.prod_congr rfl fun l _ => ?_)
      refine (Fintype.prod_sigma _).trans ?_
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => ?_
      have h := diagForm_smul_lie 1 (φ (beforeLeg ν ⟨l, i, k⟩)) (φ (afterLeg ν ⟨l, i, k⟩))
      rw [one_smul, mul_one] at h
      exact h
  rw [Finset.sum_congr rfl fun φ _ => hterm φ]
  rw [Equiv.sum_comp (chordStates ν (ι × ι)) fun q : (Fin (m + 1) → ι × ι) × _ =>
    ∏ l, junctionValue (q.1 (l - 1)) (q.1 l)
        (List.ofFn fun i => (q.2 l i 0, q.2 l i (Fin.last _)))
      * ∏ i, ∏ k : Fin (ν l)[i],
        (if q.2 l i k.succ = q.2 l i k.castSucc then legWeight (q.2 l i k.castSucc) else 0)]
  rw [Fintype.sum_prod_type]
  have hseg : ∀ (u : Fin (m + 1) → ι × ι),
      (∑ ψ : ∀ l, ∀ i, Fin ((ν l)[i] + 1) → ι × ι, ∏ l, junctionValue (u (l - 1)) (u l)
          (List.ofFn fun i => (ψ l i 0, ψ l i (Fin.last _)))
        * ∏ i, ∏ k : Fin (ν l)[i],
          (if ψ l i k.succ = ψ l i k.castSucc then legWeight (ψ l i k.castSucc) else 0))
      = ∏ l, segmentWeight (ν l) (u (l - 1)) (u l) := by
    intro u
    rw [← Fintype.prod_sum (fun l (ψ : ∀ i, Fin ((ν l)[i] + 1) → ι × ι) =>
      junctionValue (u (l - 1)) (u l) (List.ofFn fun i => (ψ i 0, ψ i (Fin.last _)))
        * ∏ i, ∏ k : Fin (ν l)[i],
          (if ψ i k.succ = ψ i k.castSucc then legWeight (ψ i k.castSucc) else 0))]
    exact Finset.prod_congr rfl fun l _ => sum_chains legWeight (fun i => (ν l)[i]) fun a b =>
      junctionValue (u (l - 1)) (u l) (List.ofFn fun i => (a i, b i))
  rw [Finset.sum_congr rfl fun u _ => hseg u]
  have hstay : ∀ (l : Fin (m + 1)) (u v : ι × ι), u.1 ≠ u.2 →
      segmentWeight (ν l) u v = if v = u then legWeight u * segmentEigen (ν l) u else 0 := by
    intro l u v hu
    rcases h : ν l with - | ⟨r, - | ⟨s, - | ⟨t, L⟩⟩⟩
    · rw [segmentWeight_nil, segmentEigen, mul_one]
    · exact segmentWeight_singleton r hu v
    · exact segmentWeight_pair (hpos l (by simp [h]) r (by simp [h]))
        (hpos l (by simp [h]) s (by simp [h])) hu v
    · have := hν l
      rw [h] at this
      simp at this
  rw [sum_prod_cycle (fun l => segmentWeight (ν l)) (fun u => u.1 ≠ u.2)
    (fun l u v hu hv => by rw [hstay l u v hu, if_neg hv]) l₀ ?_, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [Finset.prod_eq_zero (Finset.mem_univ l₀)
        (by rw [h₀, segmentWeight_nil, if_pos rfl, legWeight, sub_self]), sub_self,
        zero_pow (Nat.succ_ne_zero m), zero_mul]
    · simp [hstay _ (i, j) (i, j) hij, legWeight, Finset.prod_mul_distrib]
  · intro u v h
    rw [h₀, segmentWeight_nil]
    by_cases hv : v = u
    · rw [if_pos hv]
      rcases h with h | h
      · simp [legWeight, not_not.mp h]
      · exact absurd hv h
    · rw [if_neg hv]

end FiniteTypeBound

end
