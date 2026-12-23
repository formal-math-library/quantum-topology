/-
The bar resolution is homotopy equivalent to the module.
-/
import Canon.BorderedFloer.AInfinityModule.Witnesses.BarResolution

/-!
# The bar resolution as a resolution
-/

open FurtherNotions

namespace BorderedFloer.AInfinityModuleTest

variable {A : Type} [Ring A] [Algebra (ZMod 2) A] {I : Type} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I}

/-- A balanced family on the words that end in given letters. -/
theorem isWordMap_append {G H : Type} {p : G → I} {q : H → I} {F : List A → G → H →₀ ZMod 2}
    (h : IsBalanced D p q F) (bs : List A) :
    IsWordMap D p fun as => if as.isEmpty then 0 else F (as ++ bs) where
  nil := rfl
  add pre a b post := by simpa using h.add pre a b (post ++ bs)
  middle pre a i b post := by simpa using h.middle pre a i b (post ++ bs)
  head i a post x := by
    ext y
    have e := h.head i a (post ++ bs) x y
    simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.cons_append, e]
    split_ifs <;> rfl

section Chain

variable {G : Type*}

/-- The product of the values of `c` along a list. -/
noncomputable def chain (c : A → G → G →₀ ZMod 2) : List A → G → G →₀ ZMod 2
  | [] => rowOne
  | a :: t => rowMul (c a) (chain c t)

/-- A family that takes exactly one input. -/
def withOneInput {G H : Type*} (c : A → G → H →₀ ZMod 2) : List A → G → H →₀ ZMod 2
  | [a] => c a
  | _ => 0

omit [Ring A] [Algebra (ZMod 2) A] in
/-- The product along a list with one more entry. -/
theorem chain_concat (c : A → G → G →₀ ZMod 2) (as : List A) (b : A) :
    chain c (as ++ [b]) = rowMul (chain c as) (c b) := by
  induction as with
  | nil => simp [chain]
  | cons a as ih => rw [List.cons_append, chain, ih, chain, rowMul_assoc]

omit [Algebra (ZMod 2) A] in
/-- The product vanishes on the unit if `c` does. -/
theorem vanishesOnOne_chain {c : A → G → G →₀ ZMod 2} (hc : c 1 = 0) : VanishesOnOne (chain c) := by
  intro as h
  induction as with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.1 h with rfl | h
    · rw [chain, hc, zero_rowMul]
    · rw [chain, ih h, rowMul_zero]

/-- The product is balanced if `c` respects the idempotents on both sides. -/
theorem isBalanced_chain {p : G → I} {c : A → G → G →₀ ZMod 2} (hadd : ∀ a b, c (a + b) = c a + c b)
    (hl : ∀ i a, c (D.ι i * a) = rowMul (rowIdem p i) (c a))
    (hr : ∀ a i, c (a * D.ι i) = rowMul (c a) (rowIdem p i)) : IsBalanced D p p (chain c) where
  add pre a b post := by
    induction pre with
    | nil => simp [chain, hadd, add_rowMul]
    | cons e pre ih => simp only [List.cons_append, chain, ih, rowMul_add]
  middle pre a i b post := by
    induction pre with
    | nil => simp [chain, hl, hr, rowMul_assoc]
    | cons e pre ih => simp only [List.cons_append, chain, ih]
  head i a post x y := by rw [chain, hl, rowMul_assoc, rowIdem_rowMul_apply, chain]
  tail pre a i x y := by
    rw [chain_concat, chain_concat, hr, ← rowMul_assoc, rowMul_rowIdem_apply]
  nil x y h := by
    classical
    by_contra hne
    exact h (by rw [chain, rowOne_apply, if_neg fun e => hne (congrArg p e)])

end Chain

namespace IsBarResolution

variable {M N : AInfinityModule D} {T : List A → M.Gen → N.Gen →₀ ZMod 2}

/-- Maps on the generators that agree on words agree. -/
theorem ext (h : IsBarResolution M N T) {H : Type} {f g : N.Gen → H →₀ ZMod 2}
    (e : ∀ as a, rowMul (T (as ++ [a])) f = rowMul (T (as ++ [a])) g) : f = g :=
  h.isUniversal.ext h.isWordMap e

/-- The source's map to the module, `x ⊗ a₁ ⊗ ⋯ ⊗ aₙ` and further inputs being all fed to the
operations of `M`. -/
theorem exists_augmentation (h : IsBarResolution M N T) :
    ∃ φ : List A → N.Gen → M.Gen →₀ ZMod 2, AInfinityModule.IsMorphism N M φ ∧
      ∀ as a bs, rowMul (T (as ++ [a])) (φ bs) = M.op (as ++ a :: bs) := by
  choose φ hφ using fun bs => h.isUniversal.exists_row (isWordMap_append M.balanced bs)
  replace hφ (as a bs) : rowMul (T (as ++ [a])) (φ bs) = M.op (as ++ a :: bs) := by simp [hφ]
  have htail (as a i) : rowMul (T (as ++ [a])) (rowIdem N.idem i) = T (as ++ [a * D.ι i]) :=
    (h.balanced.tail_eq as a i).symm
  have hvan (bs) (hb : 1 ∈ bs) : φ bs = 0 := h.ext fun as a => by
    rw [hφ, rowMul_zero]
    refine M.op_one_mem _ ?_ (by simp [hb])
    have := List.length_pos_of_mem hb
    simp
    omega
  refine ⟨φ, ⟨⟨fun pre a b post => h.ext fun as c => ?_, fun pre a i b post => h.ext fun as c => ?_,
    fun i a post x y => ?_, fun pre a i x y => ?_, idem_eq_of_comm fun i => h.ext fun as c => ?_⟩,
    hvan, fun bs => h.ext fun as a => ?_⟩, hφ⟩
  · simpa only [rowMul_add, hφ, List.append_assoc, List.cons_append] using
      M.balanced.add (as ++ c :: pre) a b post
  · simpa only [hφ, List.append_assoc, List.cons_append] using
      M.balanced.middle (as ++ c :: pre) a i b post
  · rw [← rowIdem_rowMul_apply]
    refine DFunLike.congr_fun (congrFun (h.ext fun as c => ?_) x) y
    rw [← rowMul_assoc, htail, hφ, hφ]
    exact (M.balanced.middle as c i a post).symm
  · rw [← rowMul_rowIdem_apply]
    refine DFunLike.congr_fun (congrFun (h.ext fun as c => ?_) x) y
    rw [← rowMul_assoc, hφ, hφ]
    simpa only [List.append_assoc, List.cons_append] using
      M.balanced.tail_eq (as ++ c :: pre) a i
  · rw [← rowMul_assoc, ← rowMul_assoc, htail, hφ, hφ]
    exact M.balanced.tail_eq as c i
  · have h₁ : rowMul (T (as ++ [a])) (splitSum φ M.op bs) +
        rowMul (splitSum M.op T (as ++ [a])) (φ bs) = splitSum M.op M.op (as ++ a :: bs) := by
      rw [← splitSum_mul_left, splitSum_concat _ h.nil, ← splitSum_mul_right, splitSum_append,
        splitSum_cons]
      simp only [hφ, List.append_nil]
      rw [add_assoc, add_right_comm, ZModModule.add_self, zero_add, add_comm]
    have h₂ : rowMul (algebraTerms D T (as ++ [a])) (φ bs) =
        algebraTerms D (fun l => M.op (l ++ bs)) (as ++ [a]) := by
      rw [← algebraTerms_mul_right]
      refine algebraTerms_congr (fun l hl => ?_) _
      rcases List.eq_nil_or_concat l with rfl | ⟨l, e, rfl⟩
      · exact absurd rfl hl
      · simp [hφ]
    have h₃ : rowMul (T (as ++ [a])) (algebraTerms D φ bs) =
        algebraTerms D (fun l => M.op (as ++ a :: l)) bs := by
      rw [← algebraTerms_mul_left]
      simp only [hφ]
    have hr := M.relation (as ++ a :: bs)
    rw [rowMul_zero, AInfinityModule.boundary, rowMul_add, rowMul_add, h₃]
    cases bs with
    | nil =>
      rw [splitSum_nil N.op, ← rowMul_assoc, h.differential, add_rowMul, h₂, algebraTerms_nil,
        add_zero, ← add_assoc, h₁]
      simpa using hr
    | cons b t =>
      have e : splitSum (fun l => N.op (b :: l)) φ t = rowMul (N.op [b]) (φ t) :=
        splitSum_eq_nil_mul _ _ (fun l hl => h.higher _ (by
          have := List.length_pos_iff.2 hl
          simp
          omega)) t
      rw [splitSum_cons N.op, e, rowMul_add, ← rowMul_assoc, ← rowMul_assoc, h.differential,
        h.action, hφ, add_rowMul, h₂, ← hr, ← h₁, algebraTerms_append]
      abel

/-- The products of `c` satisfy the equation of a geometric series. -/
theorem chain_eq_left {N : AInfinityModule D} (c : A → N.Gen → N.Gen →₀ ZMod 2) :
    chain c = AInfinityModule.identity N + splitSum (withOneInput c) (chain c) := by
  refine funext fun as => ?_
  cases as with
  | nil =>
    rw [Pi.add_apply, splitSum_nil, withOneInput, zero_rowMul, add_zero]
    · rfl
    · simp
  | cons a t =>
    have h : ∀ l ≠ [], withOneInput c (a :: l) = 0 := fun l hl => by
      obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil hl
      rfl
    rw [Pi.add_apply, splitSum_cons, splitSum_eq_nil_mul _ _ h]
    simp [withOneInput, chain, AInfinityModule.identity]

/-- The products of `c` satisfy the equation of a geometric series on the other side. -/
theorem chain_eq_right {N : AInfinityModule D} (c : A → N.Gen → N.Gen →₀ ZMod 2) :
    chain c = AInfinityModule.identity N + splitSum (chain c) (withOneInput c) := by
  refine funext fun as => ?_
  rcases List.eq_nil_or_concat as with rfl | ⟨as, b, rfl⟩
  · rw [Pi.add_apply, splitSum_nil, withOneInput, rowMul_zero, add_zero]
    · rfl
    · simp
  · have h : ∀ l ≠ [], withOneInput c (l ++ [b]) = 0 := fun l hl => by
      obtain ⟨a, _ | ⟨e, l⟩, rfl⟩ := List.exists_cons_of_ne_nil hl <;> rfl
    rw [List.concat_eq_append, Pi.add_apply, splitSum_concat _ rfl, splitSum_eq_mul_nil _ _ h,
      AInfinityModule.identity_of_ne_nil N (by simp), chain_concat, zero_add]
    rfl

/-- The boundary of the products of `c`. -/
theorem boundary_chain (c : A → N.Gen → N.Gen →₀ ZMod 2) :
    AInfinityModule.boundary N N (chain c) = splitSum (chain c)
      (splitSum (AInfinityModule.boundary N N (withOneInput c)) (chain c)) := by
  have e₁ : AInfinityModule.boundary N N (chain c) =
      splitSum (AInfinityModule.boundary N N (withOneInput c)) (chain c) +
        splitSum (withOneInput c) (AInfinityModule.boundary N N (chain c)) := by
    refine funext fun as => ?_
    conv_lhs => rw [chain_eq_left c]
    rw [AInfinityModule.boundary_add, (AInfinityModule.isMorphism_identity N).boundary_eq_zero,
      zero_add]
    exact AInfinityModule.boundary_composite _ _ as
  refine funext fun as => ?_
  have e₂ : splitSum (chain c) (AInfinityModule.boundary N N (chain c)) as =
      splitSum (chain c) (splitSum (AInfinityModule.boundary N N (withOneInput c)) (chain c)) as +
        splitSum (splitSum (chain c) (withOneInput c))
          (AInfinityModule.boundary N N (chain c)) as := by
    conv_lhs => rw [e₁]
    rw [splitSum_add_right, splitSum_assoc]
  have e₃ : splitSum (chain c) (AInfinityModule.boundary N N (chain c)) as =
      AInfinityModule.boundary N N (chain c) as +
        splitSum (splitSum (chain c) (withOneInput c))
          (AInfinityModule.boundary N N (chain c)) as := by
    have e := congrArg (fun F => splitSum F (AInfinityModule.boundary N N (chain c)) as)
      (chain_eq_right c)
    rwa [splitSum_add_left, AInfinityModule.identity_composite] at e
  exact add_right_cancel (e₃.symm.trans e₂)

/-- The maps that take one further input in the homotopy. -/
noncomputable def letter (N : AInfinityModule D) (s : N.Gen → N.Gen →₀ ZMod 2) (a : A) :
    N.Gen → N.Gen →₀ ZMod 2 :=
  rowMul (N.op [a]) s + rowMul s (N.op [a])

/-- The map that appends the unit. -/
theorem exists_appendOne (h : IsBarResolution M N T) :
    ∃ s : N.Gen → N.Gen →₀ ZMod 2, ∀ as a, rowMul (T (as ++ [a])) s = T (as ++ [a, 1]) := by
  obtain ⟨s, hs⟩ := h.isUniversal.exists_row (isWordMap_append h.balanced [1])
  exact ⟨s, fun as a => by simp [hs]⟩

section Homotopy

variable (h : IsBarResolution M N T) {s : N.Gen → N.Gen →₀ ZMod 2}
  (hs : ∀ as a, rowMul (T (as ++ [a])) s = T (as ++ [a, 1]))
  {φ : List A → N.Gen → M.Gen →₀ ZMod 2} (hφ : AInfinityModule.IsMorphism N M φ)
  (hφT : ∀ as a bs, rowMul (T (as ++ [a])) (φ bs) = M.op (as ++ a :: bs))

include h

/-- The action composes. -/
theorem action_mul (a b : A) : rowMul (N.op [a]) (N.op [b]) = N.op [a * b] :=
  h.ext fun as c => by rw [← rowMul_assoc, h.action, h.action, h.action, mul_assoc]

include hs

/-- Appending the unit respects the idempotents. -/
theorem appendOne_comm (i : I) : rowMul (rowIdem N.idem i) s = rowMul s (rowIdem N.idem i) :=
  h.ext fun as a => by
    have e₁ := h.balanced.tail_eq as a i
    have e₂ := h.balanced.tail_eq (as ++ [a]) 1 i
    have e₃ := h.balanced.middle as a i 1 []
    simp only [List.append_assoc, List.cons_append, List.nil_append, one_mul, mul_one] at e₂ e₃
    rw [← rowMul_assoc, ← rowMul_assoc, ← e₁, hs, hs, ← e₂, e₃]

include hφT in
/-- Appending the unit, multiplying it and then augmenting feeds the factor to the augmentation. -/
theorem appendOne_action (a : A) (bs : List A) :
    rowMul (rowMul s (N.op [a])) (φ bs) = φ (a :: bs) :=
  h.ext fun as c => by
    have e := h.action (as ++ [c]) 1 a
    have e' := hφT (as ++ [c]) a bs
    simp only [List.append_assoc, List.cons_append, List.nil_append, one_mul] at e e'
    rw [← rowMul_assoc, ← rowMul_assoc, hs, e, e', hφT]

/-- The products of the letters are balanced. -/
theorem isBalanced_chain_letter : IsBalanced D N.idem N.idem (chain (letter N s)) := by
  have hl (i a) : N.op [D.ι i * a] = rowMul (rowIdem N.idem i) (N.op [a]) :=
    N.balanced.head_eq i a []
  have hr (a i) : N.op [a * D.ι i] = rowMul (N.op [a]) (rowIdem N.idem i) :=
    N.balanced.tail_eq [] a i
  have hc := h.appendOne_comm hs
  refine isBalanced_chain (fun a b => ?_) (fun i a => ?_) fun a i => ?_
  · have e : N.op [a + b] = N.op [a] + N.op [b] := N.balanced.add [] a b []
    rw [letter, e, add_rowMul, rowMul_add, add_add_add_comm]
    rfl
  · rw [letter, hl, ← rowMul_assoc s, ← hc, rowMul_assoc, rowMul_assoc, ← rowMul_add]
    rfl
  · rw [letter, hr, rowMul_assoc, hc, ← rowMul_assoc, ← rowMul_assoc, ← add_rowMul]
    rfl

include hφT in
/-- The boundary of appending the unit: the identity, a map through `M`, and the letters. -/
theorem boundary_appendOne : AInfinityModule.boundary N N (withoutInputs s) =
    AInfinityModule.identity N + splitSum (withoutInputs (φ [])) (withoutInputs (T [1])) +
      withOneInput (letter N s) := by
  refine funext fun as => ?_
  simp only [AInfinityModule.boundary, Pi.add_apply,
    algebraTerms_eq_zero D (withoutInputs_of_ne_nil s), add_zero,
    splitSum_eq_nil_mul _ _ (withoutInputs_of_ne_nil s),
    splitSum_eq_mul_nil _ _ (withoutInputs_of_ne_nil s),
    splitSum_eq_nil_mul _ _ (withoutInputs_of_ne_nil (φ []))]
  rcases as with _ | ⟨a, _ | ⟨b, t⟩⟩
  · refine h.ext fun as a => ?_
    have h0 : T (as ++ [a, 0]) = 0 := by simpa using h.balanced.add (as ++ [a]) 0 0 []
    have e₁ : splitSum M.op T (as ++ [a, 1]) =
        rowMul (splitSum M.op T (as ++ [a])) s + rowMul (M.op (as ++ [a])) (T [1]) := by
      have e := splitSum_concat M.op h.nil (as ++ [a]) 1
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e
      rw [e, splitSum_append_singleton, ← splitSum_mul_right, splitSum_concat _ (by simp [h.nil])]
      simp [hs]
    have e₂ : algebraTerms D T (as ++ [a, 1]) =
        rowMul (algebraTerms D T (as ++ [a])) s + T (as ++ [a]) := by
      have e : algebraTerms D (fun l => T (l ++ [1])) (as ++ [a]) =
          rowMul (algebraTerms D T (as ++ [a])) s := by
        rw [← algebraTerms_mul_right]
        refine algebraTerms_congr (fun l hl => ?_) _
        rcases List.eq_nil_or_concat l with rfl | ⟨l, e, rfl⟩
        · exact absurd rfl hl
        · simp [hs]
      rw [algebraTerms_append, algebraTerms_singleton, differential_one, h0, e, mul_one, add_zero]
    have e₃ : rowMul (T (as ++ [a])) (rowMul s (N.op [])) = splitSum M.op T (as ++ [a, 1]) +
        algebraTerms D T (as ++ [a, 1]) := by
      rw [← rowMul_assoc, hs, h.differential]
    simp only [withoutInputs, withOneInput, AInfinityModule.identity_nil, add_zero, rowMul_add,
      rowMul_rowOne]
    rw [e₃, e₁, e₂, ← rowMul_assoc _ (N.op []), h.differential, ← rowMul_assoc _ (φ []), hφT,
      add_rowMul, ← sub_eq_zero, ZModModule.sub_eq_add]
    abel_nf
    simp [two_zsmul, ZModModule.add_self]
  · simp [withoutInputs, withOneInput, AInfinityModule.identity, letter, add_comm]
  · simp [withoutInputs, withOneInput, AInfinityModule.identity, h.higher]

include hφT in
/-- Feeding the letters to the augmentation gives its value on all inputs at once: for maps `s'` to
the bar resolution that append one letter. -/
theorem chain_action {G : Type} {s' : G → N.Gen →₀ ZMod 2} {Φ : List A → G → M.Gen →₀ ZMod 2}
    (hΦ : ∀ a bs, rowMul (rowMul s' (N.op [a])) (φ bs) = Φ (a :: bs))
    (hΦ₁ : ∀ as : List A, 2 ≤ as.length → 1 ∈ as → Φ as = 0) (as : List A) (a : A) (bs : List A) :
    rowMul (rowMul (rowMul s' (chain (letter N s) as)) (N.op [a])) (φ bs) = Φ (as ++ a :: bs) := by
  induction as using List.reverseRecOn generalizing a bs with
  | nil => simp [chain, hΦ]
  | append_singleton as b ih =>
    have h₁ (X : G → N.Gen →₀ ZMod 2) : rowMul (rowMul (rowMul X s) (N.op [a])) (φ bs) =
        rowMul X (φ (a :: bs)) := by
      rw [← h.appendOne_action hs hφT a bs]
      simp only [rowMul_assoc]
    have h₂ : rowMul (rowMul s' (chain (letter N s) as)) (φ (b * a :: bs)) = 0 := by
      have e := ih 1 (b * a :: bs)
      rw [AInfinityModule.op_one_eq, rowMul_rowOne, hΦ₁ _ (by simp; omega) (by simp)] at e
      exact e
    have h₃ (X : G → N.Gen →₀ ZMod 2) : rowMul (rowMul (rowMul (rowMul X s) (N.op [b])) (N.op [a]))
        (φ bs) = rowMul X (φ (b * a :: bs)) := by
      rw [← h.appendOne_action hs hφT (b * a) bs, ← h.action_mul]
      simp only [rowMul_assoc]
    rw [chain_concat, letter, ← rowMul_assoc s', rowMul_add, ← rowMul_assoc _ (N.op [b]),
      ← rowMul_assoc _ s, add_rowMul, add_rowMul, h₁, h₃, h₂, add_zero, ih]
    simp

include hφT in
/-- The boundary of the letters. -/
theorem boundary_letter : AInfinityModule.boundary N N (withOneInput (letter N s)) =
    splitSum (AInfinityModule.boundary N M (withoutInputs (φ []))) (withoutInputs (T [1])) +
      splitSum (withoutInputs (φ [])) (AInfinityModule.boundary M N (withoutInputs (T [1]))) := by
  refine funext fun as => ?_
  have hS : IsBalanced D N.idem N.idem (withoutInputs (A := A) s) :=
    isBalanced_of_nil D (withoutInputs_of_ne_nil s) (idem_eq_of_comm (h.appendOne_comm hs))
  have e := boundary_boundary hS as
  rw [h.boundary_appendOne hs hφT, AInfinityModule.boundary_add, AInfinityModule.boundary_add,
    (AInfinityModule.isMorphism_identity N).boundary_eq_zero, zero_add] at e
  rw [← ZModModule.sub_eq_add, sub_eq_zero] at e
  rw [← e]
  exact AInfinityModule.boundary_composite _ _ as

include hφT in
/-- The products of the letters followed by the augmentation. -/
theorem chain_augmentation {G : Type} {s' : G → N.Gen →₀ ZMod 2} {Φ : List A → G → M.Gen →₀ ZMod 2}
    (hΦ : ∀ a bs, rowMul (rowMul s' (N.op [a])) (φ bs) = Φ (a :: bs))
    (hΦ₁ : ∀ as : List A, 2 ≤ as.length → 1 ∈ as → Φ as = 0) (as bs : List A) :
    rowMul (splitSum (withoutInputs s') (chain (letter N s)) as) (φ bs) = Φ (as ++ 1 :: bs) := by
  have e := h.chain_action hs hφT hΦ hΦ₁ as 1 bs
  rw [AInfinityModule.op_one_eq, rowMul_rowOne] at e
  rw [splitSum_eq_nil_mul _ _ (withoutInputs_of_ne_nil s')]
  exact e

include hφ hφT in
/-- The products of the letters followed by the boundary of the augmentation without inputs. -/
theorem chain_boundary {G : Type} {s' : G → N.Gen →₀ ZMod 2} {Φ : List A → G → M.Gen →₀ ZMod 2}
    (hΦ : ∀ a bs, rowMul (rowMul s' (N.op [a])) (φ bs) = Φ (a :: bs))
    (hΦ₁ : ∀ as : List A, 2 ≤ as.length → 1 ∈ as → Φ as = 0) (as : List A) :
    splitSum (splitSum (withoutInputs s') (chain (letter N s)))
        (AInfinityModule.boundary N M (withoutInputs (φ []))) as =
      if as.isEmpty then 0 else rowMul (Φ [1]) (M.op as) + Φ as := by
  have hX (l) : splitSum (withoutInputs s') (chain (letter N s)) l =
      rowMul s' (chain (letter N s) l) := splitSum_eq_nil_mul _ _ (withoutInputs_of_ne_nil s') l
  have hf := h.chain_action hs hφT hΦ hΦ₁
  have hf₁ (l) : rowMul (rowMul s' (chain (letter N s) l)) (φ []) = Φ (l ++ [1]) := by
    rw [← hX]
    exact h.chain_augmentation hs hφT hΦ hΦ₁ l []
  have hφ₀ : rowMul (N.op []) (φ []) = rowMul (φ []) (M.op []) := by
    have e := hφ.boundary_eq_zero []
    rw [AInfinityModule.boundary, splitSum_nil, splitSum_nil, algebraTerms_nil, add_zero,
      ← ZModModule.sub_eq_add, sub_eq_zero] at e
    exact e.symm
  have hb : AInfinityModule.boundary N M (withoutInputs (φ [])) =
      splitSum (withoutInputs (φ [])) M.op + splitSum N.op (withoutInputs (φ [])) :=
    funext fun l => by
      rw [AInfinityModule.boundary, algebraTerms_eq_zero D (withoutInputs_of_ne_nil _), add_zero]
      rfl
  have e₁ : splitSum (splitSum (splitSum (withoutInputs s') (chain (letter N s)))
      (withoutInputs (φ []))) M.op as = rowMul (Φ [1]) (M.op as) := by
    have e (l) : splitSum (splitSum (withoutInputs s') (chain (letter N s)))
        (withoutInputs (φ [])) l = Φ (l ++ [1]) := by
      rw [splitSum_eq_mul_nil _ _ (withoutInputs_of_ne_nil _), hX]
      exact hf₁ l
    rw [splitSum_eq_nil_mul _ _ fun l hl => ?_, e]
    · rfl
    · rw [e]
      have := List.length_pos_iff.2 hl
      exact hΦ₁ _ (by simp; omega) (by simp)
  rw [hb, splitSum_add_right, ← splitSum_assoc, ← splitSum_assoc, e₁,
    splitSum_eq_mul_nil _ _ (withoutInputs_of_ne_nil _)]
  have e₂ (l) : rowMul (rowMul (rowMul s' (chain (letter N s) l)) (N.op [])) (φ []) =
      rowMul (Φ (l ++ [1])) (M.op []) := by
    rw [rowMul_assoc, hφ₀, ← rowMul_assoc, hf₁]
  rcases List.eq_nil_or_concat as with rfl | ⟨as, a, rfl⟩
  · rw [splitSum_nil, hX]
    change rowMul (Φ [1]) (M.op []) + rowMul (rowMul _ (N.op [])) (φ []) = 0
    rw [e₂]
    exact ZModModule.add_self _
  · have hh : ∀ l ≠ [], N.op (l ++ [a]) = 0 := fun l hl => h.higher _ (by
      have := List.length_pos_iff.2 hl
      simp
      omega)
    rw [List.concat_eq_append, splitSum_append_singleton, splitSum_eq_mul_nil _ _ hh, hX, hX]
    change _ + rowMul (rowMul _ (N.op [a]) + rowMul _ (N.op [])) (φ []) = _
    rw [add_rowMul, e₂, hf, hΦ₁ (as ++ [a] ++ [1]) (by simp) (by simp), zero_rowMul, add_zero]
    simp

include hφT in
/-- The boundary of the products of the letters behind a map to the bar resolution. -/
theorem boundary_map_chain {P : AInfinityModule D} (s' : P.Gen → N.Gen →₀ ZMod 2) (as : List A) :
    AInfinityModule.boundary P N (splitSum (withoutInputs s') (chain (letter N s))) as =
      splitSum (AInfinityModule.boundary P N (withoutInputs s')) (chain (letter N s)) as +
        (splitSum (splitSum (splitSum (withoutInputs s') (chain (letter N s)))
            (AInfinityModule.boundary N M (withoutInputs (φ []))))
              (splitSum (withoutInputs (T [1])) (chain (letter N s))) as +
          splitSum (splitSum (splitSum (withoutInputs s') (chain (letter N s)))
            (withoutInputs (φ [])))
              (splitSum (AInfinityModule.boundary M N (withoutInputs (T [1])))
                (chain (letter N s))) as) := by
  have e : splitSum (AInfinityModule.boundary N N (withOneInput (letter N s)))
      (chain (letter N s)) = splitSum (AInfinityModule.boundary N M (withoutInputs (φ [])))
        (splitSum (withoutInputs (T [1])) (chain (letter N s))) +
      splitSum (withoutInputs (φ [])) (splitSum (AInfinityModule.boundary M N
        (withoutInputs (T [1]))) (chain (letter N s))) :=
    funext fun l => by
      rw [h.boundary_letter hs hφT, splitSum_add_left, splitSum_assoc, splitSum_assoc]
      rfl
  refine (AInfinityModule.boundary_composite (withoutInputs s') (chain (letter N s)) as).trans ?_
  refine congrArg (_ + ·) ?_
  rw [AInfinityModule.composite, boundary_chain, ← splitSum_assoc, e, splitSum_add_right]
  exact congrArg₂ (· + ·) (splitSum_assoc _ _ _ as).symm (splitSum_assoc _ _ _ as).symm

end Homotopy

/-- The bar resolution is homotopy equivalent to the module. -/
theorem isHomotopyEquivalent (h : IsBarResolution M N T) : N.IsHomotopyEquivalent M := by
  obtain ⟨s, hs⟩ := h.exists_appendOne
  obtain ⟨φ, hφ, hφT⟩ := h.exists_augmentation
  have hu (a bs) : rowMul (rowMul (T [1]) (N.op [a])) (φ bs) = M.op (a :: bs) := by
    have e := h.action [] 1 a
    rw [List.nil_append, List.nil_append, one_mul] at e
    rw [e]
    exact hφT [] a bs
  have hs' := h.appendOne_action hs hφT
  have hvφ (as : List A) (_ : 2 ≤ as.length) (h₁ : 1 ∈ as) : φ as = 0 := hφ.vanishesOnOne as h₁
  have hC := h.isBalanced_chain_letter hs
  have hC₁ : VanishesOnOne (chain (letter N s)) :=
    vanishesOnOne_chain (by rw [letter, AInfinityModule.op_one_eq, rowOne_rowMul, rowMul_rowOne,
      ZModModule.add_self])
  have hv {G : Type} (f : G → N.Gen →₀ ZMod 2) : VanishesOnOne (withoutInputs (A := A) f) :=
    fun as h₁ => withoutInputs_of_ne_nil f as (List.ne_nil_of_mem h₁)
  have hT₁ (i) : rowMul (rowIdem M.idem i) (T [1]) = rowMul (T [1]) (rowIdem N.idem i) := by
    have e₁ := h.balanced.head_eq i 1 []
    have e₂ := h.balanced.tail_eq [] 1 i
    rw [List.nil_append, List.nil_append, one_mul] at e₂
    rw [← e₁, ← e₂, mul_one]
  have hbT : IsBalanced D M.idem N.idem (withoutInputs (A := A) (T [1])) :=
    isBalanced_of_nil D (withoutInputs_of_ne_nil _) (idem_eq_of_comm hT₁)
  have hbs : IsBalanced D N.idem N.idem (withoutInputs (A := A) s) :=
    isBalanced_of_nil D (withoutInputs_of_ne_nil s) (idem_eq_of_comm (h.appendOne_comm hs))
  have hψ : AInfinityModule.IsMorphism M N
      (splitSum (withoutInputs (T [1])) (chain (letter N s))) := by
    refine ⟨hbT.splitSum hC, (hv _).splitSum hC₁, fun as => ?_⟩
    have e₁ : splitSum (splitSum (withoutInputs (T [1])) (chain (letter N s)))
        (AInfinityModule.boundary N M (withoutInputs (φ []))) = 0 := funext fun l => by
      rw [h.chain_boundary hs hφ hφT hu M.op_one_mem, AInfinityModule.op_one_eq, rowOne_rowMul,
        ZModModule.add_self, ite_self]
      rfl
    have e₂ : splitSum (splitSum (withoutInputs (T [1])) (chain (letter N s)))
        (withoutInputs (φ [])) = AInfinityModule.identity M := funext fun l => by
      rw [splitSum_eq_mul_nil _ _ (withoutInputs_of_ne_nil _)]
      refine (h.chain_augmentation hs hφT hu M.op_one_mem l []).trans ?_
      cases l with
      | nil => exact AInfinityModule.op_one_eq M
      | cons a l => exact M.op_one_mem _ (by simp) (by simp)
    rw [h.boundary_map_chain hs hφT, e₁, e₂, splitSum_zero_left, zero_add,
      AInfinityModule.identity_composite, ZModModule.add_self]
  refine ⟨φ, _, hφ, hψ, ⟨splitSum (withoutInputs s) (chain (letter N s)), hbs.splitSum hC,
    (hv _).splitSum hC₁, fun as => ?_⟩, ?_⟩
  · have e₁ : splitSum (splitSum (withoutInputs s) (chain (letter N s)))
        (AInfinityModule.boundary N M (withoutInputs (φ []))) = φ + withoutInputs (φ []) :=
      funext fun l => by
        rw [h.chain_boundary hs hφ hφT hs' hvφ, hφ.vanishesOnOne [1] (by simp), zero_rowMul,
          zero_add]
        cases l with
        | nil => exact (ZModModule.add_self _).symm
        | cons a l => exact (add_zero _).symm
    have e₂ : splitSum (splitSum (withoutInputs s) (chain (letter N s)))
        (withoutInputs (φ [])) = 0 := funext fun l => by
      rw [splitSum_eq_mul_nil _ _ (withoutInputs_of_ne_nil _)]
      exact (h.chain_augmentation hs hφT hs' hvφ l []).trans (hφ.vanishesOnOne _ (by simp))
    rw [h.boundary_map_chain hs hφT, e₁, e₂, splitSum_zero_left, add_zero,
      h.boundary_appendOne hs hφT, splitSum_add_left, splitSum_add_left, splitSum_add_left,
      AInfinityModule.identity_composite, splitSum_assoc, AInfinityModule.composite,
      ZModModule.sub_eq_add]
    rw [congrFun (chain_eq_left (letter N s)) as, Pi.add_apply, ← sub_eq_zero,
      ZModModule.sub_eq_add]
    abel_nf
    simp [two_zsmul, ZModModule.add_self]
  · have e : AInfinityModule.composite (splitSum (withoutInputs (T [1])) (chain (letter N s))) φ =
        AInfinityModule.identity M := funext fun as => by
      rw [AInfinityModule.composite, splitSum_eq_sum, Finset.sum_congr rfl fun j _ =>
        h.chain_augmentation hs hφT hu M.op_one_mem (as.take j) (as.drop j)]
      cases as with
      | nil => simpa [AInfinityModule.identity_nil] using AInfinityModule.op_one_eq M
      | cons a t => exact Finset.sum_eq_zero fun j _ => M.op_one_mem _ (by simp; omega) (by simp)
    rw [e]
    exact AInfinityModule.IsHomotopic.refl _

end IsBarResolution

end BorderedFloer.AInfinityModuleTest
