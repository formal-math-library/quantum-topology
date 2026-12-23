/-
The boundary of a homotopy of A-infinity modules.
-/
import Canon.Lemmas.BorderedFloer.ModuleCategory.AInfinity

/-!
# The boundary of a homotopy

The terms of the algebra keep multilinearity and square to zero, so the boundary of a homotopy is a
strictly unital morphism.

## Main results

* `BorderedFloer.AInfinityModuleTest.isMorphism_boundary`: the boundary of a homotopy is a morphism.
-/

open FurtherNotions

namespace BorderedFloer.AInfinityModuleTest

section Balanced

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} {G G' : Type*}

omit [Fintype I] in
/-- A map that commutes with the idempotents keeps them. -/
theorem idem_eq_of_comm {G H : Type*} {p : G → I} {q : H → I} {f : G → H →₀ ZMod 2}
    (h : ∀ i, rowMul (rowIdem p i) f = rowMul f (rowIdem q i)) (x : G) (y : H) (hxy : f x y ≠ 0) :
    p x = q y := by
  have e := DFunLike.congr_fun (congrFun (h (p x)) x) y
  rw [rowIdem_rowMul_apply, rowMul_rowIdem_apply, if_pos rfl] at e
  by_contra hne
  exact hxy (e.trans (if_neg (Ne.symm hne)))

/-- A family that takes no inputs. -/
def withoutInputs (f : G → G' →₀ ZMod 2) : List A → G → G' →₀ ZMod 2
  | [] => f
  | _ :: _ => 0

omit [Ring A] [Algebra (ZMod 2) A] in
/-- A family that takes no inputs vanishes on other lists. -/
theorem withoutInputs_of_ne_nil (f : G → G' →₀ ZMod 2) (as : List A) (h : as ≠ []) :
    withoutInputs f as = 0 := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  rfl

/-- The unit is a cycle. -/
theorem differential_one (D : GroundedDGA A I) : D.d 1 = 0 := by
  simp [← D.sum_ι, D.d_ι]

omit [Algebra (ZMod 2) A] in
/-- An additive family vanishes on a list with a zero input. -/
theorem map_zero_input {f : List A → G → G' →₀ ZMod 2}
    (hf : ∀ pre a b post, f (pre ++ (a + b) :: post) = f (pre ++ a :: post) + f (pre ++ b :: post))
    (pre post : List A) : f (pre ++ 0 :: post) = 0 := by
  simpa using hf pre 0 0 post

/-- The algebra terms of a family with at least one input only read such lists. -/
theorem algebraTerms_congr {f g : List A → G → G' →₀ ZMod 2}
    (h : ∀ as ≠ [], f as = g as) (as : List A) : algebraTerms D f as = algebraTerms D g as := by
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => h _ ?_)
    (Finset.sum_congr rfl fun l _ => h _ (by simp))
  intro e
  have := congrArg List.length e
  simp only [List.length_set, List.length_nil] at this
  exact absurd l.isLt (by omega)

/-- A cycle in front of the first input passes through the algebra terms. -/
theorem algebraTerms_actHead {c : A} (hc : D.d c = 0) {f g : List A → G → G' →₀ ZMod 2}
    (h : ∀ b t, g (b :: t) = f (c * b :: t)) (b : A) (t : List A) :
    algebraTerms D g (b :: t) = algebraTerms D f (c * b :: t) := by
  have hd : ∀ b, D.d (c * b) = c * D.d b := fun b => by rw [D.d_mul, hc, zero_mul, zero_add]
  cases t with
  | nil => simp [algebraTerms_singleton, h, hd]
  | cons e t =>
    rw [algebraTerms_cons, algebraTerms_cons, h, h, hd, mul_assoc,
      algebraTerms_congr (f := fun l => g (b :: l)) (g := fun l => f (c * b :: l))
        (fun l _ => h b l)]

/-- The algebra terms of a family that is additive in each input are. -/
theorem algebraTerms_add_input {f : List A → G → G' →₀ ZMod 2}
    (hf : ∀ pre a b post, f (pre ++ (a + b) :: post) = f (pre ++ a :: post) + f (pre ++ b :: post))
    (pre : List A) (a b : A) (post : List A) :
    algebraTerms D f (pre ++ (a + b) :: post) =
      algebraTerms D f (pre ++ a :: post) + algebraTerms D f (pre ++ b :: post) := by
  induction pre generalizing f with
  | nil =>
    have h0 : ∀ x y t, f ((x + y) :: t) = f (x :: t) + f (y :: t) := fun x y t => hf [] x y t
    cases post with
    | nil => simp [algebraTerms_singleton, h0]
    | cons c t =>
      have e : (fun l => f ((a + b) :: l)) = (fun l => f (a :: l)) + fun l => f (b :: l) :=
        funext fun l => h0 a b l
      simp only [List.nil_append, algebraTerms_cons]
      rw [e, algebraTerms_add, map_add, add_mul, h0, h0]
      abel
  | cons p pre ih =>
    have ih' := ih (f := fun l => f (p :: l)) fun pre a b post => hf (p :: pre) a b post
    cases pre with
    | nil =>
      have h0 : ∀ x y t, f ((x + y) :: t) = f (x :: t) + f (y :: t) := fun x y t => hf [] x y t
      have h1 : ∀ q x y t, f (q :: (x + y) :: t) = f (q :: x :: t) + f (q :: y :: t) :=
        fun q x y t => hf [q] x y t
      simp only [List.cons_append, List.nil_append, algebraTerms_cons] at ih' ⊢
      rw [ih', h1, mul_add, h0]
      abel
    | cons q pre =>
      simp only [List.cons_append, algebraTerms_cons] at ih' ⊢
      have hd := hf (D.d p :: q :: pre) a b post
      have hm := hf (p * q :: pre) a b post
      simp only [List.cons_append] at hd hm
      rw [ih', hd, hm]
      abel

/-- An idempotent moves between neighbours in the algebra terms. -/
theorem algebraTerms_middle {f : List A → G → G' →₀ ZMod 2}
    (hfm : ∀ pre a i b post,
      f (pre ++ a * D.ι i :: b :: post) = f (pre ++ a :: D.ι i * b :: post))
    (pre : List A) (a : A) (i : I) (b : A) (post : List A) :
    algebraTerms D f (pre ++ a * D.ι i :: b :: post) =
      algebraTerms D f (pre ++ a :: D.ι i * b :: post) := by
  induction pre generalizing f with
  | nil =>
    have h0 : ∀ x y t, f (x * D.ι i :: y :: t) = f (x :: D.ι i * y :: t) := fun x y t =>
      hfm [] x i y t
    have hd : D.d (a * D.ι i) = D.d a * D.ι i := by rw [D.d_mul, D.d_ι, mul_zero, add_zero]
    simp only [List.nil_append, algebraTerms_cons, hd, h0, mul_assoc]
    rw [algebraTerms_actHead (D.d_ι i) (f := fun l => f (a :: l))
      (g := fun l => f (a * D.ι i :: l)) fun y t => h0 a y t]
  | cons p pre ih =>
    have ih' := ih (f := fun l => f (p :: l)) fun pre a i b post => hfm (p :: pre) a i b post
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, algebraTerms_cons] at ih' ⊢
      have h1 := hfm [D.d p] a i b post
      have h0 := hfm [] (p * a) i b post
      simp only [List.cons_append, List.nil_append] at h1 h0
      rw [ih', h1, ← mul_assoc p a, h0]
    | cons q pre =>
      simp only [List.cons_append, algebraTerms_cons] at ih' ⊢
      have h1 := hfm (D.d p :: q :: pre) a i b post
      have h0 := hfm (p * q :: pre) a i b post
      simp only [List.cons_append] at h1 h0
      rw [ih', h1, h0]

/-- An idempotent after the last input of the algebra terms acts on the value. -/
theorem algebraTerms_tail {q : G' → I} {f : List A → G → G' →₀ ZMod 2}
    (hft : ∀ pre a i, f (pre ++ [a * D.ι i]) = rowMul (f (pre ++ [a])) (rowIdem q i))
    (pre : List A) (a : A) (i : I) :
    algebraTerms D f (pre ++ [a * D.ι i]) =
      rowMul (algebraTerms D f (pre ++ [a])) (rowIdem q i) := by
  have hd : D.d (a * D.ι i) = D.d a * D.ι i := by rw [D.d_mul, D.d_ι, mul_zero, add_zero]
  induction pre generalizing f with
  | nil => simpa only [List.nil_append, algebraTerms_singleton, hd] using hft [] (D.d a) i
  | cons p pre ih =>
    have ih' := ih (f := fun l => f (p :: l)) fun pre a i => hft (p :: pre) a i
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, algebraTerms_cons] at ih' ⊢
      have h1 := hft [D.d p] a i
      have h0 := hft [] (p * a) i
      simp only [List.cons_append, List.nil_append] at h1 h0
      rw [ih', h1, ← mul_assoc p a, h0, add_rowMul, add_rowMul]
    | cons r pre =>
      simp only [List.cons_append, algebraTerms_cons] at ih' ⊢
      have h1 := hft (D.d p :: r :: pre) a i
      have h0 := hft (p * r :: pre) a i
      simp only [List.cons_append] at h1 h0
      rw [ih', h1, h0, add_rowMul, add_rowMul]

/-- The algebra terms of a balanced family are balanced. -/
theorem isBalanced_algebraTerms {p : G → I} {q : G' → I} {f : List A → G → G' →₀ ZMod 2}
    (hf : IsBalanced D p q f) : IsBalanced D p q (algebraTerms D f) where
  add := algebraTerms_add_input hf.add
  middle := algebraTerms_middle hf.middle
  tail pre a i x y := by rw [algebraTerms_tail hf.tail_eq, rowMul_rowIdem_apply]
  nil x y h := absurd (by rw [algebraTerms_nil]; rfl) h
  head i a post x y := by
    rw [← algebraTerms_actHead (D.d_ι i) (f := f) (g := fun l => match l with
        | [] => 0
        | b :: t => f (D.ι i * b :: t)) (fun _ _ => rfl) a post,
      algebraTerms_congr (g := fun l => rowMul (rowIdem p i) (f l)), algebraTerms_mul_left,
      rowIdem_rowMul_apply]
    intro l hl
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil hl
    exact hf.head_eq i b t

/-- On a list containing one, the algebra terms keep the ends only. -/
theorem algebraTerms_one [DecidableEq A] {f : List A → G → G' →₀ ZMod 2}
    (hfa : ∀ pre a b post, f (pre ++ (a + b) :: post) = f (pre ++ a :: post) + f (pre ++ b :: post))
    (hf : VanishesOnOne f) {as : List A} (h : 1 ∈ as) (hne : as ≠ []) (hlen : 2 ≤ as.length) :
    algebraTerms D f as =
      (if as.head hne = 1 then f as.tail else 0) +
        if as.getLast hne = 1 then f as.dropLast else 0 := by
  induction as generalizing f with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => simp at hlen
    | cons b t =>
      have hd := differential_one D
      by_cases ha : a = 1
      · subst ha
        have h0 : f (D.d 1 :: b :: t) = 0 := by rw [hd]; exact map_zero_input hfa [] _
        have h1 : algebraTerms D (fun l => f (1 :: l)) (b :: t) = 0 := by
          rw [algebraTerms_congr (g := fun _ => 0) fun l _ => hf _ (List.mem_cons_self ..)]
          simp [algebraTerms]
        have h2 : (if (1 :: b :: t).getLast hne = 1 then f (1 :: b :: t).dropLast else 0) =
            (0 : G → G' →₀ ZMod 2) := by
          split_ifs
          · exact hf _ (by simp)
          · rfl
        rw [algebraTerms_cons, h0, h1, h2, one_mul]
        simp
      · have hbt : 1 ∈ b :: t := (List.mem_cons.1 h).resolve_left fun e => ha e.symm
        have hv : VanishesOnOne fun l => f (a :: l) := fun l hl =>
          hf _ (List.mem_cons_of_mem _ hl)
        have h0 : f (D.d a :: b :: t) = 0 := hf _ (List.mem_cons_of_mem _ hbt)
        rw [algebraTerms_cons, h0, zero_add]
        cases t with
        | nil =>
          obtain rfl : b = 1 := by simpa [eq_comm] using hbt
          have e : f [a, D.d 1] = 0 := by rw [hd]; exact map_zero_input hfa [a] []
          simp [algebraTerms_singleton, e, ha]
        | cons c t =>
          rw [ih (f := fun l => f (a :: l)) (fun pre x y post => hfa (a :: pre) x y post) hv hbt
            (by simp) (by simp)]
          have hm : f (a * b :: c :: t) = if b = 1 then f (a :: c :: t) else 0 := by
            split_ifs with hb
            · rw [hb, mul_one]
            · exact hf _ (List.mem_cons_of_mem _ ((List.mem_cons.1 hbt).resolve_left
                fun e => hb e.symm))
          rw [hm]
          simp [ha, ← add_assoc]
          exact AInfinityModule.matrix_add_self _

variable {M M' : AInfinityModule D}

/-- The boundary of a family that takes no inputs. -/
theorem boundary_withoutInputs (s : M.Gen → M'.Gen →₀ ZMod 2) (as : List A) :
    AInfinityModule.boundary M M' (withoutInputs s) as =
      rowMul s (M'.op as) + rowMul (M.op as) s := by
  have hs := withoutInputs_of_ne_nil (A := A) s
  rw [AInfinityModule.boundary, splitSum_eq_nil_mul _ _ hs, splitSum_eq_mul_nil _ _ hs,
    algebraTerms_eq_zero D hs, add_zero]
  rfl

/-- Splitting off the operations of the target leaves, on a list with one, its last place. -/
theorem splitSum_op_one [DecidableEq A] {f : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hf : VanishesOnOne f) {as : List A} (h : 1 ∈ as) (hne : as ≠ []) :
    splitSum f M'.op as = if as.getLast hne = 1 then f as.dropLast else 0 := by
  rw [splitSum_eq_sum, Finset.sum_eq_single (as.length - 1)]
  · rw [List.drop_length_sub_one hne, ← List.dropLast_eq_take]
    split_ifs with h1
    · rw [h1, AInfinityModule.op_one_eq, rowMul_rowOne]
    · rw [hf _ ?_, zero_rowMul]
      rw [← List.dropLast_append_getLast hne] at h
      simpa [Ne.symm h1] using h
  · intro j hj hj'
    rw [Finset.mem_range] at hj
    by_cases hj1 : 1 ∈ as.take j
    · rw [hf _ hj1, zero_rowMul]
    · have hd : 1 ∈ as.drop j := by
        rw [← List.take_append_drop j as, List.mem_append] at h
        exact h.resolve_left hj1
      rw [M'.op_one_mem _ ?_ hd, rowMul_zero]
      have := List.length_pos_of_mem hd
      simp only [List.length_drop] at this ⊢
      omega
  · simp

/-- Splitting off the operations of the source leaves, on a list with one, its first place. -/
theorem op_splitSum_one [DecidableEq A] {f : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hf : VanishesOnOne f) {as : List A} (h : 1 ∈ as) (hne : as ≠ []) :
    splitSum M.op f as = if as.head hne = 1 then f as.tail else 0 := by
  cases as with
  | nil => exact absurd rfl hne
  | cons a t =>
    rw [splitSum_eq_sum, Finset.sum_eq_single 1]
    · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.head_cons, List.tail_cons]
      by_cases h1 : a = 1
      · subst h1
        rw [AInfinityModule.op_one_eq, rowOne_rowMul]
        exact (if_pos rfl).symm
      · rw [hf t ((List.mem_cons.1 h).resolve_left fun e => h1 e.symm), rowMul_zero]
        exact (if_neg h1).symm
    · intro j hj hj'
      rw [Finset.mem_range] at hj
      by_cases hj1 : 1 ∈ (a :: t).drop j
      · rw [hf _ hj1, rowMul_zero]
      · have hd : 1 ∈ (a :: t).take j := by
          rw [← List.take_append_drop j (a :: t), List.mem_append] at h
          exact h.resolve_right hj1
        rw [M.op_one_mem _ ?_ hd, zero_rowMul]
        have := List.length_pos_of_mem hd
        simp only [List.length_take] at this ⊢
        omega
    · simp

/-- The boundary of a homotopy is strictly unital. -/
theorem vanishesOnOne_boundary {h : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hb : IsBalanced D M.idem M'.idem h) (hv : VanishesOnOne h) :
    VanishesOnOne (AInfinityModule.boundary M M' h) := by
  classical
  intro as h1
  have hne := List.ne_nil_of_mem h1
  rw [AInfinityModule.boundary, splitSum_op_one hv h1 hne, op_splitSum_one hv h1 hne]
  rcases as with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact absurd rfl hne
  · obtain rfl : a = 1 := by simpa [eq_comm] using h1
    rw [algebraTerms_singleton, differential_one D]
    have e : h [0] = 0 := map_zero_input hb.add [] []
    simp [e, AInfinityModule.matrix_add_self]
  · rw [algebraTerms_one hb.add hv h1 hne (by simp)]
    calc _ = ((if (a :: b :: t).getLast hne = 1 then h (a :: b :: t).dropLast else 0) +
          if (a :: b :: t).getLast hne = 1 then h (a :: b :: t).dropLast else 0) +
        ((if (a :: b :: t).head hne = 1 then h (a :: b :: t).tail else 0) +
          if (a :: b :: t).head hne = 1 then h (a :: b :: t).tail else 0) := by abel
      _ = 0 := by simp [AInfinityModule.matrix_add_self]

/-- The boundary of a homotopy is balanced. -/
theorem isBalanced_boundary {h : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hb : IsBalanced D M.idem M'.idem h) :
    IsBalanced D M.idem M'.idem (AInfinityModule.boundary M M' h) :=
  IsBalanced.add_family D (IsBalanced.add_family D (hb.splitSum M'.balanced)
    (M.balanced.splitSum hb)) (isBalanced_algebraTerms hb)

/-- The algebra terms square to zero. -/
theorem algebraTerms_algebraTerms {f : List A → G → G' →₀ ZMod 2}
    (hfa : ∀ pre a b post, f (pre ++ (a + b) :: post) = f (pre ++ a :: post) + f (pre ++ b :: post))
    (as : List A) : algebraTerms D (algebraTerms D f) as = 0 := by
  induction as generalizing f with
  | nil => simp [algebraTerms_nil]
  | cons a t ih =>
    cases t with
    | nil => simp [algebraTerms_singleton, D.d_d, show f [0] = 0 from map_zero_input hfa [] []]
    | cons b t =>
      have z : ∀ l, f (0 :: l) = 0 := map_zero_input hfa []
      have z' : ∀ x l, f (x :: 0 :: l) = 0 := fun x => map_zero_input hfa [x]
      have hs : ∀ x y l, f ((x + y) :: l) = f (x :: l) + f (y :: l) := fun x y l => hfa [] x y l
      have ih' := ih (f := fun l => f (a :: l)) fun pre x y post => hfa (a :: pre) x y post
      cases t with
      | nil =>
        simp only [algebraTerms_cons, algebraTerms_singleton, D.d_d, z, z', D.d_mul, hs,
          zero_add, add_zero] at ih' ⊢
        calc _ = (f [D.d a * b] + f [D.d a * b]) + (f [a * D.d b] + f [a * D.d b]) +
            (f [D.d a, D.d b] + f [D.d a, D.d b]) := by abel
          _ = 0 := by simp only [AInfinityModule.matrix_add_self, add_zero]
      | cons c t =>
        have t2 := fun X : G → G' →₀ ZMod 2 => AInfinityModule.matrix_add_self X
        simp only [algebraTerms_cons, D.d_d, D.d_mul, hs, z, mul_assoc, zero_add] at ih' ⊢
        rw [show (fun l => f (D.d a :: b :: l) + f (a * b :: l) +
            algebraTerms D (fun l => f (a :: l)) (b :: l)) =
          (fun l => f (D.d a :: b :: l)) + (fun l => f (a * b :: l)) +
            fun l => algebraTerms D (fun l => f (a :: l)) (b :: l) from rfl,
          algebraTerms_add, algebraTerms_add]
        refine Eq.trans ?_ ih'
        rw [← sub_eq_zero]
        have neg : ∀ X : G → G' →₀ ZMod 2, -X = X := fun X => neg_eq_of_add_eq_zero_left (t2 X)
        simp only [sub_eq_add_neg, neg]
        calc _ = (f (D.d a * b :: c :: t) + f (D.d a * b :: c :: t)) +
            (f (D.d a :: D.d b :: c :: t) + f (D.d a :: D.d b :: c :: t)) +
            (f (D.d a :: b * c :: t) + f (D.d a :: b * c :: t)) +
            (f (a * D.d b :: c :: t) + f (a * D.d b :: c :: t)) +
            (f (a * (b * c) :: t) + f (a * (b * c) :: t)) +
            (algebraTerms D (fun l => f (D.d a :: b :: l)) (c :: t) +
              algebraTerms D (fun l => f (D.d a :: b :: l)) (c :: t)) +
            (algebraTerms D (fun l => f (a * b :: l)) (c :: t) +
              algebraTerms D (fun l => f (a * b :: l)) (c :: t)) +
            (f (a :: 0 :: c :: t) + f (a :: 0 :: c :: t)) +
            (f (a :: D.d b * c :: t) + f (a :: D.d b * c :: t)) +
            (algebraTerms D (fun l => f (a :: D.d b :: l)) (c :: t) +
              algebraTerms D (fun l => f (a :: D.d b :: l)) (c :: t)) +
            (algebraTerms D (fun l => f (a :: l)) (b * c :: t) +
              algebraTerms D (fun l => f (a :: l)) (b * c :: t)) +
            (algebraTerms D (fun l => algebraTerms D (fun l => f (a :: l)) (b :: l)) (c :: t) +
              algebraTerms D (fun l => algebraTerms D (fun l => f (a :: l)) (b :: l))
                (c :: t)) := by
              abel
          _ = 0 := by simp only [t2]

/-- The boundary of a boundary vanishes. -/
theorem boundary_boundary {h : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hb : IsBalanced D M.idem M'.idem h) (as : List A) :
    AInfinityModule.boundary M M' (AInfinityModule.boundary M M' h) as = 0 := by
  have hrel : ∀ (N : AInfinityModule D), splitSum N.op N.op = algebraTerms D N.op := fun N =>
    funext fun l => by
      rw [← sub_eq_zero, ZModModule.sub_eq_add]
      exact N.relation l
  have hb' : AInfinityModule.boundary M M' h =
      splitSum h M'.op + splitSum M.op h + algebraTerms D h := rfl
  rw [AInfinityModule.boundary, hb']
  simp only [splitSum_add_left, splitSum_add_right, algebraTerms_add, algebraTerms_splitSum,
    splitSum_assoc, hrel]
  have e : splitSum M.op (splitSum M.op h) as = splitSum (algebraTerms D M.op) h as := by
    rw [← splitSum_assoc, hrel]
  have z : algebraTerms D (algebraTerms D h) as = 0 := algebraTerms_algebraTerms hb.add as
  have t := fun X : M.Gen → M'.Gen →₀ ZMod 2 => AInfinityModule.matrix_add_self X
  rw [e, z]
  calc _ = (splitSum h (algebraTerms D M'.op) as + splitSum h (algebraTerms D M'.op) as) +
        (splitSum M.op (splitSum h M'.op) as + splitSum M.op (splitSum h M'.op) as) +
        (splitSum (algebraTerms D h) M'.op as + splitSum (algebraTerms D h) M'.op as) +
        (splitSum (algebraTerms D M.op) h as + splitSum (algebraTerms D M.op) h as) +
        (splitSum M.op (algebraTerms D h) as + splitSum M.op (algebraTerms D h) as) := by abel
    _ = 0 := by simp only [t]

/-- The source's construction: a homotopy gives a strictly unital morphism, its boundary. -/
theorem isMorphism_boundary {h : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hb : IsBalanced D M.idem M'.idem h) (hv : VanishesOnOne h) :
    AInfinityModule.IsMorphism M M' (AInfinityModule.boundary M M' h) :=
  ⟨isBalanced_boundary hb, vanishesOnOne_boundary hb hv, boundary_boundary hb⟩

/-- A family homotopic to a morphism is a morphism. -/
theorem isMorphism_of_isHomotopic {f g : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hg : AInfinityModule.IsMorphism M M' g) (h : AInfinityModule.IsHomotopic M M' f g) :
    AInfinityModule.IsMorphism M M' f := by
  obtain ⟨k, hb, hv, e⟩ := h
  obtain rfl : f = AInfinityModule.boundary M M' k + g :=
    funext fun l => eq_add_of_sub_eq (e l)
  have hk := isMorphism_boundary hb hv
  refine ⟨hk.balanced.add_family D hg.balanced, fun as h1 => ?_, fun as => ?_⟩
  · rw [Pi.add_apply, hk.vanishesOnOne as h1, hg.vanishesOnOne as h1, add_zero]
  · rw [AInfinityModule.boundary_add, hk.boundary_eq_zero, hg.boundary_eq_zero, add_zero]

end Balanced

end BorderedFloer.AInfinityModuleTest
