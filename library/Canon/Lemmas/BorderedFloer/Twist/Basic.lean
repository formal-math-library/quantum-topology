/-
Turning A-infinity modules into type D structures over a second algebra.
-/
import Canon.BorderedFloer.AInfinityModule
import Canon.BorderedFloer.TypeDStructure
import Canon.Lemmas.BorderedFloer.BoxTensor.TypeD
import Canon.Lemmas.BorderedFloer.ModuleCategory.TypeD
import Mathlib.Algebra.Module.BigOperators

/-!
# The twist of an A∞ module

A finite family of pairs `(a_c, b_c)` of elements of two differential algebras that solves the
Maurer–Cartan equation is a type DD bimodule with one generator in each idempotent.  Feeding the
`a_c` to the operations of an A∞ module and multiplying the `b_c` gives a type D structure over
the second algebra, functorially in morphisms and homotopies.

## Main results

* `BorderedFloer.TwistData.twist_splitSum`, `BorderedFloer.TwistData.twist_algebraTerms`: the
  twist turns the product of families into the product of matrices and the algebra terms into the
  differential.
* `BorderedFloer.TwistData.module`: the type D structure of an A∞ module.
* `BorderedFloer.TwistData.isHomotopyEquivalent_module`: homotopy equivalences are preserved.
-/

open Finset FurtherNotions

namespace BorderedFloer

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {B : Type*} [Ring B] [Algebra (ZMod 2) B]
  {I : Type*} [Fintype I] [DecidableEq I] {J : Type*} [Fintype J] [DecidableEq J]

/-- Pairs of elements of two differential algebras with compatible final idempotents, with
nilpotent second factors and satisfying the Maurer–Cartan equation in every bilinear form. -/
structure TwistData (D : GroundedDGA A I) (D' : GroundedDGA B J) where
  /-- The index of the pairs. -/
  Index : Type
  [fintype : Fintype Index]
  /-- The first elements. -/
  left : Index → A
  /-- The second elements. -/
  right : Index → B
  /-- The final idempotents of the first elements. -/
  tgt : Index → I
  /-- The correspondence of the idempotents. -/
  σ : I → J
  /-- The first elements end in their idempotents. -/
  left_tgt : ∀ c, left c * D.ι (tgt c) = left c
  /-- The second elements end in the corresponding idempotents. -/
  right_tgt : ∀ c, right c * D'.ι (σ (tgt c)) = right c
  /-- A bound on the lengths of the non-zero products of second elements. -/
  bound : ℕ
  /-- Longer products vanish. -/
  prod_eq_zero : ∀ l : List Index, bound ≤ l.length → (l.map right).prod = 0
  /-- The Maurer–Cartan equation. -/
  maurerCartan : ∀ Φ : A →ₗ[ZMod 2] B →ₗ[ZMod 2] B,
    (∑ c, Φ (D.d (left c)) (right c)) + ∑ c, ∑ c', Φ (left c * left c') (right c * right c') =
      ∑ c, Φ (left c) (D'.d (right c))

section Words

variable {C : Type*} [Fintype C] {M : Type*} [AddCommMonoid M]

/-- The sum of a function over the words shorter than a bound. -/
def wordTotal : ℕ → (List C → M) → M
  | 0, _ => 0
  | n + 1, F => F [] + ∑ c, wordTotal n fun l => F (c :: l)

/-- The sum over words is additive. -/
theorem wordTotal_add (n : ℕ) (F G : List C → M) :
    wordTotal n (fun l => F l + G l) = wordTotal n F + wordTotal n G := by
  induction n generalizing F G with
  | zero => simp [wordTotal]
  | succ n ih => simp only [wordTotal, ih, Finset.sum_add_distrib]; exact add_add_add_comm _ _ _ _

/-- The sum over words of a function that vanishes. -/
theorem wordTotal_eq_zero (n : ℕ) {F : List C → M} (hF : ∀ l, F l = 0) : wordTotal n F = 0 := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => rw [wordTotal, hF, zero_add, Finset.sum_eq_zero fun c _ => ih fun l => hF _]

/-- The sum over words commutes with finite sums. -/
theorem wordTotal_sum {α : Type*} (s : Finset α) (n : ℕ) (F : α → List C → M) :
    wordTotal n (fun l => ∑ a ∈ s, F a l) = ∑ a ∈ s, wordTotal n (F a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [wordTotal_eq_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, wordTotal_add, ih]

/-- An additive map commutes with the sum over words. -/
theorem wordTotal_map {M' : Type*} [AddCommMonoid M'] (φ : M →+ M') (n : ℕ) (F : List C → M) :
    φ (wordTotal n F) = wordTotal n fun l => φ (F l) := by
  induction n generalizing F with
  | zero => simp [wordTotal]
  | succ n ih => simp [wordTotal, map_sum, ih]

/-- A longer bound does not change the sum of a function that vanishes on the longer words. -/
theorem wordTotal_succ (n : ℕ) {F : List C → M} (hF : ∀ l, n ≤ l.length → F l = 0) :
    wordTotal (n + 1) F = wordTotal n F := by
  induction n generalizing F with
  | zero => simp [wordTotal, hF [] le_rfl]
  | succ n ih =>
    rw [wordTotal]
    refine congr_arg (F [] + ·) (Finset.sum_congr rfl fun c _ => ih fun l hl => hF _ ?_)
    simpa using hl

/-- The sum over the two parts of a word. -/
theorem wordTotal_splits (n : ℕ) {G : List C → List C → M}
    (hG : ∀ a b, n ≤ a.length + b.length → G a b = 0) :
    wordTotal n (fun l => ∑ i ∈ Finset.range (l.length + 1), G (l.take i) (l.drop i)) =
      wordTotal n fun a => wordTotal n fun b => G a b := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    have hhead : wordTotal (n + 1) (fun b => G [] b) =
        G [] [] + ∑ c, wordTotal n fun l => G [] (c :: l) := rfl
    have htail : ∀ c, wordTotal n (fun a => wordTotal (n + 1) fun b => G (c :: a) b) =
        wordTotal n (fun a => wordTotal n fun b => G (c :: a) b) := fun c => by
      congr 1
      funext a
      refine wordTotal_succ n fun b hb => hG _ _ ?_
      simp only [List.length_cons]
      omega
    rw [wordTotal, wordTotal, hhead]
    simp only [List.length_cons, Finset.sum_range_succ' _ (_ + 1), List.take_succ_cons,
      List.drop_succ_cons, List.take_zero, List.drop_zero, List.length_nil, zero_add,
      Finset.range_one, Finset.sum_singleton, wordTotal_add, Finset.sum_add_distrib]
    rw [add_assoc]
    refine congr_arg (G [] [] + ·) ?_
    rw [add_comm]
    refine congr_arg (_ + ·) (Finset.sum_congr rfl fun c _ => ?_)
    refine (ih fun a b hab => hG _ _ ?_).trans (htail c).symm
    simp only [List.length_cons]
    omega

end Words

namespace TwistData

variable {D : GroundedDGA A I} {D' : GroundedDGA B J} (T : TwistData D D')

instance : Fintype T.Index := T.fintype

variable {G G' G'' : Type*} (p : G → I) (r : G' → I) (q : G'' → I)

/-- The contribution of one word to the twist of a family. -/
def wordValue (f : List A → G → G' →₀ ZMod 2) (l : List T.Index) : Matrix G G' B :=
  Matrix.of fun x y =>
    D'.ι (T.σ (p x)) * (f (l.map T.left) x y • (l.map T.right).prod) * D'.ι (T.σ (r y))

/-- The twist of a family of maps indexed by lists of inputs. -/
def twist (f : List A → G → G' →₀ ZMod 2) : Matrix G G' B :=
  wordTotal (T.bound + 1) (T.wordValue p r f)

/-- The twist is additive. -/
theorem twist_add (f g : List A → G → G' →₀ ZMod 2) :
    T.twist p r (fun as => f as + g as) = T.twist p r f + T.twist p r g := by
  rw [twist, twist, twist, ← wordTotal_add]
  congr 1
  funext l
  ext x y
  simp [wordValue, add_smul, mul_add, add_mul]

/-- The twist of zero. -/
theorem twist_zero : T.twist p r (fun _ => (0 : G → G' →₀ ZMod 2)) = 0 :=
  wordTotal_eq_zero _ fun l => by ext x y; simp [wordValue]

/-- An entry of the twist. -/
theorem twist_apply (f : List A → G → G' →₀ ZMod 2) (x : G) (y : G') :
    T.twist p r f x y = D'.ι (T.σ (p x)) *
      wordTotal (T.bound + 1) (fun l => f (l.map T.left) x y • (l.map T.right).prod) *
      D'.ι (T.σ (r y)) := by
  have e₁ := wordTotal_map (Pi.evalAddMonoidHom (fun _ : G' => B) y |>.comp
    (Pi.evalAddMonoidHom (fun _ : G => G' → B) x)) (T.bound + 1) (T.wordValue p r f)
  have e₂ := wordTotal_map ((AddMonoidHom.mulRight (D'.ι (T.σ (r y)))).comp
    (AddMonoidHom.mulLeft (D'.ι (T.σ (p x))))) (T.bound + 1)
    fun l => f (l.map T.left) x y • (l.map T.right).prod
  exact e₁.trans e₂.symm

/-- The twist lies between the idempotents of the generators. -/
theorem ι_mul_twist_mul_ι (f : List A → G → G' →₀ ZMod 2) (x : G) (y : G') :
    D'.ι (T.σ (p x)) * T.twist p r f x y * D'.ι (T.σ (r y)) = T.twist p r f x y := by
  rw [twist_apply, ← mul_assoc, ← mul_assoc, D'.ι_mul_ι, if_pos rfl,
    mul_assoc _ (D'.ι _) (D'.ι _), D'.ι_mul_ι, if_pos rfl]

variable {p r} in
/-- After a word that a balanced family does not kill, the idempotent of the target generator
changes nothing. -/
theorem mul_ι_of_isBalanced {f : List A → G → G' →₀ ZMod 2} (hf : IsBalanced D p r f)
    (l : List T.Index) (x : G) (z : G') :
    D'.ι (T.σ (p x)) * (f (l.map T.left) x z • (l.map T.right).prod) * D'.ι (T.σ (r z)) =
      D'.ι (T.σ (p x)) * (f (l.map T.left) x z • (l.map T.right).prod) := by
  by_cases h : f (l.map T.left) x z = 0
  · simp [h]
  rcases l.eq_nil_or_concat with rfl | ⟨l, c, rfl⟩
  · rw [hf.nil x z h]
    simp [D'.ι_mul_ι]
  · simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil] at h ⊢
    have he : r z = T.tgt c := by
      by_contra hne
      refine h ?_
      rw [← T.left_tgt c, hf.tail, if_neg hne]
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, he, mul_assoc,
      smul_mul_assoc, T.right_tgt]

variable {p r} in
/-- The twist turns the sum over splittings into the product of matrices. -/
theorem twist_splitSum [Fintype G'] {f : List A → G → G' →₀ ZMod 2}
    (hf : IsBalanced D p r f) (g : List A → G' → G'' →₀ ZMod 2) :
    T.twist p q (splitSum f g) = T.twist p r f * T.twist r q g := by
  have key : ∀ a b, T.wordValue p r f a * T.wordValue r q g b = Matrix.of fun x y =>
      D'.ι (T.σ (p x)) * (rowMul (f (a.map T.left)) (g (b.map T.left)) x y •
        ((a ++ b).map T.right).prod) * D'.ι (T.σ (q y)) := by
    intro a b
    ext x y
    simp only [Matrix.mul_apply, rowMul_apply_eq_sum, wordValue, Matrix.of_apply, Finset.sum_smul,
      Finset.mul_sum,
      Finset.sum_mul, List.map_append, List.prod_append]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_ι_of_isBalanced T hf a x z, ← mul_assoc (D'.ι (T.σ (p x)) * _),
      ← mul_assoc (D'.ι (T.σ (p x)) * _), mul_ι_of_isBalanced T hf a x z]
    simp [mul_assoc, smul_smul, mul_comm]
  have hval : T.wordValue p q (splitSum f g) = fun l => ∑ i ∈ Finset.range (l.length + 1),
      T.wordValue p r f (l.take i) * T.wordValue r q g (l.drop i) := by
    funext l
    ext x y
    simp only [key, Matrix.sum_apply, Matrix.of_apply, List.take_append_drop]
    simp only [wordValue, Matrix.of_apply, splitSum_eq_sum, List.length_map, List.map_take,
      List.map_drop, Finset.sum_apply, Finsupp.finsetSum_apply, Finset.sum_smul, Finset.mul_sum,
      Finset.sum_mul]
  rw [twist, hval, wordTotal_splits (T.bound + 1) (G := fun a b =>
    T.wordValue p r f a * T.wordValue r q g b)]
  · have e₂ : ∀ a, wordTotal (T.bound + 1) (fun b => T.wordValue p r f a * T.wordValue r q g b) =
        T.wordValue p r f a * T.twist r q g := fun a =>
      (wordTotal_map (AddMonoidHom.mk' (fun X : Matrix G' G'' B => T.wordValue p r f a * X)
        fun X Y => Matrix.mul_add _ X Y) (T.bound + 1) (T.wordValue r q g)).symm
    simp only [e₂]
    exact (wordTotal_map (AddMonoidHom.mk' (fun X : Matrix G G' B => X * T.twist r q g)
      fun X Y => Matrix.add_mul X Y _) (T.bound + 1) (T.wordValue p r f)).symm
  · intro a b hab
    rw [key]
    ext x y
    rw [Matrix.of_apply, T.prod_eq_zero _ (by simp; omega)]
    simp

/-- Differentiating a word on the left is differentiating its product on the right. -/
theorem wordTotal_algebraTerms (n : ℕ) {φ : List A → ZMod 2} (hφ : IsEntryAdditive φ) {P : B}
    (hP : ∀ l : List T.Index, n ≤ l.length → P * (l.map T.right).prod = 0) :
    wordTotal n (fun l => (diffTerms D.d φ (l.map T.left) + mulTerms φ (l.map T.left)) •
        (P * (l.map T.right).prod)) =
      wordTotal n fun l => φ (l.map T.left) • (P * D'.d (l.map T.right).prod) := by
  induction n generalizing φ P with
  | zero => rfl
  | succ n ih =>
    have d_one : D'.d 1 = 0 := by rw [← D'.sum_ι]; simp [D'.d_ι]
    let P' : T.Index → B := fun c => P * T.right c
    have hP' : ∀ c, ∀ l : List T.Index, n ≤ l.length → P' c * (l.map T.right).prod = 0 :=
      fun c l hl => by
        simpa [P', mul_assoc] using hP (c :: l) (by simpa using hl)
    -- the terms that touch the first letter
    have hfirst : ∀ c, wordTotal n (fun l =>
          (diffTerms D.d φ ((c :: l).map T.left) + mulTerms φ ((c :: l).map T.left)) •
            (P * ((c :: l).map T.right).prod)) =
        (wordTotal n (fun l => φ (D.d (T.left c) :: l.map T.left) •
            (P * T.right c * (l.map T.right).prod)) +
          ∑ c', wordTotal n (fun l => φ (T.left c * T.left c' :: l.map T.left) •
            (P * (T.right c * T.right c') * (l.map T.right).prod))) +
          wordTotal n fun l => φ (T.left c :: l.map T.left) •
            (P' c * D'.d (l.map T.right).prod) := by
      intro c
      rw [← ih (hφ.cons _) (hP' c), ← wordTotal_sum]
      cases n with
      | zero => simp [wordTotal]
      | succ m =>
        have hstable : ∀ c', wordTotal (m + 1) (fun l => φ (T.left c * T.left c' :: l.map T.left) •
            (P * (T.right c * T.right c') * (l.map T.right).prod)) =
            wordTotal m (fun l => φ (T.left c * T.left c' :: l.map T.left) •
            (P * (T.right c * T.right c') * (l.map T.right).prod)) := fun c' =>
          wordTotal_succ m fun l hl => by
            have h := hP' c (c' :: l) (by simpa using hl)
            simp only [P', List.map_cons, List.prod_cons, mul_assoc] at h ⊢
            rw [h, smul_zero]
        rw [wordTotal_sum]
        simp only [hstable]
        simp only [wordTotal, List.map_cons, List.map_nil, diffTerms, mulTerms, List.prod_cons,
          List.prod_nil, add_zero, zero_add, zero_smul, mul_one, P', add_smul, wordTotal_add,
          Finset.sum_add_distrib, mul_assoc]
        abel
    rw [wordTotal, wordTotal, Finset.sum_congr rfl fun c _ => hfirst c]
    simp only [List.map_nil, diffTerms, mulTerms, List.prod_nil, d_one, mul_zero,
      add_zero, zero_smul, smul_zero, zero_add, List.map_cons, List.prod_cons, D'.d_mul, mul_add,
      smul_add, wordTotal_add, Finset.sum_add_distrib, P', mul_assoc]
    congr 1
    simp only [← wordTotal_sum, ← wordTotal_add]
    congr 1
    funext l
    have h := T.maurerCartan (LinearMap.mk₂ (ZMod 2)
      (fun α β => φ (α :: l.map T.left) • (P * (β * (l.map T.right).prod)))
      (fun α α' β => by rw [show φ ((α + α') :: l.map T.left) = _ from hφ [] α α' _, add_smul]; rfl)
      (fun s α β => by
        rcases (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) s with rfl | rfl
        · rw [zero_smul, zero_smul, show φ (0 :: l.map T.left) = 0 from hφ.map_zero [] _,
            zero_smul]
        · simp)
      (fun α β β' => by simp [add_mul, mul_add, smul_add])
      (fun s α β => by rw [smul_mul_assoc, mul_smul_comm, smul_comm]))
    simpa [LinearMap.mk₂_apply, mul_assoc] using h

variable {p r} in
/-- The twist turns the algebra terms into the differential. -/
theorem twist_algebraTerms {f : List A → G → G' →₀ ZMod 2} (hf : IsBalanced D p r f) :
    T.twist p r (algebraTerms D f) = (T.twist p r f).map D'.d := by
  have hentry : ∀ (x : G) (y : G') (F : List A → G → G' →₀ ZMod 2) (as : List A),
      diffTerms D.d F as x y = diffTerms D.d (fun t => F t x y) as ∧
        mulTerms F as x y = mulTerms (fun t => F t x y) as := by
    intro x y F as
    simp only [diffTerms_eq_sum, mulTerms_eq_sum, Finset.sum_apply, Finsupp.finsetSum_apply,
      and_self]
  ext x y
  rw [Matrix.map_apply, twist_apply, twist_apply]
  simp only [algebraTerms_eq, Pi.add_apply, Finsupp.add_apply, hentry x y f, D'.d_mul, D'.d_ι, zero_mul,
    mul_zero, zero_add, add_zero]
  have h := T.wordTotal_algebraTerms (T.bound + 1) (φ := fun t => f t x y) (P := 1)
    (fun pre a b post => by simp only [hf.add, Pi.add_apply, Finsupp.add_apply])
    (fun l hl => by rw [T.prod_eq_zero l (by omega), mul_zero])
  simp only [one_mul] at h
  rw [h]
  congr 2
  refine Eq.trans ?_ (wordTotal_map D'.d.toAddMonoidHom _ _).symm
  congr 1
  funext l
  simp

variable (M M' : AInfinityModule D) [Fintype M.Gen] [Fintype M'.Gen]

/-- The type D structure of an A∞ module with finitely many generators. -/
noncomputable abbrev module : TypeDStructure D' where
  Gen := M.Gen
  decidableEq := Classical.decEq _
  idem := T.σ ∘ M.idem
  δ := T.twist M.idem M.idem M.op
  idem_mul_δ_mul_idem := T.ι_mul_twist_mul_ι M.idem M.idem M.op
  relation := by
    rw [← T.twist_splitSum M.idem M.balanced M.op, ← T.twist_algebraTerms M.balanced, ← twist_add]
    simp only [M.relation, twist_zero]

/-- The twist of the identity is the identity. -/
theorem twist_identity :
    T.twist M.idem M.idem M.identity = (T.module M).identity := by
  ext x y
  rw [twist_apply, wordTotal, Finset.sum_eq_zero fun c _ => wordTotal_eq_zero _ fun l => ?_,
    add_zero]
  · rcases eq_or_ne x y with rfl | hne
    · simp [AInfinityModule.identity, TypeDStructure.identity, D'.ι_mul_ι]
    · simp [AInfinityModule.identity, TypeDStructure.identity, hne]
  · simp [AInfinityModule.identity]

variable {M M'}

/-- The twist of the boundary of a family is the boundary of its twist. -/
theorem twist_boundary {f : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hf : IsBalanced D M.idem M'.idem f) :
    T.twist M.idem M'.idem (AInfinityModule.boundary M M' f) =
      TypeDStructure.boundary (T.module M) (T.module M') (T.twist M.idem M'.idem f) := by
  unfold AInfinityModule.boundary TypeDStructure.boundary
  simp only [twist_add, T.twist_splitSum M'.idem hf M'.op, T.twist_algebraTerms hf,
    T.twist_splitSum M'.idem M.balanced f]
  abel

/-- The twist of a morphism is a morphism. -/
theorem isMorphism_twist {f : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (hf : AInfinityModule.IsMorphism M M' f) :
    TypeDStructure.IsMorphism (T.module M) (T.module M') (T.twist M.idem M'.idem f) := by
  refine ⟨T.ι_mul_twist_mul_ι _ _ f, ?_⟩
  rw [← T.twist_boundary hf.balanced, show AInfinityModule.boundary M M' f = fun _ => 0 from
    funext hf.boundary_eq_zero, twist_zero]

/-- The twists of homotopic families are homotopic. -/
theorem isHomotopic_twist {f g : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (h : AInfinityModule.IsHomotopic M M' f g) :
    TypeDStructure.IsHomotopic (T.module M) (T.module M') (T.twist M.idem M'.idem f)
      (T.twist M.idem M'.idem g) := by
  obtain ⟨k, hk, -, e⟩ := h
  refine ⟨T.twist M.idem M'.idem k, T.ι_mul_twist_mul_ι _ _ k, ?_⟩
  rw [← T.twist_boundary hk, sub_eq_iff_eq_add, ← twist_add]
  congr 1
  funext as
  exact sub_eq_iff_eq_add.1 (e as)

/-- Homotopy equivalent modules have homotopy equivalent twists. -/
theorem isHomotopyEquivalent_module (h : M.IsHomotopyEquivalent M') :
    (T.module M).IsHomotopyEquivalent (T.module M') := by
  obtain ⟨f, g, hf, hg, e, e'⟩ := h
  refine ⟨_, _, T.isMorphism_twist hf, T.isMorphism_twist hg, ?_, ?_⟩
  · have h := T.isHomotopic_twist e
    rwa [AInfinityModule.composite, T.twist_splitSum M.idem hf.balanced g, T.twist_identity] at h
  · have h := T.isHomotopic_twist e'
    rwa [AInfinityModule.composite, T.twist_splitSum M'.idem hg.balanced f, T.twist_identity] at h

end TwistData

end BorderedFloer
