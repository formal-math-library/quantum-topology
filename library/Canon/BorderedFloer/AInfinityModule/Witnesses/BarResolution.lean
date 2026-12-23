/-
The bar resolution of an A-infinity module.
-/
import Canon.BorderedFloer.AInfinityModule.Witnesses.Boundary
import Canon.BorderedFloer.AInfinityModule.Witnesses.DGModule
import Canon.BorderedFloer.AInfinityModule.Witnesses.Words

/-!
# The bar resolution
-/

open Module FurtherNotions

namespace BorderedFloer.AInfinityModuleTest

variable {A : Type} [Ring A] [Algebra (ZMod 2) A] {I : Type} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I}

section Append

variable {G G' G'' : Type*}

omit [Ring A] [Algebra (ZMod 2) A] in
/-- The sum over the splittings of two lists in a row. -/
theorem splitSum_append (f : List A → G → G' →₀ ZMod 2) (g : List A → G' → G'' →₀ ZMod 2)
    (as bs : List A) : splitSum f g (as ++ bs) = splitSum f (fun l => g (l ++ bs)) as +
      splitSum (fun l => f (as ++ l)) g bs + rowMul (f as) (g bs) := by
  induction as generalizing f with
  | nil =>
    simp only [List.nil_append, splitSum_nil]
    rw [add_right_comm, ZModModule.add_self, zero_add]
  | cons a as ih =>
    rw [List.cons_append, splitSum_cons, ih, splitSum_cons]
    simp only [List.cons_append]
    abel

/-- The terms of the algebra on two nonempty lists in a row. -/
theorem algebraTerms_append (f : List A → G → G' →₀ ZMod 2) (as : List A) (a b : A) (t : List A) :
    algebraTerms D f (as ++ a :: b :: t) = algebraTerms D (fun l => f (l ++ b :: t)) (as ++ [a]) +
      algebraTerms D (fun l => f (as ++ a :: l)) (b :: t) + f (as ++ a * b :: t) := by
  induction as generalizing f with
  | nil =>
    simp only [List.nil_append, algebraTerms_cons, algebraTerms_singleton, List.cons_append]
    abel
  | cons c as ih =>
    cases as with
    | nil =>
      have h := ih fun l => f (c :: l)
      simp only [List.nil_append] at h
      simp only [List.nil_append, List.cons_append]
      rw [algebraTerms_cons D f, h, algebraTerms_cons]
      simp only [List.cons_append, List.nil_append]
      abel
    | cons e as =>
      have h := ih fun l => f (c :: l)
      simp only [List.cons_append] at h ⊢
      rw [algebraTerms_cons D f, h, algebraTerms_cons D (fun l => f (l ++ b :: t))]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      abel

omit [Ring A] [Algebra (ZMod 2) A] in
/-- The last input goes to the second factor, unless the first takes everything. -/
theorem splitSum_append_singleton (f : List A → G → G' →₀ ZMod 2) (g : List A → G' → G'' →₀ ZMod 2)
    (as : List A) (a : A) : splitSum f g (as ++ [a]) =
      splitSum f (fun l => g (l ++ [a])) as + rowMul (f (as ++ [a])) (g []) := by
  rw [splitSum_append, splitSum_cons, splitSum_nil, List.append_nil, add_assoc, add_right_comm,
    ZModModule.add_self, zero_add]

omit [Ring A] [Algebra (ZMod 2) A] in
/-- A second factor that vanishes without inputs takes the last one. -/
theorem splitSum_concat (f : List A → G → G' →₀ ZMod 2) {g : List A → G' → G'' →₀ ZMod 2}
    (hg : g [] = 0) (as : List A) (a : A) :
    splitSum f g (as ++ [a]) = splitSum f (fun l => g (l ++ [a])) as := by
  rw [splitSum_append_singleton, hg, rowMul_zero, add_zero]

omit [Ring A] [Algebra (ZMod 2) A] in
/-- A constant map behind the second factor comes out of the sum over the splittings. -/
theorem splitSum_mul_right {H : Type*} (f : List A → G → G' →₀ ZMod 2)
    (g : List A → G' → G'' →₀ ZMod 2) (m : G'' → H →₀ ZMod 2) (as : List A) :
    splitSum f (fun l => rowMul (g l) m) as = rowMul (splitSum f g as) m := by
  simp [splitSum_eq_sum, sum_rowMul, rowMul_assoc]

/-- A constant map behind comes out of the terms of the algebra. -/
theorem algebraTerms_mul_right (f : List A → G → G' →₀ ZMod 2) (m : G' → G'' →₀ ZMod 2)
    (as : List A) :
    algebraTerms D (fun l => rowMul (f l) m) as = rowMul (algebraTerms D f as) m := by
  simp [algebraTerms, sum_rowMul, add_rowMul]

end Append

/-- Over the field with two elements a common summand cancels. -/
theorem add_add_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x y z : V) :
    x + y + (x + z) = y + z := by
  rw [add_add_add_comm, ZModModule.add_self, zero_add]

/-- `N` is the bar resolution of `M`: it is spanned by the words `x ⊗ a₁ ⊗ ⋯ ⊗ aₙ` with `n ≥ 1`,
written `T [a₁, …, aₙ] x`, which are tensored over the ground ring; the algebra multiplies the last
letter. -/
structure IsBarResolution (M N : AInfinityModule D) (T : List A → M.Gen → N.Gen →₀ ZMod 2) :
    Prop where
  /-- There is at least one letter. -/
  nil : T [] = 0
  /-- The words are tensored over the ground ring. -/
  balanced : IsBalanced D M.idem N.idem T
  /-- Every map on words extends linearly in one way. -/
  lift : ∀ (X : Type) [AddCommGroup X] [Module (ZMod 2) X] (F : List A → M.Gen → X),
    IsWordMap D M.idem F → ∃! φ : (N.Gen →₀ ZMod 2) →ₗ[ZMod 2] X, ∀ as x, φ (T as x) = F as x
  /-- The differential applies the operations of the module to the first letters, and those of the
  algebra. -/
  differential_apply : ∀ as x, Finsupp.linearCombination (ZMod 2) (N.op []) (T as x) =
    splitSum M.op T as x + algebraTerms D T as x
  /-- The algebra acts on the last letter. -/
  action_apply : ∀ as a b x,
    Finsupp.linearCombination (ZMod 2) (N.op [b]) (T (as ++ [a]) x) = T (as ++ [a * b]) x
  /-- There are no higher operations. -/
  higher : ∀ as : List A, 2 ≤ as.length → N.op as = 0

/-- A balanced family that vanishes without letters is a map on words. -/
theorem isWordMap_of_isBalanced {G H : Type} {p : G → I} {q : H → I} {F : List A → G → H →₀ ZMod 2}
    (h : IsBalanced D p q F) (hnil : F [] = 0) : IsWordMap D p F where
  nil := hnil
  add := h.add
  middle := h.middle
  head i a post x := by
    ext y
    rw [h.head]
    split_ifs <;> rfl

/-- `T` is the universal map on words. -/
def IsUniversal (D : GroundedDGA A I) {G H : Type} (p : G → I) (T : List A → G → H →₀ ZMod 2) :
    Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module (ZMod 2) X] (F : List A → G → X),
    IsWordMap D p F → ∃! φ : (H →₀ ZMod 2) →ₗ[ZMod 2] X, ∀ as x, φ (T as x) = F as x

namespace IsUniversal

variable {G H G' : Type} {p : G → I} {T : List A → G → H →₀ ZMod 2}

/-- A map on words extends to the generators. -/
theorem exists_row (hT : IsUniversal D p T) {F : List A → G → G' →₀ ZMod 2}
    (hF : IsWordMap D p F) : ∃ f : H → G' →₀ ZMod 2, ∀ as, rowMul (T as) f = F as := by
  obtain ⟨φ, hφ, -⟩ := hT _ F hF
  refine ⟨fun y => φ (Finsupp.single y 1), fun as => funext fun x => ?_⟩
  have h : Finsupp.linearCombination (ZMod 2) (fun y => φ (Finsupp.single y 1)) = φ := by
    ext y
    simp
  rw [rowMul, h, hφ]

/-- Maps on the generators that agree on words agree. -/
theorem ext (hT : IsUniversal D p T) (hw : IsWordMap D p T) {f g : H → G' →₀ ZMod 2}
    (h : ∀ as a, rowMul (T (as ++ [a])) f = rowMul (T (as ++ [a])) g) : f = g := by
  replace h (as) : rowMul (T as) f = rowMul (T as) g := by
    rcases List.eq_nil_or_concat as with rfl | ⟨as, a, rfl⟩
    · rw [hw.nil, zero_rowMul, zero_rowMul]
    · simpa using h as a
  obtain ⟨φ, -, hφ⟩ := hT _ _ (hw.map (Finsupp.linearCombination (ZMod 2) f).toAddMonoidHom)
  have e := (hφ (Finsupp.linearCombination (ZMod 2) f) fun _ _ => rfl).trans
    (hφ (Finsupp.linearCombination (ZMod 2) g) fun as x => (congrFun (h as) x).symm).symm
  exact funext fun y => by simpa using LinearMap.congr_fun e (Finsupp.single y 1)

end IsUniversal

/-- The bar resolution exists. -/
theorem exists_isBarResolution (M : AInfinityModule D) :
    ∃ (N : AInfinityModule D) (T : List A → M.Gen → N.Gen →₀ ZMod 2), IsBarResolution M N T := by
  obtain ⟨H, q, T, hnil, hT, hu : IsUniversal D M.idem T⟩ := exists_words D M.idem
  have hw := isWordMap_of_isBalanced hT hnil
  choose ρ hρ using fun a => hu.exists_row (hw.mulLast a)
  replace hρ (as a b) : rowMul (T (as ++ [a])) (ρ b) = T (as ++ [a * b]) := by
    rw [hρ, List.modifyLast_concat]
  obtain ⟨m₁, hm⟩ := hu.exists_row (isWordMap_of_isBalanced (q := q)
    ((M.balanced.splitSum hT).add_family D (isBalanced_algebraTerms hT))
    (by simp [splitSum_nil, algebraTerms_nil, hnil]))
  have hadd (a b) : ρ (a + b) = ρ a + ρ b := hu.ext hw fun as c => by
    rw [rowMul_add, hρ, hρ, hρ, mul_add]
    exact hT.add as _ _ []
  have hone : ρ 1 = rowOne := hu.ext hw fun as c => by rw [hρ, mul_one, rowMul_rowOne]
  have hmul (a b) : ρ (a * b) = rowMul (ρ a) (ρ b) := hu.ext hw fun as c => by
    rw [← rowMul_assoc, hρ, hρ, hρ, mul_assoc]
  have hι (i) : ρ (D.ι i) = rowIdem q i := hu.ext hw fun as c => by rw [hρ, hT.tail_eq]
  have hsq : rowMul m₁ m₁ = 0 := hu.ext hw fun as c => by
    have e : (fun l => rowMul (T l) m₁) = splitSum M.op T + algebraTerms D T := funext hm
    have r : splitSum M.op M.op = algebraTerms D M.op := funext fun l => by
      rw [← sub_eq_zero, ZModModule.sub_eq_add]
      exact M.relation l
    rw [← rowMul_assoc, hm, rowMul_zero, Pi.add_apply, add_rowMul, ← splitSum_mul_right,
      ← algebraTerms_mul_right, e, splitSum_add_right, algebraTerms_add, algebraTerms_splitSum,
      algebraTerms_algebraTerms hT.add, ← splitSum_assoc, r, add_zero]
    exact ZModModule.add_self _
  have hleib (a) : ρ (D.d a) = rowMul m₁ (ρ a) + rowMul (ρ a) m₁ := hu.ext hw fun as c => by
    have e (b) : splitSum M.op T (as ++ [b]) = splitSum M.op (fun l => T (l ++ [b])) as :=
      splitSum_concat _ hnil as b
    have e' : splitSum M.op (fun l => T (l ++ [c * a])) as =
        rowMul (splitSum M.op (fun l => T (l ++ [c])) as) (ρ a) := by
      simp only [← splitSum_mul_right, hρ]
    have hs (b b') : T (as ++ [b + b']) = T (as ++ [b]) + T (as ++ [b']) := hT.add as b b' []
    rw [rowMul_add, ← rowMul_assoc, ← rowMul_assoc, hρ, hρ, hm, hm, Pi.add_apply, Pi.add_apply,
      add_rowMul, e, e, e', add_add_add_self]
    rcases List.eq_nil_or_concat as with rfl | ⟨as, b, rfl⟩
    · have h := hρ [] (D.d c) a
      simp only [List.nil_append] at h hs ⊢
      rw [algebraTerms_singleton, algebraTerms_singleton, h, D.d_mul, hs, ← add_assoc,
        ZModModule.add_self, zero_add]
    · simp only [List.concat_eq_append, List.append_assoc, List.cons_append, List.nil_append]
      have h := hρ (as ++ [b]) (D.d c) a
      have h' := hρ as (b * c) a
      have hs := hT.add (as ++ [b]) (D.d c * a) (c * D.d a) []
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h hs
      have e : rowMul (algebraTerms D (fun l => T (l ++ [c])) (as ++ [b])) (ρ a) =
          algebraTerms D (fun l => T (l ++ [c * a])) (as ++ [b]) := by
        simp only [← algebraTerms_mul_right, hρ]
      rw [algebraTerms_append, algebraTerms_append, algebraTerms_singleton, algebraTerms_singleton,
        add_rowMul, add_rowMul, e, h, h', D.d_mul, hs, mul_assoc, ← sub_eq_zero,
        ZModModule.sub_eq_add]
      abel_nf
      simp [two_zsmul, ZModModule.add_self]
  exact ⟨ofDGModule q m₁ ρ hadd hone hmul hι hsq hleib, T, hnil, hT, hu,
    fun as => congrFun (hm as), fun as a b => congrFun (hρ as a b), fun as h => by
      rcases as with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> first | rfl | simp at h⟩

namespace IsBarResolution

variable {M N : AInfinityModule D} {T : List A → M.Gen → N.Gen →₀ ZMod 2}

/-- The differential on words. -/
theorem differential (h : IsBarResolution M N T) (as : List A) :
    rowMul (T as) (N.op []) = splitSum M.op T as + algebraTerms D T as :=
  funext (h.differential_apply as)

/-- The action on words. -/
theorem action (h : IsBarResolution M N T) (as : List A) (a b : A) :
    rowMul (T (as ++ [a])) (N.op [b]) = T (as ++ [a * b]) :=
  funext (h.action_apply as a b)

/-- The words are a map on words. -/
theorem isWordMap (h : IsBarResolution M N T) : IsWordMap D M.idem T :=
  isWordMap_of_isBalanced h.balanced h.nil

/-- The words are universal. -/
theorem isUniversal (h : IsBarResolution M N T) : IsUniversal D M.idem T :=
  h.lift

/-- The bar resolution of a module with generators has infinitely many. -/
theorem infinite (h : IsBarResolution M N T) [hM : Nonempty M.Gen] : Infinite N.Gen := by
  obtain ⟨x⟩ := hM
  have hF (n : ℕ) : IsWordMap D M.idem
      fun (as : List A) x => if as.length = n + 1 then M.op [as.prod] x else 0 :=
    { nil := by ext; simp
      add := fun pre a b post => by
        have e := M.balanced.add [] (pre.prod * (a * post.prod)) (pre.prod * (b * post.prod)) []
        ext x : 1
        simp only [List.length_append, List.length_cons, List.prod_append, List.prod_cons,
          Pi.add_apply]
        split_ifs
        · rw [add_mul, mul_add]
          exact congrFun e x
        · simp
      middle := fun pre a i b post => by simp [mul_assoc]
      head := fun i a post x => by
        ext y
        have e := M.balanced.head i (a * post.prod) [] x y
        simp only [List.length_cons, List.prod_cons, mul_assoc]
        split_ifs with h₁ h₂ h₂ <;> simp_all }
  have hn (n m : ℕ) (e : T (List.replicate (n + 1) 1) x = T (List.replicate (m + 1) 1) x) :
      n = m := by
    obtain ⟨φ, hφ, -⟩ := h.lift _ _ (hF n)
    have e := congrArg φ e
    rw [hφ, hφ] at e
    by_contra hnm
    simp [M.op_one, Ne.symm hnm] at e
  by_contra hN
  have := not_infinite_iff_finite.1 hN
  have := Finite.of_equiv _ (Finsupp.equivFunOnFinite (α := N.Gen) (M := ZMod 2)).symm
  exact not_injective_infinite_finite _ hn

end IsBarResolution

end BorderedFloer.AInfinityModuleTest
