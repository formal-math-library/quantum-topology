/-
The tensor products of a module with positive tensor powers of the algebra.
-/
import Canon.BorderedFloer.AInfinityModule.Witnesses.Boundary
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.ModifyLast
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Words

The words `x ⊗ a₁ ⊗ ⋯ ⊗ aₙ` with `n ≥ 1`, tensored over the ground ring, span a vector space with a
basis adapted to the idempotents on the right.

## Main results

* `BorderedFloer.AInfinityModuleTest.exists_adaptedBasis`: a basis adapted to idempotents.
* `BorderedFloer.AInfinityModuleTest.exists_words`: the words and their universal property.
-/

open Module FurtherNotions

namespace BorderedFloer.AInfinityModuleTest

/-- A vector space with orthogonal idempotents that add up to one has a basis whose elements lie in
their images. -/
theorem exists_adaptedBasis {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V]
    [Module (ZMod 2) V] (e : I → V →ₗ[ZMod 2] V)
    (he : ∀ i j v, e i (e j v) = if i = j then e j v else 0) (hsum : ∀ v, ∑ i, e i v = v) :
    ∃ (G : Type) (p : G → I) (b : V ≃ₗ[ZMod 2] G →₀ ZMod 2),
      ∀ i v g, b (e i v) g = if p g = i then b v g else 0 := by
  let L : V ≃ₗ[ZMod 2] ∀ i, LinearMap.range (e i) :=
    { LinearMap.pi fun i => (e i).rangeRestrict with
      invFun w := ∑ i, (w i : V)
      left_inv := hsum
      right_inv w := by
        funext i
        apply Subtype.ext
        change e i (∑ j, (w j : V)) = w i
        rw [map_sum, Finset.sum_eq_single i]
        · obtain ⟨v, hv⟩ := (w i).2
          rw [← hv, he, if_pos rfl]
        · intro j _ hj
          obtain ⟨v, hv⟩ := (w j).2
          rw [← hv, he, if_neg hj.symm]
        · simp }
  let B := Pi.basis fun i => Basis.ofVectorSpace (ZMod 2) (LinearMap.range (e i))
  refine ⟨_, Sigma.fst, L.trans B.repr, fun i v g => ?_⟩
  have h (w) : (L.trans B.repr) w g =
      (Basis.ofVectorSpace (ZMod 2) (LinearMap.range (e g.1))).repr (L w g.1) g.2 := by
    simp [B]
  have hL : L (e i v) g.1 = if g.1 = i then L v g.1 else 0 := by
    apply Subtype.ext
    change e g.1 (e i v) = _
    rw [he]
    split_ifs with hg
    · subst hg; rfl
    · rfl
  rw [h, h, hL]
  split_ifs <;> simp

variable {A : Type} [Ring A] [Algebra (ZMod 2) A] {I : Type} [Fintype I] [DecidableEq I]

omit [Ring A] [Algebra (ZMod 2) A] in
/-- Changing the last of one entry. -/
theorem modifyLast_singleton (f : A → A) (a : A) : [a].modifyLast f = [f a] :=
  List.modifyLast_concat f a []

omit [Ring A] [Algebra (ZMod 2) A] in
/-- Changing the last entry after an initial part. -/
theorem modifyLast_append_cons (f : A → A) (pre : List A) (a : A) (post : List A) :
    (pre ++ a :: post).modifyLast f = pre ++ (a :: post).modifyLast f :=
  List.modifyLast_append_of_right_ne_nil f pre _ (List.cons_ne_nil a post)

omit [Ring A] [Algebra (ZMod 2) A] in
/-- Changing the last of two entries or more. -/
theorem modifyLast_cons_cons (f : A → A) (a b : A) (t : List A) :
    (a :: b :: t).modifyLast f = a :: (b :: t).modifyLast f :=
  modifyLast_append_cons f [a] b t

/-- A map on the words `x ⊗ a₁ ⊗ ⋯ ⊗ aₙ` with `n ≥ 1` and values in a vector space. -/
structure IsWordMap (D : GroundedDGA A I) {G X : Type} [AddCommGroup X] (p : G → I)
    (F : List A → G → X) : Prop where
  /-- There is at least one letter. -/
  nil : F [] = 0
  /-- Additivity in each letter. -/
  add : ∀ pre a b post, F (pre ++ (a + b) :: post) = F (pre ++ a :: post) + F (pre ++ b :: post)
  /-- An idempotent moves between neighbouring letters. -/
  middle : ∀ pre a i b post,
    F (pre ++ a * D.ι i :: b :: post) = F (pre ++ a :: D.ι i * b :: post)
  /-- An idempotent before the first letter acts on the generator. -/
  head : ∀ i a post x, F (D.ι i * a :: post) x = if p x = i then F (a :: post) x else 0

namespace IsWordMap

variable {D : GroundedDGA A I} {G X Y : Type} [AddCommGroup X] [AddCommGroup Y] {p : G → I}

/-- A linear map after a map on words. -/
theorem map {F : List A → G → X} (h : IsWordMap D p F) (φ : X →+ Y) :
    IsWordMap D p fun as x => φ (F as x) where
  nil := funext fun x => by simp [h.nil]
  add pre a b post := funext fun x => by simp [h.add]
  middle pre a i b post := funext fun x => by simp [h.middle]
  head i a post x := by rw [h.head]; split_ifs <;> simp

/-- Multiplying the last letter from the right. -/
theorem mulLast {F : List A → G → X} (h : IsWordMap D p F) (a : A) :
    IsWordMap D p fun as => F (as.modifyLast (· * a)) where
  nil := h.nil
  add pre b c post := by
    simp only [modifyLast_append_cons]
    cases post with
    | nil => simpa [modifyLast_singleton, add_mul] using h.add pre (b * a) (c * a) []
    | cons e post => simpa [modifyLast_cons_cons] using h.add pre b c _
  middle pre b i c post := by
    simp only [modifyLast_append_cons, modifyLast_cons_cons]
    cases post with
    | nil => simpa [modifyLast_singleton, mul_assoc] using h.middle pre b i (c * a) []
    | cons e post => simpa [modifyLast_cons_cons] using h.middle pre b i c _
  head i b post x := by
    cases post with
    | nil => simpa [modifyLast_singleton, mul_assoc] using h.head i (b * a) [] x
    | cons e post => simpa [modifyLast_cons_cons] using h.head i b _ x

end IsWordMap

/-- The combinations of words on which all functionals on words vanish. -/
noncomputable def wordRelations (D : GroundedDGA A I) {G : Type} (p : G → I) :
    Submodule (ZMod 2) (G × List A →₀ ZMod 2) :=
  ⨅ F : {F : List A → G → ZMod 2 // IsWordMap D p F},
    LinearMap.ker (Finsupp.linearCombination (ZMod 2) fun w => F.1 w.2 w.1)

variable (D : GroundedDGA A I) {G : Type} (p : G → I)

/-- A word modulo the relations. -/
noncomputable def wordClass (as : List A) (x : G) : (G × List A →₀ ZMod 2) ⧸ wordRelations D p :=
  Submodule.Quotient.mk (Finsupp.single (x, as) 1)

/-- The class of a combination of words vanishes if all functionals on words do. -/
theorem mk_eq_zero {w : G × List A →₀ ZMod 2}
    (h : ∀ F : List A → G → ZMod 2, IsWordMap D p F →
      Finsupp.linearCombination (ZMod 2) (fun w => F w.2 w.1) w = 0) :
    (Submodule.Quotient.mk w : (G × List A →₀ ZMod 2) ⧸ wordRelations D p) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, wordRelations, Submodule.mem_iInf]
  exact fun F => h F.1 F.2

/-- The classes are a map on words. -/
theorem isWordMap_wordClass : IsWordMap D p (wordClass D p) where
  nil := funext fun x => mk_eq_zero D p fun F hF => by simp [hF.nil]
  add pre a b post := funext fun x => by
    rw [Pi.add_apply, ← sub_eq_zero]
    exact mk_eq_zero D p fun F hF => by simp [hF.add]
  middle pre a i b post := funext fun x => by
    rw [← sub_eq_zero]
    exact mk_eq_zero D p fun F hF => by simp [hF.middle]
  head i a post x := by
    split_ifs with h
    · rw [← sub_eq_zero]
      exact mk_eq_zero D p fun F hF => by simp [hF.head, h]
    · exact mk_eq_zero D p fun F hF => by simp [hF.head, h]

/-- The universal property of the words. -/
theorem exists_lift {X : Type} [AddCommGroup X] [Module (ZMod 2) X] {F : List A → G → X}
    (hF : IsWordMap D p F) :
    ∃ φ : (G × List A →₀ ZMod 2) ⧸ wordRelations D p →ₗ[ZMod 2] X,
      ∀ as x, φ (wordClass D p as x) = F as x := by
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination (ZMod 2) fun w => F w.2 w.1) fun w hw => ?_,
    fun as x => ?_⟩
  · rw [LinearMap.mem_ker, ← Module.forall_dual_apply_eq_zero_iff (ZMod 2)]
    intro f
    rw [wordRelations, Submodule.mem_iInf] at hw
    have h := hw ⟨_, hF.map f.toAddMonoidHom⟩
    rw [LinearMap.mem_ker] at h
    rw [← h, Finsupp.apply_linearCombination]
    rfl
  · simp [wordClass]

/-- Linear maps that agree on the words agree. -/
theorem hom_ext {X : Type} [AddCommGroup X] [Module (ZMod 2) X]
    {φ ψ : (G × List A →₀ ZMod 2) ⧸ wordRelations D p →ₗ[ZMod 2] X}
    (h : ∀ as x, φ (wordClass D p as x) = ψ (wordClass D p as x)) : φ = ψ :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun w => LinearMap.ext_ring (h w.2 w.1))

/-- A map on words is additive in its last letter. -/
def IsWordMap.lastHom {D : GroundedDGA A I} {p : G → I} {X : Type} [AddCommGroup X]
    {F : List A → G → X} (h : IsWordMap D p F) (as : List A) (x : G) : A →+ X :=
  AddMonoidHom.mk' (fun a => F (as ++ [a]) x) fun a b => congrFun (h.add as a b []) x

/-- The words have a basis adapted to the idempotents on the right, and every map on words extends
linearly in one way. -/
theorem exists_words : ∃ (H : Type) (q : H → I) (T : List A → G → H →₀ ZMod 2), T [] = 0 ∧
    IsBalanced D p q T ∧ ∀ (X : Type) [AddCommGroup X] [Module (ZMod 2) X] (F : List A → G → X),
      IsWordMap D p F → ∃! φ : (H →₀ ZMod 2) →ₗ[ZMod 2] X, ∀ as x, φ (T as x) = F as x := by
  have hT := isWordMap_wordClass D p
  choose e he using fun i => exists_lift D p (hT.mulLast (D.ι i))
  have hee (i j v) : e i (e j v) = if i = j then e j v else 0 := by
    have h : e i ∘ₗ e j = if i = j then e j else 0 := hom_ext D p fun as x => by
      rcases List.eq_nil_or_concat as with rfl | ⟨as, a, rfl⟩
      · simp [hT.nil]
      · have h₁ := (hT.lastHom as x).map_zero
        change wordClass D p (as ++ [0]) x = 0 at h₁
        simp only [List.concat_eq_append, LinearMap.comp_apply, he, List.modifyLast_concat,
          mul_assoc, D.ι_mul_ι]
        by_cases h : i = j
        · simp [h, he, List.modifyLast_concat]
        · simp [h, Ne.symm h, h₁]
    have h := congrArg (fun f => f v) h
    split_ifs at h ⊢ <;> exact h
  have hsum (v) : ∑ i, e i v = v := by
    have h : ∑ i, e i = LinearMap.id := hom_ext D p fun as x => by
      rcases List.eq_nil_or_concat as with rfl | ⟨as, a, rfl⟩
      · simp [hT.nil]
      · have h := map_sum (hT.lastHom as x) (fun i => a * D.ι i) Finset.univ
        rw [← Finset.mul_sum, D.sum_ι, mul_one] at h
        simp only [List.concat_eq_append, LinearMap.sum_apply, he, List.modifyLast_concat]
        exact h.symm
    rw [← LinearMap.sum_apply, h, LinearMap.id_apply]
  obtain ⟨H, q, b, hb⟩ := exists_adaptedBasis e hee hsum
  refine ⟨H, q, fun as x => b (wordClass D p as x), funext fun x => by simp [hT.nil],
    ⟨fun pre a c post => funext fun x => by simp [hT.add], fun pre a i c post => ?_,
      fun i a post x y => ?_, fun pre a i x y => ?_, fun x y h => ?_⟩,
    fun X _ _ F hF => ?_⟩
  · simp only [hT.middle]
  · rw [hT.head]
    split_ifs <;> simp
  · rw [← hb, he, List.modifyLast_concat]
  · exact absurd (by simp [hT.nil]) h
  · obtain ⟨φ, hφ⟩ := exists_lift D p hF
    refine ⟨φ ∘ₗ b.symm.toLinearMap, fun as x => by simp [hφ], fun ψ hψ => ?_⟩
    rw [LinearEquiv.eq_comp_toLinearMap_symm]
    exact hom_ext D p fun as x => (hψ as x).trans (hφ as x).symm

end BorderedFloer.AInfinityModuleTest
