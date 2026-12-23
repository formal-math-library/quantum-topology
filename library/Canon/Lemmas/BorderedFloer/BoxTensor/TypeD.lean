/-
The box tensor product as a functor of the type D structure.
-/
import Canon.Lemmas.BorderedFloer.BoxTensor.TypeA
import Mathlib.Data.Matrix.Block

/-!
# The box tensor product in the type D factor

The mapping cone of a morphism of type D structures is a type D structure.  That the box tensor
product of a bounded module with such cones squares to zero says that morphisms induce chain maps;
applied to the cone between two cones it says that morphisms inverse up to homotopy induce chain
maps inverse up to homotopy.

## Main results

* `BorderedFloer.TypeDStructure.cone`: the mapping cone.
* `BorderedFloer.isChainHomotopyEquivalent_boxDifferential_right`: invariance in the structure.
* `BorderedFloer.isChainHomotopyEquivalent_boxDifferential_bounded`: replacing both factors by
  bounded ones.
-/

open Finset FurtherNotions

namespace BorderedFloer

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I}

namespace TypeDStructure

/-- The mapping cone of a morphism. -/
abbrev cone (N N' : TypeDStructure D) (f : Matrix N.Gen N'.Gen A) (hf : IsMorphism N N' f) :
    TypeDStructure D where
  Gen := N.Gen ⊕ N'.Gen
  idem := Sum.elim N.idem N'.idem
  δ := Matrix.fromBlocks N.δ f 0 N'.δ
  idem_mul_δ_mul_idem := by
    rintro (x | x) (y | y)
    · exact N.idem_mul_δ_mul_idem x y
    · exact hf.1 x y
    · simp
    · exact N'.idem_mul_δ_mul_idem x y
  relation := by
    have h := hf.2
    rw [boundary] at h
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_map, Matrix.fromBlocks_add,
      Matrix.map_zero _ (map_zero D.d)]
    simp [N.relation, N'.relation, h]

/-- The identity is a morphism. -/
theorem isMorphism_identity (N : TypeDStructure D) : IsMorphism N N N.identity := by
  refine ⟨fun x y => ?_, ?_⟩
  · by_cases h : x = y <;> simp [identity, h, D.ι_mul_ι]
  · have hl : N.δ * N.identity = N.δ := by
      ext x y
      rw [identity, Matrix.mul_diagonal, ← N.idem_mul_δ_mul_idem x y, mul_assoc, D.ι_mul_ι,
        if_pos rfl]
    have hr : N.identity * N.δ = N.δ := by
      ext x y
      rw [identity, Matrix.diagonal_mul, ← N.idem_mul_δ_mul_idem x y, ← mul_assoc, ← mul_assoc,
        D.ι_mul_ι, if_pos rfl]
    have hd : N.identity.map D.d = 0 := by
      ext x y
      by_cases h : x = y <;> simp [identity, h, D.d_ι]
    rw [boundary, hl, hr, hd, add_zero]
    ext x y
    rw [Matrix.add_apply, Matrix.zero_apply, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl,
      zero_smul]

/-- A homotopy from a composite to the identity gives a morphism of cones. -/
theorem isMorphism_homotopyCone {N N' : TypeDStructure D} {f : Matrix N.Gen N'.Gen A}
    {g : Matrix N'.Gen N.Gen A} (hf : IsMorphism N N' f) (hg : IsMorphism N' N g)
    {h : Matrix N.Gen N.Gen A} (hh : IsCompatible N N h)
    (heq : f * g - N.identity = boundary N N h) :
    IsMorphism (cone N N' f hf) (cone N N N.identity (isMorphism_identity N))
      (Matrix.fromBlocks N.identity h 0 g) := by
  refine ⟨?_, ?_⟩
  · rintro (x | x) (y | y)
    · exact (isMorphism_identity N).1 x y
    · exact hh x y
    · simp
    · exact hg.1 x y
  have h2 : ∀ X : Matrix N.Gen N.Gen A, X + X = 0 := fun X => by
    ext x y
    rw [Matrix.add_apply, Matrix.zero_apply, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl,
      zero_smul]
  have hsq : N.identity * N.identity = N.identity := by
    rw [identity, Matrix.diagonal_mul_diagonal]
    exact congr_arg _ (funext fun x => by rw [D.ι_mul_ι, if_pos rfl])
  have hid := (isMorphism_identity N).2
  have hgb := hg.2
  unfold boundary at hid hgb heq ⊢
  change Matrix.fromBlocks N.δ f 0 N'.δ * Matrix.fromBlocks N.identity h 0 g +
    Matrix.fromBlocks N.identity h 0 g * Matrix.fromBlocks N.δ N.identity 0 N.δ +
    (Matrix.fromBlocks N.identity h 0 g).map D.d = 0
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_map,
    Matrix.fromBlocks_add, Matrix.fromBlocks_add, Matrix.map_zero _ (map_zero D.d)]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hid, hgb, hsq]
  have e : N.δ * h + f * g + (N.identity + h * N.δ) + h.map D.d = 0 := by
    rw [sub_eq_iff_eq_add.1 heq, show N.δ * h +
        (N.δ * h + h * N.δ + h.map D.d + N.identity) + (N.identity + h * N.δ) + h.map D.d =
      N.δ * h + N.δ * h + (h * N.δ + h * N.δ) + (h.map D.d + h.map D.d) +
        (N.identity + N.identity) by abel]
    simp only [h2]
  rw [e, Matrix.fromBlocks_zero]

end TypeDStructure

open TypeDStructure

omit [Algebra (ZMod 2) A] in
/-- A sub-collection of indices that paths leave only for good has the path sums of its own
matrix. -/
theorem pathSum_submatrix {H H' R : Type*} [Fintype H] [DecidableEq H] [Fintype H']
    [DecidableEq H'] [AddCommGroup R] (δ : Matrix H H A) {e : H' → H} (he : Function.Injective e)
    (U : Set H) (hU : ∀ z z', z ∈ U → δ z z' ≠ 0 → z' ∈ U) (hdisj : ∀ a, e a ∉ U)
    (hout : ∀ a z, δ (e a) z ≠ 0 → z ∈ Set.range e ∪ U) (k : ℕ) {f : List A → R}
    (hf : IsEntryAdditive f) (a b : H') :
    pathSum δ k f (e a) (e b) = pathSum (δ.submatrix e e) k f a b := by
  have hsink : ∀ k {f : List A → R}, IsEntryAdditive f → ∀ z ∈ U,
      pathSum δ k f z (e b) = 0 := by
    intro k
    induction k with
    | zero =>
      intro f _ z hz
      rw [pathSum_zero, if_neg]
      rintro rfl
      exact hdisj b hz
    | succ k ih =>
      intro f hf z hz
      rw [pathSum_succ]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases h : δ z w = 0
      · rw [h]
        exact congrFun (congrFun (pathSum_eq_zero δ k fun l _ => hf.map_zero [] l) w) (e b)
      · exact ih (hf.cons _) w (hU z w hz h)
  induction k generalizing f a with
  | zero => simp [pathSum_zero, he.eq_iff]
  | succ k ih =>
    rw [pathSum_succ, pathSum_succ]
    refine (Fintype.sum_of_injective e he _ _ (fun w hw => ?_) fun c => ?_).symm
    · by_cases h : δ (e a) w = 0
      · rw [h]
        exact congrFun (congrFun (pathSum_eq_zero δ k fun l _ => hf.map_zero [] l) w) (e b)
      · exact hsink k (hf.cons _) w ((hout a w h).resolve_left hw)
    · exact (ih (hf := hf.cons _) c).symm

/-- Inputs from the ground ring annihilate all higher operations. -/
theorem op_eq_zero_of_idem_mem (M : AInfinityModule D) {as : List A} (hlen : 2 ≤ as.length) {i : I}
    (hi : D.ι i ∈ as) : M.op as = 0 := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hi
  rcases List.eq_nil_or_concat' pre with rfl | ⟨pre, a, rfl⟩
  · obtain ⟨b, post, rfl⟩ : ∃ b t, post = b :: t := by
      cases post with
      | nil => simp at hlen
      | cons b t => exact ⟨b, t, rfl⟩
    ext x y
    have h := M.balanced.head i 1 (b :: post) x y
    rw [mul_one] at h
    rw [List.nil_append, h, M.op_one_mem (1 :: b :: post) (by simp) (by simp)]
    simp
  · have h := M.balanced.middle pre a i 1 post
    rw [mul_one] at h
    rw [List.append_assoc, List.singleton_append, ← h,
      M.op_one_mem _ (by simp only [List.length_append, List.length_cons]; omega) (by simp)]

/-- The totals of the box sums between two sets of generators inside a larger structure,
restricted to matched pairs. -/
noncomputable def boxBetween (M : AInfinityModule D) (K : TypeDStructure D) {H H' : Type}
    [Finite H'] (e : H → K.Gen) (e' : H' → K.Gen) :
    {a : M.Gen × H // M.idem a.1 = K.idem (e a.2)} →
      {a : M.Gen × H' // M.idem a.1 = K.idem (e' a.2)} →₀ ZMod 2 :=
  matchedBlock M.idem M.idem (K.idem ∘ e) (K.idem ∘ e')
    (Matrix.of fun y y' => pathTotal K.δ M.op (e y) (e' y'))

/-- The product of two blocks inside a larger structure. -/
theorem boxBetween_mul (M : AInfinityModule D) (K : TypeDStructure D) {H H' H'' : Type}
    [Fintype H'] [Finite H''] (e : H → K.Gen) (e' : H' → K.Gen) (e'' : H'' → K.Gen)
    (a : {a : M.Gen × H // M.idem a.1 = K.idem (e a.2)})
    (b : {a : M.Gen × H'' // M.idem a.1 = K.idem (e'' a.2)}) :
    rowMul (boxBetween M K e e') (boxBetween M K e' e'') a b =
      (∑ z, rowMul (pathTotal K.δ M.op (e a.1.2) (e' z)) (pathTotal K.δ M.op (e' z) (e'' b.1.2)))
        a.1.1 b.1.1 := by
  have hS : IsMatched M.idem M.idem (K.idem ∘ e) (K.idem ∘ e')
      (Matrix.of fun y y' => pathTotal K.δ M.op (e y) (e' y')) := fun x y x' y' h =>
    isMatched_pathTotal K.idem_mul_δ_mul_idem M.balanced x (e y) x' (e' y') h
  exact DFunLike.congr_fun (congrFun (matchedBlock_blockProduct (u := M.idem)
    (r'' := K.idem ∘ e'') hS
    (Matrix.of fun y y' => pathTotal K.δ M.op (e' y) (e'' y'))).symm a) b

/-- Between matched pairs the sum over all middle generators of the products of the box sums
vanishes. -/
theorem boxBetween_sq {M : AInfinityModule D} (hM : M.IsBounded) (K : TypeDStructure D)
    {x x' : M.Gen} {y y' : K.Gen} (h : M.idem x = K.idem y) (h' : M.idem x' = K.idem y') :
    (∑ z, rowMul (pathTotal K.δ M.op y z) (pathTotal K.δ M.op z y')) x x' = 0 := by
  have e := DFunLike.congr_fun (congrFun (boxMatrix_mul_self (N := K) (.inl hM)) ⟨⟨x, y⟩, h⟩)
    ⟨⟨x', y'⟩, h'⟩
  exact (boxBetween_mul M K id id id ⟨⟨x, y⟩, h⟩ ⟨⟨x', y'⟩, h'⟩).symm.trans e

/-- Inside a larger structure, a sub-collection that paths leave only for good has the box
sums of its own. -/
theorem pathTotal_submatrix (M : AInfinityModule D) {K L : TypeDStructure D} {e : L.Gen → K.Gen}
    (he : Function.Injective e) (U : Set K.Gen) (hU : ∀ z z', z ∈ U → K.δ z z' ≠ 0 → z' ∈ U)
    (hdisj : ∀ a, e a ∉ U) (hout : ∀ a z, K.δ (e a) z ≠ 0 → z ∈ Set.range e ∪ U)
    (hsub : K.δ.submatrix e e = L.δ) (a b : L.Gen) :
    pathTotal K.δ M.op (e a) (e b) = pathTotal L.δ M.op a b :=
  finsum_congr fun k => by
    rw [pathSum_submatrix K.δ he U hU hdisj hout k M.balanced.add a b, hsub]

section Cone

variable (M : AInfinityModule D) {N N' : TypeDStructure D} {f : Matrix N.Gen N'.Gen A}
  (hf : IsMorphism N N' f)

/-- In a cone the source keeps its box sums. -/
theorem pathTotal_cone_inl (a b : N.Gen) :
    pathTotal (cone N N' f hf).δ M.op (Sum.inl a) (Sum.inl b) = pathTotal N.δ M.op a b := by
  refine pathTotal_submatrix M (K := cone N N' f hf) (L := N) (e := Sum.inl) Sum.inl_injective
    (Set.range Sum.inr) ?_ (fun a => by simp) ?_ rfl a b
  · rintro z (z' | z') ⟨c, rfl⟩ h
    · exact absurd rfl h
    · exact ⟨z', rfl⟩
  · rintro a (z | z) -
    · exact .inl ⟨z, rfl⟩
    · exact .inr ⟨z, rfl⟩

/-- In a cone the target keeps its box sums. -/
theorem pathTotal_cone_inr (a b : N'.Gen) :
    pathTotal (cone N N' f hf).δ M.op (Sum.inr a) (Sum.inr b) = pathTotal N'.δ M.op a b := by
  refine pathTotal_submatrix M (K := cone N N' f hf) (L := N') (e := Sum.inr) Sum.inr_injective
    ∅ (fun _ _ h => h.elim) (fun a => by simp) ?_ rfl a b
  rintro a (z | z) h
  · exact absurd rfl h
  · exact .inl ⟨z, rfl⟩

/-- The map induced by a morphism. -/
noncomputable def boxMapRight :
    {a : M.Gen × N.Gen // M.idem a.1 = N.idem a.2} →
      {a : M.Gen × N'.Gen // M.idem a.1 = N'.idem a.2} →₀ ZMod 2 :=
  matchedBlock M.idem M.idem N.idem N'.idem
    (Matrix.of fun y y' => pathTotal (cone N N' f hf).δ M.op (Sum.inl y) (Sum.inr y'))

end Cone

/-- The identity induces the identity. -/
theorem boxMapRight_identity (M : AInfinityModule D) (N : TypeDStructure D) :
    boxMapRight M (isMorphism_identity N) = rowOne := by
  classical
  have hlong : ∀ k {f : List A → M.Gen → M.Gen →₀ ZMod 2}, IsEntryAdditive f →
      (∀ l : List A, l.length = k → (∃ i, D.ι i ∈ l) → f l = 0) → ∀ y y' : N.Gen,
      pathSum (cone N N N.identity (isMorphism_identity N)).δ k f (Sum.inl y) (Sum.inr y') = 0 := by
    intro k
    induction k with
    | zero => exact fun _ _ y y' => by simp [pathSum_zero]
    | succ k ih =>
      intro f hadd hf y y'
      rw [pathSum_succ]
      refine Finset.sum_eq_zero fun z _ => ?_
      rcases z with z | z
      · refine ih (hadd.cons _) (fun l hl ⟨i, hi⟩ => ?_) z y'
        exact hf _ (by simp [hl]) ⟨i, List.mem_cons_of_mem _ hi⟩
      · rw [pathSum_eq_zero _ k]
        · rfl
        intro l hl
        change f (N.identity y z :: l) = 0
        by_cases h : y = z
        · subst h
          exact hf _ (by simp [hl]) ⟨N.idem y, by simp [identity]⟩
        · rw [identity, Matrix.diagonal_apply_ne _ h]
          exact hadd.map_zero [] l
  ext ⟨⟨x, y⟩, hxy⟩ ⟨⟨x', y'⟩, hxy'⟩
  have hvan : ∀ k, 2 ≤ k → pathSum (cone N N N.identity (isMorphism_identity N)).δ k M.op
      (Sum.inl y) (Sum.inr y') = 0 := fun k hk =>
    hlong k M.balanced.add (fun l hl ⟨i, hi⟩ => op_eq_zero_of_idem_mem M (hl ▸ hk) hi) y y'
  have hone : pathTotal (cone N N N.identity (isMorphism_identity N)).δ M.op (Sum.inl y)
      (Sum.inr y') = pathSum (cone N N N.identity (isMorphism_identity N)).δ 1 M.op (Sum.inl y)
        (Sum.inr y') := by
    refine finsum_eq_single _ 1 fun k hk => ?_
    rcases k with _ | _ | k
    · simp [pathSum_zero]
    · exact absurd rfl hk
    · exact hvan (k + 2) (by omega)
  rw [boxMapRight, matchedBlock, Finsupp.ofSupportFinite_coe, Matrix.of_apply, hone, pathSum_succ,
    Finset.sum_eq_single (Sum.inr y'), rowOne_apply]
  · rw [pathSum_zero, if_pos rfl]
    change M.op [N.identity y y'] x x' = _
    by_cases hy : y = y'
    · subst hy
      rw [identity, Matrix.diagonal_apply_eq, ← one_mul (D.ι (N.idem y))]
      refine ((M.balanced.tail [] 1 (N.idem y) x x').trans ?_)
      rw [List.nil_append, M.op_one]
      by_cases hx : x = x'
      · subst hx
        simp [hxy]
      · simp [hx]
    · rw [identity, Matrix.diagonal_apply_ne _ hy]
      have h := IsEntryAdditive.map_zero M.balanced.add [] []
      rw [List.nil_append] at h
      simp [h, hy]
  · intro z _ hz
    rw [pathSum_zero, if_neg hz]
  · simp

/-- A morphism induces a chain map when the module is bounded. -/
theorem boxMapRight_isMorphism {M : AInfinityModule D} (hM : M.IsBounded) {N N' : TypeDStructure D}
    {f : Matrix N.Gen N'.Gen A} (hf : IsMorphism N N' f) :
    rowMul (boxMatrix M N) (boxMapRight M hf) = rowMul (boxMapRight M hf) (boxMatrix M N') := by
  set C := cone N N' f hf
  have hll : boxMatrix M N = boxBetween M C Sum.inl Sum.inl := by
    ext a b
    exact (DFunLike.congr_fun (congrFun (pathTotal_cone_inl M hf a.1.2 b.1.2) a.1.1) b.1.1).symm
  have hrr : boxMatrix M N' = boxBetween M C Sum.inr Sum.inr := by
    ext a b
    exact (DFunLike.congr_fun (congrFun (pathTotal_cone_inr M hf a.1.2 b.1.2) a.1.1) b.1.1).symm
  refine eq_of_add_eq_zero_two ?_
  rw [hll, hrr]
  ext a b
  have hsq := boxBetween_sq hM C (x := a.1.1) (x' := b.1.1) (y := Sum.inl a.1.2)
    (y' := Sum.inr b.1.2) a.2 b.2
  change (∑ z : N.Gen ⊕ N'.Gen, rowMul (pathTotal C.δ M.op (Sum.inl a.1.2) z)
    (pathTotal C.δ M.op z (Sum.inr b.1.2))) a.1.1 b.1.1 = 0 at hsq
  simp only [Fintype.sum_sum_type, Pi.add_apply, Finsupp.add_apply] at hsq
  exact (congrArg₂ (· + ·) (boxBetween_mul M C Sum.inl Sum.inl Sum.inr a b)
    (boxBetween_mul M C Sum.inl Sum.inr Sum.inr a b)).trans hsq

/-- Morphisms with composite homotopic to the identity induce maps with product homotopic to one
when the module is bounded. -/
theorem boxMapRight_homotopic {M : AInfinityModule D} (hM : M.IsBounded) {N N' : TypeDStructure D}
    {f : Matrix N.Gen N'.Gen A} (hf : IsMorphism N N' f) {g : Matrix N'.Gen N.Gen A}
    (hg : IsMorphism N' N g) (hhom : IsHomotopic N N (f * g) N.identity) :
    ∃ K, rowMul (boxMapRight M hf) (boxMapRight M hg) =
      rowOne + (rowMul K (boxMatrix M N) + rowMul (boxMatrix M N) K) := by
  obtain ⟨h, hh, heq⟩ := hhom
  have hu := isMorphism_homotopyCone hf hg hh heq
  set C := cone N N' f hf
  set E := cone N N N.identity (isMorphism_identity N)
  set O := cone C E (Matrix.fromBlocks N.identity h 0 g) hu
  have h₁₁ : boxMatrix M N = boxBetween M O (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) := by
    ext a b
    exact (DFunLike.congr_fun (congrFun ((pathTotal_cone_inl M hu (Sum.inl a.1.2) (Sum.inl b.1.2)).trans
      (pathTotal_cone_inl M hf a.1.2 b.1.2)) a.1.1) b.1.1).symm
  have h₄₄ : boxMatrix M N = boxBetween M O (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) := by
    ext a b
    exact (DFunLike.congr_fun (congrFun ((pathTotal_cone_inr M hu (Sum.inr a.1.2) (Sum.inr b.1.2)).trans
      (pathTotal_cone_inr M (isMorphism_identity N) a.1.2 b.1.2)) a.1.1) b.1.1).symm
  have h₁₂ : boxMapRight M hf = boxBetween M O (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) := by
    ext a b
    exact (DFunLike.congr_fun (congrFun (pathTotal_cone_inl M hu (Sum.inl a.1.2) (Sum.inr b.1.2))
      a.1.1) b.1.1).symm
  have h₃₄ : boxMapRight M (isMorphism_identity N) =
      boxBetween M O (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) := by
    ext a b
    exact (DFunLike.congr_fun (congrFun (pathTotal_cone_inr M hu (Sum.inl a.1.2) (Sum.inr b.1.2))
      a.1.1) b.1.1).symm
  have h₁₃ : boxMapRight M (isMorphism_identity N) =
      boxBetween M O (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl) := by
    ext a b
    refine (DFunLike.congr_fun (congrFun (pathTotal_submatrix M (K := O) (L := E)
      (e := Sum.map Sum.inl Sum.inl)
      (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
      (Set.range (Sum.map Sum.inr Sum.inr)) ?_ ?_ ?_ ?_ (Sum.inl a.1.2) (Sum.inr b.1.2))
      a.1.1) b.1.1).symm
    · rintro z ((z' | z') | (z' | z')) ⟨c | c, rfl⟩ hne <;>
        first
          | exact absurd rfl hne
          | exact ⟨Sum.inl z', rfl⟩
          | exact ⟨Sum.inr z', rfl⟩
    · rintro (a | a) ⟨c | c, hc⟩ <;> cases hc
    · rintro a ((z | z) | (z | z)) -
      · exact .inl ⟨Sum.inl z, rfl⟩
      · exact .inr ⟨Sum.inl z, rfl⟩
      · exact .inl ⟨Sum.inr z, rfl⟩
      · exact .inr ⟨Sum.inr z, rfl⟩
    · ext (a | a) (b | b) <;> rfl
  have h₂₄ : boxMapRight M hg = boxBetween M O (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr) := by
    ext a b
    refine (DFunLike.congr_fun (congrFun (pathTotal_submatrix M (K := O) (L := cone N' N g hg)
      (e := Sum.map Sum.inr Sum.inr)
      (Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩) ∅
      (fun _ _ h => h.elim) (fun a => by simp) ?_ ?_ (Sum.inl a.1.2) (Sum.inr b.1.2))
      a.1.1) b.1.1).symm
    · rintro (a | a) ((z | z) | (z | z)) hne <;>
        first
          | exact absurd rfl hne
          | exact .inl ⟨Sum.inl z, rfl⟩
          | exact .inl ⟨Sum.inr z, rfl⟩
    · ext (a | a) (b | b) <;> rfl
  refine ⟨boxBetween M O (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr), ?_⟩
  have hone : rowOne =
      rowMul (boxMapRight M (isMorphism_identity N)) (boxMapRight M (isMorphism_identity N)) := by
    rw [boxMapRight_identity, rowOne_rowMul]
  refine eq_of_add_eq_zero_two ?_
  rw [hone]
  nth_rewrite 1 [h₁₃]
  rw [h₃₄, h₁₂, h₂₄]
  nth_rewrite 1 [h₄₄]
  rw [h₁₁]
  ext a b
  have hsq := boxBetween_sq hM O (x := a.1.1) (x' := b.1.1) (y := Sum.inl (Sum.inl a.1.2))
    (y' := Sum.inr (Sum.inr b.1.2)) a.2 b.2
  change (∑ z : (N.Gen ⊕ N'.Gen) ⊕ (N.Gen ⊕ N.Gen),
    rowMul (pathTotal O.δ M.op (Sum.inl (Sum.inl a.1.2)) z)
      (pathTotal O.δ M.op z (Sum.inr (Sum.inr b.1.2)))) a.1.1 b.1.1 = 0 at hsq
  simp only [Fintype.sum_sum_type, Pi.add_apply, Finsupp.add_apply] at hsq
  refine (congrArg₂ (· + ·)
    (boxBetween_mul M O (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr) a b)
    (congrArg₂ (· + ·)
      (boxBetween_mul M O (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) a b)
      (congrArg₂ (· + ·)
        (boxBetween_mul M O (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) a b)
        (boxBetween_mul M O (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr) a b)))
    ).trans (Eq.trans ?_ hsq)
  simp only [Function.comp_apply]
  abel

/-- **Invariance in the type D structure.** With a bounded module homotopy equivalent structures
have homotopy equivalent box tensor products. -/
theorem isChainHomotopyEquivalent_boxDifferential_right {M : AInfinityModule D} (hM : M.IsBounded)
    {N N' : TypeDStructure D} (h : N.IsHomotopyEquivalent N') :
    IsChainHomotopyEquivalent (boxDifferential M N) (boxDifferential M N') := by
  obtain ⟨f, g, hf, hg, hfg, hgf⟩ := h
  obtain ⟨K, hK⟩ := boxMapRight_homotopic hM hf hg hfg
  obtain ⟨K', hK'⟩ := boxMapRight_homotopic hM hg hf hgf
  rw [boxDifferential_eq_linearCombination (isPathFinite_op (.inl hM)).1,
    boxDifferential_eq_linearCombination (isPathFinite_op (.inl hM)).1]
  exact isChainHomotopyEquivalent_linearCombination (boxMapRight_isMorphism hM hf)
    (boxMapRight_isMorphism hM hg) hK hK'

/-- **Replacing both factors.** If one factor is bounded, the box tensor product is homotopy
equivalent to that of homotopy equivalent bounded factors. -/
theorem isChainHomotopyEquivalent_boxDifferential_bounded {M M₀ : AInfinityModule D}
    {N N₀ : TypeDStructure D} (hb : M.IsBounded ∨ N.IsBounded) (hM : M.IsHomotopyEquivalent M₀)
    (hN : N.IsHomotopyEquivalent N₀) (hM₀ : M₀.IsBounded) (hN₀ : N₀.IsBounded) :
    IsChainHomotopyEquivalent (boxDifferential M N) (boxDifferential M₀ N₀) := by
  rcases hb with h | h
  · exact (isChainHomotopyEquivalent_boxDifferential_right h hN).trans
      (isChainHomotopyEquivalent_boxDifferential_left hN₀ hM)
  · exact (isChainHomotopyEquivalent_boxDifferential_left h hM).trans
      (isChainHomotopyEquivalent_boxDifferential_right hM₀ hN)

end BorderedFloer
