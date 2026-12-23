import Canon.Lemmas.Braid.ClosureDiagram.Parity
import Canon.Lemmas.CGP.KashaevMatrix
import Canon.Lemmas.CGP.ModifiedDim
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.QuantumGroup.UnrolledHopfLink
import Canon.QuantumGroup.UnrolledTwist
import Canon.RibbonDiagram.BraidClosure
import Canon.RibbonDiagram.Renormalized

/-!
# The renormalised invariant of a closed braid coloured by the module of Kashaev

Let `V_0` be the module of dimension `r` of the unrolled quantum group of `sl(2)` at
`q = exp (π i / r)` whose highest weight is `r - 1`.  This file computes the Reshetikhin–Turaev
functor on the closure of a braid word with all strands coloured `V_0`, cut open on its first
strand (`RibbonDiagramB.braidTangle`), and identifies the scalar with the state sum of the
coloured Jones polynomial for the colour `r` at the root of unity.

The computation is done for any weight module `V` with a basis of eigenvectors of the element
`K ^ (1 - r)`, through which strands are closed.  The diagram of a braid word acts on the tensor
products of the basis vectors by the matrix `YangBaxter.wordMatrix` of the matrices of the
braiding and of its inverse; closing a strand is a partial trace weighted by the eigenvalues.
For `V_0` the matrices of the braiding are those of the coloured Jones state sum at
`T = exp (-π i / (2 r))` up to a rescaling of the basis, which does not change the diagonal
entries of the matrix of a word, and `K ^ (1 - r)` is `(-1) ^ (r - 1)` times the operator `K⁻¹`
of that state sum.

## Main results

* `RibbonDiagramB.eval_closeLast`: closing the last strand of a diagram is the right partial
  trace.
* `QuantumGroup.UnrolledSl2.WeightModuleB.hasMatrix_braidWord`: the diagram of a braid word acts
  by the matrix of the word.
* `QuantumGroup.UnrolledSl2.WeightModuleB.eval_braidTangle_typicalModule`: the diagram of a braid
  word coloured by a module `V_α`, with all strands but the first closed, is a state sum.
* `QuantumGroup.UnrolledSl2.WeightModuleB.eval_braidTangle_typicalModule_zero`: for `V_0` the
  scalar is `(-1) ^ ((r - 1) m)` times the value of the coloured Jones polynomial.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isRenormalizedValueAt_braidClosure_typicalModule_zero`:
  the renormalised invariant of the closure of a braid word whose components have framing `0`;
  `…_of_even` is the same for any number with the parity of the number of strands.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- The evaluation of the diagram that closes the last strand is the right partial trace. -/
theorem eval_closeLast (θ : 𝟭 C ≅ 𝟭 C) (V : C) {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C (X.tensor (FreeMonoidalCategory.of (V, true)))
      (Y.tensor (FreeMonoidalCategory.of (V, true)))) :
    eval θ (closeLast V f) = ModifiedTrace.rightPartialTrace θ V (eval θ f) := by
  have h1 : eval θ ((RibbonDiagramB.id X).tensor (RibbonDiagramB.cup V)) = obj X ◁ η_ V Vᘁ :=
    MonoidalCategory.id_tensorHom _ _
  have h2 : eval θ (f.tensor (RibbonDiagramB.id (FreeMonoidalCategory.of (V, false)))) =
      eval θ f ▷ Vᘁ := MonoidalCategory.tensorHom_id _ _
  have h3 : eval θ ((RibbonDiagramB.id Y).tensor
      (((RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true))).tensor
          (RibbonDiagramB.id (FreeMonoidalCategory.of (V, false)))).comp
        ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
            (FreeMonoidalCategory.of (V, false))).comp (RibbonDiagramB.cap V)))) =
      obj Y ◁ (θ.hom.app V ▷ Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ) := by
    refine (MonoidalCategory.id_tensorHom _ _).trans ?_
    congr 1
    exact congrArg (· ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ) (MonoidalCategory.tensorHom_id _ _)
  change _ ≫ eval θ ((RibbonDiagramB.id X).tensor (RibbonDiagramB.cup V)) ≫ _ ≫
    eval θ (f.tensor (RibbonDiagramB.id (FreeMonoidalCategory.of (V, false)))) ≫ _ ≫
    eval θ ((RibbonDiagramB.id Y).tensor
      (((RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true))).tensor
          (RibbonDiagramB.id (FreeMonoidalCategory.of (V, false)))).comp
        ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
            (FreeMonoidalCategory.of (V, false))).comp (RibbonDiagramB.cap V)))) ≫ _ = _
  rw [h1, h2, h3]
  rfl

end RibbonDiagramB

namespace YangBaxter

variable {k : Type*} [Semiring k] {N : ℕ}

/-- The matrix of a letter that does not cross the last strand, at a row extended by one
entry. -/
theorem letterMatrix_snoc_of_lt {n : ℕ} (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (x : Fin (n + 2 - 1) × Bool) (hx : x.1.val < n) (c : Fin (n + 1) → Fin N) (j : Fin N)
    (a : Fin (n + 2) → Fin N) :
    letterMatrix R R' (n + 2) x (Fin.snoc c j : Fin (n + 2) → Fin N) a =
      if j = a (Fin.last (n + 1)) then
        letterMatrix R R' (n + 1) (⟨x.1.val, hx⟩, x.2) c (Fin.init a)
      else 0 := by
  have key : (∀ j' : Fin (n + 2), j'.val ≠ x.1.val → j'.val ≠ x.1.val + 1 →
      (Fin.snoc c j : Fin (n + 2) → Fin N) j' = a j') ↔
      (j = a (Fin.last (n + 1)) ∧ ∀ j'' : Fin (n + 1), j''.val ≠ x.1.val →
        j''.val ≠ x.1.val + 1 → c j'' = (Fin.init a : Fin (n + 1) → Fin N) j'') := by
    rw [Fin.forall_fin_succ']
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun j'' hj1 hj2 => ?_⟩
      · have := h2 (by simp only [Fin.val_last]; omega) (by simp only [Fin.val_last]; omega)
        rwa [Fin.snoc_last] at this
      · have := h1 j'' hj1 hj2
        rwa [Fin.snoc_castSucc] at this
    · rintro ⟨h1, h2⟩
      refine ⟨fun j'' hj1 hj2 => ?_, fun _ _ => ?_⟩
      · rw [Fin.snoc_castSucc]
        exact h2 j'' hj1 hj2
      · rw [Fin.snoc_last]
        exact h1
  have e1 : (Fin.snoc c j : Fin (n + 2) → Fin N) ⟨x.1.val, by omega⟩ =
      c ⟨x.1.val, by omega⟩ :=
    Fin.snoc_castSucc (α := fun _ => Fin N) j c ⟨x.1.val, by omega⟩
  have e2 : (Fin.snoc c j : Fin (n + 2) → Fin N) ⟨x.1.val + 1, by omega⟩ =
      c ⟨x.1.val + 1, by omega⟩ :=
    Fin.snoc_castSucc (α := fun _ => Fin N) j c ⟨x.1.val + 1, by omega⟩
  unfold letterMatrix
  by_cases hj : j = a (Fin.last (n + 1))
  · rw [if_pos hj]
    by_cases h : ∀ j'' : Fin (n + 1), j''.val ≠ x.1.val → j''.val ≠ x.1.val + 1 →
        c j'' = (Fin.init a : Fin (n + 1) → Fin N) j''
    · rw [if_pos (key.2 ⟨hj, h⟩), if_pos h, e1, e2]
      rfl
    · rw [if_neg (fun h' => h (key.1 h').2), if_neg h]
  · rw [if_neg hj, if_neg (fun h' => hj (key.1 h').1)]

/-- The matrix of the letter that crosses the last two strands, at a row extended by two
entries. -/
theorem letterMatrix_snoc_snoc {n : ℕ} (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (x : Fin (n + 2 - 1) × Bool) (hx : x.1.val = n) (u : Fin n → Fin N) (c d : Fin N)
    (a : Fin (n + 2) → Fin N) :
    letterMatrix R R' (n + 2) x
        (Fin.snoc (Fin.snoc u c : Fin (n + 1) → Fin N) d : Fin (n + 2) → Fin N) a =
      if u = Fin.init (Fin.init a : Fin (n + 1) → Fin N) then
        (bif x.2 then R else R') (c, d) (a (Fin.castSucc (Fin.last n)), a (Fin.last (n + 1)))
      else 0 := by
  have key : (∀ j' : Fin (n + 2), j'.val ≠ x.1.val → j'.val ≠ x.1.val + 1 →
      (Fin.snoc (Fin.snoc u c : Fin (n + 1) → Fin N) d : Fin (n + 2) → Fin N) j' = a j') ↔
      u = Fin.init (Fin.init a : Fin (n + 1) → Fin N) := by
    rw [Fin.forall_fin_succ', Fin.forall_fin_succ']
    constructor
    · rintro ⟨⟨h1, -⟩, -⟩
      funext j''
      have := h1 j'' (by simp only [Fin.val_castSucc]; omega)
        (by simp only [Fin.val_castSucc]; omega)
      rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
    · intro h
      refine ⟨⟨fun j'' _ _ => ?_, fun h1 _ => ?_⟩, fun _ h2 => ?_⟩
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, h]
        rfl
      · exact absurd (by simp only [Fin.val_castSucc, Fin.val_last]; exact hx.symm) h1
      · exact absurd (by simp only [Fin.val_last]; omega) h2
  have e1 : (Fin.snoc (Fin.snoc u c : Fin (n + 1) → Fin N) d : Fin (n + 2) → Fin N)
      ⟨x.1.val, by omega⟩ = c := by
    have h0 : (⟨x.1.val, by omega⟩ : Fin (n + 2)) = Fin.castSucc (Fin.last n) := Fin.ext hx
    rw [h0, Fin.snoc_castSucc, Fin.snoc_last]
  have e2 : (Fin.snoc (Fin.snoc u c : Fin (n + 1) → Fin N) d : Fin (n + 2) → Fin N)
      ⟨x.1.val + 1, by omega⟩ = d := by
    have h0 : (⟨x.1.val + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    rw [h0, Fin.snoc_last]
  have e3 : a ⟨x.1.val, by omega⟩ = a (Fin.castSucc (Fin.last n)) :=
    congrArg a (Fin.ext hx)
  have e4 : a ⟨x.1.val + 1, by omega⟩ = a (Fin.last (n + 1)) :=
    congrArg a (Fin.ext (by simp only [Fin.val_last]; omega))
  unfold letterMatrix
  by_cases h : u = Fin.init (Fin.init a : Fin (n + 1) → Fin N)
  · rw [if_pos (key.2 h), if_pos h, e1, e2, e3, e4]
  · rw [if_neg (fun h' => h (key.1 h')), if_neg h]

/-- A sum over the labellings of `k + 1` strands is the sum over the label of the first strand
and the labellings of the other strands. -/
theorem sum_labellings_cons {M : Type*} [AddCommMonoid M] {N k : ℕ}
    (F : (Fin (k + 1) → Fin N) → M) :
    ∑ a, F a =
      ∑ j : Fin N, ∑ t : Fin k → Fin N, F (Fin.cons j t : Fin (k + 1) → Fin N) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin N) _ _ (fun _ => rfl)).symm

end YangBaxter

namespace ColoredJones

open LaurentPolynomial

/-- The normalised coloured Jones polynomial of a braid word on `m + 1` strands without its
writhe factor: the state sum over the labellings of the closed strands `1, …, m`, the open strand
being labelled `0`. -/
theorem T_neg_mul_normalized (N m : ℕ) (hN : 0 < N) (w : List (Fin (m + 1 - 1) × Bool)) :
    T (-(((N : ℤ) ^ 2 - 1) * wordExponent w)) * normalized N (m + 1) w =
      ∑ t : Fin m → Fin N,
        braidMatrix N (m + 1) w (Fin.cons ⟨0, hN⟩ t) (Fin.cons ⟨0, hN⟩ t) *
          T (-(2 * (((N : ℤ) - 1) * m - 2 * ∑ l, ((t l : ℕ) : ℤ)))) := by
  rw [normalized_eq_brokenTrace N (Nat.succ_ne_zero m)]
  unfold brokenTrace
  rw [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul, YangBaxter.sum_labellings_cons,
    Finset.sum_eq_single ⟨0, hN⟩]
  · refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : ∀ j : Fin (m + 1), j.val = 0 →
        ((Fin.cons ⟨0, hN⟩ t : Fin (m + 1) → Fin N) j).val = 0 := by
      intro j hj
      have hj0 : j = 0 := Fin.ext hj
      rw [hj0, Fin.cons_zero]
    rw [if_pos h1, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    congr 2
    push_cast
    ring
  · intro j _ hj
    refine Finset.sum_eq_zero fun t _ => ?_
    refine if_neg fun h => hj (Fin.ext ?_)
    have h0 := h 0 rfl
    rwa [Fin.cons_zero] at h0
  · intro h
    exact absurd (Finset.mem_univ _) h

end ColoredJones

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

open RibbonDiagramB LaurentPolynomial

section Matrix

variable {r : ℕ} [NeZero r] (V : WeightModuleB r) {N : ℕ} (b : Fin N → V.obj.V)

/-- The tensor product of the vectors `b (a 0), …, b (a (k - 1))` in the tensor power of `V`
attached to a row of `k` strands. -/
noncomputable def strandsVec :
    (k : ℕ) → (Fin k → Fin N) → (obj (strands V k) : WeightModuleB r).obj.V
  | 0, _ => (1 : ℂ)
  | k + 1, a => strandsVec k (Fin.init a) ⊗ₜ[ℂ] b (a (Fin.last k))

/-- The vector of a row extended by one entry. -/
theorem strandsVec_snoc (k : ℕ) (c : Fin k → Fin N) (j : Fin N) :
    strandsVec V b (k + 1) (Fin.snoc c j : Fin (k + 1) → Fin N) =
      strandsVec V b k c ⊗ₜ[ℂ] b j := by
  have h1 : Fin.init (Fin.snoc c j : Fin (k + 1) → Fin N) = c := Fin.init_snoc _ _
  have h2 : (Fin.snoc c j : Fin (k + 1) → Fin N) (Fin.last k) = j := Fin.snoc_last _ _
  rw [strandsVec, h1, h2]
  rfl

/-- A linear map between the tensor powers of `V` attached to two rows of strands acts on the
tensor products of the vectors `b j` by the matrix `M`. -/
def HasMatrix {k k' : ℕ}
    (f : (obj (strands V k) : WeightModuleB r).obj.V →ₗ[ℂ]
      (obj (strands V k') : WeightModuleB r).obj.V)
    (M : Matrix (Fin k' → Fin N) (Fin k → Fin N) ℂ) : Prop :=
  ∀ a, f (strandsVec V b k a) = ∑ c, M c a • strandsVec V b k' c

variable {V b}

/-- The identity acts by the identity matrix. -/
theorem hasMatrix_id (k : ℕ) :
    HasMatrix V b (LinearMap.id : (obj (strands V k) : WeightModuleB r).obj.V →ₗ[ℂ] _) 1 := by
  classical
  intro a
  rw [LinearMap.id_apply, Finset.sum_eq_single a]
  · rw [Matrix.one_apply_eq, one_smul]
  · intro c _ hc
    rw [Matrix.one_apply_ne hc, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- A composite acts by the product of the matrices. -/
theorem HasMatrix.comp {k k' k'' : ℕ}
    {f : (obj (strands V k) : WeightModuleB r).obj.V →ₗ[ℂ]
      (obj (strands V k') : WeightModuleB r).obj.V}
    {g : (obj (strands V k') : WeightModuleB r).obj.V →ₗ[ℂ]
      (obj (strands V k'') : WeightModuleB r).obj.V}
    {F : Matrix (Fin k' → Fin N) (Fin k → Fin N) ℂ}
    {G : Matrix (Fin k'' → Fin N) (Fin k' → Fin N) ℂ}
    (hf : HasMatrix V b f F) (hg : HasMatrix V b g G) : HasMatrix V b (g ∘ₗ f) (G * F) := by
  intro a
  rw [LinearMap.comp_apply, hf a, map_sum]
  simp only [map_smul, hg _, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm]

variable (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
  {B B' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}

/-- The letter that crosses the last two strands of a row, on a tensor product of vectors. -/
theorem eval_braidLetter_last_apply
    (hB : ∀ p q, (β_ V V).hom.hom.1 (b p ⊗ₜ[ℂ] b q) =
      ∑ c, ∑ d, B (c, d) (p, q) • (b c ⊗ₜ[ℂ] b d))
    (hB' : ∀ p q, (β_ V V).inv.hom.1 (b p ⊗ₜ[ℂ] b q) =
      ∑ c, ∑ d, B' (c, d) (p, q) • (b c ⊗ₜ[ℂ] b d))
    (s : Bool) (k : ℕ) (x : (obj (strands V k) : WeightModuleB r).obj.V) (p q : Fin N) :
    (eval θ (braidLetter V s (k + 2) k)).hom.1 ((x ⊗ₜ[ℂ] b p) ⊗ₜ[ℂ] b q) =
      ∑ c, ∑ d,
        (bif s then B else B') (c, d) (p, q) • ((x ⊗ₜ[ℂ] b c) ⊗ₜ[ℂ] b d) := by
  have h1 : braidLetter V s (k + 2) k =
      (RibbonDiagramB.struct (α_ (strands V k) (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (V, true))).hom).comp
        (((RibbonDiagramB.id (strands V k)).tensor
            (bif s then RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
                (FreeMonoidalCategory.of (V, true))
              else RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, true))
                (FreeMonoidalCategory.of (V, true)))).comp
          (RibbonDiagramB.struct (α_ (strands V k) (FreeMonoidalCategory.of (V, true))
            (FreeMonoidalCategory.of (V, true))).inv)) := if_pos rfl
  rw [h1]
  cases s
  · change (TensorProduct.assoc ℂ _ _ _).symm
      (TensorProduct.map LinearMap.id (β_ V V).inv.hom.1
        (TensorProduct.assoc ℂ _ _ _ ((x ⊗ₜ[ℂ] b p) ⊗ₜ[ℂ] b q))) = _
    rw [TensorProduct.assoc_tmul, TensorProduct.map_tmul, hB', LinearMap.id_apply,
      TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul]
    rfl
  · change (TensorProduct.assoc ℂ _ _ _).symm
      (TensorProduct.map LinearMap.id (β_ V V).hom.hom.1
        (TensorProduct.assoc ℂ _ _ _ ((x ⊗ₜ[ℂ] b p) ⊗ₜ[ℂ] b q))) = _
    rw [TensorProduct.assoc_tmul, TensorProduct.map_tmul, hB, LinearMap.id_apply,
      TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul]
    rfl

/-- A letter that does not cross the last strand of a row, on a tensor product. -/
theorem eval_braidLetter_succ_apply (s : Bool) (k i : ℕ) (hi : i ≠ k)
    (x : (obj (strands V (k + 1)) : WeightModuleB r).obj.V) (y : V.obj.V) :
    (eval θ (braidLetter V s (k + 2) i)).hom.1 (x ⊗ₜ[ℂ] y) =
      (eval θ (braidLetter V s (k + 1) i)).hom.1 x ⊗ₜ[ℂ] y := by
  have h1 : braidLetter V s (k + 2) i = (braidLetter V s (k + 1) i).tensor
      (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))) := if_neg hi
  rw [h1]
  rfl

/-- The diagram of a letter of a braid word acts on the tensor products of the vectors `b j` by
the matrix of the letter, when the braiding of `V` with itself and its inverse act on the
products `b p ⊗ b q` by the matrices `B` and `B'`. -/
theorem hasMatrix_braidLetter
    (hB : ∀ p q, (β_ V V).hom.hom.1 (b p ⊗ₜ[ℂ] b q) =
      ∑ c, ∑ d, B (c, d) (p, q) • (b c ⊗ₜ[ℂ] b d))
    (hB' : ∀ p q, (β_ V V).inv.hom.1 (b p ⊗ₜ[ℂ] b q) =
      ∑ c, ∑ d, B' (c, d) (p, q) • (b c ⊗ₜ[ℂ] b d)) :
    ∀ (k : ℕ) (x : Fin (k - 1) × Bool),
      HasMatrix V b (eval θ (braidLetter V x.2 k x.1.val)).hom.1 (YangBaxter.letterMatrix B B' k x)
  | 0, x => x.1.elim0
  | 1, x => x.1.elim0
  | k + 2, x => by
    classical
    intro a
    by_cases hx : x.1.val = k
    · have hx2 : braidLetter V x.2 (k + 2) x.1.val = braidLetter V x.2 (k + 2) k := by rw [hx]
      have key := eval_braidLetter_last_apply θ hB hB' x.2 k
        (strandsVec V b k (Fin.init (Fin.init a : Fin (k + 1) → Fin N)))
        (a (Fin.castSucc (Fin.last k))) (a (Fin.last (k + 1)))
      rw [← hx2] at key
      refine key.trans ?_
      rw [SiteMatrix.sum_snoc]
      simp_rw [SiteMatrix.sum_snoc (m := k), YangBaxter.letterMatrix_snoc_snoc B B' x hx,
        ite_smul, zero_smul]
      rw [Finset.sum_eq_single (Fin.init (Fin.init a : Fin (k + 1) → Fin N))]
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [if_pos rfl, strandsVec_snoc, strandsVec_snoc]
        rfl
      · intro u _ hu
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
        rw [if_neg hu]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hx' : x.1.val < k := by
        have := x.1.isLt
        omega
      have ih := hasMatrix_braidLetter hB hB' (k + 1) (⟨x.1.val, hx'⟩, x.2) (Fin.init a)
      refine (eval_braidLetter_succ_apply θ x.2 k x.1.val hx (strandsVec V b (k + 1) (Fin.init a))
        (b (a (Fin.last (k + 1))))).trans ?_
      rw [ih, TensorProduct.sum_tmul, SiteMatrix.sum_snoc (m := k + 1)]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [YangBaxter.letterMatrix_snoc_of_lt B B' x hx', ite_smul, zero_smul]
      rw [Finset.sum_ite_eq' Finset.univ (a (Fin.last (k + 1))), if_pos (Finset.mem_univ _),
        strandsVec_snoc]
      exact TensorProduct.smul_tmul' _ _ _

/-- The diagram of a braid word acts on the tensor products of the vectors `b j` by the matrix of
the word. -/
theorem hasMatrix_braidWord
    (hB : ∀ p q, (β_ V V).hom.hom.1 (b p ⊗ₜ[ℂ] b q) =
      ∑ c, ∑ d, B (c, d) (p, q) • (b c ⊗ₜ[ℂ] b d))
    (hB' : ∀ p q, (β_ V V).inv.hom.1 (b p ⊗ₜ[ℂ] b q) =
      ∑ c, ∑ d, B' (c, d) (p, q) • (b c ⊗ₜ[ℂ] b d))
    (k : ℕ) (w : List (Fin (k - 1) × Bool)) :
    HasMatrix V b (eval θ (braidWord V k (w.map fun x => (x.1.val, x.2)))).hom.1
      (YangBaxter.wordMatrix B B' k w) := by
  induction w with
  | nil => exact hasMatrix_id k
  | cons x w ih =>
    rw [YangBaxter.wordMatrix_cons]
    exact ih.comp (hasMatrix_braidLetter θ hB hB' k x)

end Matrix

section Closing

variable {r : ℕ} [NeZero r] {V : WeightModuleB r} {N : ℕ}
  (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
  {B B' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}

/-- The partial trace over the second factor, twisted by an operator `g` that is diagonal in a
basis `b`, of a combination of the tensors `x c ⊗ b i`. -/
theorem sum_rid_map_coord_comp {Y W ι : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W]
    [Module ℂ W] [Fintype ι] (b : Module.Basis (Fin N) ℂ W) (g : W →ₗ[ℂ] W)
    {μ : Fin N → ℂ}
    (hμ : ∀ j, g (b j) = μ j • b j) (x : ι → Y) (G : ι → Fin N → Fin N → ℂ) :
    ∑ j, TensorProduct.rid ℂ Y (TensorProduct.map LinearMap.id (b.coord j ∘ₗ g)
        (∑ c, ∑ i, G c i j • (x c ⊗ₜ[ℂ] b i))) =
      ∑ c, (∑ j, G c j j * μ j) • x c := by
  classical
  have h2 : ∀ (j i : Fin N) (y : Y),
      TensorProduct.rid ℂ Y
          (TensorProduct.map LinearMap.id (b.coord j ∘ₗ g) (y ⊗ₜ[ℂ] b i)) =
        (if j = i then μ i else 0) • y := by
    intro j i y
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, hμ, map_smul,
      TensorProduct.rid_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    by_cases h : i = j
    · rw [if_pos h, if_pos h.symm, mul_one]
    · rw [if_neg h, if_neg (fun h' => h h'.symm), mul_zero]
  simp only [map_sum, map_smul, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, smul_smul]
  · intro i _ hi
    rw [if_neg (fun h => hi h.symm), zero_smul, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Closing the last strand of a diagram that acts by a matrix `F` on the tensor products of the
vectors of a basis `b` of eigenvectors of `K ^ (1 - r)`, with eigenvalues `μ`, gives a diagram
that acts by the partial trace of `F` weighted by `μ`. -/
theorem HasMatrix.closeLast
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (b : Module.Basis (Fin N) ℂ V.obj.V) {μ : Fin N → ℂ}
    (hμ : ∀ j, (V.obj.ρ Kinv ^ (r - 1)) (b j) = μ j • b j) {k k' : ℕ}
    {f : RibbonDiagramB (WeightModuleB r) (strands V (k + 1)) (strands V (k' + 1))}
    {F : Matrix (Fin (k' + 1) → Fin N) (Fin (k + 1) → Fin N) ℂ}
    (hf : HasMatrix V b (eval θ f).hom.1 F) :
    HasMatrix V b (eval θ (closeLast V f)).hom.1
      (fun c a => ∑ j, F (Fin.snoc c j) (Fin.snoc a j) * μ j) := by
  intro a
  have h1 : ∀ j, (eval θ f).hom.1 (strandsVec V b k a ⊗ₜ[ℂ] b j) =
      ∑ c : Fin k' → Fin N, ∑ i : Fin N,
        F (Fin.snoc c i) (Fin.snoc a j) • (strandsVec V b k' c ⊗ₜ[ℂ] b i) := by
    intro j
    refine (congrArg (eval θ f).hom.1 (strandsVec_snoc V b k a j).symm).trans ?_
    refine (hf (Fin.snoc a j)).trans ?_
    refine (SiteMatrix.sum_snoc (m := k') _).trans ?_
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (F (Fin.snoc c i) (Fin.snoc a j) • ·) (strandsVec_snoc V b k' c i)
  refine (congrArg (fun g => g.hom.1 (strandsVec V b k a)) (eval_closeLast θ V f)).trans ?_
  refine (rightPartialTrace_hom_val_apply_of_ribbonSum θ hθ V b (eval θ f)
    (strandsVec V b k a)).trans ?_
  refine (Finset.sum_congr rfl fun j _ => congrArg (fun y => TensorProduct.rid ℂ _
    (TensorProduct.map LinearMap.id (b.coord j ∘ₗ (V.obj.ρ Kinv ^ (r - 1))) y))
    (h1 j)).trans ?_
  exact sum_rid_map_coord_comp b (V.obj.ρ Kinv ^ (r - 1)) hμ (strandsVec V b k')
    (fun c i j => F (Fin.snoc c i) (Fin.snoc a j))

/-- Closing all strands but the first of a diagram that acts by a matrix `F` on the tensor
products of the vectors of a basis `b` of eigenvectors of `K ^ (1 - r)`, with eigenvalues `μ`,
gives a diagram that acts by the iterated partial trace of `F` weighted by `μ`. -/
theorem HasMatrix.closeStrands
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (b : Module.Basis (Fin N) ℂ V.obj.V) {μ : Fin N → ℂ}
    (hμ : ∀ j, (V.obj.ρ Kinv ^ (r - 1)) (b j) = μ j • b j) :
    ∀ (k : ℕ) {f : RibbonDiagramB (WeightModuleB r) (strands V (k + 1)) (strands V (k + 1))}
      {F : Matrix (Fin (k + 1) → Fin N) (Fin (k + 1) → Fin N) ℂ},
      HasMatrix V b (eval θ f).hom.1 F →
      HasMatrix V b (eval θ (closeStrands V k f)).hom.1
        (fun c a => ∑ t : Fin k → Fin N,
          F (Fin.cons (c 0) t) (Fin.cons (a 0) t) * ∏ i, μ (t i))
  | 0, f, F, hf => by
    have e : (fun (c a : Fin 1 → Fin N) => ∑ t : Fin 0 → Fin N,
        F (Fin.cons (c 0) t) (Fin.cons (a 0) t) * ∏ i, μ (t i)) = F := by
      funext c a
      have hc : ∀ (c : Fin 1 → Fin N) (t : Fin 0 → Fin N),
          (Fin.cons (c 0) t : Fin 1 → Fin N) = c := by
        intro c t
        funext i
        rw [Fin.fin_one_eq_zero i]
        rfl
      simp only [hc, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_unique, one_smul]
    rw [e]
    exact hf
  | k + 1, f, F, hf => by
    have ih := HasMatrix.closeStrands hθ b hμ k (HasMatrix.closeLast θ hθ b hμ hf)
    have e : (fun (c a : Fin 1 → Fin N) => ∑ t : Fin (k + 1) → Fin N,
        F (Fin.cons (c 0) t) (Fin.cons (a 0) t) * ∏ i, μ (t i)) =
        fun c a => ∑ t : Fin k → Fin N,
          (∑ j, F (Fin.snoc (Fin.cons (c 0) t : Fin (k + 1) → Fin N) j)
            (Fin.snoc (Fin.cons (a 0) t : Fin (k + 1) → Fin N) j) * μ j) * ∏ i, μ (t i) := by
      funext c a
      rw [SiteMatrix.sum_snoc]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    rw [e]
    exact ih

/-- The left unitor on a combination of tensors `1 ⊗ y c`. -/
theorem lid_sum_smul_one_tmul {W ι : Type*} [AddCommGroup W] [Module ℂ W] [Fintype ι]
    (x : ι → ℂ) (y : ι → W) :
    TensorProduct.lid ℂ W (∑ c, x c • ((1 : ℂ) ⊗ₜ[ℂ] y c)) = ∑ c, x c • y c := by
  simp only [map_sum, map_smul, TensorProduct.lid_tmul, one_smul]

/-- The diagram of a braid word with all strands but the first closed, on a vector of a basis
`b` of eigenvectors of `K ^ (1 - r)` with eigenvalues `μ`, when the braiding of `V` with itself
and its inverse act on the products `b p ⊗ b q` by the matrices `B` and `B'`. -/
theorem eval_braidTangle_apply
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (b : Module.Basis (Fin N) ℂ V.obj.V) {μ : Fin N → ℂ}
    (hμ : ∀ j, (V.obj.ρ Kinv ^ (r - 1)) (b j) = μ j • b j)
    (hB : ∀ p q, (β_ V V).hom.hom.1 (b p ⊗ₜ[ℂ] b q) =
      ∑ c, ∑ d, B (c, d) (p, q) • (b c ⊗ₜ[ℂ] b d))
    (hB' : ∀ p q, (β_ V V).inv.hom.1 (b p ⊗ₜ[ℂ] b q) =
      ∑ c, ∑ d, B' (c, d) (p, q) • (b c ⊗ₜ[ℂ] b d))
    {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) (j : Fin N) :
    (eval θ (braidTangle V w)).hom.1 (b j) =
      ∑ i : Fin N, (∑ t : Fin m → Fin N,
        YangBaxter.wordMatrix B B' (m + 1) w (Fin.cons i t) (Fin.cons j t) * ∏ l, μ (t l)) •
          b i := by
  have h1 := HasMatrix.closeStrands θ hθ b hμ m (hasMatrix_braidWord θ hB hB' (m + 1) w)
    (fun _ => j)
  have h2 : (eval θ (braidTangle V w)).hom.1 (b j) = TensorProduct.lid ℂ V.obj.V
      ((eval θ (closeStrands V m
        (braidWord V (m + 1) (w.map fun x => (x.1.val, x.2))))).hom.1
          ((1 : ℂ) ⊗ₜ[ℂ] b j)) := rfl
  refine h2.trans ((congrArg (TensorProduct.lid ℂ V.obj.V) h1).trans
    ((lid_sum_smul_one_tmul (fun c : Fin 1 → Fin N => ∑ t : Fin m → Fin N,
      YangBaxter.wordMatrix B B' (m + 1) w (Fin.cons (c 0) t) (Fin.cons j t) * ∏ l, μ (t l))
      (fun c => b (c 0))).trans ?_))
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ fun c => rfl

/-- The diagram of a braid word with all strands but the first closed and coloured by the module
`V_α` is the scalar given by the state sum of the matrices `B` and `B'` of the braiding and its
inverse in the basis `v₀, …, v_{r-1}` with the first strand labelled `0`, weighted by the
eigenvalues `μ` of `K ^ (1 - r)`. -/
theorem eval_braidTangle_typicalModule
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (hr : 0 < r) (α : ℂ) {μ : Fin r → ℂ}
    (hμ : ∀ j : Fin r, ((typicalModule r α).obj.ρ Kinv ^ (r - 1)) (Pi.single j 1) =
      μ j • Pi.single j 1)
    {B B' : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ}
    (hB : ∀ p q : Fin r, (β_ (typicalModule r α) (typicalModule r α)).hom.hom.1
        (Pi.single p 1 ⊗ₜ[ℂ] Pi.single q 1) =
      ∑ c, ∑ d, B (c, d) (p, q) •
        ((Pi.single c 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single d 1 : Fin r → ℂ)))
    (hB' : ∀ p q : Fin r, (β_ (typicalModule r α) (typicalModule r α)).inv.hom.1
        (Pi.single p 1 ⊗ₜ[ℂ] Pi.single q 1) =
      ∑ c, ∑ d, B' (c, d) (p, q) •
        ((Pi.single c 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single d 1 : Fin r → ℂ)))
    {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) :
    eval θ (braidTangle (typicalModule r α) w) =
      (∑ t : Fin m → Fin r,
        YangBaxter.wordMatrix B B' (m + 1) w (Fin.cons ⟨0, hr⟩ t) (Fin.cons ⟨0, hr⟩ t) *
          ∏ l, μ (t l)) • 𝟙 (typicalModule r α) := by
  classical
  have hb : ∀ j : Fin r, (Pi.basisFun ℂ (Fin r)) j = Pi.single j 1 := fun j =>
    Pi.basisFun_apply ℂ (Fin r) j
  have h1 := eval_braidTangle_apply (V := typicalModule r α) θ hθ (Pi.basisFun ℂ (Fin r))
    (μ := μ) (B := B) (B' := B') (fun j => by rw [hb]; exact hμ j)
    (fun p q => by simp only [hb]; exact hB p q) (fun p q => by simp only [hb]; exact hB' p q)
    w ⟨0, hr⟩
  rw [typicalModule_end_eq_smul_id hr α (eval θ (braidTangle (typicalModule r α) w))]
  congr 1
  rw [hb] at h1
  refine (congrFun h1 ⟨0, hr⟩).trans ?_
  rw [Finset.sum_apply, Finset.sum_eq_single ⟨0, hr⟩]
  · rw [Pi.smul_apply, hb, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro i _ hi
    rw [Pi.smul_apply, hb, Pi.single_eq_of_ne hi.symm, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Closing

section Kashaev

variable {r : ℕ} [NeZero r] (ζ : ℂˣ)
  (hζ : (ζ : ℂ) = Complex.exp (-(Real.pi * Complex.I) / (2 * r)))

include hζ

/-- The diagram of a braid word on `m + 1` strands coloured by the module `V_0` with all strands
but the first closed is the scalar `(-1) ^ ((r - 1) m)` times the value at
`T = exp (-π i / (2 r))` of the normalised coloured Jones polynomial of the word for the colour
`r` without its writhe factor. -/
theorem eval_braidTangle_typicalModule_zero (hr : 2 ≤ r) {m : ℕ}
    (w : List (Fin (m + 1 - 1) × Bool)) :
    eval (twist r) (braidTangle (typicalModule r 0) w) =
      ((-1) ^ ((r - 1) * m) * eval₂ (Int.castRingHom ℂ) ζ
        (T (-(((r : ℤ) ^ 2 - 1) * ColoredJones.wordExponent w)) *
          ColoredJones.normalized r (m + 1) w)) • 𝟙 (typicalModule r 0) := by
  have hθ : ∀ (W : WeightModuleB r) (w : W.obj.V),
      ribbonSum W (((twist r).hom.app W).hom.1 w) = w :=
    fun V v => (ribbonOperatorEquiv V).apply_symm_apply v
  rw [eval_braidTangle_typicalModule (twist r) hθ (NeZero.pos r) 0
    (typicalModule_zero_Kinv_pow_single ζ hζ hr)
    (braiding_typicalModule_zero_hom_apply_single_eq_gaugeMatrix ζ hζ hr)
    (braiding_typicalModule_zero_inv_apply_single_eq_gaugeMatrix ζ hζ hr) w]
  congr 1
  rw [ColoredJones.T_neg_mul_normalized r m (NeZero.pos r) w, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [YangBaxter.wordMatrix_gaugeMatrix_diag, YangBaxter.wordMatrix_map, Matrix.map_apply,
    map_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, ← map_prod, ← ColoredJones.T_sum]
  have h1 : ∑ l : Fin m, -(2 * ((r : ℤ) - 1 - 2 * ((t l : ℕ) : ℤ))) =
      -(2 * (((r : ℤ) - 1) * m - 2 * ∑ l, ((t l : ℕ) : ℤ))) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    simp only [nsmul_eq_mul]
    ring
  rw [h1]
  unfold ColoredJones.braidMatrix
  ring

/-- The renormalised invariant of the closure of a braid word on `m + 1` strands coloured by the
module `V_0` and cut on a component: a closed diagram isotopic to the closure has the value
`(-1) ^ ((r - 1) n)`, for every `n` with the parity of `m + 1`, times the value at
`T = exp (-π i / (2 r))` of the normalised coloured Jones polynomial of the word for the colour
`r` without its writhe factor. -/
theorem isRenormalizedValueAt_braidClosure_typicalModule_zero_of_even (hr : 2 ≤ r) {m : ℕ}
    (w : List (Fin (m + 1 - 1) × Bool)) {n : ℕ} (hn : Even (m + 1 + n))
    (L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hL : IsotopicB (braidClosure (typicalModule r 0) w) L) :
    IsRenormalizedValueAt (twist r) (typicalModule r 0) (CGP.modifiedDim r 0) L
      ((-1) ^ ((r - 1) * n) *
        eval₂ (Int.castRingHom ℂ) ζ
          (T (-(((r : ℤ) ^ 2 - 1) * ColoredJones.wordExponent w)) *
            ColoredJones.normalized r (m + 1) w)) := by
  refine ⟨isRibbon_of_ribbonSum _ fun V v => (ribbonOperatorEquiv V).apply_symm_apply v,
    typicalModule_smul_id_bijective (NeZero.pos r) 0, braidTangle (typicalModule r 0) w, _, hL, eval_braidTangle_typicalModule_zero ζ hζ hr w, ?_⟩
  have hd : CGP.modifiedDim r 0 = (-1) ^ (r - 1) := CGP.ModifiedDim.zero r
  obtain ⟨k, hk⟩ := hn
  have h1 : ((-1 : ℂ) ^ ((r - 1) * n)) * (-1) ^ (r - 1 + (r - 1) * m) = 1 := by
    have e : (r - 1) * n + (r - 1 + (r - 1) * m) = 2 * ((r - 1) * k) := by
      calc (r - 1) * n + (r - 1 + (r - 1) * m) = (r - 1) * (m + 1 + n) := by ring
        _ = 2 * ((r - 1) * k) := by rw [hk]; ring
    rw [← pow_add, e, pow_mul, neg_one_sq, one_pow]
  have h2 : ((-1 : ℂ) ^ (r - 1 + (r - 1) * m)) * (-1) ^ (r - 1 + (r - 1) * m) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h3 : ((-1 : ℂ) ^ ((r - 1) * n)) = (-1) ^ (r - 1 + (r - 1) * m) := by
    calc ((-1 : ℂ) ^ ((r - 1) * n))
        = (-1) ^ ((r - 1) * n) *
            ((-1) ^ (r - 1 + (r - 1) * m) * (-1) ^ (r - 1 + (r - 1) * m)) := by
          rw [h2, mul_one]
      _ = (-1) ^ (r - 1 + (r - 1) * m) := by rw [← mul_assoc, h1, one_mul]
  rw [hd, h3, pow_add]
  ring

/-- The renormalised invariant of the closure of a braid word on `m + 1` strands all of whose
components have the framing `0`, coloured by the module `V_0` and cut on a component: a closed
diagram isotopic to the closure has the value `(-1) ^ ((r - 1) n)`, where `n` is the number of
components, times the value at `T = exp (-π i / (2 r))` of the normalised coloured Jones
polynomial of the word for the colour `r` without its writhe factor. -/
theorem isRenormalizedValueAt_braidClosure_typicalModule_zero (hr : 2 ≤ r) {m : ℕ}
    (w : List (Fin (m + 1 - 1) × Bool))
    (h0 : ∀ a : (Braid.closureDiagram w).Component,
      (Braid.closureDiagram w).linkingMatrix (Braid.closureOrientation w) a a = 0)
    (L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hL : IsotopicB (braidClosure (typicalModule r 0) w) L) :
    IsRenormalizedValueAt (twist r) (typicalModule r 0) (CGP.modifiedDim r 0) L
      ((-1) ^ ((r - 1) * Fintype.card (Braid.closureDiagram w).Component) *
        eval₂ (Int.castRingHom ℂ) ζ
          (T (-(((r : ℤ) ^ 2 - 1) *
              (Braid.closureDiagram w).writhe (Braid.closureOrientation w))) *
            ColoredJones.normalized r (m + 1) w)) := by
  rw [Braid.writhe_closureOrientation, ← ColoredJones.wordExponent_eq_exponentSum]
  exact isRenormalizedValueAt_braidClosure_typicalModule_zero_of_even ζ hζ hr w
    (Braid.even_add_card_component_closureDiagram w h0) L hL

end Kashaev

end WeightModuleB

end UnrolledSl2

end QuantumGroup
