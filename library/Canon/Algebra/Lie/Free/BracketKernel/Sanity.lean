import Canon.Algebra.Lie.Free.BracketKernel
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace BracketKernelSanity

open FreeLieAlgebra TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

/-- The Lie algebra endomorphism of the free Lie algebra that scales each generator by `t` acts
on the degree-`k` part as multiplication by `t ^ k`. (Not printed in the source: a consequence of
the grading by the degree of Lie monomials, used below to separate degrees.)

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.3.2, pdf p. 487.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem lift_smul_of_mem_degreePart {X : Type*} {k : ℕ} (t : ℚ) {x : FreeLieAlgebra ℚ X}
    (hx : x ∈ degreePart ℚ X k) :
    FreeLieAlgebra.lift ℚ (fun i => t • of ℚ i) x = t ^ k • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl, rfl⟩ := hx
    induction m with
    | ih1 i =>
      rw [show lieMonomial ℚ (FreeMagma.of i) = of ℚ i from rfl,
        show (FreeMagma.of i).length = 1 from rfl]
      simp
    | ih2 a b iha ihb =>
      rw [show lieMonomial ℚ (a * b) = ⁅lieMonomial ℚ a, lieMonomial ℚ b⁆ from rfl,
        show (a * b).length = a.length + b.length from rfl]
      simp only [LieHom.map_lie, iha, ihb, smul_lie, lie_smul, smul_smul, pow_add]
      rw [mul_comm]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy, smul_add]
  | smul r x _ hx => simp [hx, smul_comm r]

/-- A generator of the free Lie algebra over `ℚ` is not zero.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.3.2, pdf p. 486.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem of_ne_zero {X : Type*} (i : X) : of ℚ i ≠ 0 := by
  intro h
  have := congrArg (FreeLieAlgebra.lift ℚ (fun _ : X => (1 : ℚ))) h
  simp at this

/-- Over `ℚ` with two generators, the degree-`0` part of the free Lie algebra is zero: no Lie
monomial has degree `0`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.3.2, pdf p. 486.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem degreePart_zero : degreePart ℚ (Fin 2) 0 = ⊥ := by
  rw [degreePart, Submodule.span_eq_bot]
  rintro _ ⟨m, hm, rfl⟩
  exact absurd hm (FreeMagma.length_pos m).ne'

/-- A generator is not of degree `2`: `L_k(H)` is not the span of the monomials of degree at
most `k`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.3.2, pdf p. 487.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem of_not_mem_degreePart_two : of ℚ (0 : Fin 2) ∉ degreePart ℚ (Fin 2) 2 := by
  intro h
  have h2 := lift_smul_of_mem_degreePart (2 : ℚ) h
  have h1 := lift_smul_of_mem_degreePart (2 : ℚ) (of_mem_degreePart_one (R := ℚ) (0 : Fin 2))
  rw [h1] at h2
  have h3 : ((2 : ℚ) ^ 2 - 2 ^ 1) • of ℚ (0 : Fin 2) = 0 := by rw [sub_smul, ← h2, sub_self]
  rw [smul_eq_zero] at h3
  norm_num at h3
  exact of_ne_zero _ h3

/-- Over `ℚ` the sum of the parts `L_k(H)` is direct: `L_k(H)` lies in the eigenspace for the
eigenvalue `2 ^ k` of the endomorphism that doubles every generator, and eigenspaces for distinct
eigenvalues are independent.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14;
§A.3.2, pdf p. 487.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem degreePart_iSupIndep (X : Type*) : iSupIndep (degreePart ℚ X) := by
  have h := Module.End.eigenspaces_iSupIndep
    (FreeLieAlgebra.lift ℚ (fun i : X => (2 : ℚ) • of ℚ i)).toLinearMap
  have h2 := h.comp (f := fun k : ℕ => (2 : ℚ) ^ k)
    (pow_right_injective₀ (by norm_num) (by norm_num))
  refine h2.mono fun k x hx => ?_
  rw [Function.comp_apply, Module.End.mem_eigenspace_iff]
  exact lift_smul_of_mem_degreePart 2 hx

/-- The printed `L(H) = ⊕_k L_k(H)`, over `ℚ`: the free Lie algebra is the internal direct sum of
its parts `L_k(H)`.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14;
§A.3.2, pdf p. 487.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem degreePart_isInternal (X : Type*) : DirectSum.IsInternal (degreePart ℚ X) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨degreePart_iSupIndep X, iSup_degreePart_eq_top⟩

/-- A double bracket of generators is not of degree `2`: `[α₀, [α₀, α₁]]` lies in `L_3(H)` and
is not zero, and the sum of the parts is direct.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.3.2, pdf p. 487.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem lie_lie_not_mem_degreePart_two :
    ⁅of ℚ (0 : Fin 2), ⁅of ℚ (0 : Fin 2), of ℚ (1 : Fin 2)⁆⁆ ∉ degreePart ℚ (Fin 2) 2 := by
  intro h
  have hne : ⁅of ℚ (0 : Fin 2), ⁅of ℚ (0 : Fin 2), of ℚ (1 : Fin 2)⁆⁆ ≠ 0 := by
    intro h0
    have := congrArg (fun z => FreeLieAlgebra.lift ℚ
      (![Matrix.of ![![(0 : ℚ), 1], ![0, 0]], Matrix.of ![![(0 : ℚ), 0], ![1, 0]]]) z 0 1) h0
    norm_num [Ring.lie_def] at this
  have h3 := lie_mem_degreePart (m := 1) (n := 2) (of_mem_degreePart_one (R := ℚ) (0 : Fin 2))
    (lie_mem_degreePart (m := 1) (n := 1) (of_mem_degreePart_one (R := ℚ) (0 : Fin 2))
      (of_mem_degreePart_one (R := ℚ) (1 : Fin 2)))
  exact hne ((degreePart_iSupIndep (Fin 2)).pairwiseDisjoint (by decide : (2 : ℕ) ≠ 1 + 2)
    |>.le_bot ⟨h, h3⟩)

/-- The double bracket `[α₀, [α₀, α₁]]` lies in the degree-`3` part.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.3.2, pdf p. 486.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem lie_lie_mem_degreePart_three :
    ⁅of ℚ (0 : Fin 2), ⁅of ℚ (0 : Fin 2), of ℚ (1 : Fin 2)⁆⁆ ∈ degreePart ℚ (Fin 2) 3 :=
  lie_mem_degreePart (m := 1) (n := 2) (of_mem_degreePart_one (R := ℚ) (0 : Fin 2))
    (lie_mem_degreePart (m := 1) (n := 1) (of_mem_degreePart_one (R := ℚ) (0 : Fin 2))
      (of_mem_degreePart_one (R := ℚ) (1 : Fin 2)))

/-- The bracket `[α₀, α₁]` of two distinct generators is not zero: its image under the Lie
algebra map to `2 × 2` rational matrices sending `α₀, α₁` to the elementary matrices `E₀₁, E₁₀`
is `E₀₁E₁₀ - E₁₀E₀₁`, whose top left entry is `1`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, §A.3.2, pdf p. 486.
Catalogue: qt-con-degree-k-part-of-the-free-lie-algebra. -/
theorem lie_of_of_ne_zero : ⁅of ℚ (0 : Fin 2), of ℚ (1 : Fin 2)⁆ ≠ 0 := by
  intro h
  have := congrArg (fun z => FreeLieAlgebra.lift ℚ
    (![Matrix.of ![![(0 : ℚ), 1], ![0, 0]], Matrix.of ![![(0 : ℚ), 0], ![1, 0]]]) z 0 0) h
  simp [Ring.lie_def] at this

/-- The bracket map sends `α₀ ⊗ α₁` to the bracket `[α₀, α₁]` in the free Lie algebra.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
theorem bracketMap_single_of :
    (bracketMap ℚ (Fin 2) 1 (Finsupp.single 0 1 ⊗ₜ
      (⟨of ℚ 1, of_mem_degreePart_one 1⟩ : degreePart ℚ (Fin 2) 1)) : FreeLieAlgebra ℚ (Fin 2)) =
      ⁅of ℚ (0 : Fin 2), of ℚ (1 : Fin 2)⁆ := by
  simp

/-- The bracket map does not kill `α₀ ⊗ α₁`, and it is `h ⊗ x ↦ [h, x]`, not `[x, h]`: its value
at `α₀ ⊗ α₁` is not `[α₁, α₀]`.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
theorem bracketMap_single_of_ne :
    bracketMap ℚ (Fin 2) 1 (Finsupp.single 0 1 ⊗ₜ
      (⟨of ℚ 1, of_mem_degreePart_one 1⟩ : degreePart ℚ (Fin 2) 1)) ≠ 0 ∧
    (bracketMap ℚ (Fin 2) 1 (Finsupp.single 0 1 ⊗ₜ
      (⟨of ℚ 1, of_mem_degreePart_one 1⟩ : degreePart ℚ (Fin 2) 1)) : FreeLieAlgebra ℚ (Fin 2)) ≠
      ⁅of ℚ (1 : Fin 2), of ℚ (0 : Fin 2)⁆ := by
  refine ⟨fun h => lie_of_of_ne_zero ?_, fun h => lie_of_of_ne_zero ?_⟩
  · simpa using congrArg Subtype.val h
  · rw [bracketMap_single_of] at h
    have h' : ⁅of ℚ (0 : Fin 2), of ℚ (1 : Fin 2)⁆ = -⁅of ℚ (0 : Fin 2), of ℚ (1 : Fin 2)⁆ :=
      h.trans (lie_skew _ _).symm
    have h2 : (2 : ℚ) • ⁅of ℚ (0 : Fin 2), of ℚ (1 : Fin 2)⁆ = 0 := by
      rw [two_smul]
      nth_rewrite 2 [h']
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Example 4.1, first sentence: the element `α_i ⊗ α_j + α_j ⊗ α_i`, to which, in the source,
a single chord with vertices labelled `i` and `j` is sent, lies in `D_1(H)` by antisymmetry.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
theorem chord_mem_bracketKernel {l : ℕ} (i j : Fin l) :
    Finsupp.single i (1 : ℚ) ⊗ₜ
        (⟨of ℚ j, of_mem_degreePart_one j⟩ : degreePart ℚ (Fin l) 1) +
      Finsupp.single j (1 : ℚ) ⊗ₜ
        (⟨of ℚ i, of_mem_degreePart_one i⟩ : degreePart ℚ (Fin l) 1) ∈
      bracketKernel ℚ (Fin l) 1 := by
  rw [mem_bracketKernel_iff, map_add]
  apply Subtype.ext
  simp only [Submodule.coe_add, coe_bracketMap_tmul, Finsupp.linearCombination_single,
    one_smul, ZeroMemClass.coe_zero]
  rw [← lie_skew (of ℚ j), add_neg_cancel]

/-- Example 4.1, the case `i = j`: the element `2 α_i ⊗ α_i` (the factor `2` is printed), to
which, in the source, the chord labelled `i, i` is sent, lies in `D_1(H)`.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
theorem chord_self_mem_bracketKernel {l : ℕ} (i : Fin l) :
    (2 : ℚ) • (Finsupp.single i (1 : ℚ) ⊗ₜ
        (⟨of ℚ i, of_mem_degreePart_one i⟩ : degreePart ℚ (Fin l) 1)) ∈
      bracketKernel ℚ (Fin l) 1 := by
  rw [mem_bracketKernel_iff]
  apply Subtype.ext
  simp

/-- Example 4.1, second sentence: the element
`α_i ⊗ [α_j, α_k] + α_j ⊗ [α_k, α_i] + α_k ⊗ [α_i, α_j]`, to which, in the source, a `Y`-shaped
diagram with univalent vertices labelled `i, j, k` is sent, lies in `D_2(H)` by the Jacobi
identity. (For `i = j = k` the element is zero.)

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
theorem yShaped_mem_bracketKernel {l : ℕ} (i j k : Fin l) :
    Finsupp.single i (1 : ℚ) ⊗ₜ (⟨⁅of ℚ j, of ℚ k⁆, lie_mem_degreePart (m := 1) (n := 1)
        (of_mem_degreePart_one j) (of_mem_degreePart_one k)⟩ : degreePart ℚ (Fin l) 2) +
      Finsupp.single j (1 : ℚ) ⊗ₜ (⟨⁅of ℚ k, of ℚ i⁆, lie_mem_degreePart (m := 1) (n := 1)
        (of_mem_degreePart_one k) (of_mem_degreePart_one i)⟩ : degreePart ℚ (Fin l) 2) +
      Finsupp.single k (1 : ℚ) ⊗ₜ (⟨⁅of ℚ i, of ℚ j⁆, lie_mem_degreePart (m := 1) (n := 1)
        (of_mem_degreePart_one i) (of_mem_degreePart_one j)⟩ : degreePart ℚ (Fin l) 2) ∈
      bracketKernel ℚ (Fin l) 2 := by
  rw [mem_bracketKernel_iff, map_add, map_add]
  apply Subtype.ext
  simp only [Submodule.coe_add, coe_bracketMap_tmul, Finsupp.linearCombination_single,
    one_smul, ZeroMemClass.coe_zero]
  exact lie_jacobi _ _ _

/-- The chord element `α₀ ⊗ α₁ + α₁ ⊗ α₀` of Example 4.1, at distinct labels, is not zero: the
functional `h ⊗ x ↦ h₀ · φ(x)`, with `φ` the Lie algebra map to `ℚ` sending every generator to
`1`, takes the value `1` on it.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
theorem chord_ne_zero :
    Finsupp.single (0 : Fin 2) (1 : ℚ) ⊗ₜ[ℚ]
        (⟨of ℚ 1, of_mem_degreePart_one 1⟩ : degreePart ℚ (Fin 2) 1) +
      Finsupp.single (1 : Fin 2) (1 : ℚ) ⊗ₜ[ℚ]
        (⟨of ℚ 0, of_mem_degreePart_one 0⟩ : degreePart ℚ (Fin 2) 1) ≠ 0 := by
  intro h
  have := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (Finsupp.lapply 0)
    ((FreeLieAlgebra.lift ℚ (fun _ : Fin 2 => (1 : ℚ))).toLinearMap ∘ₗ
      (degreePart ℚ (Fin 2) 1).subtype))) h
  simp at this

/-- `D_1(H)` is not zero: it holds the non-zero chord element of Example 4.1.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
theorem bracketKernel_one_ne_bot : bracketKernel ℚ (Fin 2) 1 ≠ ⊥ :=
  fun h => chord_ne_zero ((Submodule.eq_bot_iff _).mp h _ (chord_mem_bracketKernel 0 1))

/-- The `Y`-shaped element `α₀ ⊗ [α₁, α₂] + α₁ ⊗ [α₂, α₀] + α₂ ⊗ [α₀, α₁]` of Example 4.1, at
three distinct labels, is not zero: the functional `h ⊗ x ↦ h₀ · ψ(x)₀₀`, with `ψ` the Lie
algebra map to `2 × 2` rational matrices sending `α₀, α₁, α₂` to `0, E₀₁, E₁₀`, takes the value
`1` on it.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
theorem yShaped_ne_zero :
    Finsupp.single (0 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] (⟨⁅of ℚ 1, of ℚ 2⁆,
        lie_mem_degreePart (m := 1) (n := 1) (of_mem_degreePart_one 1)
          (of_mem_degreePart_one 2)⟩ : degreePart ℚ (Fin 3) 2) +
      Finsupp.single (1 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] (⟨⁅of ℚ 2, of ℚ 0⁆,
        lie_mem_degreePart (m := 1) (n := 1) (of_mem_degreePart_one 2)
          (of_mem_degreePart_one 0)⟩ : degreePart ℚ (Fin 3) 2) +
      Finsupp.single (2 : Fin 3) (1 : ℚ) ⊗ₜ[ℚ] (⟨⁅of ℚ 0, of ℚ 1⁆,
        lie_mem_degreePart (m := 1) (n := 1) (of_mem_degreePart_one 0)
          (of_mem_degreePart_one 1)⟩ : degreePart ℚ (Fin 3) 2) ≠ 0 := by
  intro h
  have := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (Finsupp.lapply 0)
    (Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2) ∘ₗ
      (FreeLieAlgebra.lift ℚ ![0, Matrix.of ![![(0 : ℚ), 1], ![0, 0]],
        Matrix.of ![![(0 : ℚ), 0], ![1, 0]]]).toLinearMap ∘ₗ
      (degreePart ℚ (Fin 3) 2).subtype))) h
  simp [Ring.lie_def] at this

/-- `D_2(H)` is not zero: it holds the non-zero `Y`-shaped element of Example 4.1.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
theorem bracketKernel_two_ne_bot : bracketKernel ℚ (Fin 3) 2 ≠ ⊥ :=
  fun h => yShaped_ne_zero ((Submodule.eq_bot_iff _).mp h _ (yShaped_mem_bracketKernel 0 1 2))

/-- A non-example: `α₀ ⊗ α₁` is not in `D_1(H)`, since `[α₀, α₁] ≠ 0`; so `D_1(H)` is not the
whole of `H ⊗ L_1(H)`.

See more: Meilhan, Suzuki, The universal sl₂ invariant and Milnor invariants, §4.2, pdf p. 14.
Catalogue: qt-def-kernel-of-the-lie-bracket-map-d-k-h. -/
theorem single_tmul_not_mem_bracketKernel :
    Finsupp.single (0 : Fin 2) (1 : ℚ) ⊗ₜ
        (⟨of ℚ 1, of_mem_degreePart_one 1⟩ : degreePart ℚ (Fin 2) 1) ∉
      bracketKernel ℚ (Fin 2) 1 := by
  rw [mem_bracketKernel_iff]
  exact bracketMap_single_of_ne.1

end BracketKernelSanity
