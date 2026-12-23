import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.HolonomicLocalization
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExternalFrame
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# External products of modules over differential frames

The tensor product over the ground field of modules over `D` and `D'` is a module over `D ⊗ D'`.
For any such external product the growths add, so the bounds on the characteristic varieties add:
the external product of holonomic modules is holonomic, in particular that of the functions with
a holonomic module, the inverse image along a projection.

## Main results

* `DifferentialFrame.externalModule`: the module structure.
* `DifferentialFrame.HasGrowth.external`: growths add.
* `DifferentialFrame.HasCharDimLE.external`: dimensions of characteristic varieties add.
-/

noncomputable section

open MvPolynomial TensorProduct Module

namespace DifferentialFrame

variable (k D E M N : Type*) [Field k] [Ring D] [Algebra k D] [Ring E] [Algebra k E]
  [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]
  [AddCommGroup N] [Module k N] [Module E N] [IsScalarTower k E N]

/-- The action of `D ⊗ E` on `M ⊗ N`, factor by factor. -/
def externalEnd : D ⊗[k] E →ₐ[k] Module.End k (M ⊗[k] N) :=
  (Module.endTensorEndAlgHom (R := k) (A := k) (M := M) (N := N)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul k k M) (Algebra.lsmul k k N))

/-- The external product as a module over `D ⊗ E`. -/
@[reducible]
def externalModule : Module (D ⊗[k] E) (M ⊗[k] N) :=
  Module.compHom _ (externalEnd k D E M N).toRingHom

theorem externalModule_tmul_smul (P : D) (Q : E) (a : M) (b : N) :
    letI := externalModule k D E M N
    (P ⊗ₜ[k] Q) • (a ⊗ₜ[k] b) = (P • a) ⊗ₜ (Q • b) :=
  rfl

theorem externalModule_isScalarTower :
    letI := externalModule k D E M N
    IsScalarTower k (D ⊗[k] E) (M ⊗[k] N) :=
  letI := externalModule k D E M N
  ⟨fun c x z => LinearMap.congr_fun (map_smul (externalEnd k D E M N) c x) z⟩

variable {k D E M N} {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  {m n : ℕ} {Φ : DifferentialFrame A D m} {Ψ : DifferentialFrame B E n}
  (hΦ : ∀ c, Φ.coeff (algebraMap k A c) = algebraMap k D c)
  (hΨ : ∀ c, Ψ.coeff (algebraMap k B c) = algebraMap k E c)
  {P : Type*} [AddCommGroup P] [Module k P] [Module (D ⊗[k] E) P]
  [IsScalarTower k (D ⊗[k] E) P]
  {μ : M ⊗[k] N →ₗ[k] P} (hμ : Function.Surjective μ)
  (hsmul : ∀ (S : D) (T : E) (a : M) (b : N), (S ⊗ₜ[k] T) • μ (a ⊗ₜ b) = μ ((S • a) ⊗ₜ (T • b)))

include hμ hsmul

omit [IsScalarTower k D M] [IsScalarTower k E N] in
/-- The growth of an external product is the sum of the growths. -/
theorem HasGrowth.external {σ τ : Type*} {g : σ → A} {h : τ → B} {d e : ℕ}
    (hM : Φ.HasGrowth k g M d) (hN : Ψ.HasGrowth k h N e) :
    (prod hΦ hΨ).HasGrowth k
      (Sum.elim (fun s => g s ⊗ₜ[k] (1 : B)) fun t => (1 : A) ⊗ₜ[k] h t) P (d + e) := by
  obtain ⟨F, c, hF, hc⟩ := hM
  obtain ⟨F', c', hF', hc'⟩ := hN
  let G : ℕ → Submodule k P := fun j =>
    LinearMap.range (μ ∘ₗ TensorProduct.map (F j).subtype (F' j).subtype)
  have hG : ∀ {j : ℕ} {a : M} {b : N}, a ∈ F j → b ∈ F' j → μ (a ⊗ₜ b) ∈ G j :=
    fun {j a b} ha hb => ⟨(⟨a, ha⟩ : F j) ⊗ₜ (⟨b, hb⟩ : F' j), rfl⟩
  have hle : ∀ {j : ℕ} {S : Submodule k P},
      (∀ a ∈ F j, ∀ b ∈ F' j, μ (a ⊗ₜ b) ∈ S) → G j ≤ S := fun {j S} h => by
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact h a a.2 b b.2
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hmono : Monotone G := monotone_nat_of_le_succ fun j => hle fun a ha b hb =>
    hG (hF.mono j.le_succ ha) (hF'.mono j.le_succ hb)
  have hleft : ∀ (S : D) (j : ℕ), (∀ a ∈ F j, S • a ∈ F (j + 1)) →
      ∀ z ∈ G j, (S ⊗ₜ[k] (1 : E)) • z ∈ G (j + 1) := fun S j h z hz =>
    hle (S := (G (j + 1)).comap (Algebra.lsmul k k P (S ⊗ₜ[k] (1 : E))))
      (fun a ha b hb => by
        rw [Submodule.mem_comap, Algebra.lsmul_coe]
        simp only [hsmul, one_smul]
        exact hG (h a ha) (hF'.mono j.le_succ hb)) hz
  have hright : ∀ (T : E) (j : ℕ), (∀ b ∈ F' j, T • b ∈ F' (j + 1)) →
      ∀ z ∈ G j, ((1 : D) ⊗ₜ[k] T) • z ∈ G (j + 1) := fun T j h z hz =>
    hle (S := (G (j + 1)).comap (Algebra.lsmul k k P ((1 : D) ⊗ₜ[k] T)))
      (fun a ha b hb => by
        rw [Submodule.mem_comap, Algebra.lsmul_coe]
        simp only [hsmul, one_smul]
        exact hG (hF.mono j.le_succ ha) (h b hb)) hz
  refine ⟨G, c * c', ⟨hmono, fun j => ?_, fun s j z hz => ?_, fun i j z hz => ?_, fun z => ?_⟩,
    fun j => ?_⟩
  · have := hF.finite j; have := hF'.finite j; exact Module.Finite.range _
  · rcases s with s | t
    · simp only [Sum.elim_inl, prod_coeff_tmul, map_one]
      exact hleft _ j (hF.coeff_mem s j) z hz
    · simp only [Sum.elim_inr, prod_coeff_tmul, map_one]
      exact hright _ j (hF'.coeff_mem t j) z hz
  · induction i using Fin.addCases with
    | left i => rw [prod_op_castAdd]; exact hleft _ j (hF.op_mem i j) z hz
    | right i => rw [prod_op_natAdd]; exact hright _ j (hF'.op_mem i j) z hz
  · obtain ⟨w, rfl⟩ := hμ z
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero]; exact zero_mem _⟩
    | tmul a b =>
      obtain ⟨i, hi⟩ := hF.exhaustive a
      obtain ⟨j, hj⟩ := hF'.exhaustive b
      exact ⟨i + j, hG (hF.mono (Nat.le_add_right i j) hi) (hF'.mono (Nat.le_add_left j i) hj)⟩
    | add x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      exact ⟨i + j, by
        rw [map_add]
        exact add_mem (hmono (Nat.le_add_right i j) hi) (hmono (Nat.le_add_left j i) hj)⟩
  · have := hF.finite j; have := hF'.finite j
    refine (LinearMap.finrank_range_le _).trans ?_
    rw [Module.finrank_tensorProduct, pow_add, mul_mul_mul_comm c c']
    exact Nat.mul_le_mul (hc j) (hc' j)

omit [IsScalarTower k D M] [IsScalarTower k E N] [IsScalarTower k (D ⊗[k] E) P] in
/-- An external product of finitely generated modules is finitely generated. -/
theorem finite_external [Module.Finite D M] [Module.Finite E N] :
    Module.Finite (D ⊗[k] E) P := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := D) (M := M)
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := E) (M := N)
  refine ⟨⟨(s ×ˢ t).image fun p => μ (p.1 ⊗ₜ p.2), eq_top_iff.2 fun z hz => ?_⟩⟩
  obtain ⟨w, rfl⟩ := hμ z
  clear hz
  set S := Submodule.span (D ⊗[k] E)
    (((s ×ˢ t).image fun p => μ (p.1 ⊗ₜ p.2) : Finset P) : Set P)
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul a b =>
    have key : ∀ a₀ ∈ s, ∀ b ∈ Submodule.span E (t : Set N), μ (a₀ ⊗ₜ b) ∈ S := by
      intro a₀ ha₀ b hb
      induction hb using Submodule.span_induction with
      | mem b hb => exact Submodule.subset_span (by simpa using ⟨a₀, b, ⟨ha₀, hb⟩, rfl⟩)
      | zero => rw [tmul_zero, map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [tmul_add, map_add]; exact add_mem hx hy
      | smul T x _ hx =>
        have := S.smul_mem ((1 : D) ⊗ₜ T) hx
        rwa [hsmul, one_smul] at this
    have ha : a ∈ Submodule.span D (s : Set M) := hs ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha => exact key a ha b (ht ▸ Submodule.mem_top)
    | zero => rw [zero_tmul, map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_tmul, map_add]; exact add_mem hx hy
    | smul T x _ hx =>
      have := S.smul_mem (T ⊗ₜ (1 : E)) hx
      rwa [hsmul, one_smul] at this

/-- The dimensions of the characteristic varieties of an external product add; with `d = m` and
`e = n`, the external product of holonomic modules is holonomic. -/
theorem HasCharDimLE.external [Algebra.FiniteType k A] [Algebra.FiniteType k B] {d e : ℕ}
    (hM : Φ.HasCharDimLE M d) (hN : Ψ.HasCharDimLE N e) :
    (prod hΦ hΨ).HasCharDimLE P (d + e) := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
  have hs' : Algebra.adjoin k (Set.range ((↑) : s → A)) = ⊤ := by
    rw [Subtype.range_coe_subtype]; exact hs
  have ht' : Algebra.adjoin k (Set.range ((↑) : t → B)) = ⊤ := by
    rw [Subtype.range_coe_subtype]; exact ht
  have hgrowth :=
    (hM.hasGrowth hΦ hs').external hΦ hΨ hμ hsmul (hN.hasGrowth hΨ ht')
  have := hM.1
  have := hN.1
  refine ⟨finite_external hμ hsmul, fun G hG Q _ hQ => le_trans
    (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hQ) (Ideal.Quotient.factor_surjective hQ))
    (hgrowth.ringKrullDim_le (prod_coeff_algebraMap hΦ hΨ) (adjoin_prod_eq_top k hs' ht') hG)⟩

end DifferentialFrame
