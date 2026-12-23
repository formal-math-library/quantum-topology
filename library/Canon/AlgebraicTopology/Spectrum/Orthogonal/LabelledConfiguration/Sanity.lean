import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration
import Canon.Models.CoordinateLines
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Finiteness.Bilinear
import Mathlib.Topology.LocallyConstant.Basic

open scoped TensorProduct InnerProductSpace

noncomputable section

namespace LabelledConfigurationSanity

open Classical in
/-- The configuration in `ℂ` with the whole line at the label `a` (and nothing else). -/
def pointConfig {A : Type*} (a₀ a : A) : OrthogonalConfiguration ℂ A a₀ where
  space b := if b = a ∧ b ≠ a₀ then ⊤ else ⊥
  space_basepoint := if_neg fun h => h.2 rfl
  pairwise_isOrtho b c hbc := by
    dsimp only
    split_ifs with h1 h2
    · exact absurd (h1.1.trans h2.1.symm) hbc
    · exact Submodule.isOrtho_bot_right
    · exact Submodule.isOrtho_bot_left
    · exact Submodule.isOrtho_bot_left
  finiteDimensional_iSup := inferInstance

/-- Non-instance: no configuration in `ℂ` puts the whole line at two different labels. Catches a
structure that forgets pairwise orthogonality (subspaces merely given, or merely independent).
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem not_exists_top_top :
    ¬ ∃ E : OrthogonalConfiguration ℂ (Option (Fin 2)) none,
      E.space (some 0) = ⊤ ∧ E.space (some 1) = ⊤ := by
  rintro ⟨E, h0, h1⟩
  have h : E.space (some 0) ⟂ E.space (some 1) :=
    E.pairwise_isOrtho (show (some 0 : Option (Fin 2)) ≠ some 1 by decide)
  rw [h0, h1] at h
  have := h.inner_eq (u := (1 : ℂ)) (v := 1) trivial trivial
  simp at this

/-- Degenerate case: `C(U, {a₀})` is a single point. Catches a structure without the condition
that the subspace at the basepoint is zero. Catalogue:
ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem subsingleton_unit {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] :
    Subsingleton (LabelledConfiguration U Unit ()) :=
  ⟨fun E F => OrthogonalConfiguration.ext <| funext fun _ =>
    E.space_basepoint.trans F.space_basepoint.symm⟩

/-- Collapsing `2₊ → 1₊` sums the labelled subspaces, so the line at `1` survives as the
whole line. Catches a `map` that discards the spaces or keeps only the basepoint.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem map_collapse_space :
    ((pointConfig none (some 0)).map (b₀ := (none : Option Unit)) (Option.map fun _ => ())).space
      (some ()) = ⊤ := by
  simp only [OrthogonalConfiguration.map]
  rw [if_neg (Option.some_ne_none _)]
  refine le_antisymm le_top (le_iSup_of_le ⟨some 0, rfl⟩ ?_)
  simp [pointConfig]

/-- The topology of `C(U, A)` makes each orthogonal projection `E ↦ P_{Eₐ}` continuous. Catches
the indiscrete (or any coarser than Grassmannian) topology.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem continuous_projection {U A : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (a₀ a : A) : Continuous fun E : OrthogonalConfiguration U A a₀ => E.projection a := by
  refine continuous_iSup_dom.2 fun W => continuous_coinduced_dom.2 ?_
  exact @Continuous.comp _ _ _
    (TopologicalSpace.induced (fun E a => E.1.projection a) inferInstance) _ _
    (fun E : {E : OrthogonalConfiguration U A a₀ // ∀ b, E.space b ≤ W.1} => fun b =>
      E.1.projection b) (fun p : A → U →L[ℂ] U => p a) (continuous_apply a) continuous_induced_dom

/-- `P_{Eₐ}` lands in the labelled subspace `Eₐ`. Catches the projection onto the orthogonal
complement. Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem projection_apply_mem {U A : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {a₀ : A}
    (E : OrthogonalConfiguration U A a₀) (a : A) (x : U) : E.projection a x ∈ E.space a := by
  have := E.finiteDimensional_iSup
  have : FiniteDimensional ℂ (E.space a) := Submodule.finiteDimensional_of_le (le_iSup E.space a)
  have := FiniteDimensional.complete ℂ (E.space a)
  exact Submodule.starProjection_apply_mem _ x

/-- `P_{Eₐ}` is the identity on `Eₐ`. Catches the projection onto the orthogonal complement, or a
zero map. Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem projection_apply_eq_self {U A : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {a₀ : A} (E : OrthogonalConfiguration U A a₀) (a : A) {x : U} (hx : x ∈ E.space a) :
    E.projection a x = x := by
  have := E.finiteDimensional_iSup
  have : FiniteDimensional ℂ (E.space a) := Submodule.finiteDimensional_of_le (le_iSup E.space a)
  have := FiniteDimensional.complete ℂ (E.space a)
  exact Submodule.starProjection_eq_self_iff.2 hx

/-- Degenerate case: the projection onto a zero labelled subspace is zero. Catches the projection
onto the complement (which would be the identity).
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem projection_eq_zero {U A : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {a₀ : A}
    (E : OrthogonalConfiguration U A a₀) (a : A) (h : E.space a = ⊥) : E.projection a = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hmem := projection_apply_mem E a x
  rw [h] at hmem
  exact (Submodule.mem_bot ℂ).1 hmem

/-- For distinct non-basepoint labels `kᵢ`, `[E₁,…,Eₙ; k₁,…,kₙ]` has `Eᵢ` at `kᵢ`. Catches
`mk'` attaching the labels in the wrong order or to the wrong subspaces.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem mk'_space {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (k₀ : K) {n : ℕ}
    (k : Fin n → K) (hk : Function.Injective k) (hk₀ : ∀ i, k i ≠ k₀)
    (E : OrthogonalConfiguration U (Option (Fin n)) none) (i : Fin n) :
    (LabelledConfiguration.mk' k₀ k E).space (k i) = E.space (some i) := by
  simp only [LabelledConfiguration.mk', OrthogonalConfiguration.map]
  rw [if_neg (hk₀ i)]
  refine le_antisymm (iSup_le fun ⟨o, ho⟩ => ?_) (le_iSup_of_le ⟨some i, rfl⟩ le_rfl)
  cases o with
  | none => exact absurd ho.symm (hk₀ i)
  | some j =>
    have : j = i := hk ho
    subst this
    exact le_rfl

/-- A labelled subspace moves continuously with its label: `k ↦ [E; k]` is continuous. Catches
the product-of-Grassmannians topology on `K`-indexed configurations (which ignores the topology of
`K`) in place of the coend quotient topology.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem continuous_mk'_const {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [TopologicalSpace K] (k₀ : K) (E : OrthogonalConfiguration U (Option (Fin 1)) none) :
    Continuous fun k : K => LabelledConfiguration.mk' k₀ (fun _ : Fin 1 => k) E := by
  have h : Continuous fun p : Σ n : ℕ, (Fin n → K) ×
      OrthogonalConfiguration U (Option (Fin n)) none =>
      LabelledConfiguration.mk' k₀ p.2.1 p.2.2 := continuous_coinduced_rng
  exact h.comp (f := fun k : K => (⟨1, (fun _ => k, E)⟩ : Σ n : ℕ, (Fin n → K) ×
    OrthogonalConfiguration U (Option (Fin n)) none))
    (continuous_sigmaMk.comp ((continuous_pi fun _ => continuous_id).prodMk continuous_const))

/-- In `ℂ ⊗ ℂ`, `[ℂ; true] · [ℂ; true] = [ℂ ⊗ ℂ; true ∧ true]` for the pairing `∧` on
`({false, true}, false)`. Catches a product labelled by `μ(k, l₀)` (which here is the basepoint),
a `tensor` that drops the subspaces, and a `map` that discards them.
Catalogue: ht-con-multiplication-and-associativity-commutativity-for-labelled. -/
theorem mul_pointConfig_space :
    (LabelledConfiguration.mul false (· && ·) (pointConfig false true)
      (pointConfig false true)).space true = ⊤ := by
  simp only [LabelledConfiguration.mul, OrthogonalConfiguration.map]
  rw [if_neg (by decide : ¬ (true = false))]
  refine le_antisymm le_top (le_iSup_of_le ⟨(true, true), rfl⟩ ?_)
  simp [OrthogonalConfiguration.tensor, pointConfig, TensorProduct.map₂_mk_top_top_eq_top]

/-- Degenerate case: multiplying by the basepoint gives the basepoint (the product factors through
the smash product). Catches a basepoint `empty` that is not the zero configuration.
Catalogue: ht-con-multiplication-and-associativity-commutativity-for-labelled. -/
theorem mul_empty {U V K L M : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (k₀ : K) (l₀ : L) (m₀ : M) (μ : K → L → M)
    (E : LabelledConfiguration U K k₀) :
    LabelledConfiguration.mul m₀ μ E (OrthogonalConfiguration.empty (a₀ := l₀) :
      LabelledConfiguration V L l₀) = OrthogonalConfiguration.empty := by
  refine OrthogonalConfiguration.ext (funext fun m => ?_)
  simp [LabelledConfiguration.mul, OrthogonalConfiguration.map, OrthogonalConfiguration.tensor,
    OrthogonalConfiguration.empty]

/-- Degenerate case: the basepoint times anything is the basepoint, the other half of the wedge
`C(U, K) ∨ C(V, L)` (with `mul_empty`, the product factors through the smash product). Catches a
`mul` that keeps the right factor when the left one is empty.
Catalogue: ht-con-multiplication-and-associativity-commutativity-for-labelled. -/
theorem empty_mul {U V K L M : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (k₀ : K) (l₀ : L) (m₀ : M) (μ : K → L → M)
    (F : LabelledConfiguration V L l₀) :
    LabelledConfiguration.mul m₀ μ (OrthogonalConfiguration.empty (a₀ := k₀) :
      LabelledConfiguration U K k₀) F = OrthogonalConfiguration.empty := by
  refine OrthogonalConfiguration.ext (funext fun m => ?_)
  simp [LabelledConfiguration.mul, OrthogonalConfiguration.map, OrthogonalConfiguration.tensor,
    OrthogonalConfiguration.empty]

/-- Degenerate case: the empty configuration goes to the identity. Catches `ψ = ∑ λ P_{E_λ}`
(zero, not the identity, off the labelled subspaces) and a non-zero basepoint `empty`.
Catalogue: ht-con-map-s-c-c-u-identifying-configurations-with-unitary-transfor. -/
theorem toOperator_empty {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] :
    LabelledConfiguration.toOperator (OrthogonalConfiguration.empty :
      LabelledConfiguration U Circle 1) = 1 := by
  simp only [LabelledConfiguration.toOperator]
  rw [finsum_eq_zero_of_forall_eq_zero fun z => by
    rw [projection_eq_zero _ z rfl, smul_zero], add_zero]

/-- The whole line of `ℂ` labelled by `λ ∈ S(ℂ)`, `λ ≠ 1`, goes to multiplication by `λ`.
Catches a sign or conjugation slip (`1 - λ`, `λ⁻¹`) and the identity-free `∑ λ P_{E_λ}`.
Catalogue: ht-con-map-s-c-c-u-identifying-configurations-with-unitary-transfor. -/
theorem toOperator_pointConfig (z : Circle) (hz : z ≠ 1) :
    LabelledConfiguration.toOperator (pointConfig 1 z : LabelledConfiguration ℂ Circle 1) =
      (z : ℂ) • 1 := by
  simp only [LabelledConfiguration.toOperator]
  rw [finsum_eq_single _ z fun w hw => by
    rw [projection_eq_zero _ w (by simp [pointConfig, hw]), smul_zero]]
  have hP : (pointConfig 1 z).projection z = 1 := by
    refine ContinuousLinearMap.ext fun x => ?_
    exact projection_apply_eq_self _ z (by simp [pointConfig, hz])
  rw [hP, sub_smul, one_smul, add_sub_cancel]

/-- `Sym(V)` is a commutative `ℂ`-algebra with `Sym⁰(V) = ℂ` and `Sym¹(V) = V`, that is,
multiplication commutes and `algebraMap ℂ` and `ι` are injective. Catches a noncommutative
algebra (the tensor algebra) and a quotient that collapses the scalars or the generators.
Catalogue: ht-def-symmetric-algebra. -/
theorem symmetricAlgebra_test {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    (∀ a b : SymmetricAlgebra ℂ V, a * b = b * a) ∧
      Function.Injective (algebraMap ℂ (SymmetricAlgebra ℂ V)) ∧
      Function.Injective (SymmetricAlgebra.ι ℂ V) := by
  refine ⟨mul_comm, (SymmetricAlgebra.algebraMap_leftInverse V).injective, ?_⟩
  intro x y hxy
  have := congrArg (SymmetricAlgebra.lift (innerₛₗ ℂ (x - y))) hxy
  simp only [SymmetricAlgebra.lift_ι_apply] at this
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right, sub_eq_zero]
  exact this

/-- The permanent normalisation (Schwede, GHT Prop. 6.3.8), `⟨vⁿ, wⁿ⟩ = n! ⟨v, w⟩ⁿ` in
`Symⁿ(V)` for every `n`. It evaluates the form on powers only; that `Sym⁰ = ℂ` and `Sym¹ = V`
`symmetricAlgebra_test`. Catches the `1/n!` (quotient) normalisation.
Catalogue: ht-def-symmetric-algebra. -/
theorem form_pow {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (h : SymmetricAlgebra.HermitianForm V) (v w : V) (n : ℕ) :
    h.form (SymmetricAlgebra.ι ℂ V v ^ n) (SymmetricAlgebra.ι ℂ V w ^ n) =
      (n.factorial : ℂ) * ⟪v, w⟫_ℂ ^ n := by
  have := h.form_prod_ι n n (fun _ => v) (fun _ => w)
  simp only [dite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, Fintype.card_perm, nsmul_eq_mul] at this
  exact this

/-- Consequence of the law for any `h` (conditional: no `HermitianForm` on `ℂ²` is constructed here),
separating the normalisations: `‖e₀ · e₁‖² = 1` in `Sym²(ℂ²)`, equal to
`‖e₀ ⊗ e₁‖² = ‖e₀‖² ‖e₁‖²` in `Sym¹ ⊗ Sym¹`, as the isometry `Sym(V) ⊗ Sym(W) ≅ Sym(V ⊕ W)`
requires (the `1/n!` normalisation gives `1/2`). Catalogue: ht-def-symmetric-algebra. -/
theorem form_e0e1 (h : SymmetricAlgebra.HermitianForm (EuclideanSpace ℂ (Fin 2))) :
    h.form (SymmetricAlgebra.ι ℂ _ (EuclideanSpace.single 0 1) *
        SymmetricAlgebra.ι ℂ _ (EuclideanSpace.single 1 1))
      (SymmetricAlgebra.ι ℂ _ (EuclideanSpace.single 0 1) *
        SymmetricAlgebra.ι ℂ _ (EuclideanSpace.single 1 1)) = 1 := by
  have := h.form_prod_ι 2 2 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [this, dif_pos trivial,
    show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide)]
  simp [EuclideanSpace.inner_single_left, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- Symmetric powers of different degrees are orthogonal: `⟨1, w⟩ = 0` for `w ∈ Sym¹(V)`. Catches
a law without the degree condition `δ_{nm}`. Catalogue: ht-def-symmetric-algebra. -/
theorem form_one_ι {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (h : SymmetricAlgebra.HermitianForm V) (w : V) :
    h.form 1 (SymmetricAlgebra.ι ℂ V w) = 0 := by
  simpa using h.form_prod_ι 0 1 Fin.elim0 (fun _ => w)

/-- The Hermitian form on `Sym(0) = ℂ`, `⟨p, q⟩ = conj (ε p) · ε q`. -/
def zeroHermitianForm : SymmetricAlgebra.HermitianForm (EuclideanSpace ℂ (Fin 0)) where
  form := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun p q => starRingEnd ℂ (SymmetricAlgebra.algebraMapInv p) * SymmetricAlgebra.algebraMapInv q)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring)
  form_prod_ι n m v w := by
    have hv : ∀ i, v i = 0 := fun _ => Subsingleton.elim _ _
    have hw : ∀ j, w j = 0 := fun _ => Subsingleton.elim _ _
    simp only [LinearMap.mk₂'ₛₗ_apply, hv, hw,
      inner_zero_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rcases n with _ | n <;> rcases m with _ | m <;> simp

/-- Non-vacuity: the laws of `SymmetricAlgebra.HermitianForm` are consistent (`V = 0`), and there
`⟨1, 1⟩ = 1`. Catches an inconsistent law (for instance a wrong normalisation at `n = 0`).
Catalogue: ht-def-symmetric-algebra. -/
theorem zeroHermitianForm_one_one : zeroHermitianForm.form 1 1 = 1 := by
  simp [zeroHermitianForm]

/-- The algebra map `Sym(ℂ) → ℂ[X]`, `ι c ↦ c X`. -/
def toPoly_prepWitness : SymmetricAlgebra ℂ ℂ →ₐ[ℂ] Polynomial ℂ :=
  SymmetricAlgebra.lift (LinearMap.toSpanSingleton ℂ (Polynomial ℂ) Polynomial.X)

/-- A monomial `v₁⋯vₙ` of `Sym(ℂ)` goes to `(∏ vᵢ) Xⁿ`. -/
theorem toPoly_prod_ι_prepWitness (n : ℕ) (v : Fin n → ℂ) :
    toPoly_prepWitness (∏ i, SymmetricAlgebra.ι ℂ ℂ (v i)) =
      Polynomial.monomial n (∏ i, v i) := by
  rw [map_prod]
  simp only [toPoly_prepWitness, SymmetricAlgebra.lift_ι_apply, LinearMap.toSpanSingleton_apply,
    Polynomial.smul_eq_C_mul, Finset.prod_mul_distrib, ← map_prod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Polynomial.C_mul_X_pow_eq_monomial]

/-- The sesquilinear pairing `⟨p, q⟩ = ∑ₖ k! conj (pₖ) qₖ` on `ℂ[X]`, read on `Sym(ℂ)`. -/
def fockPair_prepWitness (p q : SymmetricAlgebra ℂ ℂ) : ℂ :=
  (toPoly_prepWitness q).sum fun k b =>
    (k.factorial : ℂ) * (starRingEnd ℂ ((toPoly_prepWitness p).coeff k) * b)

/-- Inhabitant: the Hermitian form on `Sym(ℂ)` with `⟨Xⁿ, Xᵐ⟩ = δₙₘ n!`, the permanent
normalisation of Schwede's Proposition 6.3.8 (GHT p. 630) for `V = ℂ`, pulled back along
`Sym(ℂ) → ℂ[X]`, `ι c ↦ c X`. Here `V = ℂ ≠ 0`: the degree condition `δₙₘ` and the factor `n!` are
exercised in every degree, but `dim V = 1` makes all `n!` summands of the permanent equal, so the
sum over `σ` is exercised only in collapsed form.
Catalogue: ht-def-symmetric-algebra. -/
def fockForm_prepWitness : SymmetricAlgebra.HermitianForm ℂ where
  form := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) fockPair_prepWitness
    (fun p₁ p₂ q => by
      simp only [fockPair_prepWitness, Polynomial.sum_def]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [map_add, Polynomial.coeff_add, add_mul, mul_add])
    (fun c p q => by
      simp only [fockPair_prepWitness, Polynomial.sum_def, map_smul, Polynomial.coeff_smul,
        smul_eq_mul, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun p q₁ q₂ => by
      simp only [fockPair_prepWitness, map_add]
      exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => by ring)
    (fun c p q => by
      simp only [fockPair_prepWitness, map_smul]
      rw [Polynomial.sum_smul_index _ _ _ fun _ => by simp]
      simp only [Polynomial.sum_def, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)
  form_prod_ι n m v w := by
    simp only [LinearMap.mk₂'ₛₗ_apply, fockPair_prepWitness, toPoly_prod_ι_prepWitness]
    rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.coeff_monomial]
    split_ifs with h
    · subst h
      simp only [RCLike.inner_apply', Fin.cast_eq_self, Finset.prod_mul_distrib, map_prod]
      simp only [fun σ : Equiv.Perm (Fin n) => Equiv.prod_comp σ w, Finset.sum_const,
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    · simp

/-- `form_pow` at `fockForm_prepWitness`, `n = 2`: `⟨X², X²⟩ = 2` in `Sym²(ℂ)`; it holds of every
`HermitianForm ℂ`. Case `k = 1` of Schwede, Global homotopy theory, printed p. 631, pdf p. 648;
the family `eᵢ·eⱼ` is empty at `k = 1`.
Catalogue: ht-def-symmetric-algebra. -/
theorem fockForm_prepWitness_sq :
    fockForm_prepWitness.form (SymmetricAlgebra.ι ℂ ℂ 1 ^ 2)
      (SymmetricAlgebra.ι ℂ ℂ 1 ^ 2) = 2 := by
  rw [form_pow]
  norm_num [Nat.factorial]

/-- `fockPair_prepWitness` as a finite sum `∑ₖ k! conj (pₖ) qₖ` over the union of the two
supports. -/
theorem fockPair_prepWitness_eq_sum (p q : SymmetricAlgebra ℂ ℂ) :
    fockPair_prepWitness p q =
      ∑ k ∈ (toPoly_prepWitness p).support ∪ (toPoly_prepWitness q).support,
        (k.factorial : ℂ) *
          (starRingEnd ℂ ((toPoly_prepWitness p).coeff k) * (toPoly_prepWitness q).coeff k) :=
  Polynomial.sum_eq_of_subset _ (fun _ => by simp) Finset.subset_union_right

/-- Conjugate symmetry of `fockForm_prepWitness`: `⟨q, p⟩ = conj ⟨p, q⟩`, a property of an inner
product that the structure does not demand.
Catalogue: ht-def-symmetric-algebra. -/
theorem fockForm_prepWitness_conj (p q : SymmetricAlgebra ℂ ℂ) :
    starRingEnd ℂ (fockForm_prepWitness.form p q) = fockForm_prepWitness.form q p := by
  simp only [fockForm_prepWitness, LinearMap.mk₂'ₛₗ_apply, fockPair_prepWitness_eq_sum,
    map_sum, Finset.union_comm (toPoly_prepWitness p).support]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [map_mul, map_natCast, Complex.conj_conj]
  ring

open scoped ComplexOrder in
/-- Positivity of `fockForm_prepWitness`: `⟨p, p⟩ ≥ 0` (in the order of `ℂ`), a property of an
inner product that the structure does not demand.
Catalogue: ht-def-symmetric-algebra. -/
theorem fockForm_prepWitness_nonneg (p : SymmetricAlgebra ℂ ℂ) :
    0 ≤ fockForm_prepWitness.form p p := by
  simp only [fockForm_prepWitness, LinearMap.mk₂'ₛₗ_apply, fockPair_prepWitness, Polynomial.sum_def]
  refine Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) ?_
  rw [Complex.conj_mul']
  exact_mod_cast sq_nonneg ‖(toPoly_prepWitness p).coeff k‖

/-- The form `zeroHermitianForm` vanishes on `ι v ^ 2` (every `v` being zero when `V = 0`).
Catalogue: ht-def-symmetric-algebra. -/
theorem zeroHermitianForm_sq (v w : EuclideanSpace ℂ (Fin 0)) :
    zeroHermitianForm.form (SymmetricAlgebra.ι ℂ _ v ^ 2) (SymmetricAlgebra.ι ℂ _ w ^ 2) = 0 := by
  rw [Subsingleton.elim v 0, map_zero, zero_pow two_ne_zero, map_zero, LinearMap.zero_apply]

/-- The coordinate configuration of `ℂⁿ`: the line `ℂ eᵢ` labelled `i` for each `i < n`, and the
zero subspace at the basepoint `none` of `n₊ = (Option (Fin n), none)`.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
def coordConfig (n : ℕ) :
    OrthogonalConfiguration (EuclideanSpace ℂ (Fin n)) (Option (Fin n)) none where
  space := CoordinateLines.coordSpace n
  space_basepoint := CoordinateLines.coordSpace_none n
  pairwise_isOrtho := CoordinateLines.coordSpace_isOrtho n
  finiteDimensional_iSup := inferInstance

/-- Inhabitant: the two coordinate lines `ℂ e₀ ⟂ ℂ e₁` of `ℂ²` labelled by `2₊ = {∗, 0, 1}`, a
point of `C(ℂ², 2₊)` away from the basepoint. The source prints no particular point; it only
defines the space. `finiteDimensional_iSup` is idle here, `U = ℂ²` being finite-dimensional.
Source (definition): Schwede, Global homotopy theory, Construction 6.3.1, p. 628.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
def coordLines : OrthogonalConfiguration (EuclideanSpace ℂ (Fin 2)) (Option (Fin 2)) none :=
  coordConfig 2

/-- By `rfl`, `coordLines` carries the coordinate line `ℂ eᵢ` at the label `some i`.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem coordLines_space_some (i : Fin 2) :
    coordLines.space (some i) = ℂ ∙ EuclideanSpace.single i 1 := rfl

/-- The orthogonality clause is in earnest at `coordLines`: both labelled subspaces are nonzero
(the content); their orthogonality is the field `pairwise_isOrtho` read back.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem coordLines_isOrtho_ne_bot :
    coordLines.space (some 0) ⟂ coordLines.space (some 1) ∧
      coordLines.space (some 0) ≠ ⊥ ∧ coordLines.space (some 1) ≠ ⊥ :=
  ⟨coordLines.pairwise_isOrtho (by decide), CoordinateLines.coordSpace_some_ne_bot 2 0,
    CoordinateLines.coordSpace_some_ne_bot 2 1⟩

/-- The source's formula for the induced map, evaluated at the term (a definition in the source,
not a theorem; it does not use orthogonality): the based map `2₊ → 1₊` sending both labels to the
one label sends `coordLines` to the sum `F = ℂ e₀ ⊕ ℂ e₁`, the whole of `ℂ²`.
See more: Schwede, Global homotopy theory, Construction 6.3.1, printed p. 628, pdf p. 645.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem coordLines_map_collapse :
    (coordLines.map (b₀ := (none : Option Unit)) (Option.map fun _ => ())).space (some ()) =
      ⊤ := by
  simp only [OrthogonalConfiguration.map]
  rw [if_neg (Option.some_ne_none _)]
  exact CoordinateLines.iSup_coordSpace_collapse 2

/-- Degenerate term: the basepoint of `C(ℂ², 2₊)`, where every labelled subspace is zero.
See more: Schwede, Global homotopy theory, Construction 6.3.1, printed p. 628, pdf p. 645.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
def coordLinesEmpty :
    OrthogonalConfiguration (EuclideanSpace ℂ (Fin 2)) (Option (Fin 2)) none :=
  OrthogonalConfiguration.empty

/-- `coordLines` is not the basepoint `coordLinesEmpty`. A one-line configuration passes this too;
it is separated by `coordLines_isOrtho_ne_bot` (both lines nonzero) and `coordLines_map_collapse`
(`⊤`, not a line).
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem coordLines_ne_empty : coordLines ≠ coordLinesEmpty := fun h =>
  coordLines_isOrtho_ne_bot.2.1 (congrArg (fun E => E.space (some 0)) h)

/-- `P_{Eₐ}` vanishes on the subspace at another label `b ≠ a`. Catches a projection that ignores
orthogonality. Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem projection_apply_eq_zero {U A : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {a₀ : A} (E : OrthogonalConfiguration U A a₀) {a b : A} (hab : a ≠ b) {x : U}
    (hx : x ∈ E.space b) : E.projection a x = 0 := by
  have := E.finiteDimensional_iSup
  have : FiniteDimensional ℂ (E.space a) := Submodule.finiteDimensional_of_le (le_iSup E.space a)
  have := FiniteDimensional.complete ℂ (E.space a)
  exact (Submodule.starProjection_apply_eq_zero_iff _).2 ((E.pairwise_isOrtho hab).symm.le hx)

/-- `P_{Eₐ}` vanishes on every vector orthogonal to `Eₐ`, not only on the other labelled
subspaces: with `projection_apply_eq_self` it is the orthogonal projection and no other idempotent
onto `Eₐ`. Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem projection_apply_eq_zero_of_mem_orthogonal {U A : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] {a₀ : A} (E : OrthogonalConfiguration U A a₀) (a : A) {x : U}
    (hx : x ∈ (E.space a)ᗮ) : E.projection a x = 0 := by
  have := E.finiteDimensional_iSup
  have : FiniteDimensional ℂ (E.space a) := Submodule.finiteDimensional_of_le (le_iSup E.space a)
  have := FiniteDimensional.complete ℂ (E.space a)
  exact (Submodule.starProjection_apply_eq_zero_iff _).2 hx

/-- The eigenspace description of Schwede, Global homotopy theory, Remark 6.3.3 (printed p. 629,
pdf p. 646), checked at `coordLines`: labelling the two lines by distinct `z₀, z₁ ∈ S(ℂ)` away
from `1`, `ψ` (labels in `Circle` directly, not through the Remark's Cayley transform) has `eᵢ`
as an eigenvector for the eigenvalue `zᵢ`. The proof uses the orthogonality of the two lines
(through `projection_apply_eq_zero`).
Catalogue: ht-con-map-s-c-c-u-identifying-configurations-with-unitary-transfor. -/
theorem coordLines_toOperator (z : Fin 2 → Circle) (hz : Function.Injective z)
    (hz1 : ∀ i, z i ≠ 1) (i : Fin 2) :
    LabelledConfiguration.toOperator (LabelledConfiguration.mk' 1 z coordLines)
        (EuclideanSpace.single i 1) = (z i : ℂ) • EuclideanSpace.single i 1 := by
  classical
  set E := LabelledConfiguration.mk' 1 z coordLines with hE
  have hsp (j : Fin 2) : E.space (z j) = ℂ ∙ EuclideanSpace.single j 1 :=
    mk'_space 1 z hz hz1 coordLines j
  have hbot (w : Circle) (hw : ∀ j, z j ≠ w) : E.projection w = 0 := by
    refine projection_eq_zero E w ?_
    simp only [hE, LabelledConfiguration.mk', OrthogonalConfiguration.map]
    split_ifs
    · rfl
    refine iSup_eq_bot.2 fun ⟨o, ho⟩ => ?_
    cases o with
    | none => rfl
    | some j => exact absurd ho (hw j)
  have hsum : (∑ᶠ w : Circle, ((w : ℂ) - 1) • E.projection w) =
      ∑ j, ((z j : ℂ) - 1) • E.projection (z j) := by
    rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image z), Finset.sum_image
      fun a _ b _ h => hz h]
    intro w hw
    by_contra h
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, not_exists] at h
    exact hw (by simp [hbot w h])
  have hmem (j : Fin 2) : EuclideanSpace.single j (1 : ℂ) ∈ E.space (z j) := by
    rw [hsp]; exact Submodule.mem_span_singleton_self _
  rw [LabelledConfiguration.toOperator, hsum, Fin.sum_univ_two]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · simp [projection_apply_eq_self E _ (hmem 0),
      projection_apply_eq_zero E (hz.ne (by decide : (1 : Fin 2) ≠ 0)) (hmem 0), sub_smul]
  · simp [projection_apply_eq_self E _ (hmem 1),
      projection_apply_eq_zero E (hz.ne (by decide : (0 : Fin 2) ≠ 1)) (hmem 1), sub_smul]

/-- Non-instance: no configuration in `ℂ²` puts the line `ℂ e₀` at both labels `0` and `1`. The
family with `ℂ e₀` at both labels is zero at the basepoint and has finite-dimensional sum, so it
fails the orthogonality clause only.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem not_exists_line_line :
    ¬ ∃ E : OrthogonalConfiguration (EuclideanSpace ℂ (Fin 2)) (Option (Fin 2)) none,
      E.space (some 0) = ℂ ∙ EuclideanSpace.single 0 1 ∧
        E.space (some 1) = ℂ ∙ EuclideanSpace.single 0 1 := by
  rintro ⟨E, h0, h1⟩
  have h : E.space (some 0) ⟂ E.space (some 1) :=
    E.pairwise_isOrtho (show (some 0 : Option (Fin 2)) ≠ some 1 by decide)
  rw [h0, h1] at h
  have := h.inner_eq (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _)
  simp at this

/-- The two coordinate lines `ℂ e₀ ⟂ ℂ e₁` inside the infinite-dimensional Hilbert space
`ℓ²(ℕ, ℂ)`, labelled by `2₊`: here `finiteDimensional_iSup` is proved, not inherited from the
ambient space. That `ℓ²` is infinite-dimensional is not formalized here.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
def ell2Lines : OrthogonalConfiguration (lp (fun _ : ℕ => ℂ) 2) (Option (Fin 2)) none where
  space := CoordinateLines.ell2Space
  space_basepoint := CoordinateLines.ell2Space_none
  pairwise_isOrtho := CoordinateLines.ell2Space_isOrtho
  finiteDimensional_iSup := CoordinateLines.finiteDimensional_iSup_ell2Space

/-- Both labelled lines of `ell2Lines` are nonzero.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem ell2Lines_ne_bot : ell2Lines.space (some 0) ≠ ⊥ ∧ ell2Lines.space (some 1) ≠ ⊥ :=
  ⟨CoordinateLines.ell2Space_some_ne_bot 0, CoordinateLines.ell2Space_some_ne_bot 1⟩

/-- Every member of a configuration is finite-dimensional, as the source asks of each `E_a`: it
lies in the finite-dimensional span of all the members.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem finiteDimensional_space {U A : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {a₀ : A} (E : OrthogonalConfiguration U A a₀) (a : A) : FiniteDimensional ℂ (E.space a) :=
  have := E.finiteDimensional_iSup
  Submodule.finiteDimensional_of_le (le_iSup E.space a)

/-- `ℓ²(ℕ, ℂ)` is infinite-dimensional, its unit vectors being pairwise orthogonal and
nonzero. -/
theorem not_finiteDimensional_ell2 : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) := by
  intro h
  have hli : LinearIndependent ℂ
      (fun i : ℕ => (lp.single 2 i (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2)) := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) (fun i h0 => ?_) fun i j hij => ?_
    · have := congrArg (fun f : lp (fun _ : ℕ => ℂ) 2 => f i) h0
      simp at this
    · show ⟪(lp.single 2 i (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2), lp.single 2 j (1 : ℂ)⟫_ℂ = 0
      have h1 : (lp.single 2 j (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) i = 0 :=
        lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 j (1 : ℂ) hij
      rw [lp.inner_single_left, h1, inner_zero_right]
  have := hli.finite
  exact not_finite ℕ

/-- Non-instance: in the infinite-dimensional `ℓ²(ℕ, ℂ)` no configuration on `1₊` has the whole
space for its member, a member being finite-dimensional. A structure that asks only for finitely
many nonzero members, of any dimension, has this one.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem not_exists_top_ell2 :
    ¬ ∃ E : OrthogonalConfiguration (lp (fun _ : ℕ => ℂ) 2) (Option Unit) none,
      E.space (some ()) = ⊤ := by
  rintro ⟨E, hE⟩
  have h := finiteDimensional_space E (some ())
  rw [hE] at h
  exact not_finiteDimensional_ell2 (Module.Finite.equiv Submodule.topEquiv)

/-- The underlying space of the Γ-space: the points of `C(U, 1₊)` are the finite-dimensional
subspaces of `U`, the union over `n ≥ 0` of the Grassmannians `Grₙ(U)`, through `E ↦ E₁`.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem exists_equiv_finiteDimensional_submodule {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] :
    ∃ e : OrthogonalConfiguration U (Option Unit) none ≃
        {W : Submodule ℂ U // FiniteDimensional ℂ W},
      ∀ E, (e E : Submodule ℂ U) = E.space (some ()) := by
  refine ⟨{ toFun := fun E => ⟨E.space (some ()), finiteDimensional_space E _⟩
            invFun := fun W =>
              { space := fun o => o.elim ⊥ fun _ => W.1
                space_basepoint := rfl
                pairwise_isOrtho := fun a b hab => by
                  cases a with
                  | none => exact Submodule.isOrtho_bot_left
                  | some i =>
                    cases b with
                    | none => exact Submodule.isOrtho_bot_right
                    | some j => exact absurd rfl hab
                finiteDimensional_iSup := by
                  have := W.2
                  refine Submodule.finiteDimensional_of_le (S₂ := W.1) (iSup_le fun o => ?_)
                  cases o with
                  | none => exact bot_le
                  | some _ => exact le_rfl }
            left_inv := fun E => by
              refine OrthogonalConfiguration.ext (funext fun o => ?_)
              cases o with
              | none => exact E.space_basepoint.symm
              | some _ => rfl
            right_inv := fun W => rfl }, fun E => rfl⟩

/-- The label rule of the multiplication: for configurations in `ℂ` labelled by
`({false, true}, false)` and the pairing `∧`, the product carries at the label `true` exactly
`E_true ⊗ F_true`, since `(true, true)` is the only pair of labels that `∧` sends off the
basepoint; the summand `Eᵢ ⊗ Fⱼ` is labelled `μ(kᵢ, lⱼ)`. Catches a product labelled by
`μ(k, l₀)` (the basepoint here, which empties the label `true`) and a `tensor` that drops the
subspaces. Catalogue: ht-con-multiplication-and-associativity-commutativity-for-labelled. -/
theorem mul_and_space_true :
    ∀ E F : LabelledConfiguration ℂ Bool false,
      (LabelledConfiguration.mul false (· && ·) E F).space true =
        Submodule.map₂ (TensorProduct.mk ℂ ℂ ℂ) (E.space true) (F.space true) := by
  intro E F
  simp only [LabelledConfiguration.mul, OrthogonalConfiguration.map,
    OrthogonalConfiguration.tensor]
  rw [if_neg (by decide : ¬ (true = false))]
  refine le_antisymm (iSup_le fun ⟨⟨a, b⟩, h⟩ => ?_)
    (le_iSup_of_le ⟨(true, true), rfl⟩ le_rfl)
  obtain ⟨rfl, rfl⟩ : a = true ∧ b = true := by simpa using h
  exact le_rfl

/-- The external tensor product of configurations in `ℂ` labelled by `({false, true}, false)`
keeps nonzero subspaces: if `E_true` and `F_true` are nonzero, so is `E_true ⊗ F_true` at the
label `(true, true)`, a product `x ⊗ y` of nonzero vectors having norm `‖x‖ ‖y‖ ≠ 0`. Catches a
`tensor` that sends every pair of configurations to the zero configuration.
Catalogue: ht-con-multiplication-and-associativity-commutativity-for-labelled. -/
theorem tensor_space_ne_bot :
    ∀ E F : OrthogonalConfiguration ℂ Bool false, E.space true ≠ ⊥ → F.space true ≠ ⊥ →
      (OrthogonalConfiguration.tensor E F).space (true, true) ≠ ⊥ := by
  intro E F hE hF
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF
  refine (Submodule.ne_bot_iff _).2
    ⟨x ⊗ₜ[ℂ] y, Submodule.apply_mem_map₂ (TensorProduct.mk ℂ ℂ ℂ) hx hy, fun h => ?_⟩
  have h2 := congrArg (fun t => ⟪t, t⟫_ℂ) h
  simp [TensorProduct.inner_tmul, hx0, hy0] at h2

/-- Test for `empty`, the basepoint of `C(ℂ², 2₊)`. The based map `2₊ → 2₊` that sends every
label to the basepoint sends `coordLines` (the lines `ℂ e₀`, `ℂ e₁` at the labels `0`, `1`) to the
tuple of zero subspaces, since the source's induced map discards what lands on the basepoint; that tuple is the basepoint (not proved here; Schwede, Global
homotopy theory, Construction 6.3.1, printed p. 628). The statement says that `empty` is exactly that
image, and that `coordLines` is not `empty`. A basepoint that is a chosen or a nonzero
configuration fails the first half.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem test_empty_coordLines :
    coordLines.map (b₀ := (none : Option (Fin 2))) (fun _ => none) =
        OrthogonalConfiguration.empty ∧
      coordLines ≠ OrthogonalConfiguration.empty := by
  refine ⟨OrthogonalConfiguration.ext (funext fun b => ?_), coordLines_ne_empty⟩
  simp only [OrthogonalConfiguration.map, OrthogonalConfiguration.empty]
  split_ifs with hb
  · rfl
  · exact iSup_eq_bot.2 fun ⟨_, h⟩ => absurd h.symm hb

/-- Test for `map`: the based map `2₊ → 1₊` sending the label `0` to the basepoint and the label
`1` to the one label sends `coordLines` to the configuration with `ℂ e₁` at that label. From the source's formula `F_b = ⊕_{α a = b} Eₐ`: only `a = 1` lies over the label, so the value
is `ℂ e₁`, a line, neither `0` nor the whole of `ℂ²`. A `map` that discards the subspaces gives
`0`; one that keeps the subspace sent to the basepoint gives `ℂ²`; one that ignores `α` fails too.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem test_map_coordLines :
    (coordLines.map (b₀ := (none : Option Unit))
      (fun o => o.bind fun i => if i = 1 then some () else none)).space (some ()) =
      ℂ ∙ EuclideanSpace.single 1 1 := by
  have hα : ∀ o : Option (Fin 2),
      (o.bind fun i => if i = 1 then some () else none) = some () → o = some 1 := by decide
  simp only [OrthogonalConfiguration.map]
  rw [if_neg (Option.some_ne_none _)]
  refine le_antisymm (iSup_le fun ⟨o, ho⟩ => ?_)
    (le_iSup_of_le ⟨some 1, by decide⟩ (coordLines_space_some 1).ge)
  obtain rfl := hα o ho
  exact (coordLines_space_some 1).le

/-- Example for `projection`: the orthogonal projection of `ℂ²` onto the line `ℂ e₀` carried by the
label `0` of `coordLines` sends `e₀ + e₁` to `e₀` (`e₀` lies in the line, `e₁` is
orthogonal to it). The identity would give `e₀ + e₁`, the zero map `0`, and the projection onto
the orthogonal complement `e₁`.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem test_projection_coordLines :
    coordLines.projection (some 0) (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) =
      EuclideanSpace.single 0 1 := by
  have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ coordLines.space (some 0) := by
    rw [coordLines_space_some]; exact Submodule.mem_span_singleton_self _
  have h1 : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ coordLines.space (some 1) := by
    rw [coordLines_space_some]; exact Submodule.mem_span_singleton_self _
  have e0 : coordLines.projection (some 0) (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 :=
    Submodule.starProjection_eq_self_iff.2 h0
  have e1 : coordLines.projection (some 0) (EuclideanSpace.single 1 1) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2
      ((coordLines.pairwise_isOrtho (by decide : (some 0 : Option (Fin 2)) ≠ some 1)).symm.le h1)
  rw [map_add, e0, e1, add_zero]

/-- Test for `tensor`: the external tensor product of `coordLines` with itself carries, at the
label `(0, 1)`, the line `ℂ (e₀ ⊗ e₁)` of `ℂ² ⊗ ℂ²` (from the source's `Eₐ ⊗ F_b`:
`ℂ e₀ ⊗ ℂ e₁ = ℂ (e₀ ⊗ e₁)`), and that line is not zero (`‖e₀ ⊗ e₁‖ = ‖e₀‖ ‖e₁‖ = 1`). A
`tensor` that drops the subspaces gives `0`; one that pairs the wrong labels gives another line.
Catalogue: ht-con-multiplication-and-associativity-commutativity-for-labelled. -/
theorem test_tensor_coordLines :
    (OrthogonalConfiguration.tensor coordLines coordLines).space (some 0, some 1) =
        ℂ ∙ (EuclideanSpace.single 0 1 ⊗ₜ[ℂ] EuclideanSpace.single 1 1) ∧
      (OrthogonalConfiguration.tensor coordLines coordLines).space (some 0, some 1) ≠ ⊥ := by
  have h : (OrthogonalConfiguration.tensor coordLines coordLines).space (some 0, some 1) =
      ℂ ∙ (EuclideanSpace.single 0 1 ⊗ₜ[ℂ] EuclideanSpace.single 1 1) := by
    show Submodule.map₂ (TensorProduct.mk ℂ _ _) (coordLines.space (some 0))
      (coordLines.space (some 1)) = _
    rw [coordLines_space_some, coordLines_space_some, Submodule.map₂_span_span,
      Set.image2_singleton, TensorProduct.mk_apply]
  refine ⟨h, ?_⟩
  rw [h]
  intro h0
  have h1 := congrArg (fun t => ⟪t, t⟫_ℂ) ((Submodule.span_singleton_eq_bot).1 h0)
  simp [TensorProduct.inner_tmul] at h1

/-- Test for `mk'`: the point `[ℂ e₀, ℂ e₁; 0, 2]` of `C(ℂ², {0, 1, 2})` (basepoint `0`). From the source's rule (labels summed on collision, dropped at the basepoint): the line `ℂ e₀`
labelled by the basepoint is dropped, so the label `2` carries `ℂ e₁` and the label `1` carries
`0`. An `mk'` that attaches the labels in reverse order puts `ℂ e₀` at `2`; one that keeps what
is labelled by the basepoint, or that drops everything, fails too.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem test_mk'_coordLines :
    (LabelledConfiguration.mk' 0 ![(0 : Fin 3), 2] coordLines).space 2 =
        ℂ ∙ EuclideanSpace.single 1 1 ∧
      (LabelledConfiguration.mk' 0 ![(0 : Fin 3), 2] coordLines).space 1 = ⊥ := by
  have h2 : ∀ o : Option (Fin 2), Option.elim o 0 ![(0 : Fin 3), 2] = 2 → o = some 1 := by
    decide
  have h1 : ∀ o : Option (Fin 2), Option.elim o 0 ![(0 : Fin 3), 2] ≠ 1 := by decide
  simp only [LabelledConfiguration.mk', OrthogonalConfiguration.map]
  rw [if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (1 : Fin 3) ≠ 0)]
  refine ⟨le_antisymm (iSup_le fun ⟨o, ho⟩ => ?_)
    (le_iSup_of_le ⟨some 1, rfl⟩ (coordLines_space_some 1).ge),
    iSup_eq_bot.2 fun ⟨o, ho⟩ => absurd ho (h1 o)⟩
  obtain rfl := h2 o ho
  exact (coordLines_space_some 1).le

/-- Test for `mul`, on `E = [ℂ e₀, ℂ e₁; 1, 2]` in `C(ℂ², {0, 1, 2})` (basepoint `0`) multiplied
with itself along the multiplication of `ℤ/3`, `μ(k, l) = k l`, which sends `K × {0} ∪ {0} × K`
to `0`. From `[Eᵢ; kᵢ] ∧ [Fⱼ; lⱼ] ↦ [Eᵢ ⊗ Fⱼ; μ(kᵢ, lⱼ)]`: the pairs of labels with
`k l = 2` are `(1, 2)` and `(2, 1)`, so the label `2` carries `ℂ (e₀ ⊗ e₁) ⊕ ℂ (e₁ ⊗ e₀)`. A
product labelled by `μ(k, l₀)` gives `0` there; one that drops the subspaces gives `0`; one that
keeps only the diagonal pairs gives another plane.
Catalogue: ht-con-multiplication-and-associativity-commutativity-for-labelled. -/
theorem test_mul_coordLines :
    (LabelledConfiguration.mul (0 : Fin 3) (· * ·)
      (LabelledConfiguration.mk' 0 ![(1 : Fin 3), 2] coordLines)
      (LabelledConfiguration.mk' 0 ![(1 : Fin 3), 2] coordLines)).space 2 =
      (ℂ ∙ (EuclideanSpace.single 0 1 ⊗ₜ[ℂ] EuclideanSpace.single 1 1)) ⊔
        ℂ ∙ (EuclideanSpace.single 1 1 ⊗ₜ[ℂ] EuclideanSpace.single 0 1) := by
  set E := LabelledConfiguration.mk' 0 ![(1 : Fin 3), 2] coordLines with hE
  have e1 : E.space 1 = ℂ ∙ EuclideanSpace.single 0 1 :=
    mk'_space 0 ![1, 2] (by decide) (by decide) coordLines 0
  have e2 : E.space 2 = ℂ ∙ EuclideanSpace.single 1 1 :=
    mk'_space 0 ![1, 2] (by decide) (by decide) coordLines 1
  have hp : ∀ a b : Fin 3, a * b = 2 → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
  have t12 : Submodule.map₂ (TensorProduct.mk ℂ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2))) (E.space 1) (E.space 2) =
      ℂ ∙ (EuclideanSpace.single 0 1 ⊗ₜ[ℂ] EuclideanSpace.single 1 1) := by
    rw [e1, e2, Submodule.map₂_span_span, Set.image2_singleton, TensorProduct.mk_apply]
  have t21 : Submodule.map₂ (TensorProduct.mk ℂ (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2))) (E.space 2) (E.space 1) =
      ℂ ∙ (EuclideanSpace.single 1 1 ⊗ₜ[ℂ] EuclideanSpace.single 0 1) := by
    rw [e1, e2, Submodule.map₂_span_span, Set.image2_singleton, TensorProduct.mk_apply]
  simp only [LabelledConfiguration.mul, OrthogonalConfiguration.map]
  rw [if_neg (by decide : (2 : Fin 3) ≠ 0)]
  refine le_antisymm (iSup_le fun ⟨⟨a, b⟩, h⟩ => ?_) (sup_le ?_ ?_)
  · rcases hp a b h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact t12.le.trans le_sup_left
    · exact t21.le.trans le_sup_right
  · exact t12.ge.trans (le_iSup_of_le ⟨(1, 2), by decide⟩ le_rfl)
  · exact t21.ge.trans (le_iSup_of_le ⟨(2, 1), by decide⟩ le_rfl)

/-- Test for `toOperator`: in `ℂ²` label the line `ℂ e₀` by `i = exp(iπ/2) ∈ S(ℂ)` and the line
`ℂ e₁` by the basepoint `1` of `S(ℂ)`, so that `ℂ e₁` is dropped and `e₁` lies off every labelled
subspace. From `ψ(E) = 1 + ∑_λ (λ - 1) P_{E_λ}` (Schwede, Symmetric spectra, p. 22): `ψ`
multiplies `e₀` by `i` and fixes `e₁`, so `e₀ + e₁ ↦ i e₀ + e₁`. The identity gives `e₀ + e₁`;
`∑ λ P_{E_λ}` (zero off the labelled subspaces) gives `i e₀`; `1 - λ` in place of `λ - 1` gives
`(2 - i) e₀ + e₁`; the label `λ⁻¹ = -i` gives `-i e₀ + e₁`.
Catalogue: ht-con-map-s-c-c-u-identifying-configurations-with-unitary-transfor. -/
theorem test_toOperator_coordLines :
    LabelledConfiguration.toOperator
        (LabelledConfiguration.mk' 1 ![Circle.exp (Real.pi / 2), 1] coordLines)
        (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) =
      Complex.I • EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 := by
  have hI : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hne : Circle.exp (Real.pi / 2) ≠ 1 := fun h => by
    have := congrArg (fun w : Circle => (w : ℂ).im) h
    simp [hI] at this
  set E := LabelledConfiguration.mk' 1 ![Circle.exp (Real.pi / 2), 1] coordLines with hE
  have hsp : E.space (Circle.exp (Real.pi / 2)) = ℂ ∙ EuclideanSpace.single 0 1 := by
    simp only [hE, LabelledConfiguration.mk', OrthogonalConfiguration.map]
    rw [if_neg hne]
    refine le_antisymm (iSup_le fun ⟨o, ho⟩ => ?_)
      (le_iSup_of_le ⟨some 0, rfl⟩ (coordLines_space_some 0).ge)
    rcases o with _ | j
    · exact absurd ho.symm hne
    · fin_cases j
      · exact (coordLines_space_some 0).le
      · exact absurd ho.symm hne
  have hbot : ∀ w, w ≠ Circle.exp (Real.pi / 2) → E.space w = ⊥ := by
    intro w hw
    simp only [hE, LabelledConfiguration.mk', OrthogonalConfiguration.map]
    split_ifs with hw1
    · rfl
    · refine iSup_eq_bot.2 fun ⟨o, ho⟩ => ?_
      rcases o with _ | j
      · exact absurd ho.symm hw1
      · fin_cases j
        · exact absurd ho.symm hw
        · exact absurd ho.symm hw1
  have hP : ∀ w, w ≠ Circle.exp (Real.pi / 2) → E.projection w = 0 := fun w hw =>
    ContinuousLinearMap.ext fun x => (Submodule.starProjection_apply_eq_zero_iff _).2
      (by rw [hbot w hw, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top)
  have hP0 : E.projection (Circle.exp (Real.pi / 2)) (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 :=
    Submodule.starProjection_eq_self_iff.2 (by rw [hsp]; exact Submodule.mem_span_singleton_self _)
  have hP1 : E.projection (Circle.exp (Real.pi / 2)) (EuclideanSpace.single 1 1) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 (by
      rw [hsp, Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [EuclideanSpace.inner_single_left])
  rw [LabelledConfiguration.toOperator, finsum_eq_single _ (Circle.exp (Real.pi / 2))
    fun w hw => by rw [hP w hw, smul_zero]]
  simp only [_root_.add_apply, _root_.one_apply_eq_self, _root_.smul_apply, map_add, hP0, hP1,
    hI, smul_zero, add_zero]
  rw [sub_smul, one_smul]
  abel

/-- Two suprema of submodules over subtypes agree when the two predicates agree at every
index whose submodule is nonzero. -/
theorem iSup_subtype_congr_of_ne_bot_coend {U A : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (E : A → Submodule ℂ U) (p q : A → Prop)
    (h : ∀ a, E a ≠ ⊥ → (p a ↔ q a)) :
    ⨆ a : {a // p a}, E a = ⨆ a : {a // q a}, E a := by
  refine le_antisymm (iSup_le fun a => ?_) (iSup_le fun a => ?_)
  · by_cases ha : E a = ⊥
    · rw [ha]; exact bot_le
    · exact le_iSup_of_le (⟨a, (h a ha).1 a.2⟩ : {a // q a}) le_rfl
  · by_cases ha : E a = ⊥
    · rw [ha]; exact bot_le
    · exact le_iSup_of_le (⟨a, (h a ha).2 a.2⟩ : {a // p a}) le_rfl

/-- The Γ-space structure away from the basepoint: `C(U, α)(E)_b = ⊕_{α a = b} Eₐ` for `b ≠ b₀`.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem map_space_of_ne {U A B : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {a₀ : A}
    {b₀ : B} (α : A → B) (E : OrthogonalConfiguration U A a₀) {b : B} (hb : b ≠ b₀) :
    (E.map (b₀ := b₀) α).space b = ⨆ a : {a // α a = b}, E.space a := by
  simp only [OrthogonalConfiguration.map]
  rw [if_neg hb]

/-- `C(U, α)` only depends on `α` at the labels that carry a nonzero subspace.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem map_congr_of_ne_bot {U A B : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {a₀ : A} {b₀ : B} (α β : A → B) (E : OrthogonalConfiguration U A a₀)
    (h : ∀ a, E.space a ≠ ⊥ → α a = β a) : E.map (b₀ := b₀) α = E.map β := by
  refine OrthogonalConfiguration.ext (funext fun b => ?_)
  by_cases hb : b = b₀
  · rw [hb, (E.map (b₀ := b₀) α).space_basepoint, (E.map (b₀ := b₀) β).space_basepoint]
  · rw [map_space_of_ne α E hb, map_space_of_ne β E hb]
    exact iSup_subtype_congr_of_ne_bot_coend E.space _ _ fun a ha => by rw [h a ha]

/-- Functoriality: `C(U, id)` is the identity.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem map_id {U A : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {a₀ : A}
    (E : OrthogonalConfiguration U A a₀) : E.map (b₀ := a₀) id = E := by
  refine OrthogonalConfiguration.ext (funext fun b => ?_)
  by_cases hb : b = a₀
  · rw [hb, (E.map (b₀ := a₀) id).space_basepoint, E.space_basepoint]
  · rw [map_space_of_ne id E hb]
    refine le_antisymm (iSup_le fun ⟨a, ha⟩ => ?_) (le_iSup_of_le ⟨b, rfl⟩ le_rfl)
    subst ha
    exact le_rfl

/-- Functoriality: `C(U, β) ∘ C(U, α) = C(U, β ∘ α)` for based `β`.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem map_map {U A B C : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {a₀ : A}
    {b₀ : B} {c₀ : C} (α : A → B) (β : B → C) (hβ : β b₀ = c₀)
    (E : OrthogonalConfiguration U A a₀) :
    (E.map (b₀ := b₀) α).map (b₀ := c₀) β = E.map (β ∘ α) := by
  refine OrthogonalConfiguration.ext (funext fun c => ?_)
  by_cases hc : c = c₀
  · rw [hc, ((E.map (b₀ := b₀) α).map (b₀ := c₀) β).space_basepoint,
      (E.map (b₀ := c₀) (β ∘ α)).space_basepoint]
  · rw [map_space_of_ne β _ hc, map_space_of_ne (β ∘ α) E hc]
    refine le_antisymm (iSup_le fun ⟨b, hb⟩ => ?_) (iSup_le fun ⟨a, ha⟩ => ?_)
    · have hb₀ : b ≠ b₀ := fun h => hc (by rw [← hb, h, hβ])
      rw [map_space_of_ne α E hb₀]
      refine iSup_le fun ⟨a, ha⟩ => ?_
      exact le_iSup_of_le (⟨a, by rw [Function.comp_apply, ha, hb]⟩ : {a // (β ∘ α) a = c}) le_rfl
    · have hb₀ : α a ≠ b₀ := fun h => hc (by rw [← ha, Function.comp_apply, h, hβ])
      refine le_iSup_of_le (⟨α a, ha⟩ : {b // β b = c}) ?_
      rw [map_space_of_ne α E hb₀]
      exact le_iSup_of_le (⟨a, rfl⟩ : {a' // α a' = α a}) le_rfl

/-- The source's multiplication into `C(U ⊗ V, K ∧ L)` is `mul` along the quotient map
`K × L → K ∧ L`, `(k, l) ↦ k ∧ l`, with the class of `(k₀, l₀)` for basepoint.
Catalogue: ht-con-multiplication-and-associativity-commutativity-for-labelled. -/
theorem mul_mk_eq_smashMul {U V K L : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k₀ : K} {l₀ : L}
    (E : LabelledConfiguration U K k₀) (F : LabelledConfiguration V L l₀) :
    LabelledConfiguration.mul (Quot.mk _ (k₀, l₀))
      (fun k l => Quot.mk (LabelledConfiguration.SmashRel k₀ l₀) (k, l)) E F =
      LabelledConfiguration.smashMul E F :=
  rfl

/-- `mul` along any pairing `μ` is the source's multiplication into `C(U ⊗ V, K ∧ L)` followed by
the map of labels `K ∧ L → M` that `μ` induces: for every `f` that sends the basepoint to `m₀` and
`k ∧ l` to `μ k l` off the wedge, `mul m₀ μ E F = C(U ⊗ V, f) (E · F)`. So the wider `mul` holds
nothing beyond the source's map and the functoriality of `C(U ⊗ V, -)`.
Catalogue: ht-con-multiplication-and-associativity-commutativity-for-labelled. -/
theorem mul_eq_map_smashMul {U V K L M : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k₀ : K} {l₀ : L} (m₀ : M) (μ : K → L → M)
    (f : Quot (LabelledConfiguration.SmashRel k₀ l₀) → M) (hf₀ : f (Quot.mk _ (k₀, l₀)) = m₀)
    (hf : ∀ k l, k ≠ k₀ → l ≠ l₀ → f (Quot.mk _ (k, l)) = μ k l)
    (E : LabelledConfiguration U K k₀) (F : LabelledConfiguration V L l₀) :
    LabelledConfiguration.mul m₀ μ E F =
      OrthogonalConfiguration.map f (LabelledConfiguration.smashMul E F) := by
  have h := map_map (c₀ := m₀) (fun p : K × L => Quot.mk (LabelledConfiguration.SmashRel k₀ l₀) p)
    f hf₀ (OrthogonalConfiguration.tensor E F)
  refine Eq.trans ?_ h.symm
  refine map_congr_of_ne_bot _ _ _ fun p hp => (hf p.1 p.2 (fun h1 => hp ?_) fun h2 => hp ?_).symm
  · show Submodule.map₂ (TensorProduct.mk ℂ U V) (E.space p.1) (F.space p.2) = ⊥
    rw [h1, E.space_basepoint, Submodule.map₂_bot_left]
  · show Submodule.map₂ (TensorProduct.mk ℂ U V) (E.space p.1) (F.space p.2) = ⊥
    rw [h2, F.space_basepoint, Submodule.map₂_bot_right]

/-- The label space `K ∧ L`, off the wedge: for `q` off the wedge `K × {l₀} ∪ {k₀} × L`, the
classes of `p` and `q` agree only when `p = q`. A relation that identifies more than the wedge
(all of `K × L`, or pairs with a common coordinate) fails this. -/
theorem smash_mk_eq_iff {K L : Type*} {k₀ : K} {l₀ : L} {p q : K × L}
    (hq : q.1 ≠ k₀ ∧ q.2 ≠ l₀) :
    Quot.mk (LabelledConfiguration.SmashRel k₀ l₀) p = Quot.mk _ q ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have key : ∀ a b : K × L, Relation.EqvGen (LabelledConfiguration.SmashRel k₀ l₀) a b →
      a = b ∨ ((a.1 = k₀ ∨ a.2 = l₀) ∧ (b.1 = k₀ ∨ b.2 = l₀)) := by
    intro a b hab
    induction hab with
    | rel a b h => exact Or.inr h
    | refl => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩
  rcases key p q (Quot.eqvGen_exact h) with h' | ⟨_, h2⟩
  · exact h'
  · rcases h2 with h2 | h2
    · exact absurd h2 hq.1
    · exact absurd h2 hq.2

/-- Off the wedge a class of `K ∧ L` is not the basepoint: the product `E · F` is not forced to
vanish there. A relation that collapses all of `K × L` fails this. -/
theorem smash_mk_ne_basepoint {K L : Type*} {k₀ : K} {l₀ : L} {k : K} {l : L} (hk : k ≠ k₀)
    (hl : l ≠ l₀) :
    Quot.mk (LabelledConfiguration.SmashRel k₀ l₀) (k, l) ≠ Quot.mk _ (k₀, l₀) :=
  fun h => hk (congrArg Prod.fst ((smash_mk_eq_iff ⟨hk, hl⟩).1 h.symm)).symm

/-- The label space `K ∧ L`, on the wedge: every pair with `k = k₀` or `l = l₀` is the
basepoint. With `smash_mk_eq_iff`, `K ∧ L` is the basepoint together with the pairs `(k, l)`,
`k ≠ k₀`, `l ≠ l₀`. The product `K × L` (no collapse) fails this. -/
theorem smash_mk_eq_basepoint {K L : Type*} {k₀ : K} {l₀ : L} {p : K × L}
    (hp : p.1 = k₀ ∨ p.2 = l₀) :
    Quot.mk (LabelledConfiguration.SmashRel k₀ l₀) p = Quot.mk _ (k₀, l₀) :=
  Quot.sound ⟨hp, Or.inl rfl⟩

/-- In `{false, true} ∧ {false, true}` (basepoints `false`) the two halves of the wedge meet in
one point: the classes of `(true, false)` and `(false, true)` agree. The product `K × L` in place
of `K ∧ L` fails this. -/
theorem smash_bool_wedge_collapse :
    Quot.mk (LabelledConfiguration.SmashRel false false) (true, false) =
      Quot.mk _ (false, true) :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

/-- The relation itself on `({false, true}, false) × ({false, true}, false)`: the two wedge points
`(true, false)` and `(false, true)` are related, and the pair `(true, true)` off the wedge is not
related even to itself. -/
theorem smashRel_test :
    LabelledConfiguration.SmashRel false false (true, false) (false, true) ∧
      ¬ LabelledConfiguration.SmashRel false false (true, true) (true, true) :=
  ⟨⟨Or.inr rfl, Or.inl rfl⟩, fun h => absurd h.1 (by decide)⟩

/-- The formula `[Eᵢ; kᵢ] ∧ [Fⱼ; lⱼ] ↦ [Eᵢ ⊗ Fⱼ; kᵢ ∧ lⱼ]` in normal form: off the wedge, the
label `k ∧ l` of the product carries exactly `E_k ⊗ F_l`, one subspace for each pair, since
`(k, l)` is the only pair in its class. A product that merges labels off the wedge, or sends them
to the basepoint, fails this. -/
theorem smashMul_space_mk {U V K L : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k₀ : K} {l₀ : L}
    (E : LabelledConfiguration U K k₀) (F : LabelledConfiguration V L l₀) {k : K} {l : L}
    (hk : k ≠ k₀) (hl : l ≠ l₀) :
    (LabelledConfiguration.smashMul E F).space (Quot.mk _ (k, l)) =
      Submodule.map₂ (TensorProduct.mk ℂ U V) (E.space k) (F.space l) := by
  rw [LabelledConfiguration.smashMul,
    map_space_of_ne _ _ (smash_mk_ne_basepoint hk hl)]
  refine le_antisymm (iSup_le fun ⟨⟨a, b⟩, hab⟩ => ?_) (le_iSup_of_le ⟨(k, l), rfl⟩ le_rfl)
  have h := (smash_mk_eq_iff (p := (a, b)) ⟨hk, hl⟩).1 hab
  injection h with h1 h2
  subst h1 h2
  exact le_rfl

/-- The product is pinned by the formula: a point of `C(U ⊗ V, K ∧ L)` that carries `E_k ⊗ F_l`
at every label `k ∧ l` off the wedge is the product of `E` and `F`, for `K ∧ L` has no label
besides these and the basepoint. With the wedge not collapsed, or collapsed in part, a point of
the target can differ from the product at a label on the wedge. -/
theorem eq_smashMul_of_space_mk {U V K L : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k₀ : K} {l₀ : L}
    (E : LabelledConfiguration U K k₀) (F : LabelledConfiguration V L l₀)
    (Y : LabelledConfiguration (U ⊗[ℂ] V) (Quot (LabelledConfiguration.SmashRel k₀ l₀))
      (Quot.mk _ (k₀, l₀)))
    (h : ∀ k l, k ≠ k₀ → l ≠ l₀ → Y.space (Quot.mk _ (k, l)) =
      Submodule.map₂ (TensorProduct.mk ℂ U V) (E.space k) (F.space l)) :
    Y = LabelledConfiguration.smashMul E F := by
  refine OrthogonalConfiguration.ext (funext fun c => ?_)
  obtain ⟨⟨k, l⟩, rfl⟩ := Quot.exists_rep c
  by_cases hw : k = k₀ ∨ l = l₀
  · rw [smash_mk_eq_basepoint (p := (k, l)) hw, Y.space_basepoint,
      (LabelledConfiguration.smashMul E F).space_basepoint]
  · rw [not_or] at hw
    rw [h k l hw.1 hw.2, smashMul_space_mk E F hw.1 hw.2]

/-- The product is a map from the smash product `C(U, K) ∧ C(V, L)`: it sends the wedge, the
pairs with `E` or `F` the basepoint, to the basepoint of `C(U ⊗ V, K ∧ L)`. -/
theorem smashMul_eq_empty {U V K L : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k₀ : K} {l₀ : L}
    (E : LabelledConfiguration U K k₀) (F : LabelledConfiguration V L l₀)
    (h : E = OrthogonalConfiguration.empty ∨ F = OrthogonalConfiguration.empty) :
    LabelledConfiguration.smashMul E F = OrthogonalConfiguration.empty := by
  refine OrthogonalConfiguration.ext (funext fun m => ?_)
  rcases h with rfl | rfl <;>
    simp [LabelledConfiguration.smashMul, OrthogonalConfiguration.map,
      OrthogonalConfiguration.tensor, OrthogonalConfiguration.empty]

/-- Computed value: the whole line of `ℂ` at the label `true` of `({false, true}, false)`,
multiplied with itself, gives the whole of `ℂ ⊗ ℂ` at `true ∧ true`. From
`[Eᵢ; kᵢ] ∧ [Fⱼ; lⱼ] ↦ [Eᵢ ⊗ Fⱼ; kᵢ ∧ lⱼ]`: `ℂ ⊗ ℂ` labelled `true ∧ true`, which is not the
basepoint of `K ∧ L`. A product that drops the labels gives `0`. -/
theorem smashMul_line_line :
    ∃ E : LabelledConfiguration ℂ Bool false, E.space true = ⊤ ∧
      (LabelledConfiguration.smashMul E E).space (Quot.mk _ (true, true)) = ⊤ := by
  let E : LabelledConfiguration ℂ Bool false := pointConfig false true
  have hE : E.space true = ⊤ := if_pos ⟨rfl, by decide⟩
  refine ⟨E, hE, ?_⟩
  rw [smashMul_space_mk E E (k := true) (l := true) (by decide) (by decide), hE]
  exact TensorProduct.map₂_mk_top_top_eq_top ℂ ℂ ℂ

/-- The product keeps nonzero subspaces: for configurations in `ℂ` labelled by
`({false, true}, false)` with nonzero subspaces at `true`, the product is nonzero at
`true ∧ true`, a product `x ⊗ y` of nonzero vectors having norm `‖x‖ ‖y‖ ≠ 0`. -/
theorem smashMul_space_true_ne_bot :
    ∀ E F : LabelledConfiguration ℂ Bool false, E.space true ≠ ⊥ → F.space true ≠ ⊥ →
      (LabelledConfiguration.smashMul E F).space (Quot.mk _ (true, true)) ≠ ⊥ := by
  intro E F hE hF
  rw [smashMul_space_mk E F (k := true) (l := true) (by decide) (by decide)]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF
  refine (Submodule.ne_bot_iff _).2
    ⟨x ⊗ₜ[ℂ] y, Submodule.apply_mem_map₂ (TensorProduct.mk ℂ ℂ ℂ) hx hy, fun h => ?_⟩
  have h2 := congrArg (fun t => ⟪t, t⟫_ℂ) h
  simp [TensorProduct.inner_tmul, hx0, hy0] at h2

/-- Computed value with two labels: there is `E = [ℂ e₀, ℂ e₁; 1, 2]` in `C(ℂ², {0, 1, 2})`
(basepoint `0`), and its product with itself carries the line `ℂ (e₀ ⊗ e₁)` at `1 ∧ 2` and the
line `ℂ (e₁ ⊗ e₀)` at `2 ∧ 1`. Not proved here; it follows from `[Eᵢ; kᵢ] ∧ [Fⱼ; lⱼ] ↦ [Eᵢ ⊗ Fⱼ; kᵢ ∧ lⱼ]`: the
classes of `(1, 2)` and `(2, 1)` are single pairs. A product labelled `lⱼ ∧ kᵢ` swaps the two
lines; labels merged as by the multiplication of `ℤ/3` give a plane at one label. -/
theorem smashMul_coordLines :
    ∃ E : LabelledConfiguration (EuclideanSpace ℂ (Fin 2)) (Fin 3) 0,
      E.space 1 = ℂ ∙ EuclideanSpace.single 0 1 ∧ E.space 2 = ℂ ∙ EuclideanSpace.single 1 1 ∧
      (LabelledConfiguration.smashMul E E).space (Quot.mk _ (1, 2)) =
        ℂ ∙ (EuclideanSpace.single 0 1 ⊗ₜ[ℂ] EuclideanSpace.single 1 1) ∧
      (LabelledConfiguration.smashMul E E).space (Quot.mk _ (2, 1)) =
        ℂ ∙ (EuclideanSpace.single 1 1 ⊗ₜ[ℂ] EuclideanSpace.single 0 1) := by
  have e1 : (LabelledConfiguration.mk' 0 ![(1 : Fin 3), 2]
      coordLines).space 1 = ℂ ∙ EuclideanSpace.single 0 1 :=
    mk'_space 0 ![1, 2] (by decide) (by decide) _ 0
  have e2 : (LabelledConfiguration.mk' 0 ![(1 : Fin 3), 2]
      coordLines).space 2 = ℂ ∙ EuclideanSpace.single 1 1 :=
    mk'_space 0 ![1, 2] (by decide) (by decide) _ 1
  refine ⟨_, e1, e2, ?_, ?_⟩
  · rw [smashMul_space_mk _ _ (by decide) (by decide), e1, e2, Submodule.map₂_span_span,
      Set.image2_singleton, TensorProduct.mk_apply]
  · rw [smashMul_space_mk _ _ (by decide) (by decide), e1, e2, Submodule.map₂_span_span,
      Set.image2_singleton, TensorProduct.mk_apply]

/-- The inner product of `U ⊗ V` that the product uses is the source's:
`(u ⊗ v, u' ⊗ v') = (u, u') · (v, v')` on elementary tensors. -/
theorem inner_tmul_tmul {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (u u' : U) (v v' : V) :
    ⟪u ⊗ₜ[ℂ] v, u' ⊗ₜ[ℂ] v'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ :=
  TensorProduct.inner_tmul ℂ u u' v v'

/-- The source's remark that makes the product a configuration: if `E` and `F` are subspaces of `U`
orthogonal to each other and `E'` is a subspace of `V`, then `E ⊗ E'` is orthogonal to `F ⊗ E'` in
`U ⊗ V`. -/
theorem isOrtho_map₂_mk {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {E F : Submodule ℂ U} (h : E ⟂ F)
    (E' : Submodule ℂ V) :
    Submodule.map₂ (TensorProduct.mk ℂ U V) E E' ⟂
      Submodule.map₂ (TensorProduct.mk ℂ U V) F E' := by
  simp only [Submodule.map₂_eq_span_image2, Submodule.isOrtho_span]
  rintro _ ⟨x, hx, y, _, rfl⟩ _ ⟨x', hx', y', _, rfl⟩
  simp only [TensorProduct.mk_apply, TensorProduct.inner_tmul]
  rw [h.inner_eq hx hx', zero_mul]

/-- Commutativity, label by label: the swap isometry `τ : U ⊗ V → V ⊗ U` takes the subspace of
`E · F` at `k ∧ l` onto the subspace of `F · E` at `l ∧ k`, for all `k` and `l`. This is the
source's square: multiplication followed by `C(τ_{U,V}, τ_{K,L})` is the swap followed by
multiplication. -/
theorem smashMul_comm {U V K L : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {k₀ : K} {l₀ : L}
    (E : LabelledConfiguration U K k₀) (F : LabelledConfiguration V L l₀) (k : K) (l : L) :
    ((LabelledConfiguration.smashMul E F).space (Quot.mk _ (k, l))).map
        (TensorProduct.comm ℂ U V).toLinearMap =
      (LabelledConfiguration.smashMul F E).space (Quot.mk _ (l, k)) := by
  by_cases h : k = k₀ ∨ l = l₀
  · rw [smash_mk_eq_basepoint (p := (k, l)) h, smash_mk_eq_basepoint (p := (l, k)) h.symm,
      (LabelledConfiguration.smashMul E F).space_basepoint,
      (LabelledConfiguration.smashMul F E).space_basepoint, Submodule.map_bot]
  · rw [not_or] at h
    rw [smashMul_space_mk E F h.1 h.2, smashMul_space_mk F E h.2 h.1, Submodule.map_map₂,
      ← Submodule.map₂_flip]
    rfl

/-- The associator of the tensor product takes `(P ⊗ Q) ⊗ R` onto `P ⊗ (Q ⊗ R)`, for
subspaces `P`, `Q`, `R`. -/
theorem map_assoc_map₂_map₂ {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] (P : Submodule ℂ U) (Q : Submodule ℂ V)
    (R : Submodule ℂ W) :
    (Submodule.map₂ (TensorProduct.mk ℂ (U ⊗[ℂ] V) W)
        (Submodule.map₂ (TensorProduct.mk ℂ U V) P Q) R).map
        (TensorProduct.assoc ℂ U V W).toLinearMap =
      Submodule.map₂ (TensorProduct.mk ℂ U (V ⊗[ℂ] W)) P
        (Submodule.map₂ (TensorProduct.mk ℂ V W) Q R) := by
  rw [Submodule.map₂_eq_span_image2 (TensorProduct.mk ℂ U V) P Q,
    Submodule.map₂_eq_span_image2 (TensorProduct.mk ℂ V W) Q R]
  conv_lhs => rw [← Submodule.span_eq R]
  conv_rhs => rw [← Submodule.span_eq P]
  rw [Submodule.map₂_span_span, Submodule.map₂_span_span, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨p, hp, q, hq, rfl⟩, r, hr, rfl⟩, rfl⟩
    exact ⟨p, hp, _, ⟨q, hq, r, hr, rfl⟩, rfl⟩
  · rintro ⟨p, hp, _, ⟨q, hq, r, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨p, hp, q, hq, rfl⟩, r, hr, rfl⟩, rfl⟩

/-- Associativity, label by label: for a third space `W` and based set `M`, the associator
`(U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)` takes the subspace of `(E · F) · G` at `(k ∧ l) ∧ m` onto the subspace
of `E · (F · G)` at `k ∧ (l ∧ m)`, for labels off the basepoints (at the others both products are
zero). -/
theorem smashMul_assoc {U V W K L M : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {k₀ : K} {l₀ : L} {m₀ : M} (E : LabelledConfiguration U K k₀)
    (F : LabelledConfiguration V L l₀) (G : LabelledConfiguration W M m₀) {k : K} {l : L} {m : M}
    (hk : k ≠ k₀) (hl : l ≠ l₀) (hm : m ≠ m₀) :
    ((LabelledConfiguration.smashMul (LabelledConfiguration.smashMul E F) G).space
        (Quot.mk _ (Quot.mk _ (k, l), m))).map (TensorProduct.assoc ℂ U V W).toLinearMap =
      (LabelledConfiguration.smashMul E (LabelledConfiguration.smashMul F G)).space
        (Quot.mk _ (k, Quot.mk _ (l, m))) := by
  rw [smashMul_space_mk _ G (smash_mk_ne_basepoint hk hl) hm, smashMul_space_mk E F hk hl,
    smashMul_space_mk E _ hk (smash_mk_ne_basepoint hl hm), smashMul_space_mk F G hl hm]
  exact map_assoc_map₂_map₂ _ _ _

/-- A configuration has finitely many nonzero labelled subspaces: nonzero vectors, one in each,
are pairwise orthogonal, so linearly independent in the finite-dimensional span.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem finite_ne_bot {U A : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {a₀ : A}
    (E : OrthogonalConfiguration U A a₀) : Finite {a // E.space a ≠ ⊥} := by
  have := E.finiteDimensional_iSup
  have hx : ∀ a : {a // E.space a ≠ ⊥}, ∃ x ∈ E.space a, x ≠ 0 := fun a =>
    Submodule.exists_mem_ne_zero_of_ne_bot a.2
  choose x hxm hx0 using hx
  let v : {a // E.space a ≠ ⊥} → ↥(⨆ a, E.space a) := fun a =>
    ⟨x a, le_iSup E.space a.1 (hxm a)⟩
  have hli : LinearIndependent ℂ v := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero
      (fun a h => hx0 a (congrArg Subtype.val h)) fun a b hab => ?_
    exact (E.pairwise_isOrtho fun h => hab (Subtype.ext h)).inner_eq (hxm a) (hxm b)
  exact hli.finite

/-- The number of nonzero labels of `X`. -/
def nfCard {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {k₀ : K}
    (X : LabelledConfiguration U K k₀) : ℕ :=
  Nat.card {k // X.space k ≠ ⊥}

/-- An enumeration of the nonzero labels of `X`. -/
def nfEquiv {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {k₀ : K}
    (X : LabelledConfiguration U K k₀) : Fin (nfCard X) ≃ {k // X.space k ≠ ⊥} :=
  haveI := finite_ne_bot X
  (Finite.equivFin _).symm

/-- The labels `k₁, …, k_N` of the normal-form representative of `X`. -/
def nfLabels {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {k₀ : K}
    (X : LabelledConfiguration U K k₀) : Fin (nfCard X) → K :=
  fun j => (nfEquiv X j).1

/-- The configuration `(X_{k₁}, …, X_{k_N})` of the normal-form representative of `X`. -/
def nfConfig {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {k₀ : K}
    (X : LabelledConfiguration U K k₀) :
    OrthogonalConfiguration U (Option (Fin (nfCard X))) none where
  space o := o.elim ⊥ fun j => X.space (nfEquiv X j)
  space_basepoint := rfl
  pairwise_isOrtho o o' h := by
    cases o with
    | none => exact Submodule.isOrtho_bot_left
    | some j =>
      cases o' with
      | none => exact Submodule.isOrtho_bot_right
      | some j' =>
        exact X.pairwise_isOrtho fun h' =>
          h (congrArg some ((nfEquiv X).injective (Subtype.ext h')))
  finiteDimensional_iSup := by
    have := X.finiteDimensional_iSup
    refine Submodule.finiteDimensional_of_le (S₂ := ⨆ k, X.space k) (iSup_le fun o => ?_)
    cases o with
    | none => exact bot_le
    | some j => exact le_iSup X.space _

/-- Every point of `C(U, K)` is `[E₁,…,Eₙ; k₁,…,kₙ] = mk' k₀ k E` for some `n`, `k`, `E`: index
the finitely many nonzero labelled subspaces.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem mk'_surjective {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (k₀ : K)
    (X : LabelledConfiguration U K k₀) :
    ∃ (n : ℕ) (k : Fin n → K) (E : OrthogonalConfiguration U (Option (Fin n)) none),
      LabelledConfiguration.mk' k₀ k E = X := by
  refine ⟨nfCard X, nfLabels X, nfConfig X, OrthogonalConfiguration.ext (funext fun b => ?_)⟩
  by_cases hb : b = k₀
  · rw [hb]
    exact (LabelledConfiguration.mk' k₀ (nfLabels X) (nfConfig X)).space_basepoint.trans
      X.space_basepoint.symm
  · show (OrthogonalConfiguration.map _ (nfConfig X)).space b = X.space b
    rw [map_space_of_ne _ _ hb]
    by_cases hX : X.space b = ⊥
    · rw [hX]
      refine iSup_eq_bot.2 fun ⟨o, ho⟩ => ?_
      cases o with
      | none => rfl
      | some j =>
        show X.space (nfEquiv X j) = ⊥
        rw [show ((nfEquiv X j) : K) = b from ho, hX]
    · refine le_antisymm (iSup_le fun ⟨o, ho⟩ => ?_) ?_
      · cases o with
        | none => exact bot_le
        | some j =>
          show X.space (nfEquiv X j) ≤ X.space b
          rw [show ((nfEquiv X j) : K) = b from ho]
      · refine le_iSup_of_le (⟨some ((nfEquiv X).symm ⟨b, hX⟩), ?_⟩ :
          {o // Option.elim o k₀ (nfLabels X) = b}) ?_
        · show ((nfEquiv X ((nfEquiv X).symm ⟨b, hX⟩)) : K) = b
          rw [Equiv.apply_symm_apply]
        · show X.space b ≤ X.space (nfEquiv X ((nfEquiv X).symm ⟨b, hX⟩))
          rw [Equiv.apply_symm_apply]

/-- One generating step of `CoendRel`: `(k ∘ α, E) ∼ (k, α_* E)` for based `α : m₊ → n₊`.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem coendRel_step {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (k₀ : K)
    {n m : ℕ} (α : Option (Fin m) → Option (Fin n)) (hα : α none = none) (k : Fin n → K)
    (E : OrthogonalConfiguration U (Option (Fin m)) none) :
    LabelledConfiguration.CoendRel k₀ ⟨m, fun i => (α (some i)).elim k₀ k, E⟩
      ⟨n, k, E.map α⟩ :=
  Relation.EqvGen.rel _ _ ⟨α, hα, rfl, rfl⟩

/-- Related representatives give the same point: `mk'` is constant on the classes of `CoendRel`.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem mk'_eq_of_coendRel {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (k₀ : K)
    (p q : Σ n : ℕ, (Fin n → K) × OrthogonalConfiguration U (Option (Fin n)) none)
    (h : LabelledConfiguration.CoendRel k₀ p q) :
    LabelledConfiguration.mk' k₀ p.2.1 p.2.2 = LabelledConfiguration.mk' k₀ q.2.1 q.2.2 := by
  unfold LabelledConfiguration.CoendRel at h
  induction h with
  | rel p q hpq =>
    obtain ⟨α, hα, hk, hE⟩ := hpq
    rw [hE, hk]
    show OrthogonalConfiguration.map (b₀ := k₀) _ p.2.2 =
      OrthogonalConfiguration.map (b₀ := k₀) (fun o => Option.elim o k₀ q.2.1)
        (OrthogonalConfiguration.map (b₀ := none) α p.2.2)
    refine Eq.trans ?_
      (map_map (b₀ := none) (c₀ := k₀) α (fun o => Option.elim o k₀ q.2.1) rfl p.2.2).symm
    congr 1
    funext o
    cases o with
    | none => simp [hα]
    | some i => rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Labels may be changed at will where the subspace is zero.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem coendRel_relabel {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (k₀ : K)
    {n : ℕ} (k k' : Fin n → K) (E : OrthogonalConfiguration U (Option (Fin n)) none)
    (h : ∀ i, E.space (some i) ≠ ⊥ → k i = k' i) :
    LabelledConfiguration.CoendRel k₀ ⟨n, k, E⟩ ⟨n, k', E⟩ := by
  classical
  let α : Option (Fin n) → Option (Fin n) := fun o =>
    o.bind fun i => if E.space (some i) = ⊥ then none else some i
  have hE : E.map (b₀ := none) α = E := by
    rw [map_congr_of_ne_bot α id E ?_, map_id]
    intro o ho
    cases o with
    | none => rfl
    | some i => simp [α, ho]
  have hk : (fun i => (α (some i)).elim k₀ k) = fun i => (α (some i)).elim k₀ k' := by
    funext i
    by_cases hi : E.space (some i) = ⊥
    · simp [α, hi]
    · simp [α, hi, h i hi]
  have h₁ := coendRel_step k₀ α rfl k E
  have h₂ := coendRel_step k₀ α rfl k' E
  rw [hE, hk] at h₁
  rw [hE] at h₂
  unfold LabelledConfiguration.CoendRel at h₁ h₂ ⊢
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₁) h₂

/-- Every representative `(n, k, E)` of a point `X` is related to the normal-form representative
`(N, nfLabels X, nfConfig X)` of `X`.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem coendRel_nf {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (k₀ : K)
    (X : LabelledConfiguration U K k₀) {n : ℕ} (k : Fin n → K)
    (E : OrthogonalConfiguration U (Option (Fin n)) none)
    (hX : LabelledConfiguration.mk' k₀ k E = X) :
    LabelledConfiguration.CoendRel k₀ ⟨n, k, E⟩ ⟨nfCard X, nfLabels X, nfConfig X⟩ := by
  classical
  have hXs : ∀ b, b ≠ k₀ → X.space b = ⨆ a : {a // Option.elim a k₀ k = b}, E.space a :=
    fun b hb => by rw [← hX]; exact map_space_of_ne _ E hb
  let α : Option (Fin n) → Option (Fin (nfCard X)) := fun o =>
    o.bind fun i => if h : X.space (k i) ≠ ⊥ then some ((nfEquiv X).symm ⟨k i, h⟩) else none
  have hmap : E.map (b₀ := none) α = nfConfig X := by
    refine OrthogonalConfiguration.ext (funext fun o => ?_)
    cases o with
    | none => exact (E.map (b₀ := none) α).space_basepoint
    | some j =>
      have hj := (nfEquiv X j).2
      have hne : ((nfEquiv X j) : K) ≠ k₀ := fun h => hj (by rw [h]; exact X.space_basepoint)
      show _ = X.space (nfEquiv X j)
      rw [map_space_of_ne α E (Option.some_ne_none j), hXs _ hne]
      refine iSup_subtype_congr_of_ne_bot_coend E.space _ _ fun a _ => ?_
      cases a with
      | none => simp [α, Ne.symm hne]
      | some i =>
        show α (some i) = some j ↔ k i = (nfEquiv X j : K)
        by_cases hi : X.space (k i) ≠ ⊥
        · simp only [α, Option.bind_some, dif_pos hi, Option.some.injEq, Equiv.symm_apply_eq]
          exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
        · simp only [α, Option.bind_some, dif_neg hi, reduceCtorEq, false_iff]
          exact fun h => hi (by rw [h]; exact hj)
  have hk : ∀ i, E.space (some i) ≠ ⊥ → k i = (α (some i)).elim k₀ (nfLabels X) := by
    intro i hi
    by_cases hX0 : X.space (k i) = ⊥
    · have : α (some i) = none := by simp [α, hX0]
      rw [this]
      by_contra hne
      have hle : E.space (some i) ≤ X.space (k i) := by
        rw [hXs _ hne]
        exact le_iSup_of_le (⟨some i, rfl⟩ : {a // Option.elim a k₀ k = k i}) le_rfl
      rw [hX0] at hle
      exact hi (le_bot_iff.1 hle)
    · have : α (some i) = some ((nfEquiv X).symm ⟨k i, hX0⟩) := by simp [α, hX0]
      rw [this]
      show k i = ((nfEquiv X ((nfEquiv X).symm ⟨k i, hX0⟩)) : K)
      rw [Equiv.apply_symm_apply]
  have h₁ := coendRel_relabel k₀ k _ E hk
  have h₂ := coendRel_step k₀ α rfl (nfLabels X) E
  rw [hmap] at h₂
  unfold LabelledConfiguration.CoendRel at h₁ h₂ ⊢
  exact Relation.EqvGen.trans _ _ _ h₁ h₂

/-- The fibres of `(n, k, E) ↦ mk' k₀ k E` are the classes of the coend relation:
`mk' k₀ k E = mk' k₀ k' E'` iff `(n, k, E)` and `(m, k', E')` are related by the equivalence
relation generated by `(k ∘ α, E) ∼ (k, α_* E)`, `α` based. With `mk'_surjective` this says that
`LabelledConfiguration U K k₀` is the normal-form model of the coend `∫^{n₊ ∈ Γ} Kⁿ × C(U, n₊)`.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem mk'_eq_mk'_iff {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (k₀ : K)
    {n m : ℕ} (k : Fin n → K) (E : OrthogonalConfiguration U (Option (Fin n)) none)
    (k' : Fin m → K) (E' : OrthogonalConfiguration U (Option (Fin m)) none) :
    LabelledConfiguration.mk' k₀ k E = LabelledConfiguration.mk' k₀ k' E' ↔
      LabelledConfiguration.CoendRel k₀ ⟨n, k, E⟩ ⟨m, k', E'⟩ := by
  refine ⟨fun h => ?_, fun h => mk'_eq_of_coendRel k₀ _ _ h⟩
  have h₁ := coendRel_nf k₀ (LabelledConfiguration.mk' k₀ k E) k E rfl
  have h₂ := coendRel_nf k₀ (LabelledConfiguration.mk' k₀ k E) k' E' h.symm
  unfold LabelledConfiguration.CoendRel at h₁ h₂ ⊢
  exact Relation.EqvGen.trans _ _ _ h₁ (Relation.EqvGen.symm _ _ h₂)

/-- Separating example for `CoendRel`: in `ℂ` with labels `({false, true}, true)`, the representative
`[E; false]` with `E ≠ 0` is not related to the empty representative `(0, ∅, 0)`: the two give
different points. A relation generated by the label rule `k ∘ α` alone (with no condition
`α_* E` on the configurations) relates them through `α : 0₊ → 1₊`.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem coendRel_sep :
    ∀ E : OrthogonalConfiguration ℂ (Option (Fin 1)) none, E.space (some 0) ≠ ⊥ →
      ¬ LabelledConfiguration.CoendRel true ⟨1, fun _ => false, E⟩
        ⟨0, Fin.elim0, OrthogonalConfiguration.empty⟩ := by
  intro E hE h
  have h' : (E.map (b₀ := true) fun o => Option.elim o true fun _ => false).space false =
      ((OrthogonalConfiguration.empty : OrthogonalConfiguration ℂ (Option (Fin 0)) none).map
        (b₀ := true) fun o => Option.elim o true Fin.elim0).space false :=
    congrArg (fun X : LabelledConfiguration ℂ Bool true => X.space false)
      (mk'_eq_of_coendRel true _ _ h)
  rw [map_space_of_ne _ _ Bool.false_ne_true, map_space_of_ne _ _ Bool.false_ne_true] at h'
  refine hE (le_bot_iff.1 ?_)
  calc E.space (some 0)
      ≤ ⨆ a : {a : Option (Fin 1) // Option.elim a true (fun _ => false) = false}, E.space a :=
        le_iSup_of_le (⟨some 0, rfl⟩ :
          {a : Option (Fin 1) // Option.elim a true (fun _ => false) = false}) le_rfl
    _ = _ := h'
    _ ≤ ⊥ := iSup_le fun _ => le_rfl

/-- A sound instance of `CoendRel`: a subspace labelled by the basepoint is dropped, so
`[E; k₀] ∼ (0, ∅, 0)` for every `E`, through the based map `1₊ → 0₊`.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem coendRel_drop_basepoint :
    ∀ E : OrthogonalConfiguration ℂ (Option (Fin 1)) none,
      LabelledConfiguration.CoendRel true ⟨1, fun _ => true, E⟩
        ⟨0, Fin.elim0, OrthogonalConfiguration.empty⟩ := by
  intro E
  have hE : E.map (b₀ := (none : Option (Fin 0))) (fun _ => none) =
      OrthogonalConfiguration.empty := by
    refine OrthogonalConfiguration.ext (funext fun o => ?_)
    cases o with
    | none => exact (E.map (b₀ := (none : Option (Fin 0))) fun _ => none).space_basepoint
    | some j => exact j.elim0
  have h := coendRel_step true (fun _ : Option (Fin 1) => (none : Option (Fin 0))) rfl Fin.elim0 E
  rw [hE] at h
  exact h

/-- A subspace labelled by the basepoint disappears: the point `[E; k₀]` of `Λ(K, U)` is the
point represented by no labels at all. Labels based at another point of `K` keep `E` here.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem mk'_basepoint_label {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (k₀ : K)
    (E : OrthogonalConfiguration U (Option (Fin 1)) none)
    (E' : OrthogonalConfiguration U (Option (Fin 0)) none) :
    LabelledConfiguration.mk' k₀ (fun _ => k₀) E = LabelledConfiguration.mk' k₀ Fin.elim0 E' := by
  refine OrthogonalConfiguration.ext (funext fun b => ?_)
  by_cases hb : b = k₀
  · rw [hb, (LabelledConfiguration.mk' k₀ (fun _ => k₀) E).space_basepoint,
      (LabelledConfiguration.mk' k₀ Fin.elim0 E').space_basepoint]
  · simp only [LabelledConfiguration.mk']
    rw [map_space_of_ne _ _ hb, map_space_of_ne _ _ hb, iSup_eq_bot.2, iSup_eq_bot.2]
    · rintro ⟨o, ho⟩
      cases o with
      | none => exact absurd ho.symm hb
      | some j => exact j.elim0
    · rintro ⟨o, ho⟩
      cases o with
      | none => exact absurd ho.symm hb
      | some j => exact absurd ho.symm hb

/-- A nonzero subspace labelled off the basepoint does not disappear: for `k ≠ k₀` and `E ≠ 0`
the point `[E; k]` of `Λ(K, U)` is not the point represented by no labels. With
`mk'_basepoint_label`: the subspace disappears exactly at the basepoint `k₀`.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem mk'_label_ne {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (k₀ : K)
    {k : K} (hk : k ≠ k₀) (E : OrthogonalConfiguration U (Option (Fin 1)) none)
    (hE : E.space (some 0) ≠ ⊥) (E' : OrthogonalConfiguration U (Option (Fin 0)) none) :
    LabelledConfiguration.mk' k₀ (fun _ => k) E ≠ LabelledConfiguration.mk' k₀ Fin.elim0 E' := by
  intro h
  have h1 := congrArg (fun X : LabelledConfiguration U K k₀ => X.space k) h
  have h2 : (LabelledConfiguration.mk' k₀ (fun _ : Fin 1 => k) E).space k = E.space (some 0) :=
    mk'_space k₀ (fun _ : Fin 1 => k) (fun i j _ => Subsingleton.elim i j) (fun _ => hk) E 0
  have h3 : (LabelledConfiguration.mk' k₀ Fin.elim0 E').space k = ⊥ := by
    simp only [LabelledConfiguration.mk']
    rw [map_space_of_ne _ _ hk, iSup_eq_bot.2]
    rintro ⟨o, ho⟩
    cases o with
    | none => exact absurd ho.symm hk
    | some j => exact j.elim0
  exact hE (h2.symm.trans (h1.trans h3))

/-- `ψ(E) = 1 + ∑_{λ ∈ s} (λ - 1) P_{E_λ}` over any finite set `s` of labels that holds every label
carrying a nonzero subspace.
Catalogue: ht-con-map-s-c-c-u-identifying-configurations-with-unitary-transfor. -/
theorem toOperator_eq_sum {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (E : LabelledConfiguration U Circle 1) (s : Finset Circle)
    (hs : ∀ z, OrthogonalConfiguration.space E z ≠ ⊥ → z ∈ s) :
    LabelledConfiguration.toOperator E =
      1 + ∑ z ∈ s, ((z : ℂ) - 1) • OrthogonalConfiguration.projection E z := by
  rw [LabelledConfiguration.toOperator, finsum_eq_sum_of_support_subset]
  intro z hz
  by_contra h
  apply hz
  have h0 : OrthogonalConfiguration.space E z = ⊥ :=
    by_contra fun h' => h (Finset.mem_coe.2 (hs z h'))
  show ((z : ℂ) - 1) • OrthogonalConfiguration.projection E z = 0
  rw [projection_eq_zero E z h0, smul_zero]

/-- `ψ(E)` is multiplication by `λ` on the subspace `E_λ` labelled `λ` (Schwede, Symmetric
spectra, p. 22). Catches `ψ = 1 + ∑ (1 - λ) P_{E_λ}`, the label
`λ⁻¹`, and a `ψ` that ignores the labels.
Catalogue: ht-con-map-s-c-c-u-identifying-configurations-with-unitary-transfor. -/
theorem toOperator_apply_of_mem {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (E : LabelledConfiguration U Circle 1) {z : Circle} {x : U}
    (hx : x ∈ OrthogonalConfiguration.space E z) :
    LabelledConfiguration.toOperator E x = (z : ℂ) • x := by
  classical
  have hfin : Set.Finite {w : Circle | OrthogonalConfiguration.space E w ≠ ⊥} :=
    Set.finite_coe_iff.1 (finite_ne_bot E)
  rw [toOperator_eq_sum E (insert z hfin.toFinset)
    fun w hw => Finset.mem_insert_of_mem (hfin.mem_toFinset.2 hw)]
  rw [_root_.add_apply, _root_.one_apply_eq_self, _root_.sum_apply,
    Finset.sum_eq_single_of_mem z (Finset.mem_insert_self z _) fun w _ hw => by
      rw [_root_.smul_apply, projection_apply_eq_zero E hw hx, smul_zero],
    _root_.smul_apply, projection_apply_eq_self E z hx, sub_smul, one_smul, add_sub_cancel]

/-- `ψ(E)` is the identity on the vectors orthogonal to every labelled subspace (Schwede,
Symmetric spectra, p. 22). Catches
`ψ = ∑_λ λ P_{E_λ}`, which is zero there.
Catalogue: ht-con-map-s-c-c-u-identifying-configurations-with-unitary-transfor. -/
theorem toOperator_apply_of_ortho {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (E : LabelledConfiguration U Circle 1) {x : U}
    (hx : ∀ z, x ∈ (OrthogonalConfiguration.space E z)ᗮ) :
    LabelledConfiguration.toOperator E x = x := by
  classical
  have hfin : Set.Finite {w : Circle | OrthogonalConfiguration.space E w ≠ ⊥} :=
    Set.finite_coe_iff.1 (finite_ne_bot E)
  have hP : ∀ w, OrthogonalConfiguration.projection E w x = 0 := by
    intro w
    have := OrthogonalConfiguration.finiteDimensional_iSup E
    have : FiniteDimensional ℂ (OrthogonalConfiguration.space E w) :=
      Submodule.finiteDimensional_of_le (le_iSup (OrthogonalConfiguration.space E) w)
    have := FiniteDimensional.complete ℂ (OrthogonalConfiguration.space E w)
    exact (Submodule.starProjection_apply_eq_zero_iff _).2 (hx w)
  rw [toOperator_eq_sum E hfin.toFinset fun w hw => hfin.mem_toFinset.2 hw,
    _root_.add_apply, _root_.one_apply_eq_self, _root_.sum_apply,
    Finset.sum_eq_zero fun w _ => by rw [_root_.smul_apply, hP w, smul_zero], add_zero]

/-- `ψ(E)` is unitary (Schwede, Symmetric spectra, p. 22): it is a
linear isometry equivalence of `U`, with inverse `y ↦ y + ∑_λ (λ⁻¹ - 1) P_{E_λ} y`. It is stated
by `≃ₗᵢ`, not by membership in `unitary (U →L[ℂ] U)`, since `U` is not assumed complete. Catches
`ψ = ∑_λ λ P_{E_λ}` (not injective off the labelled subspaces) and a factor `c` in place of
`λ - 1` with `‖1 + c‖ ≠ 1` at a label carrying a nonzero subspace.
Catalogue: ht-con-map-s-c-c-u-identifying-configurations-with-unitary-transfor. -/
theorem toOperator_unitary {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (E : LabelledConfiguration U Circle 1) :
    ∃ e : U ≃ₗᵢ[ℂ] U, ∀ x, e x = LabelledConfiguration.toOperator E x := by
  classical
  have hfin : Set.Finite {w : Circle | OrthogonalConfiguration.space E w ≠ ⊥} :=
    Set.finite_coe_iff.1 (finite_ne_bot E)
  have hs : ∀ w, OrthogonalConfiguration.space E w ≠ ⊥ → w ∈ hfin.toFinset :=
    fun w hw => hfin.mem_toFinset.2 hw
  have hPP : ∀ w v y, OrthogonalConfiguration.projection E w
      (OrthogonalConfiguration.projection E v y) =
      if w = v then OrthogonalConfiguration.projection E v y else 0 := by
    intro w v y
    split_ifs with h
    · subst h
      exact projection_apply_eq_self E w (projection_apply_mem E w y)
    · exact projection_apply_eq_zero E h (projection_apply_mem E v y)
  have hT : ∀ y, LabelledConfiguration.toOperator E y =
      y + ∑ w ∈ hfin.toFinset, ((w : ℂ) - 1) • OrthogonalConfiguration.projection E w y := by
    intro y
    rw [toOperator_eq_sum E _ hs, _root_.add_apply, _root_.one_apply_eq_self, _root_.sum_apply]
    simp only [_root_.smul_apply]
  have hsurj : Function.Surjective (LabelledConfiguration.toOperator E) := by
    intro y
    refine ⟨y + ∑ w ∈ hfin.toFinset, ((w : ℂ)⁻¹ - 1) • OrthogonalConfiguration.projection E w y,
      ?_⟩
    have hPS : ∀ v ∈ hfin.toFinset, OrthogonalConfiguration.projection E v
        (y + ∑ w ∈ hfin.toFinset, ((w : ℂ)⁻¹ - 1) • OrthogonalConfiguration.projection E w y) =
        (v : ℂ)⁻¹ • OrthogonalConfiguration.projection E v y := by
      intro v hv
      rw [map_add, map_sum]
      simp only [map_smul, hPP, smul_ite, smul_zero, Finset.sum_ite_eq, hv, if_true]
      rw [sub_smul, one_smul, add_sub_cancel]
    have hsum : ∑ w ∈ hfin.toFinset, ((w : ℂ) - 1) • OrthogonalConfiguration.projection E w
        (y + ∑ w ∈ hfin.toFinset, ((w : ℂ)⁻¹ - 1) • OrthogonalConfiguration.projection E w y) =
        ∑ w ∈ hfin.toFinset,
          ((w : ℂ) - 1) • ((w : ℂ)⁻¹ • OrthogonalConfiguration.projection E w y) :=
      Finset.sum_congr rfl fun v hv => by rw [hPS v hv]
    rw [hT, hsum, add_assoc, ← Finset.sum_add_distrib]
    refine (add_eq_left).2 (Finset.sum_eq_zero fun w _ => ?_)
    have hw := Circle.coe_ne_zero w
    have hc : ((w : ℂ)⁻¹ - 1) + ((w : ℂ) - 1) * (w : ℂ)⁻¹ = 0 := by
      rw [sub_mul, mul_inv_cancel₀ hw, one_mul]
      ring
    rw [smul_smul, ← add_smul, hc, zero_smul]
  have hnorm : ∀ x, ‖LabelledConfiguration.toOperator E x‖ = ‖x‖ := by
    intro x
    have hV : OrthogonalFamily ℂ (fun w => ↥(OrthogonalConfiguration.space E w))
        (fun w => (OrthogonalConfiguration.space E w).subtypeₗᵢ) :=
      OrthogonalFamily.of_pairwise (OrthogonalConfiguration.pairwise_isOrtho E)
    have hR : ∀ w ∈ hfin.toFinset, ∀ u ∈ OrthogonalConfiguration.space E w,
        ⟪x - ∑ v ∈ hfin.toFinset, OrthogonalConfiguration.projection E v x, u⟫_ℂ = 0 := by
      intro w hw u hu
      have h0 : OrthogonalConfiguration.projection E w
          (x - ∑ v ∈ hfin.toFinset, OrthogonalConfiguration.projection E v x) = 0 := by
        rw [map_sub, map_sum]
        simp only [hPP, Finset.sum_ite_eq, hw, if_true, sub_self]
      have := OrthogonalConfiguration.finiteDimensional_iSup E
      have : FiniteDimensional ℂ (OrthogonalConfiguration.space E w) :=
        Submodule.finiteDimensional_of_le (le_iSup (OrthogonalConfiguration.space E) w)
      have := FiniteDimensional.complete ℂ (OrthogonalConfiguration.space E w)
      exact (Submodule.mem_orthogonal' _ _).1
        ((Submodule.starProjection_apply_eq_zero_iff _).1 h0) u hu
    have hC : ∀ c : Circle → ℂ, ⟪x - ∑ v ∈ hfin.toFinset, OrthogonalConfiguration.projection E v x,
        ∑ w ∈ hfin.toFinset, c w • OrthogonalConfiguration.projection E w x⟫_ℂ = 0 := by
      intro c
      rw [inner_sum]
      exact Finset.sum_eq_zero fun w hw => by
        rw [inner_smul_right, hR w hw _ (projection_apply_mem E w x), mul_zero]
    have hN : ∀ c : Circle → ℂ, (∀ w, ‖c w‖ = 1) →
        ‖∑ w ∈ hfin.toFinset, c w • OrthogonalConfiguration.projection E w x‖ ^ 2 =
          ∑ w ∈ hfin.toFinset, ‖OrthogonalConfiguration.projection E w x‖ ^ 2 := by
      intro c hc
      have := hV.norm_sum (fun w => c w •
        (⟨_, projection_apply_mem E w x⟩ : OrthogonalConfiguration.space E w)) hfin.toFinset
      simp only [Submodule.coe_subtypeₗᵢ, norm_smul, hc, one_mul, Submodule.coe_norm] at this
      exact this
    have hTx : LabelledConfiguration.toOperator E x =
        (x - ∑ v ∈ hfin.toFinset, OrthogonalConfiguration.projection E v x) +
          ∑ w ∈ hfin.toFinset, (w : ℂ) • OrthogonalConfiguration.projection E w x := by
      rw [hT]
      simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
      abel
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hC fun w => (w : ℂ))
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hC fun _ => 1)
    simp only [one_smul, sub_add_cancel] at h2
    have hN1 := hN (fun w => (w : ℂ)) Circle.norm_coe
    have hN2 := hN (fun _ => 1) fun _ => norm_one
    simp only [one_smul] at hN2
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [hTx, sq, h1, sq, h2, ← sq, ← sq, ← sq, hN1, hN2]
  exact ⟨LinearIsometryEquiv.ofSurjective
    { toLinearMap := (LabelledConfiguration.toOperator E : U →ₗ[ℂ] U), norm_map' := hnorm }
    hsurj, fun x => rfl⟩

/-- The member at `a` is the range of the orthogonal projection `P_{Eₐ}`, so that a
configuration is known from its projections. -/
theorem range_projection {U A : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {a₀ : A}
    (E : OrthogonalConfiguration U A a₀) (a : A) : (E.projection a).range = E.space a := by
  have := E.finiteDimensional_iSup
  have : FiniteDimensional ℂ (E.space a) := Submodule.finiteDimensional_of_le (le_iSup E.space a)
  have := FiniteDimensional.complete ℂ (E.space a)
  exact Submodule.range_starProjection _

/-- The topology on the configurations inside a finite-dimensional `W ≤ U`, for `U` of any
dimension: as a subspace of `C(U, A)` they sit in the product of copies of the bounded operators
on `U` (operator norm) through `E ↦ (P_{Eₐ})ₐ`, a topological embedding. So on each such piece
the topology is the subspace topology inherited from a product of Grassmannians, each Grassmannian
taken inside the operators; neither a finer topology (the discrete one) nor a coarser one has this property.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem isEmbedding_projection_of_le {U A : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (a₀ : A) (W : Submodule ℂ U) [FiniteDimensional ℂ W] :
    Topology.IsEmbedding fun (E : {E : OrthogonalConfiguration U A a₀ // ∀ a, E.space a ≤ W})
      (a : A) => E.1.projection a := by
  refine ⟨⟨le_antisymm ?_ ?_⟩, fun E F h => ?_⟩
  · exact continuous_iff_le_induced.1
      (continuous_pi fun a => (continuous_projection a₀ a).comp continuous_subtype_val)
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hs
    exact isOpen_coinduced.1 ((isOpen_iSup_iff.1 ht) ⟨W, inferInstance⟩)
  · exact Subtype.ext (OrthogonalConfiguration.ext (funext fun a => by
      rw [← range_projection E.1 a, ← range_projection F.1 a, congrFun h a]))

/-- The topology of `C(U, A)` is the colimit topology over the finite-dimensional subspaces of
`U`: a map out of `C(U, A)` is continuous exactly when it is continuous on the configurations
inside each finite-dimensional `W ≤ U`. With `isEmbedding_projection_of_le` this fixes the
topology for every `U`, of finite or infinite dimension.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem continuous_iff_forall_finiteDimensional {U A X : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [TopologicalSpace X] (a₀ : A)
    (f : OrthogonalConfiguration U A a₀ → X) :
    Continuous f ↔ ∀ W : Submodule ℂ U, FiniteDimensional ℂ W →
      Continuous fun E : {E : OrthogonalConfiguration U A a₀ // ∀ a, E.space a ≤ W} => f E.1 := by
  refine ⟨fun h W _ => h.comp continuous_subtype_val, fun h => ?_⟩
  refine continuous_iSup_dom.2 fun W => continuous_coinduced_dom.2 ?_
  have := W.2
  have h1 := h W.1 W.2
  rw [(isEmbedding_projection_of_le a₀ W.1).eq_induced] at h1
  exact h1

/-- For a finite-dimensional `U` the space `C(U, A)` is a subspace of a product of Grassmannians:
`E ↦ (P_{Eₐ})ₐ` is a topological embedding into the product over `A` of the bounded operators on
`U`, each member going to its orthogonal projection. The discrete topology fails this (see
`not_discreteTopology`), and so does any topology for which some `E ↦ P_{Eₐ}` is not continuous.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem isEmbedding_projection {U A : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] (a₀ : A) :
    Topology.IsEmbedding fun (E : OrthogonalConfiguration U A a₀) (a : A) => E.projection a := by
  refine ⟨⟨le_antisymm ?_ ?_⟩, fun E F h => ?_⟩
  · exact continuous_iff_le_induced.1 (continuous_pi fun a => continuous_projection a₀ a)
  · refine le_iSup_of_le ⟨⊤, inferInstance⟩ ?_
    intro s hs
    rw [isOpen_coinduced] at hs
    obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.1 hs
    refine isOpen_induced_iff.2 ⟨t, ht, Set.ext fun E => ?_⟩
    have := congrArg (fun S => (⟨E, fun _ => le_top⟩ :
      {E : OrthogonalConfiguration U A a₀ // ∀ a, E.space a ≤ (⊤ : Submodule ℂ U)}) ∈ S) hts
    simpa using this
  · refine OrthogonalConfiguration.ext (funext fun a => ?_)
    rw [← range_projection E a, ← range_projection F a, congrFun h a]

/-- The configuration on `1₊` whose member is the finite-dimensional subspace `W`. -/
def ofSubmodule {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (W : Submodule ℂ U)
    [FiniteDimensional ℂ W] : OrthogonalConfiguration U (Option Unit) none where
  space o := o.elim ⊥ fun _ => W
  space_basepoint := rfl
  pairwise_isOrtho a b hab := by
    cases a with
    | none => exact Submodule.isOrtho_bot_left
    | some i =>
      cases b with
      | none => exact Submodule.isOrtho_bot_right
      | some j => exact absurd rfl hab
  finiteDimensional_iSup := by
    refine Submodule.finiteDimensional_of_le (S₂ := W) (iSup_le fun o => ?_)
    cases o with
    | none => exact bot_le
    | some _ => exact le_rfl

/-- On `1₊` the topology is induced by the one projection `E ↦ P_{E₁}`, the projection at
the basepoint being zero. -/
theorem isInducing_projection_some {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] :
    Topology.IsInducing fun E : OrthogonalConfiguration U (Option Unit) none =>
      E.projection (some ()) := by
  refine ⟨?_⟩
  rw [(isEmbedding_projection (U := U) (none : Option Unit)).eq_induced]
  simp only [Pi.topologicalSpace, induced_iInf, induced_compose]
  refine le_antisymm (iInf_le _ (some ())) (le_iInf fun o => ?_)
  cases o with
  | none =>
    have h0 : ((fun p : Option Unit → U →L[ℂ] U => p none) ∘
        fun (E : OrthogonalConfiguration U (Option Unit) none) (a : Option Unit) =>
          E.projection a) = fun _ => 0 :=
      funext fun E => projection_eq_zero E none E.space_basepoint
    rw [h0, induced_const]
    exact le_top
  | some u => exact le_rfl

/-- The underlying space of the Γ-space, with its topology: for a finite-dimensional `U`,
`C(U, 1₊)` is homeomorphic, through `E ↦ P_{E₁}`, to the space of orthogonal projections of `U`
(the self-adjoint idempotent operators, in the operator norm). That space is the usual model of
`⊔_{n ≥ 0} Grₙ(U)`, a subspace going to its orthogonal projection; its pieces of fixed rank are
open and closed by `isLocallyConstant_finrank_space`. The bijection of
`exists_equiv_finiteDimensional_submodule` alone says nothing about the topology.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem exists_homeomorph_isSymmetricProjection {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] :
    ∃ h : OrthogonalConfiguration U (Option Unit) none ≃ₜ
        {P : U →L[ℂ] U // (P : U →ₗ[ℂ] U).IsSymmetricProjection},
      ∀ E, (h E : U →L[ℂ] U) = (E.space (some ())).starProjection := by
  let e : OrthogonalConfiguration U (Option Unit) none ≃
      {P : U →L[ℂ] U // (P : U →ₗ[ℂ] U).IsSymmetricProjection} :=
    { toFun := fun E => ⟨(E.space (some ())).starProjection,
        Submodule.isSymmetricProjection_starProjection _⟩
      invFun := fun P => ofSubmodule P.1.range
      left_inv := fun E => by
        refine OrthogonalConfiguration.ext (funext fun o => ?_)
        cases o with
        | none => exact E.space_basepoint.symm
        | some _ => exact Submodule.range_starProjection _
      right_inv := fun P => by
        obtain ⟨_, hP⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.1 P.2
        exact Subtype.ext (ContinuousLinearMap.coe_injective hP).symm }
  refine ⟨e.toHomeomorphOfIsInducing ?_, fun E => rfl⟩
  exact (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).1
    (isInducing_projection_some (U := U))

/-- The disjoint union in the topology: for a finite-dimensional `U` the dimension of each member
is locally constant on `C(U, A)`, so `C(U, A)` is the topological disjoint union of its pieces
with prescribed dimensions, and `C(U, 1₊)` that of the Grassmannians `Grₙ(U)`, `n ≥ 0`. The
dimension is the trace of the orthogonal projection. A connected topology (the indiscrete one, or
one gluing Grassmannians of different ranks) fails this.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem isLocallyConstant_finrank_space {U A : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] (a₀ a : A) :
    IsLocallyConstant fun E : OrthogonalConfiguration U A a₀ => Module.finrank ℂ (E.space a) := by
  rw [IsLocallyConstant.iff_continuous, Nat.isClosedEmbedding_coe_real.isInducing.continuous_iff]
  have htr : ((↑) : ℕ → ℝ) ∘ (fun E : OrthogonalConfiguration U A a₀ =>
      Module.finrank ℂ (E.space a)) = fun E =>
      (LinearMap.trace ℂ U (ContinuousLinearMap.coeLM ℂ (E.projection a))).re := by
    funext E
    have hp : LinearMap.IsProj (E.space a) (ContinuousLinearMap.coeLM ℂ (E.projection a)) :=
      ⟨fun x => projection_apply_mem E a x, fun x hx => projection_apply_eq_self E a hx⟩
    rw [hp.trace]
    simp
  rw [htr]
  exact Complex.continuous_re.comp
    (((LinearMap.trace ℂ U).comp (ContinuousLinearMap.coeLM ℂ)).continuous_of_finiteDimensional.comp
      (continuous_projection a₀ a))

/-- The unit vector `(cos t, sin t)` of `ℂ²`. -/
def rotVec (t : ℝ) : EuclideanSpace ℂ (Fin 2) := !₂[(Real.cos t : ℂ), (Real.sin t : ℂ)]

/-- `(cos t, sin t)` has norm one. -/
theorem norm_rotVec (t : ℝ) : ‖rotVec t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
  simp [rotVec, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- `t ↦ (cos t, sin t)` is continuous. -/
theorem continuous_rotVec : Continuous rotVec := by
  unfold rotVec
  fun_prop

/-- The configuration on `1₊` in `ℂ²` whose member is the line through
`(cos t, sin t)`. -/
def rotLine (t : ℝ) : OrthogonalConfiguration (EuclideanSpace ℂ (Fin 2)) (Option Unit) none :=
  ofSubmodule (ℂ ∙ rotVec t)

/-- A line of `ℂ²` that turns is a continuous path in `C(ℂ², 1₊)`: the points of a Grassmannian
are not isolated. Catches the discrete topology, and any topology finer than that of the
Grassmannians. Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem continuous_rotLine : Continuous rotLine := by
  rw [(isEmbedding_projection (none : Option Unit)).continuous_iff]
  refine continuous_pi fun o => ?_
  cases o with
  | none =>
    have h0 : (fun t => ((fun (E : OrthogonalConfiguration (EuclideanSpace ℂ (Fin 2))
        (Option Unit) none) (a : Option Unit) => E.projection a) ∘ rotLine) t none) =
        fun _ => 0 :=
      funext fun t => projection_eq_zero (rotLine t) none (rotLine t).space_basepoint
    rw [h0]
    exact continuous_const
  | some u =>
    refine continuous_clm_apply.2 fun w => ?_
    have h1 : (fun t => ((fun (E : OrthogonalConfiguration (EuclideanSpace ℂ (Fin 2))
        (Option Unit) none) (a : Option Unit) => E.projection a) ∘ rotLine) t (some u) w) =
        fun t => ⟪rotVec t, w⟫_ℂ • rotVec t :=
      funext fun t => Submodule.starProjection_unit_singleton ℂ (norm_rotVec t) w
    have hi : Continuous fun t => ⟪rotVec t, w⟫_ℂ := continuous_rotVec.inner continuous_const
    rw [h1]
    exact hi.smul continuous_rotVec

/-- The turning line is not constant: the two coordinate axes of `ℂ²` are different points of
`C(ℂ², 1₊)`. Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem rotLine_zero_ne : rotLine 0 ≠ rotLine (Real.pi / 2) := by
  intro h
  have h1 : rotVec 0 ∈ (rotLine (Real.pi / 2)).space (some ()) := by
    rw [← h]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) hc
  simp [rotVec] at this

/-- Non-instance: `C(ℂ², 1₊)` is not discrete, since it contains the non-constant continuous
path of the turning line. Catches the discrete topology, for which every `E ↦ P_{Eₐ}` is
continuous too. Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem not_discreteTopology :
    ¬ DiscreteTopology (OrthogonalConfiguration (EuclideanSpace ℂ (Fin 2)) (Option Unit) none) :=
  fun _ => rotLine_zero_ne
    (((IsLocallyConstant.iff_continuous _).2 continuous_rotLine).apply_eq_of_preconnectedSpace 0
      (Real.pi / 2))

/-- The source's points give the notion back: for a finite based set `A`, every family of
pairwise orthogonal finite-dimensional subspaces of `U` that is zero at the basepoint is the
family of a configuration, the finite span asked by the structure holding by itself. With
`finiteDimensional_space` the configurations on a finite `A` are exactly the source's families.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem exists_space_eq_of_finite {U A : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [Finite A] (a₀ : A) (F : A → Submodule ℂ U) (h₀ : F a₀ = ⊥)
    (hF : Pairwise fun a b => F a ⟂ F b) (hfd : ∀ a, FiniteDimensional ℂ (F a)) :
    ∃ E : OrthogonalConfiguration U A a₀, E.space = F :=
  ⟨⟨F, h₀, hF, inferInstance⟩, rfl⟩

/-- The Grassmannian coordinates of `C(U, α)(E)`: away from the basepoint, the orthogonal
projection onto the member at `b` is the sum of the projections onto the members of `E` over the
fibre of `α` at `b`, these being pairwise orthogonal.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem projection_map_of_ne {U A B : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [Fintype A] [DecidableEq B] {a₀ : A} {b₀ : B} (α : A → B) (E : OrthogonalConfiguration U A a₀)
    {b : B} (hb : b ≠ b₀) :
    (E.map (b₀ := b₀) α).projection b = ∑ a with α a = b, E.projection a := by
  classical
  refine ContinuousLinearMap.ext fun x => ?_
  set y : U := ∑ a with α a = b, E.projection a x with hy
  have hspace := map_space_of_ne (b₀ := b₀) α E hb
  have hymem : y ∈ (E.map (b₀ := b₀) α).space b := by
    rw [hspace]
    refine Submodule.sum_mem _ fun a ha => ?_
    exact (le_iSup (fun a : {a // α a = b} => E.space a) ⟨a, (Finset.mem_filter.1 ha).2⟩)
      (projection_apply_mem E a x)
  have hortho : x - y ∈ ((E.map (b₀ := b₀) α).space b)ᗮ := by
    rw [hspace, Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.iSup_induction (motive := fun w => ⟪w, x - y⟫_ℂ = 0) _ hw
      (fun a' w hw => ?_) (inner_zero_left _) fun u v hu hv => by
        rw [inner_add_left, hu, hv, add_zero]
    have h1 : ⟪w, x - E.projection a'.1 x⟫_ℂ = 0 := by
      have := E.finiteDimensional_iSup
      have : FiniteDimensional ℂ (E.space a'.1) :=
        Submodule.finiteDimensional_of_le (le_iSup E.space a'.1)
      have := FiniteDimensional.complete ℂ (E.space a'.1)
      exact Submodule.sub_starProjection_mem_orthogonal (K := E.space a'.1) x w hw
    have h2 : ∀ a ∈ (Finset.univ.filter fun a => α a = b).erase a'.1,
        ⟪w, E.projection a x⟫_ℂ = 0 := fun a ha =>
      (E.pairwise_isOrtho (Finset.ne_of_mem_erase ha).symm).inner_eq hw
        (projection_apply_mem E a x)
    have ha' : a'.1 ∈ Finset.univ.filter fun a => α a = b :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, a'.2⟩
    rw [hy, ← Finset.add_sum_erase _ _ ha', ← sub_sub, inner_sub_right, h1, inner_sum,
      Finset.sum_eq_zero h2, sub_zero]
  have hx : x = y + (x - y) := by abel
  rw [_root_.sum_apply, ← hy]
  conv_lhs => rw [hx]
  rw [map_add, projection_apply_eq_self _ b hymem,
    projection_apply_eq_zero_of_mem_orthogonal _ b hortho, add_zero]

/-- `C(U, α)` preserves the basepoint, for every map of labels `α`: the sums of zero subspaces
are zero. Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem map_empty {U A B : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (a₀ : A) (b₀ : B)
    (α : A → B) :
    (OrthogonalConfiguration.empty : OrthogonalConfiguration U A a₀).map (b₀ := b₀) α =
      OrthogonalConfiguration.empty := by
  refine OrthogonalConfiguration.ext (funext fun b => ?_)
  by_cases hb : b = b₀
  · rw [hb, OrthogonalConfiguration.space_basepoint, OrthogonalConfiguration.space_basepoint]
  · rw [map_space_of_ne α _ hb]
    exact le_antisymm (iSup_le fun _ => le_rfl) bot_le

/-- The basepoints are forced: a choice of a point in every `C(U, A)` that the maps `C(U, α)` of
based maps `α` preserve is the zero family, since it is the image of the only point of
`C(U, 0₊)`. -/
theorem eq_empty_of_natural {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (e : ∀ (A : Type) (a₀ : A), OrthogonalConfiguration U A a₀)
    (he : ∀ (A B : Type) (a₀ : A) (b₀ : B) (α : A → B), α a₀ = b₀ →
      (e A a₀).map (b₀ := b₀) α = e B b₀) (A : Type) (a₀ : A) :
    e A a₀ = OrthogonalConfiguration.empty := by
  rw [← he PUnit A PUnit.unit a₀ (fun _ => a₀) rfl,
    show e PUnit PUnit.unit = OrthogonalConfiguration.empty from
      OrthogonalConfiguration.ext (funext fun _ => (e PUnit PUnit.unit).space_basepoint),
    map_empty]

/-- `C(U, α)` is a continuous map for a finite label set `A`, as in the source, where it is a map
of based spaces (with `map_empty`): on the configurations inside a finite-dimensional `W ≤ U` its
Grassmannian coordinates are finite sums of those of the argument (`projection_map_of_ne`). The
target label set `B` may be any type.
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem continuous_map {U A B : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Finite A]
    (a₀ : A) (b₀ : B) (α : A → B) :
    Continuous (OrthogonalConfiguration.map (U := U) (a₀ := a₀) (b₀ := b₀) α) := by
  classical
  cases nonempty_fintype A
  refine (continuous_iff_forall_finiteDimensional a₀ _).2 fun W hW => ?_
  have hle : ∀ E : {E : OrthogonalConfiguration U A a₀ // ∀ a, E.space a ≤ W}, ∀ b,
      (E.1.map (b₀ := b₀) α).space b ≤ W := by
    intro E b
    by_cases hb : b = b₀
    · rw [hb, OrthogonalConfiguration.space_basepoint]
      exact bot_le
    · rw [map_space_of_ne α E.1 hb]
      exact iSup_le fun a => E.2 a
  have hg : Continuous fun E : {E : OrthogonalConfiguration U A a₀ // ∀ a, E.space a ≤ W} =>
      (⟨E.1.map α, hle E⟩ : {F : OrthogonalConfiguration U B b₀ // ∀ b, F.space b ≤ W}) := by
    rw [(isEmbedding_projection_of_le b₀ W).continuous_iff]
    refine continuous_pi fun b => ?_
    by_cases hb : b = b₀
    · have h0 : ∀ E : {E : OrthogonalConfiguration U A a₀ // ∀ a, E.space a ≤ W},
          (E.1.map (b₀ := b₀) α).projection b = 0 := fun E =>
        projection_eq_zero _ b (by rw [hb, OrthogonalConfiguration.space_basepoint])
      simp only [Function.comp_def, h0]
      exact continuous_const
    · simp only [Function.comp_def, projection_map_of_ne α _ hb]
      exact continuous_finsetSum _ fun a _ =>
        (continuous_projection a₀ a).comp continuous_subtype_val
  exact continuous_subtype_val.comp hg

/-- The fibres of the class map with the generating relation written out: two representatives
`(n, k, E)` and `(m, k', E')` give the same point of `Λ(K, U)` exactly when the equivalence
relation generated by the steps `(k ∘ α, E) ∼ (k, α_* E)`, for the based maps `α : n₊ → m₊`,
relates them. So `CoendRel` is that generated relation and no other relation with the fibres of
`mk'` as classes is meant.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem mk'_eq_mk'_iff_eqvGen {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (k₀ : K) {n m : ℕ} (k : Fin n → K) (E : OrthogonalConfiguration U (Option (Fin n)) none)
    (k' : Fin m → K) (E' : OrthogonalConfiguration U (Option (Fin m)) none) :
    LabelledConfiguration.mk' k₀ k E = LabelledConfiguration.mk' k₀ k' E' ↔
      Relation.EqvGen (fun p q : Σ n : ℕ, (Fin n → K) ×
          OrthogonalConfiguration U (Option (Fin n)) none =>
        ∃ α : Option (Fin p.1) → Option (Fin q.1), α none = none ∧
          p.2.1 = (fun i => (α (some i)).elim k₀ q.2.1) ∧ q.2.2 = p.2.2.map α)
        ⟨n, k, E⟩ ⟨m, k', E'⟩ :=
  mk'_eq_mk'_iff k₀ k E k' E'

/-- The topology of `Λ(K, U)` is the quotient topology of `⊔ₙ Kⁿ × C(U, n₊)`: the class map is a
quotient map, onto, and a subset of `Λ(K, U)` is open exactly when its preimage is. Neither a
finer nor a coarser topology has this property.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem isQuotientMap_mk' {U K : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [TopologicalSpace K] (k₀ : K) :
    Topology.IsQuotientMap fun p : Σ n : ℕ, (Fin n → K) ×
      OrthogonalConfiguration U (Option (Fin n)) none =>
        LabelledConfiguration.mk' k₀ p.2.1 p.2.2 :=
  ⟨⟨rfl⟩, fun E => by
    obtain ⟨n, k, F, h⟩ := mk'_surjective k₀ E
    exact ⟨⟨n, k, F⟩, h⟩⟩

/-- Maps out of `Λ(K, U)`: a map is continuous exactly when it is continuous on every
`Kⁿ × C(U, n₊)`, as a function of the points `k₁, …, kₙ` and the labels `E₁, …, Eₙ` together.
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
theorem continuous_iff_forall_comp_mk' {U K X : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [TopologicalSpace K] [TopologicalSpace X] (k₀ : K)
    (f : LabelledConfiguration U K k₀ → X) :
    Continuous f ↔ ∀ n : ℕ, Continuous fun p : (Fin n → K) ×
      OrthogonalConfiguration U (Option (Fin n)) none =>
        f (LabelledConfiguration.mk' k₀ p.1 p.2) := by
  rw [(isQuotientMap_mk' k₀).continuous_iff, continuous_sigma_iff]
  rfl

/-- The operators `S` on `U` and `T` on `V` act on `U ⊗ V` by `S ⊗ T`; evaluated at one
vector this depends continuously on the pair `(S, T)`. -/
theorem continuous_map_apply {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x : U ⊗[ℂ] V) :
    Continuous fun p : (U →L[ℂ] U) × (V →L[ℂ] V) =>
      TensorProduct.map p.1.toLinearMap p.2.toLinearMap x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact continuous_const
  | tmul u v =>
    simp only [TensorProduct.map_tmul]
    exact TensorProduct.continuous_tmul.comp
      (((ContinuousLinearMap.apply ℂ U u).continuous.comp continuous_fst).prodMk
        ((ContinuousLinearMap.apply ℂ V v).continuous.comp continuous_snd))
  | add x y hx hy => simp only [map_add]; exact hx.add hy

/-- Inside the finite-dimensional `W ⊗ W'` the orthogonal projection onto `E_a ⊗ F_b` is
`P_{E_a} ⊗ P_{F_b}` after the projection onto `W ⊗ W'`. -/
theorem projection_tensor_apply {U V A B : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {a₀ : A} {b₀ : B}
    (E : OrthogonalConfiguration U A a₀) (F : OrthogonalConfiguration V B b₀)
    (W : Submodule ℂ U) (W' : Submodule ℂ V)
    [(Submodule.map₂ (TensorProduct.mk ℂ U V) W W').HasOrthogonalProjection]
    (hE : ∀ a, E.space a ≤ W) (hF : ∀ b, F.space b ≤ W') (a : A) (b : B) (t : U ⊗[ℂ] V) :
    (OrthogonalConfiguration.tensor E F).projection (a, b) t =
      TensorProduct.map (E.projection a).toLinearMap (F.projection b).toLinearMap
        ((Submodule.map₂ (TensorProduct.mk ℂ U V) W W').starProjection t) := by
  set W'' := Submodule.map₂ (TensorProduct.mk ℂ U V) W W' with hW
  set K := (OrthogonalConfiguration.tensor E F).space (a, b) with hK
  have := finiteDimensional_space (OrthogonalConfiguration.tensor E F) (a, b)
  have := FiniteDimensional.complete ℂ ↥K
  have hmem : ∀ s, TensorProduct.map (E.projection a).toLinearMap (F.projection b).toLinearMap s ∈
      K := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul u v =>
      exact Submodule.apply_mem_map₂ (TensorProduct.mk ℂ U V) (projection_apply_mem E a u)
        (projection_apply_mem F b v)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hsym : ∀ e ∈ E.space a, ∀ f ∈ F.space b, ∀ s : U ⊗[ℂ] V, ⟪e ⊗ₜ[ℂ] f,
      TensorProduct.map (E.projection a).toLinearMap (F.projection b).toLinearMap s⟫_ℂ =
        ⟪e ⊗ₜ[ℂ] f, s⟫_ℂ := by
    intro e he f hf s
    have := E.finiteDimensional_iSup
    have := finiteDimensional_space E a
    have := FiniteDimensional.complete ℂ (E.space a)
    have := F.finiteDimensional_iSup
    have := finiteDimensional_space F b
    have := FiniteDimensional.complete ℂ (F.space b)
    induction s using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | tmul u v =>
      simp only [TensorProduct.map_tmul, TensorProduct.inner_tmul, ContinuousLinearMap.coe_coe]
      congr 1
      · show ⟪e, (E.space a).starProjection u⟫_ℂ = _
        rw [← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 he]
      · show ⟪f, (F.space b).starProjection v⟫_ℂ = _
        rw [← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 hf]
    | add x y hx hy => rw [map_add, inner_add_right, inner_add_right, hx, hy]
  show K.starProjection t = _
  refine Submodule.eq_starProjection_of_mem_orthogonal (hmem _) ?_
  rw [Submodule.mem_orthogonal]
  intro z hz
  have hz' : z ∈ Submodule.span ℂ
      (Set.image2 (fun e f => e ⊗ₜ[ℂ] f) (E.space a : Set U) (F.space b : Set V)) := by
    simpa [hK, OrthogonalConfiguration.tensor, Submodule.map₂_eq_span_image2] using hz
  induction hz' using Submodule.span_induction with
  | mem z h =>
    obtain ⟨e, he, f, hf, rfl⟩ := h
    have h2 : e ⊗ₜ[ℂ] f ∈ W'' :=
      Submodule.apply_mem_map₂ (TensorProduct.mk ℂ U V) (hE a he) (hF b hf)
    rw [inner_sub_right, hsym e he f hf, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 h2, sub_self]
  | zero => exact inner_zero_left _
  | add x y hx' hy' hx hy =>
    rw [inner_add_left]
    rw [hx (by simpa [hK, OrthogonalConfiguration.tensor, Submodule.map₂_eq_span_image2] using hx'),
      hy (by simpa [hK, OrthogonalConfiguration.tensor, Submodule.map₂_eq_span_image2] using hy'),
      add_zero]
  | smul c x hx' hx =>
    rw [inner_smul_left,
      hx (by simpa [hK, OrthogonalConfiguration.tensor, Submodule.map₂_eq_span_image2] using hx'),
      mul_zero]

/-- `(S, T) ↦ (S ⊗ T) ∘ P_X` is continuous in the operator norm for a finite-dimensional
`X ≤ U ⊗ V`, being continuous at each vector of `X`. -/
theorem continuous_map_comp_projection {U V : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (X : Submodule ℂ (U ⊗[ℂ] V)) [FiniteDimensional ℂ X] [X.HasOrthogonalProjection] :
    Continuous fun p : (U →L[ℂ] U) × (V →L[ℂ] V) =>
      (LinearMap.toContinuousLinearMap
        ((TensorProduct.map p.1.toLinearMap p.2.toLinearMap).comp X.subtype)).comp
          X.orthogonalProjectionOnto := by
  refine Continuous.clm_comp (g := fun p : (U →L[ℂ] U) × (V →L[ℂ] V) =>
      LinearMap.toContinuousLinearMap
        ((TensorProduct.map p.1.toLinearMap p.2.toLinearMap).comp X.subtype))
    (f := fun _ => X.orthogonalProjectionOnto) ?_ continuous_const
  rw [continuous_clm_apply (𝕜 := ℂ) (E := ↥X) (F := U ⊗[ℂ] V)]
  exact fun x => continuous_map_apply (x : U ⊗[ℂ] V)

/-- `(E, F) ↦ E ⊗ F` is continuous on the pieces inside finite-dimensional `W ≤ U`, `W' ≤ V`:
its Grassmannian coordinates are the products `P_{E_a} ⊗ P_{F_b}`. -/
theorem continuous_tensor {U V A B : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a₀ : A) (b₀ : B)
    (W : Submodule ℂ U) (W' : Submodule ℂ V) [FiniteDimensional ℂ W] [FiniteDimensional ℂ W'] :
    Continuous fun p : {E : OrthogonalConfiguration U A a₀ // ∀ a, E.space a ≤ W} ×
        {F : OrthogonalConfiguration V B b₀ // ∀ b, F.space b ≤ W'} =>
      OrthogonalConfiguration.tensor p.1.1 p.2.1 := by
  have hfd : FiniteDimensional ℂ ↥(Submodule.map₂ (TensorProduct.mk ℂ U V) W W') :=
    (Submodule.fg_iff_finiteDimensional _).1 (Submodule.FG.map₂ (TensorProduct.mk ℂ U V)
      ((Submodule.fg_iff_finiteDimensional W).2 inferInstance)
      ((Submodule.fg_iff_finiteDimensional W').2 inferInstance))
  set W'' := Submodule.map₂ (TensorProduct.mk ℂ U V) W W' with hW
  have := FiniteDimensional.complete ℂ ↥W''
  have hle : ∀ p : {E : OrthogonalConfiguration U A a₀ // ∀ a, E.space a ≤ W} ×
      {F : OrthogonalConfiguration V B b₀ // ∀ b, F.space b ≤ W'}, ∀ q,
      (OrthogonalConfiguration.tensor p.1.1 p.2.1).space q ≤ W'' :=
    fun p q => Submodule.map₂_le_map₂ (p.1.2 q.1) (p.2.2 q.2)
  have hg : Continuous fun p : {E : OrthogonalConfiguration U A a₀ // ∀ a, E.space a ≤ W} ×
      {F : OrthogonalConfiguration V B b₀ // ∀ b, F.space b ≤ W'} =>
      (⟨OrthogonalConfiguration.tensor p.1.1 p.2.1, hle p⟩ :
        {G : OrthogonalConfiguration (U ⊗[ℂ] V) (A × B) (a₀, b₀) // ∀ q, G.space q ≤ W''}) := by
    rw [(isEmbedding_projection_of_le (a₀, b₀) W'').continuous_iff]
    refine continuous_pi fun q => ?_
    have hp : Continuous fun p : {E : OrthogonalConfiguration U A a₀ // ∀ a, E.space a ≤ W} ×
        {F : OrthogonalConfiguration V B b₀ // ∀ b, F.space b ≤ W'} =>
        (p.1.1.projection q.1, p.2.1.projection q.2) :=
      ((continuous_projection a₀ q.1).comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_projection b₀ q.2).comp (continuous_subtype_val.comp continuous_snd))
    refine ((continuous_map_comp_projection W'').comp hp).congr fun p => ?_
    exact ContinuousLinearMap.ext fun t =>
      (projection_tensor_apply p.1.1 p.2.1 W W' p.1.2 p.2.2 q.1 q.2 t).symm
  exact continuous_subtype_val.comp hg

/-- The label `(i, j)` of a pair of indices among `n * m` indices. -/
def pairIndex {n m : ℕ} (o : Option (Fin n) × Option (Fin m)) : Option (Fin (n * m)) :=
  o.1.bind fun i => o.2.map fun j => finProdFinEquiv (i, j)

/-- The labels `kᵢ ∧ lⱼ` of the pairs of indices. -/
def pairLabels {K L : Type*} (k₀ : K) (l₀ : L) {n m : ℕ} (k : Fin n → K) (l : Fin m → L) :
    Fin (n * m) → Quot (LabelledConfiguration.SmashRel k₀ l₀) :=
  fun i => Quot.mk _ (k (finProdFinEquiv.symm i).1, l (finProdFinEquiv.symm i).2)

/-- The formula on representatives, labels allowed to collide or to be basepoints: the product of
`[Eᵢ; kᵢ]` and `[Fⱼ; lⱼ]` is `[Eᵢ ⊗ Fⱼ; kᵢ ∧ lⱼ]`, one subspace for each of the `n * m` pairs. -/
theorem smashMul_mk'_mk' {U V K L : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (k₀ : K) (l₀ : L) {n m : ℕ}
    (k : Fin n → K) (l : Fin m → L) (E : OrthogonalConfiguration U (Option (Fin n)) none)
    (F : OrthogonalConfiguration V (Option (Fin m)) none) :
    LabelledConfiguration.smashMul (LabelledConfiguration.mk' k₀ k E)
        (LabelledConfiguration.mk' l₀ l F) =
      LabelledConfiguration.mk' (Quot.mk _ (k₀, l₀)) (pairLabels k₀ l₀ k l)
        ((OrthogonalConfiguration.tensor E F).map (b₀ := none) pairIndex) := by
  have h1 : LabelledConfiguration.mk' (Quot.mk _ (k₀, l₀)) (pairLabels k₀ l₀ k l)
      ((OrthogonalConfiguration.tensor E F).map (b₀ := none) pairIndex) =
      (OrthogonalConfiguration.tensor E F).map
        (b₀ := Quot.mk (LabelledConfiguration.SmashRel k₀ l₀) (k₀, l₀))
        fun o => Quot.mk _ (o.1.elim k₀ k, o.2.elim l₀ l) := by
    refine (map_map (b₀ := none) pairIndex _ rfl _).trans (map_congr_of_ne_bot _ _ _ ?_)
    rintro ⟨_ | i, _ | j⟩ _ <;>
      simp only [Function.comp_apply, pairIndex, Option.bind_none, Option.bind_some,
        Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, pairLabels,
        Equiv.symm_apply_apply]
    · exact (smash_mk_eq_basepoint (p := (k₀, l j)) (Or.inl rfl)).symm
    · exact (smash_mk_eq_basepoint (p := (k i, l₀)) (Or.inr rfl)).symm
  rw [h1]
  refine (eq_smashMul_of_space_mk _ _ _ fun a b ha hb => ?_).symm
  rw [map_space_of_ne _ _ (smash_mk_ne_basepoint ha hb)]
  have hE : (LabelledConfiguration.mk' k₀ k E).space a =
      ⨆ o : {o // Option.elim o k₀ k = a}, E.space o := map_space_of_ne _ E ha
  have hF : (LabelledConfiguration.mk' l₀ l F).space b =
      ⨆ o : {o // Option.elim o l₀ l = b}, F.space o := map_space_of_ne _ F hb
  rw [hE, hF, Submodule.map₂_iSup_left]
  simp only [Submodule.map₂_iSup_right]
  refine le_antisymm (iSup_le fun ⟨⟨o, o'⟩, ho⟩ => ?_)
    (iSup_le fun ⟨o, ho⟩ => iSup_le fun ⟨o', ho'⟩ => ?_)
  · have h := (smash_mk_eq_iff (p := (o.elim k₀ k, o'.elim l₀ l)) (q := (a, b)) ⟨ha, hb⟩).1 ho
    injection h with h1 h2
    exact le_iSup_of_le ⟨o, h1⟩ (le_iSup_of_le ⟨o', h2⟩ le_rfl)
  · refine le_iSup_of_le ⟨(o, o'), ?_⟩ le_rfl
    show Quot.mk _ (o.elim k₀ k, o'.elim l₀ l) = _
    rw [ho, ho']

/-- The multiplication is continuous on representatives, as the source's map is: for all `n`,
`m` and all finite-dimensional `W ≤ U`, `W' ≤ V` it is continuous as a function of the labels
`k`, `l` and of the configurations inside `W` and `W'` together, into `C(U ⊗ V, K ∧ L)` with the
quotient topology, `K ∧ L` carrying that of `K × L`. These pieces determine the topologies of
`C(U, K)` and `C(V, L)` (`continuous_iff_forall_comp_mk'`,
`continuous_iff_forall_finiteDimensional`). -/
theorem continuous_smashMul {U V K L : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [TopologicalSpace K] [TopologicalSpace L]
    (k₀ : K) (l₀ : L) (n m : ℕ) (W : Submodule ℂ U) (W' : Submodule ℂ V)
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ W'] :
    Continuous fun p : ((Fin n → K) ×
        {E : OrthogonalConfiguration U (Option (Fin n)) none // ∀ a, E.space a ≤ W}) ×
        ((Fin m → L) ×
        {F : OrthogonalConfiguration V (Option (Fin m)) none // ∀ b, F.space b ≤ W'}) =>
      LabelledConfiguration.smashMul (LabelledConfiguration.mk' k₀ p.1.1 p.1.2.1)
        (LabelledConfiguration.mk' l₀ p.2.1 p.2.2.1) := by
  simp only [smashMul_mk'_mk']
  have hq : Continuous fun q : (Fin (n * m) → Quot (LabelledConfiguration.SmashRel k₀ l₀)) ×
      OrthogonalConfiguration (U ⊗[ℂ] V) (Option (Fin (n * m))) none =>
      LabelledConfiguration.mk' (Quot.mk (LabelledConfiguration.SmashRel k₀ l₀) (k₀, l₀))
        q.1 q.2 :=
    ((isQuotientMap_mk' _).continuous).comp (continuous_sigmaMk (i := n * m))
  refine hq.comp (f := fun p : ((Fin n → K) ×
        {E : OrthogonalConfiguration U (Option (Fin n)) none // ∀ a, E.space a ≤ W}) ×
        ((Fin m → L) ×
        {F : OrthogonalConfiguration V (Option (Fin m)) none // ∀ b, F.space b ≤ W'}) =>
      (pairLabels k₀ l₀ p.1.1 p.2.1,
        (OrthogonalConfiguration.tensor p.1.2.1 p.2.2.1).map (b₀ := none) pairIndex))
    (Continuous.prodMk ?_ ?_)
  · refine continuous_pi fun i => continuous_quot_mk.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_apply _).comp (continuous_fst.comp continuous_fst)
    · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  · have hm := continuous_map (U := U ⊗[ℂ] V) ((none : Option (Fin n)), (none : Option (Fin m)))
      (none : Option (Fin (n * m))) pairIndex
    refine hm.comp (f := fun p : ((Fin n → K) ×
        {E : OrthogonalConfiguration U (Option (Fin n)) none // ∀ a, E.space a ≤ W}) ×
        ((Fin m → L) ×
        {F : OrthogonalConfiguration V (Option (Fin m)) none // ∀ b, F.space b ≤ W'}) =>
      OrthogonalConfiguration.tensor p.1.2.1 p.2.2.1) ?_
    have ht := continuous_tensor (U := U) (V := V) (A := Option (Fin n)) (B := Option (Fin m))
      none none W W'
    exact ht.comp (f := fun p : ((Fin n → K) ×
        {E : OrthogonalConfiguration U (Option (Fin n)) none // ∀ a, E.space a ≤ W}) ×
        ((Fin m → L) ×
        {F : OrthogonalConfiguration V (Option (Fin m)) none // ∀ b, F.space b ≤ W'}) =>
      (p.1.2, p.2.2))
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))

end LabelledConfigurationSanity

end
