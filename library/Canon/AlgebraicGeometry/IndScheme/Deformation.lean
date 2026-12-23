import Canon.AlgebraicGeometry.IndScheme.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

universe u

open CategoryTheory Limits Opposite TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A dg Lie algebra `L = ⊕_{i ≥ 0} A^i` over `k`: a bracket `[A^i, A^j] ⊆ A^{i+j}`, `d : A^i →
A^{i+1}`, `d² = 0`, with graded antisymmetry, the graded Jacobi identity and the Leibniz rule.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
structure NatGradedDGLieAlgebra (k L : Type u) [Field k] [AddCommGroup L] [Module k L] where
  /-- The homogeneous components `A^i`, with `L = ⊕ A^i`. -/
  grading : ℕ → Submodule k L
  isInternal : DirectSum.IsInternal grading
  /-- The bracket, of degree `0`. -/
  bracket : L →ₗ[k] L →ₗ[k] L
  /-- The differential, of degree `+1`. -/
  d : L →ₗ[k] L
  bracket_mem {i j : ℕ} {a b : L} : a ∈ grading i → b ∈ grading j → bracket a b ∈ grading (i + j)
  d_mem {i : ℕ} {a : L} : a ∈ grading i → d a ∈ grading (i + 1)
  d_d (a : L) : d (d a) = 0
  bracket_swap {i j : ℕ} {a b : L} : a ∈ grading i → b ∈ grading j →
    bracket a b = -((-1 : ℤ) ^ (i * j) • bracket b a)
  jacobi {i j : ℕ} {a b : L} (c : L) : a ∈ grading i → b ∈ grading j →
    bracket a (bracket b c) = bracket (bracket a b) c + (-1 : ℤ) ^ (i * j) • bracket b (bracket a c)
  d_bracket {i : ℕ} {a : L} (b : L) : a ∈ grading i →
    d (bracket a b) = bracket (d a) b + (-1 : ℤ) ^ i • bracket a (d b)

/-- A `𝔤`-deformation diagram `(A, ε)`: a dgla `A`, a Lie map `ε : A⁰ → 𝔤`, `𝔤 = Lie G ⊆ 𝔤𝔩_ι(k)`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
structure DeformationDiagram (k L ι : Type u) [Field k] [AddCommGroup L] [Module k L] [Fintype ι]
    [DecidableEq ι] (g : LieSubalgebra k (Matrix ι ι k)) extends NatGradedDGLieAlgebra k L where
  /-- The augmentation `ε : A⁰ → 𝔤 ⊆ 𝔤𝔩_ι(k)`. -/
  ε : grading 0 →ₗ[k] Matrix ι ι k
  ε_mem (a : grading 0) : ε a ∈ g
  ε_bracket (a b : grading 0) : ε ⟨bracket a b, bracket_mem a.2 b.2⟩ = ⁅ε a, ε b⁆

/-- `∑_{i < N} X^i / (i + j)!`; if `X^N = 0`, `e^X` (`j = 0`) and `(e^X - 1)/X` (`j = 1`).
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
noncomputable def DeformationDiagram.expSeries (k : Type u) {A : Type u} [Field k] [Ring A]
    [Algebra k A] (j N : ℕ) (X : A) : A :=
  ∑ i ∈ Finset.range N, (((i + j).factorial : k)⁻¹) • X ^ i

variable {k L ι : Type u} [Field k] [AddCommGroup L] [Module k L] [Fintype ι] [DecidableEq ι]
  (S : Type u) [CommRing S] [Algebra k S] [IsLocalRing S]

/-- `G°(S) = exp(𝔤 ⊗ m_S) ⊆ GL_ι(S)`, with `𝔤 ⊗ m_S` spanned by the `s • x`, `x ∈ 𝔤`, `s ∈ m_S`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
def LieSubalgebra.formalGroup [CharZero k] (g : LieSubalgebra k (Matrix ι ι k)) :
    Set (Matrix ι ι S) :=
  {h | ∃ X ∈ Submodule.span k {Y | ∃ x ∈ g, ∃ s ∈ IsLocalRing.maximalIdeal S,
      Y = s • (Algebra.linearMap k S).mapMatrix x},
    ∃ N : ℕ, X ^ N = 0 ∧ h = DeformationDiagram.expSeries k 0 N X}

namespace DeformationDiagram
variable {g : LieSubalgebra k (Matrix ι ι k)} (D : DeformationDiagram k L ι g)

/-- `A^i ⊗ m_S → L ⊗ S`; its range is `A^i ⊗ m_S` (`k` is a field).
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
def maxIncl (i : ℕ) :
    D.grading i ⊗[k] (IsLocalRing.maximalIdeal S).restrictScalars k →ₗ[k] L ⊗[k] S :=
  TensorProduct.map (D.grading i).subtype (Submodule.subtype _)

/-- The bracket of `L ⊗ S`, `[a ⊗ s, b ⊗ t] = [a, b] ⊗ st`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
noncomputable def bracketS : L ⊗[k] S →ₗ[k] L ⊗[k] S →ₗ[k] L ⊗[k] S :=
  TensorProduct.map₂ D.bracket (LinearMap.mul k S)

/-- `ε ⊗ m_S : A⁰ ⊗ m_S → 𝔤 ⊗ m_S ⊆ 𝔤𝔩_ι(S)`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
noncomputable def epsS :
    D.grading 0 ⊗[k] (IsLocalRing.maximalIdeal S).restrictScalars k →ₗ[k] Matrix ι ι S :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun a s => (s : S) • (Algebra.linearMap k S).mapMatrix (D.ε a))
    (fun _ _ _ => by simp only [map_add, smul_add])
    (fun _ _ _ => by rw [map_smul, map_smul, smul_comm])
    (fun _ _ _ => by simp only [Submodule.coe_add, add_smul])
    (fun _ _ _ => by simp only [Submodule.coe_smul, smul_assoc]))

/-- The Maurer–Cartan elements `η ∈ A¹ ⊗ m_S`, `dη + ½[η, η] = 0` in `A² ⊗ m_S`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
def maurerCartanSet [CharZero k] : Set (L ⊗[k] S) :=
  {η | η ∈ LinearMap.range (D.maxIncl S 1) ∧ D.d.rTensor S η + (2 : k)⁻¹ • D.bracketS S η η = 0}

/-- Gauge step by `u`: `(η, h) ↦ (η + ((e^{ad u} - 1)/ad u)([u, η] - du), e^{ε(u)} h)`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
def gaugeRel [CharZero k] (p q : (L ⊗[k] S) × Matrix ι ι S) : Prop :=
  ∃ (v : D.grading 0 ⊗[k] (IsLocalRing.maximalIdeal S).restrictScalars k) (N M : ℕ),
    D.bracketS S (D.maxIncl S 0 v) ^ N = 0 ∧ D.epsS S v ^ M = 0 ∧
    q.1 = p.1 + expSeries k 1 N (D.bracketS S (D.maxIncl S 0 v))
      (D.bracketS S (D.maxIncl S 0 v) p.1 - D.d.rTensor S (D.maxIncl S 0 v)) ∧
    q.2 = expSeries k 0 M (D.epsS S v) * p.2

/-- The Maurer–Cartan functor `F(S, A, ε)`: pairs `(η, h)`, `η` Maurer–Cartan, `h ∈ G°(S)`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
def maurerCartanFunctor [CharZero k] : Set ((L ⊗[k] S) × Matrix ι ι S) :=
  {p | p.1 ∈ D.maurerCartanSet S ∧ p.2 ∈ LieSubalgebra.formalGroup S g}

/-- The deformation functor `R(S, A, ε) = F(S, A, ε) / G°(A⁰, S)`, the quotient by gauge.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
def deformationFunctor [CharZero k] : Type u :=
  Quot fun p q : maurerCartanFunctor S D => D.gaugeRel S p.1 q.1

section Functoriality

variable {S} {S' : Type u} [CommRing S'] [Algebra k S'] [IsLocalRing S'] (φ : S →ₐ[k] S')
  [IsLocalHom φ]

/-- A local `k`-algebra map `φ : S → S'` restricted to `m_S → m_{S'}`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
def maxIdealMap :
    (IsLocalRing.maximalIdeal S).restrictScalars k →ₗ[k]
      (IsLocalRing.maximalIdeal S').restrictScalars k :=
  φ.toLinearMap.restrict fun s hs => by
    simp only [Submodule.restrictScalars_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      AlgHom.toLinearMap_apply] at hs ⊢
    exact fun h => hs (isUnit_of_map_unit φ s h)

variable [CharZero k]

/-- `(η, h) ↦ ((id ⊗ φ)(η), φ(h))`, the map `F(S) → F(S')` before restriction.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
def baseChange (p : (L ⊗[k] S) × Matrix ι ι S) : (L ⊗[k] S') × Matrix ι ι S' :=
  (φ.toLinearMap.lTensor L p.1, φ.mapMatrix p.2)

/-- The map `F(S, A, ε) → F(S', A, ε)`, `(η, h) ↦ ((id ⊗ φ)(η), φ(h))`, along a local `k`-algebra
map `φ : S → S'`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
def maurerCartanFunctorMap (p : D.maurerCartanFunctor S) : D.maurerCartanFunctor S' :=
  ⟨baseChange φ p.1, by
    have hmaxIncl (w : D.grading 1 ⊗[k] (IsLocalRing.maximalIdeal S).restrictScalars k) :
        φ.toLinearMap.lTensor L (D.maxIncl S 1 w) =
          D.maxIncl S' 1 (TensorProduct.map LinearMap.id (maxIdealMap φ) w) := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a s => rfl
      | add w w' hw hw' => simp only [map_add, hw, hw']
    have hd (x : L ⊗[k] S) :
        φ.toLinearMap.lTensor L (D.d.rTensor S x) = D.d.rTensor S' (φ.toLinearMap.lTensor L x) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
    have hbr (x y : L ⊗[k] S) :
        φ.toLinearMap.lTensor L (D.bracketS S x y) =
          D.bracketS S' (φ.toLinearMap.lTensor L x) (φ.toLinearMap.lTensor L y) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
      | tmul a s =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add y y' hy hy' => simp only [map_add, hy, hy']
        | tmul b t =>
          simp only [bracketS, map₂_apply_tmul, LinearMap.lTensor_tmul, LinearMap.mul_apply',
            TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_mul]
    have hle : Submodule.span k {Y : Matrix ι ι S | ∃ x ∈ g, ∃ s ∈ IsLocalRing.maximalIdeal S,
        Y = s • (Algebra.linearMap k S).mapMatrix x} ≤
        (Submodule.span k {Y : Matrix ι ι S' | ∃ x ∈ g, ∃ s ∈ IsLocalRing.maximalIdeal S',
          Y = s • (Algebra.linearMap k S').mapMatrix x}).comap φ.mapMatrix.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, s, hs, rfl⟩
      refine Submodule.subset_span ⟨x, hx, φ s, (maxIdealMap φ ⟨s, hs⟩).2, ?_⟩
      ext i j
      simp only [LinearMap.mapMatrix_apply, AlgHom.toLinearMap_apply, AlgHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.smul_apply, Algebra.linearMap_apply, smul_eq_mul, map_mul,
        AlgHom.commutes]
    rcases p with ⟨⟨η, h⟩, ⟨⟨w, hw⟩, hmc⟩, ⟨X, hX, N, hN, hh⟩⟩
    dsimp only at hw hmc hh
    subst hw hh
    refine ⟨⟨⟨TensorProduct.map LinearMap.id (maxIdealMap φ) w, (hmaxIncl w).symm⟩, ?_⟩,
      φ.mapMatrix X, hle hX, N, by rw [← map_pow, hN, map_zero], ?_⟩
    · have := congrArg (φ.toLinearMap.lTensor L) hmc
      rwa [map_add, map_smul, hd, hbr, map_zero] at this
    · simp only [baseChange, expSeries, map_sum, map_smul, map_pow]⟩

/-- The map `R(S, A, ε) → R(S', A, ε)` induced by a local `k`-algebra map `φ : S → S'`: the
quotient of `maurerCartanFunctorMap`, which carries gauge steps to gauge steps.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-maurer-cartan-deformation-functor. -/
def deformationFunctorMap : D.deformationFunctor S → D.deformationFunctor S' :=
  Quot.map (D.maurerCartanFunctorMap φ) fun p q hpq => by
    have hmaxIncl (w : D.grading 0 ⊗[k] (IsLocalRing.maximalIdeal S).restrictScalars k) :
        φ.toLinearMap.lTensor L (D.maxIncl S 0 w) =
          D.maxIncl S' 0 (TensorProduct.map LinearMap.id (maxIdealMap φ) w) := by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a s => rfl
      | add w w' hw hw' => simp only [map_add, hw, hw']
    have hd (x : L ⊗[k] S) :
        φ.toLinearMap.lTensor L (D.d.rTensor S x) = D.d.rTensor S' (φ.toLinearMap.lTensor L x) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
    have hbr (x y : L ⊗[k] S) :
        φ.toLinearMap.lTensor L (D.bracketS S x y) =
          D.bracketS S' (φ.toLinearMap.lTensor L x) (φ.toLinearMap.lTensor L y) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
      | tmul a s =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add y y' hy hy' => simp only [map_add, hy, hy']
        | tmul b t =>
          simp only [bracketS, map₂_apply_tmul, LinearMap.lTensor_tmul, LinearMap.mul_apply',
            TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_mul]
    have heps (v : D.grading 0 ⊗[k] (IsLocalRing.maximalIdeal S).restrictScalars k) :
        φ.mapMatrix (D.epsS S v) =
          D.epsS S' (TensorProduct.map LinearMap.id (maxIdealMap φ) v) := by
      induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add v v' hv hv' => simp only [map_add, hv, hv']
      | tmul a s =>
        ext i j
        simp only [epsS, LinearMap.mapMatrix_apply, lift.tmul, LinearMap.mk₂_apply,
          AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Algebra.linearMap_apply,
          smul_eq_mul, map_mul, AlgHom.commutes, maxIdealMap, map_tmul, LinearMap.id_coe, id_eq,
          LinearMap.coe_restrict_apply, AlgHom.toLinearMap_apply]
    have hexp (j N : ℕ) (X : Matrix ι ι S) :
        φ.mapMatrix (expSeries k j N X) = expSeries k j N (φ.mapMatrix X) := by
      simp only [expSeries, map_sum, map_smul, map_pow]
    have hc (x : L ⊗[k] S) :
        (D.bracketS S' (φ.toLinearMap.lTensor L x)).comp (φ.toLinearMap.lTensor L) =
          (φ.toLinearMap.lTensor L).comp (D.bracketS S x) :=
      LinearMap.ext fun z => (hbr x z).symm
    have hexpbr (j N : ℕ) (x y : L ⊗[k] S) :
        φ.toLinearMap.lTensor L (expSeries k j N (D.bracketS S x) y) =
          expSeries k j N (D.bracketS S' (φ.toLinearMap.lTensor L x))
            (φ.toLinearMap.lTensor L y) := by
      simp only [expSeries, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      exact (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute (hc x) i) y).symm
    have hpow {x : L ⊗[k] S} {N : ℕ} (h : D.bracketS S x ^ N = 0) :
        D.bracketS S' (φ.toLinearMap.lTensor L x) ^ N = 0 := by
      set T := D.bracketS S' (φ.toLinearMap.lTensor L x)
      have hρ (s : S') : T.comp ((LinearMap.mulLeft k s).lTensor L) =
          ((LinearMap.mulLeft k s).lTensor L).comp T := by
        refine TensorProduct.ext' fun a t => ?_
        simp only [T, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
        induction φ.toLinearMap.lTensor L x using TensorProduct.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
        | tmul b r =>
          simp only [bracketS, map₂_apply_tmul, LinearMap.lTensor_tmul, LinearMap.mul_apply',
            TensorProduct.map_tmul, LinearMap.mulLeft_apply, mul_left_comm]
      refine TensorProduct.ext' fun a s => ?_
      have ha : a ⊗ₜ[k] s = (LinearMap.mulLeft k s).lTensor L
          (φ.toLinearMap.lTensor L (a ⊗ₜ[k] (1 : S))) := by
        simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one,
          LinearMap.mulLeft_apply, mul_one]
      rw [ha, ← LinearMap.comp_apply, Module.End.commute_pow_left_of_commute (hρ s),
        LinearMap.comp_apply, ← LinearMap.comp_apply (T ^ N),
        Module.End.commute_pow_left_of_commute (hc x), h, LinearMap.comp_zero,
        LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    show D.gaugeRel S' (baseChange φ p.1) (baseChange φ q.1)
    obtain ⟨v, N, M, hN, hM, h1, h2⟩ := hpq
    refine ⟨TensorProduct.map LinearMap.id (maxIdealMap φ) v, N, M, ?_, ?_, ?_, ?_⟩
    · rw [← hmaxIncl]
      exact hpow hN
    · rw [← heps, ← map_pow, hM, map_zero]
    · simp only [baseChange, h1, map_add, hexpbr, map_sub, hbr, hd, hmaxIncl]
    · simp only [baseChange, h2, map_mul, ← heps, hexp]

end Functoriality

/-- A morphism of deformation diagrams: a graded linear `f = (f^i : A^i(D₁) → A^i(D₂))` with
`f ∘ δ₁ = δ₂ ∘ f`, `f[a, b] = [f a, f b]` and `ε₂ ∘ f⁰ = ε₁`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 66, prose.
Catalogue: rt-def-morphism-deformation-diagrams. -/
structure Hom {L₁ L₂ : Type u} [AddCommGroup L₁] [Module k L₁] [AddCommGroup L₂] [Module k L₂]
    (D₁ : DeformationDiagram k L₁ ι g) (D₂ : DeformationDiagram k L₂ ι g) where
  /-- The underlying linear map `f = (f^i)_i`. -/
  toLinearMap : L₁ →ₗ[k] L₂
  map_mem {i : ℕ} {a : L₁} : a ∈ D₁.grading i → toLinearMap a ∈ D₂.grading i
  map_d (a : L₁) : toLinearMap (D₁.d a) = D₂.d (toLinearMap a)
  map_bracket (a b : L₁) :
    toLinearMap (D₁.bracket a b) = D₂.bracket (toLinearMap a) (toLinearMap b)
  ε_map (a : D₁.grading 0) : D₂.ε ⟨toLinearMap a, map_mem a.2⟩ = D₁.ε a

end DeformationDiagram

namespace AlgebraicGeometry

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- A morphism `f : Y₁ → Y₂` is locally almost of finite presentation if for every map from an
affine `S = Spec A → Y₂`, the base change `Y₁ ×_{Y₂} S` is locally almost of finite presentation
over `S`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, A.9.5.
Catalogue: rt-def-morphism-locally-almost-finite-presentation-between-ind-affi. -/
def IsLocallyAlmostFinitePresentation {Y₁ Y₂ : M.Alg ⥤ Type u} (f : Y₁ ⟶ Y₂) : Prop :=
  ∀ (A : M.Alg) (s : coyoneda.obj (op A) ⟶ Y₂),
    M.IsLocallyAlmostFinitePresentationOver A (pullback.snd f s)

end AlgebraicGeometry
