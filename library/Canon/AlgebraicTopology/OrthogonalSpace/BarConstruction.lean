import Canon.AlgebraicTopology.OrthogonalSpace.MonoidValued
import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Compactification.OnePoint.Basic

open CategoryTheory Limits MonoidalCategory Opposite Simplicial OrthogonalSpace
open CategoryTheory.SimplicialObject (geometricRealization)
open scoped Matrix

noncomputable section

universe u

namespace TopCat

variable (M : Type u) [Monoid M] [TopologicalSpace M] [ContinuousMul M]

/-- The simplicial space `M^•` of a topological monoid: `n`-simplices the composable strings
`x₁, …, xₙ` recorded with all composites `a i j = x_{i+1} ⋯ x_j` (a subspace of `∏ M`, `≅ Mⁿ`);
`θ^* a = a (θ -, θ -)`. See more: Schwede, Global homotopy theory, Construction 2.3.21.
Catalogue: ht-con-bar-construction-8. -/
def barSimplicial : SimplicialObject TopCat.{u} where
  obj n := TopCat.of {a : {p : Fin (n.unop.len + 1) × Fin (n.unop.len + 1) // p.1 ≤ p.2} → M //
    (∀ i, a ⟨(i, i), le_rfl⟩ = 1) ∧ ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      a ⟨(i, j), hij⟩ * a ⟨(j, k), hjk⟩ = a ⟨(i, k), hij.trans hjk⟩}
  map θ := TopCat.ofHom ⟨fun a ↦ ⟨fun p ↦ a.1 ⟨(θ.unop.toOrderHom p.1.1,
      θ.unop.toOrderHom p.1.2), θ.unop.toOrderHom.monotone p.2⟩, fun _ ↦ a.2.1 _,
      fun _ _ _ _ _ ↦ a.2.2 _ _ _ _ _⟩,
    (continuous_pi fun p ↦ (continuous_apply (⟨(θ.unop.toOrderHom p.1.1, θ.unop.toOrderHom p.1.2),
      θ.unop.toOrderHom.monotone p.2⟩ : {q : Fin _ × Fin _ // q.1 ≤ q.2})).comp
        continuous_subtype_val).subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {M} in
/-- The map `B•(f) : M^• → N^•` of a continuous homomorphism, `fᵢ` on every arrow; its
realization is `Bf : BM → BN`. See more: Schwede, Global homotopy theory, Construction 2.3.21.
Catalogue: ht-con-bar-construction-8. -/
def barSimplicialMap {N : Type u} [Monoid N] [TopologicalSpace N] [ContinuousMul N]
    (f : M →ₜ* N) : barSimplicial M ⟶ barSimplicial N where
  app _ := TopCat.ofHom ⟨fun a ↦ ⟨fun p ↦ f (a.1 p), fun i ↦ (congrArg f (a.2.1 i)).trans
      (map_one f), fun i j k hij hjk ↦
        (map_mul f _ _).symm.trans (congrArg f (a.2.2 i j k hij hjk))⟩,
    (continuous_pi fun p ↦ (map_continuous f).comp
      ((continuous_apply p).comp continuous_subtype_val)).subtype_mk _⟩
  naturality _ _ _ := rfl

/-- The comparison `B(M × N) → BM × BN` of (2.3.22), `(B pr₁, B pr₂)`.
See more: Schwede, Global homotopy theory, Example 2.4.14.
Catalogue: ht-con-bar-construction-model-b-o. -/
def barProdComparison (N : Type u) [Monoid N] [TopologicalSpace N] [ContinuousMul N] :
    geometricRealization.obj (barSimplicial (M × N)) ⟶
      geometricRealization.obj (barSimplicial M) ⊗ geometricRealization.obj (barSimplicial N) :=
  CartesianMonoidalCategory.lift
    (geometricRealization.map (barSimplicialMap (ContinuousMonoidHom.fst M N)))
    (geometricRealization.map (barSimplicialMap (ContinuousMonoidHom.snd M N)))

/-- For a commutative monoid `A`, the multiplication `BA × BA ≅ B(A × A) → BA` (`B` of `μ_A`), the
product that `R(BA)` inherits objectwise through `res_{V,W}`.
See more: Schwede, Global homotopy theory, Construction 2.3.23.
Catalogue: ht-con-multiplicative-model-for-the-global-classifying-space-of-an. -/
def barMul (A : Type u) [CommMonoid A] [TopologicalSpace A] [ContinuousMul A]
    [IsIso (barProdComparison A A)] :
    geometricRealization.obj (barSimplicial A) ⊗ geometricRealization.obj (barSimplicial A) ⟶
      geometricRealization.obj (barSimplicial A) :=
  inv (barProdComparison A A) ≫
    geometricRealization.map (barSimplicialMap ⟨mulMonoidHom, continuous_mul⟩)

variable (X : Type u) [TopologicalSpace X] [MulAction Mᵐᵒᵖ X]

/-- The two-sided bar construction `B•(X, M, ∗)` of a right `M`-space: `n`-simplices
`(x₀, …, xₙ; a)` with `a ∈ M^•_n` and `x_j = x_i · a i j`, `≅ X × Mⁿ`; `d₀` acts by `x₁`.
See more: Schwede, Global homotopy theory, p. 166-167, prose (unnumbered construction).
Catalogue: ht-con-combined-bar-construction-model-b-o. -/
def twoSidedBarSimplicial : SimplicialObject TopCat.{u} where
  obj n := TopCat.of {p : (Fin (n.unop.len + 1) → X) × (barSimplicial M).obj n //
    ∀ i j (h : i ≤ j), p.1 j = MulOpposite.op (Subtype.val p.2 ⟨(i, j), h⟩) • p.1 i}
  map θ := TopCat.ofHom ⟨fun p ↦ ⟨(fun i ↦ p.1.1 (θ.unop.toOrderHom i),
      (barSimplicial M).map θ p.1.2), fun _ _ h ↦ p.2 _ _ (θ.unop.toOrderHom.monotone h)⟩,
    by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact continuous_pi fun i ↦ (continuous_apply (θ.unop.toOrderHom i)).comp
          (continuous_fst.comp continuous_subtype_val)
      · exact (ConcreteCategory.hom ((barSimplicial M).map θ)).continuous.comp
          (continuous_snd.comp continuous_subtype_val)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The projection `B•(X, M, ∗) → B•(∗, M, ∗) = M^•` induced by `X → ∗` (realizing to `α`).
See more: Schwede, Global homotopy theory, p. 166-167, prose (unnumbered construction).
Catalogue: ht-con-combined-bar-construction-model-b-o. -/
def twoSidedBarProj : twoSidedBarSimplicial M X ⟶ barSimplicial M where
  app _ := TopCat.ofHom ⟨fun p ↦ p.1.2, continuous_snd.comp continuous_subtype_val⟩
  naturality _ _ _ := rfl

variable {M X} in
/-- The map `B•(X, M, ∗) → B•(Y, N, ∗)` of an equivariant pair: a continuous homomorphism
`f : M → N` and a continuous `g : X → Y` with `g (x · a) = g x · f a`; `g` on every vertex, `f` on
every arrow. For `f = O(φ)`, `g = φ♯` it is the structure map `B•(B′O)(φ)`.
See more: Schwede, Global homotopy theory, p. 166-167, prose (unnumbered construction).
Catalogue: ht-con-combined-bar-construction-model-b-o. -/
def twoSidedBarSimplicialMap {N : Type u} [Monoid N] [TopologicalSpace N] [ContinuousMul N]
    {Y : Type u} [TopologicalSpace Y] [MulAction Nᵐᵒᵖ Y] (f : M →ₜ* N) (g : C(X, Y))
    (hg : ∀ (a : M) (x : X), g (MulOpposite.op a • x) = MulOpposite.op (f a) • g x) :
    twoSidedBarSimplicial M X ⟶ twoSidedBarSimplicial N Y where
  app k := TopCat.ofHom ⟨fun p ↦ ⟨(fun i ↦ g (p.1.1 i), (barSimplicialMap f).app k p.1.2),
      fun i j h ↦ (congrArg g (p.2 i j h)).trans (hg _ _)⟩,
    Continuous.subtype_mk (Continuous.prodMk
      (continuous_pi fun i ↦ g.continuous.comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)))
      ((ConcreteCategory.hom ((barSimplicialMap f).app k)).continuous.comp
        (continuous_snd.comp continuous_subtype_val))) _⟩
  naturality _ _ _ := rfl

end TopCat

namespace OrthogonalSpace.IsometricEmbedding

/-- The right action of `O(ℝⁿ)` on `L(ℝⁿ, ℝᵐ)` by precomposition, `ψ · A = ψ ∘ A`.
See more: Schwede, Global homotopy theory, p. 166-167, prose (unnumbered construction).
Catalogue: ht-con-combined-bar-construction-model-b-o. -/
instance instMulActionOrthogonalGroup (n m : ℕ) :
    MulAction (MonoidValuedOrthogonalSpace.orthogonalGroup.obj n)ᵐᵒᵖ (IsometricEmbedding n m) where
  smul A ψ := ⟨ψ.1 * Subtype.val A.unop, by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ψ.1ᴴ, ψ.2, Matrix.one_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).1 (Subtype.property A.unop)⟩
  one_smul ψ := Subtype.ext (Matrix.mul_one ψ.1)
  mul_smul A B ψ :=
    Subtype.ext (Matrix.mul_assoc ψ.1 (Subtype.val B.unop) (Subtype.val A.unop)).symm

/-- `φ♯ : L(ℝⁿ, ℝⁿ ⊕ ℝⁿ) → L(ℝᵐ, ℝᵐ ⊕ ℝᵐ)` of `φ : ℝⁿ → ℝᵐ`, `(φ♯ψ)(φ v + w) = φ²(ψ v) + (w, 0)`
for `w ⊥ φ(ℝⁿ)`: with `ψ = (ψ₁; ψ₂)` in row blocks, `φ♯ψ = (φ ψ₁ φᴴ + (1 - φ φᴴ); φ ψ₂ φᴴ)`.
See more: Schwede, Global homotopy theory, p. 166-167, prose (unnumbered construction).
Catalogue: ht-con-combined-bar-construction-model-b-o. -/
def sharp {n m : ℕ} (φ : IsometricEmbedding n m) :
    C(IsometricEmbedding n (n + n), IsometricEmbedding m (m + m)) where
  toFun ψ := ⟨(Matrix.fromRows
      (φ.1 * (ψ.1.submatrix finSumFinEquiv _root_.id).toRows₁ * φ.1ᴴ + (1 - φ.1 * φ.1ᴴ))
      (φ.1 * (ψ.1.submatrix finSumFinEquiv _root_.id).toRows₂ * φ.1ᴴ)).submatrix
        finSumFinEquiv.symm _root_.id, by
    set ψ₁ := (ψ.1.submatrix finSumFinEquiv _root_.id).toRows₁
    set ψ₂ := (ψ.1.submatrix finSumFinEquiv _root_.id).toRows₂
    have hψ : ψ₁ᴴ * ψ₁ + ψ₂ᴴ * ψ₂ = 1 := by
      rw [← Matrix.fromCols_mul_fromRows, ← Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
        Matrix.fromRows_toRows, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        ψ.2, Matrix.submatrix_id_id]
    have hφ : ∀ X : Matrix (Fin n) (Fin m) ℝ, φ.1ᴴ * (φ.1 * X) = X := fun X ↦ by
      rw [← Matrix.mul_assoc, φ.2, Matrix.one_mul]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
      Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
    calc _ = φ.1 * ((ψ₁ᴴ * ψ₁ + ψ₂ᴴ * ψ₂) * φ.1ᴴ) + (1 - φ.1 * φ.1ᴴ) := by
          simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_add,
            Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_one,
            Matrix.one_mul, hφ]
          abel
      _ = 1 := by rw [hψ, Matrix.one_mul, add_sub_cancel]⟩
  continuous_toFun := by
    have h : ∀ a : Fin n ⊕ Fin n, Continuous fun ψ : IsometricEmbedding n (n + n) ↦
        fun j ↦ ψ.1 (finSumFinEquiv a) j := fun a ↦
      continuous_pi fun j ↦
        (continuous_apply j).comp ((continuous_apply _).comp continuous_subtype_val)
    refine Continuous.subtype_mk (Continuous.matrix_submatrix (continuous_pi fun i ↦ ?_) _ _) _
    rcases i with i | i
    · exact (continuous_apply i).comp (((continuous_const.matrix_mul
        (continuous_pi fun k ↦ h (Sum.inl k))).matrix_mul continuous_const).add continuous_const)
    · exact (continuous_apply i).comp ((continuous_const.matrix_mul
        (continuous_pi fun k ↦ h (Sum.inr k))).matrix_mul continuous_const)

end OrthogonalSpace.IsometricEmbedding

namespace MonoidValuedOrthogonalSpace

variable (R : MonoidValuedOrthogonalSpace.{u})

/-- The structure map `B•(R)(φ) = B•(R(φ)) : B•(R)(ℝⁿ) → B•(R)(ℝᵐ)` of the simplicial orthogonal
space `B•(R) = ([k] ↦ Rᵏ)`; `B(R)(ℝⁿ) = |B•(R(ℝⁿ))|`, `B(R)(φ) = |B•(R)(φ)|`.
See more: Schwede, Global homotopy theory, equation (2.5.22).
Catalogue: ht-con-bar-construction-9. -/
def barSimplicialMap {n m : ℕ} (φ : IsometricEmbedding n m) :
    TopCat.barSimplicial (R.obj n) ⟶ TopCat.barSimplicial (R.obj m) :=
  TopCat.barSimplicialMap
    ⟨R.map φ, (R.continuous_map n m).comp (continuous_const.prodMk continuous_id)⟩

/-- For symmetric `R`, the homomorphism `R(ℝⁿ) × R(ℝᵐ) → R(ℝⁿ⁺ᵐ)`, `(x, y) ↦ R(i₁)x · R(i₂)y`.
See more: Schwede, Global homotopy theory, Example 2.4.17.
Catalogue: ht-con-bar-construction-b-m-for-a-monoid-valued-orthogonal-space. -/
def sumHom (hR : R.IsSymmetric) (n m : ℕ) : R.obj n × R.obj m →ₜ* R.obj (n + m) :=
  ⟨(R.map (IsometricEmbedding.inl n m)).noncommCoprod (R.map (IsometricEmbedding.inr n m)) (hR n m),
    (((R.continuous_map n (n + m)).comp (continuous_const.prodMk continuous_id)).comp
      continuous_fst).mul
      (((R.continuous_map m (n + m)).comp (continuous_const.prodMk continuous_id)).comp
        continuous_snd)⟩

/-- The multiplication `μ_{V,W} : B◦R(ℝⁿ) × B◦R(ℝᵐ) ≅ B(R(ℝⁿ) × R(ℝᵐ)) → B◦R(ℝⁿ⁺ᵐ)` of `B◦R`
for symmetric `R`; for `R = O` it is the multiplication of `B◦O` (`B⊕`).
See more: Schwede, Global homotopy theory, Example 2.4.17.
Catalogue: ht-con-bar-construction-b-m-for-a-monoid-valued-orthogonal-space. -/
def barMul (hR : R.IsSymmetric) (n m : ℕ) [IsIso (TopCat.barProdComparison (R.obj n) (R.obj m))] :
    geometricRealization.obj (TopCat.barSimplicial (R.obj n)) ⊗
        geometricRealization.obj (TopCat.barSimplicial (R.obj m)) ⟶
      geometricRealization.obj (TopCat.barSimplicial (R.obj (n + m))) :=
  inv (TopCat.barProdComparison (R.obj n) (R.obj m)) ≫
    geometricRealization.map (TopCat.barSimplicialMap (R.sumHom hR n m))

end MonoidValuedOrthogonalSpace

/-- The Cayley transform `c : S¹ ≅ U(1)`, `x ↦ (x + i)(x − i)⁻¹`, `∞ ↦ 1`, as a homeomorphism: `c`
embeds `ℝ` onto `U(1) ∖ {1}` (inverse `w ↦ i(w + 1)(w − 1)⁻¹`), so it extends over `OnePoint ℝ`.
See more: Schwede, Global homotopy theory, equation (2.5.26).
Catalogue: ht-con-homeomorphism-u-s-0-1-0-1-via-the-cayley-transform. -/
def Circle.cayleyTransform : OnePoint ℝ ≃ₜ Circle :=
  have hz : ∀ x : ℝ, (x : ℂ) - Complex.I ≠ 0 := fun x h ↦ by
    simpa only [Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub, Complex.zero_im,
      neg_eq_zero, one_ne_zero] using congrArg Complex.im h
  have hc : ∀ x : ℝ, ((Circle.ofConjDivSelf _ (hz x) : Circle) : ℂ) =
      (x + Complex.I) / (x - Complex.I) := fun x ↦ by
    change (starRingEnd ℂ) ((x : ℂ) - Complex.I) / ((x : ℂ) - Complex.I) = _
    rw [map_sub, Complex.conj_ofReal, Complex.conj_I, sub_neg_eq_add]
  have hne : ∀ x : ℝ, Circle.ofConjDivSelf _ (hz x) ≠ 1 := fun x h ↦ by
    have h' := congrArg (fun w : Circle ↦ (w : ℂ)) h
    simp only [hc, Circle.coe_one, div_eq_one_iff_eq (hz x)] at h'
    have h'' := congrArg Complex.im h'
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_add,
      zero_sub] at h''
    norm_num at h''
  have hw : ∀ w : Circle, w ≠ 1 → (w : ℂ) - 1 ≠ 0 := fun w hw h ↦
    hw (Circle.ext (sub_eq_zero.1 h))
  have hgc : ∀ x : ℝ, Complex.I * (((Circle.ofConjDivSelf _ (hz x) : Circle) : ℂ) + 1) /
      (((Circle.ofConjDivSelf _ (hz x) : Circle) : ℂ) - 1) = x := fun x ↦ by
    rw [hc]
    have h2 : (x + Complex.I) / (x - Complex.I) - 1 = 2 * Complex.I / (x - Complex.I) := by
      field_simp [hz x]; ring
    have h3 : (x + Complex.I) / (x - Complex.I) + 1 = 2 * x / (x - Complex.I) := by
      field_simp [hz x]; ring
    rw [h2, h3, div_eq_iff (div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (hz x))]
    ring
  OnePoint.equivOfIsEmbeddingOfRangeEq 1 (fun x : ℝ ↦ Circle.ofConjDivSelf _ (hz x))
    (by
      let g : ({1}ᶜ : Set Circle) → ℝ := fun w ↦ (Complex.I * (w.1 + 1) / (w.1 - 1)).re
      have hv : Continuous fun w : ({1}ᶜ : Set Circle) ↦ ((w.1 : Circle) : ℂ) :=
        continuous_subtype_val.comp continuous_subtype_val
      have hg : Continuous g := Complex.continuous_re.comp
        ((continuous_const.mul (hv.add continuous_const)).div (hv.sub continuous_const)
          fun w ↦ hw w.1 w.2)
      let f' : ℝ → ({1}ᶜ : Set Circle) := fun x ↦ ⟨Circle.ofConjDivSelf _ (hz x), hne x⟩
      have hf' : Continuous f' := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (Complex.continuous_conj.comp (Complex.continuous_ofReal.sub continuous_const)).div
          (Complex.continuous_ofReal.sub continuous_const) hz
      have hgf : Function.LeftInverse g f' := fun x ↦ by
        change (Complex.I * (((Circle.ofConjDivSelf _ (hz x) : Circle) : ℂ) + 1) /
          (((Circle.ofConjDivSelf _ (hz x) : Circle) : ℂ) - 1)).re = x
        rw [hgc, Complex.ofReal_re]
      exact Topology.IsEmbedding.subtypeVal.comp (hgf.isEmbedding hg hf'))
    (by
      ext w
      simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ hne x, fun h1 ↦ ?_⟩
      set z : ℂ := Complex.I * ((w : ℂ) + 1) / ((w : ℂ) - 1)
      have hinv : (starRingEnd ℂ) (w : ℂ) = (w : ℂ)⁻¹ := by
        rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
      have hw0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
      have hw1 := hw w h1
      have h' : (w : ℂ)⁻¹ - 1 ≠ 0 := sub_ne_zero.2 fun h ↦
        h1 (Circle.ext (by rw [← inv_inv (w : ℂ), h, inv_one]; rfl))
      have hreal : (starRingEnd ℂ) z = z := by
        simp only [z, map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I, hinv]
        rw [div_eq_div_iff h' hw1]
        field_simp
        ring
      have hzI : z - Complex.I = 2 * Complex.I / ((w : ℂ) - 1) := by
        simp only [z]; field_simp; ring
      refine ⟨z.re, Circle.ext ?_⟩
      rw [hc, Complex.conj_eq_iff_re.1 hreal, div_eq_iff (by
        rw [hzI]; exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hw1), hzI]
      simp only [z]
      field_simp
      ring)

/-- The homeomorphism `u = log ∘ c : S¹ ≅ [0,1]/{0,1}`, `log` inverse to `t ↦ e^{2πit}`.
See more: Schwede, Global homotopy theory, equation (2.5.26).
Catalogue: ht-con-homeomorphism-u-s-0-1-0-1-via-the-cayley-transform. -/
def OnePoint.cayleyCoordinate :
    OnePoint ℝ ≃ₜ Quot (AddCircle.EndpointIdent (hp := ⟨one_pos⟩) (1 : ℝ) 0) :=
  Circle.cayleyTransform.trans ((AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm.trans
    (AddCircle.homeoIccQuot (hp := ⟨one_pos⟩) 1 0))

/-- The group-completion map `η_R : R(ℝⁿ) → ΩB(R)(ℝⁿ)` on points: `η(r)(s) = [r, u(s)]`, the
point `u(s) ∈ [0, 1)` of the `1`-simplex `(r)` of `B•(R)(ℝⁿ)`.
See more: Schwede, Global homotopy theory, equation (2.5.27).
Catalogue: ht-con-group-completion-map-m-bm. -/
def MonoidValuedOrthogonalSpace.groupCompletionMap (R : MonoidValuedOrthogonalSpace.{u}) (n : ℕ)
    (r : R.obj n) (s : OnePoint ℝ) : geometricRealization.obj (TopCat.barSimplicial (R.obj n)) :=
  let t := AddCircle.equivIco (hp := ⟨one_pos⟩) 1 0
    ((AddCircle.homeoIccQuot (hp := ⟨one_pos⟩) 1 0).symm (OnePoint.cayleyCoordinate s))
  coend.ι ((SimplexCategory.realizationBifunctor (𝟭 _)).obj (TopCat.barSimplicial (R.obj n))) ⦋1⦌
    (Subtype.mk (fun p ↦ if p.1.1 = p.1.2 then 1 else r) ⟨fun _ ↦ if_pos rfl, fun i j k hij hjk ↦ by
        rcases eq_or_ne i j with rfl | h1
        · simp only [↓reduceIte, mul_ite, mul_one, one_mul]
        rcases eq_or_ne j k with rfl | h2
        · simp only [↓reduceIte, mul_one]
        have h3 : i.val < j.val := lt_of_le_of_ne hij (fun h ↦ h1 (Fin.ext h))
        have h4 : j.val < k.val := lt_of_le_of_ne hjk (fun h ↦ h2 (Fin.ext h))
        have h5 : k.val < 2 := k.is_lt
        omega⟩,
      ULift.up (stdSimplexHomeomorphUnitInterval.symm
        ⟨t.1, t.2.1, (t.2.2.trans_eq (zero_add 1)).le⟩))
