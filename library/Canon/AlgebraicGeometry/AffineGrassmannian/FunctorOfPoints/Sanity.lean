import Canon.AlgebraicGeometry.AffineGrassmannian.FunctorOfPoints
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

noncomputable section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry LaurentSeries

namespace FunctorOfPointsSanity

section Adelic

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H] {P : Type*}
  (κ : P → Type*) [∀ x, CommRing (κ x)] [∀ x, Algebra k (κ x)] (R : Type*) [CommRing R]
  [Algebra k R]

/-- Degenerate (one point): any point `y` of the local Grassmannian at `x₀`, with the base point
elsewhere, is a point of `Gr(G)_X(∞)`. Fails if the restriction forces every component to the base
point (restriction along `⊤` instead of the cofinite filter).
Catalogue: rt-def-set-gr-x-g-g-functor-points. -/
theorem exists_adelic_single (x₀ : P) (y : AffineGrassmannian k H (R ⊗[k] κ x₀)) :
    ∃ f : AdelicAffineGrassmannian k H κ R, f x₀ = y ∧
      ∀ x, x ≠ x₀ → f x = QuotientGroup.mk (1 : LoopGroup k H (R ⊗[k] κ x)) := by
  classical
  let b : ∀ x, AffineGrassmannian k H (R ⊗[k] κ x) := fun x =>
    QuotientGroup.mk (1 : LoopGroup k H (R ⊗[k] κ x))
  refine ⟨⟨Function.update b x₀ y, (Filter.eventually_cofinite_ne x₀).mono fun x hx =>
    Set.mem_singleton_iff.2 (Function.update_of_ne hx y b)⟩, ?_, fun x hx => ?_⟩
  · exact Function.update_self x₀ y b
  · exact Function.update_of_ne hx y b

/-- Agreement: for finitely many points the restricted product is the full product
`∏_x Gr_{G,x}(R)`. Fails if the restriction is along a filter other than the cofinite one.
Catalogue: rt-def-set-gr-x-g-g-functor-points. -/
theorem adelic_surjective_of_finite [Finite P] (f : ∀ x, AffineGrassmannian k H (R ⊗[k] κ x)) :
    ∃ g : AdelicAffineGrassmannian k H κ R, ∀ x, g x = f x :=
  ⟨⟨f, by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot⟩, fun _ => rfl⟩

/-- Degenerate (infinitely many points): no point of `Gr(G)_X(∞)` is away from the base point at
every `x`. Fails if the base sets are widened (restricted product along `Set.univ`, i.e. the full
product `∏_x Gr_{G,x}(R)`).
Catalogue: rt-def-set-gr-x-g-g-functor-points. -/
theorem adelic_not_nowhere_base [Infinite P] :
    ¬ ∃ f : AdelicAffineGrassmannian k H κ R,
      ∀ x, f x ≠ QuotientGroup.mk (1 : LoopGroup k H (R ⊗[k] κ x)) := by
  rintro ⟨f, hf⟩
  have h := f.2
  rw [Filter.eventually_cofinite] at h
  exact Set.infinite_univ (Set.Finite.subset h fun x _ => hf x)

end Adelic

section Schubert

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H] {W Λ : Type*}
  [AddCommGroup Λ] {d : W → ℕ} (V : ∀ χ, Bialgebra.MatrixCoefficients k H (d χ)) (wt : W → Λ)
  (R : Type*) [CommRing R] [Algebra k R]

/-- Test (base point): for `μ` with `⟨wt χ, μ⟩ ≥ 0` on the family (dominant `μ`), the base point
`t^0 = 1 · G(O)` lies in `Gr'_{≤μ}` (its coefficients `ε(c_{ij})` are constants). Fails under the
sign flip `t^{+⟨χ,μ⟩}` (the constant `ε(c_{ii}) = 1` has order `0 < ⟨χ,μ⟩`).
Catalogue: rt-def-scheme-theoretic-variant-gr. -/
theorem one_mem_schemeTheoreticSchubert (μ : Λ →+ ℤ) (hμ : ∀ χ, 0 ≤ μ (wt χ)) :
    QuotientGroup.mk 1 ∈ AffineGrassmannian.schemeTheoreticSchubert k H V wt μ R := by
  refine ⟨1, rfl, fun χ i j m hm => ?_⟩
  rw [inv_one]
  have h := hμ χ
  show (algebraMap k (LaurentSeries R) (Coalgebra.counit ((V χ).coeff i j))).coeff m = 0
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]

/-- Characterisation (easiest instance): `Gr'_{≤μ} ⊆ Gr'_{≤μ'}` when `⟨χ, μ⟩ ≤ ⟨χ, μ'⟩` on the
family. Fails under the sign flip (the inclusion reverses).
Catalogue: rt-def-scheme-theoretic-variant-gr. -/
theorem schemeTheoreticSchubert_mono {μ μ' : Λ →+ ℤ} (h : ∀ χ, μ (wt χ) ≤ μ' (wt χ)) :
    AffineGrassmannian.schemeTheoreticSchubert k H V wt μ R ⊆
      AffineGrassmannian.schemeTheoreticSchubert k H V wt μ' R := by
  rintro x ⟨g, rfl, hg⟩
  exact ⟨g, rfl, fun χ i j m hm => hg χ i j m (by have := h χ; omega)⟩

/-- Degenerate: with no representations imposed, `Gr'_{≤μ}` is all of `Gr_G(R)`. Fails if the
bound is imposed on cosets by something other than the family.
Catalogue: rt-def-scheme-theoretic-variant-gr. -/
theorem schemeTheoreticSchubert_of_isEmpty [IsEmpty W] (μ : Λ →+ ℤ) :
    AffineGrassmannian.schemeTheoreticSchubert k H V wt μ R = Set.univ :=
  Set.eq_univ_of_forall fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨g, rfl, fun χ => isEmptyElim χ⟩

section MatrixCoefficients

open HopfAlgebra

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] {d : ℕ}
  (V : Bialgebra.MatrixCoefficients k H d) {R : Type*} [CommRing R] [Algebra k R]

/-- The matrix `(g(c_{ij}))` of a point `g ∈ G(R)` in the representation `V`. -/
def pointMatrix (g : Points k H R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => (g : WithConv (H →ₐ[k] R)).ofConv (V.coeff i j)

/-- Characterisation: `V` is a representation, `ρ(g h) = ρ(g) ρ(h)`. Fails under the transposed
law `Δ c_{ij} = ∑_l c_{lj} ⊗ c_{il}` (an anti-representation, `ρ(g h) = (ρ(h) ρ(g))`).
Catalogue: rt-def-scheme-theoretic-variant-gr. -/
theorem pointMatrix_mul (g h : Points k H R) :
    pointMatrix V (g * h) = pointMatrix V g * pointMatrix V h := by
  ext i j
  simp only [pointMatrix, Matrix.of_apply, Matrix.mul_apply, Units.val_mul]
  rw [AlgHom.convMul_apply, V.comul_coeff, map_sum]
  simp only [Algebra.TensorProduct.lift_tmul]

/-- Degenerate: the unit point acts by the identity matrix, `ρ(1) = 1`. Fails if the counit law
`ε(c_{ij}) = δ_{ij}` is dropped.
Catalogue: rt-def-scheme-theoretic-variant-gr. -/
theorem pointMatrix_one : pointMatrix V (1 : Points k H R) = 1 := by
  ext i j
  simp only [pointMatrix, Matrix.of_apply, Units.val_one]
  rw [AlgHom.convOne_apply, V.counit_coeff, Matrix.one_apply]
  split_ifs <;> simp only [map_one, map_zero]

end MatrixCoefficients

end Schubert

section SchubertSign

open AffineGrassmannian HopfAlgebra

/-- The character `T^a` of `𝔾_m = Spec ℚ[T^±]` as a `1 × 1` representation. -/
def gmChar (a : ℤ) : Bialgebra.MatrixCoefficients ℚ (LaurentPolynomial ℚ) 1 where
  coeff _ _ := LaurentPolynomial.T a
  comul_coeff _ _ := by
    rw [Fin.sum_univ_one]
    exact (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) a).comul_eq_tmul_self
  counit_coeff i j := by
    rw [Subsingleton.elim i j, if_pos rfl]
    exact (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) a).counit_eq_one

/-- `(g h)(T^a) = g(T^a) h(T^a)`. -/
lemma gmChar_mul {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℤ)
    (g h : Points ℚ (LaurentPolynomial ℚ) R) :
    ((g * h : Points ℚ (LaurentPolynomial ℚ) R) :
      WithConv (LaurentPolynomial ℚ →ₐ[ℚ] R)).ofConv (LaurentPolynomial.T a) =
      (g : WithConv (LaurentPolynomial ℚ →ₐ[ℚ] R)).ofConv (LaurentPolynomial.T a) *
        (h : WithConv (LaurentPolynomial ℚ →ₐ[ℚ] R)).ofConv (LaurentPolynomial.T a) := by
  have := congrArg (fun M => M 0 0) (pointMatrix_mul (gmChar a) g h)
  simp only [pointMatrix, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one] at this
  exact this

/-- `1(T^a) = 1`. -/
lemma gmChar_one {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℤ) :
    ((1 : Points ℚ (LaurentPolynomial ℚ) R) :
      WithConv (LaurentPolynomial ℚ →ₐ[ℚ] R)).ofConv (LaurentPolynomial.T a) = 1 := by
  have := congrArg (fun M => M 0 0) (pointMatrix_one (gmChar a) (R := R))
  simp only [pointMatrix, Matrix.of_apply, Matrix.one_apply_eq] at this
  exact this

/-- `t^μ(T^a) = t^a` for the cocharacter `μ = id` of `𝔾_m`. -/
lemma tPow_id_T (a : ℤ) :
    ((tPow ℚ (LaurentPolynomial ℚ) (BialgHom.id ℚ _) : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ) :
      WithConv (LaurentPolynomial ℚ →ₐ[ℚ] LaurentSeries ℚ)).ofConv (LaurentPolynomial.T a) =
      HahnSeries.single a 1 := by
  show LaurentPolynomial.toLaurentSeriesAlgHom ℚ (AddMonoidAlgebra.single a 1) = _
  rw [LaurentPolynomial.toLaurentSeriesAlgHom, AddMonoidAlgebra.lift_single]
  rw [Algebra.smul_def, map_one, one_mul]
  rfl

/-- `(t^μ)⁻¹(T^a) = t^{-a}` for the cocharacter `μ = id` of `𝔾_m`. -/
lemma tPow_id_inv_T (a : ℤ) :
    (((tPow ℚ (LaurentPolynomial ℚ) (BialgHom.id ℚ _))⁻¹ : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ) :
      WithConv (LaurentPolynomial ℚ →ₐ[ℚ] LaurentSeries ℚ)).ofConv (LaurentPolynomial.T a) =
      HahnSeries.single (-a) 1 := by
  have hx := gmChar_mul a (tPow ℚ (LaurentPolynomial ℚ) (BialgHom.id ℚ _))⁻¹
    (tPow ℚ (LaurentPolynomial ℚ) (BialgHom.id ℚ _))
  rw [inv_mul_cancel, gmChar_one, tPow_id_T] at hx
  calc _ = _ * (HahnSeries.single a (1 : ℚ) * HahnSeries.single (-a) 1) := by
        rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one,
          mul_one]
    _ = HahnSeries.single (-a) 1 := by rw [← mul_assoc, ← hx, one_mul]

/-- Test (sign, non-base point): for `𝔾_m` with the family of all its characters `T^a` (weight
`a`) and `μ = 1`, `t^μ ∈ Gr'_{≤μ}` (as `t^μ ∈ Gr_μ ⊆ Gr_{≤μ}`) and `t^{-μ} ∉ Gr'_{≤μ}`. Fails
under the literal orientation of Zhu Remark 2.1.7 (`g(c_{ij})` in place of `g⁻¹(c_{ij})`, which
cuts out `Gr'_{≤-w₀μ}`: there `t^μ ∉` and `t^{-μ} ∈`), and under the sign flip `t^{+⟨χ,μ⟩}`.
Catalogue: rt-def-scheme-theoretic-variant-gr. -/
theorem tPow_mem_schemeTheoreticSchubert_gm :
    (QuotientGroup.mk (tPow ℚ (LaurentPolynomial ℚ) (BialgHom.id ℚ _)) :
      AffineGrassmannian ℚ (LaurentPolynomial ℚ) ℚ) ∈
        schemeTheoreticSchubert ℚ _ gmChar (fun a : ℤ => a) (AddMonoidHom.id ℤ) ℚ ∧
    (QuotientGroup.mk (tPow ℚ (LaurentPolynomial ℚ) (BialgHom.id ℚ _))⁻¹ :
      AffineGrassmannian ℚ (LaurentPolynomial ℚ) ℚ) ∉
        schemeTheoreticSchubert ℚ _ gmChar (fun a : ℤ => a) (AddMonoidHom.id ℤ) ℚ := by
  refine ⟨⟨tPow ℚ (LaurentPolynomial ℚ) (BialgHom.id ℚ _), rfl, fun a i j m hm => ?_⟩, ?_⟩
  · have hm' : m < -a := hm
    exact (congrArg (HahnSeries.coeff · m) (tPow_id_inv_T a)).trans
      (HahnSeries.coeff_single_of_ne (by omega))
  ·
    rintro ⟨g, hg, hb⟩
    obtain ⟨h, hh⟩ := QuotientGroup.eq.1 hg
    have hgt : g⁻¹ =
        ArcGroup.toLoopGroup ℚ _ ℚ h * tPow ℚ (LaurentPolynomial ℚ) (BialgHom.id ℚ _) := by
      rw [hh]; group
    have hc := hb (-1) 0 0 (-1) (by show (-1 : ℤ) < -(-1); omega)
    change (((g⁻¹ : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ) :
      WithConv (LaurentPolynomial ℚ →ₐ[ℚ] LaurentSeries ℚ)).ofConv
        (LaurentPolynomial.T (-1))).coeff (-1) = 0 at hc
    rw [hgt, gmChar_mul, tPow_id_T] at hc
    set p := ((h : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :
      WithConv (LaurentPolynomial ℚ →ₐ[ℚ] PowerSeries ℚ)).ofConv (LaurentPolynomial.T (-1))
    have hunit : p * ((h⁻¹ : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :
        WithConv (LaurentPolynomial ℚ →ₐ[ℚ] PowerSeries ℚ)).ofConv
          (LaurentPolynomial.T (-1)) = 1 := by
      rw [← gmChar_mul, mul_inv_cancel, gmChar_one]
    have e2 : ((ArcGroup.toLoopGroup ℚ _ ℚ h : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ) :
        WithConv (LaurentPolynomial ℚ →ₐ[ℚ] LaurentSeries ℚ)).ofConv (LaurentPolynomial.T (-1)) =
        HahnSeries.ofPowerSeries ℤ ℚ p :=
      rfl
    have hcoeff := HahnSeries.coeff_mul_single_add (r := (1 : ℚ)) (a := 0) (b := -1)
      (x := HahnSeries.ofPowerSeries ℤ ℚ p)
    rw [zero_add] at hcoeff
    rw [e2, hcoeff, mul_one, ← Nat.cast_zero, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
    have := congrArg PowerSeries.constantCoeff hunit
    rw [map_mul, hc, zero_mul, map_one] at this
    exact zero_ne_one this

end SchubertSign

section Lattice

variable (R : Type*) [CommRing R] (n : ℕ)

/-- `t^{m'} Λ₀ ⊆ t^m Λ₀` for `m ≤ m'`. -/
lemma standardLattice_anti {m m' : ℤ} (h : m ≤ m') :
    standardLattice R n m' ≤ standardLattice R n m :=
  fun _ hv i j hj => hv i j (lt_of_lt_of_le hj h)

/-- The standard lattice `Λ₀ = K[[t]]^n` as a point of `Gr_{GL_n}(K)`. -/
def standardPoint (K : Type*) [Field K] (n : ℕ) : LatticeGrassmannian K n where
  carrier := standardLattice K n 0
  t_mem v hv i j hj := by
    show (HahnSeries.single (1 : ℤ) (1 : K) * v i).coeff j = 0
    have h := HahnSeries.coeff_single_mul_add (r := (1 : K)) (x := v i) (a := j - 1) (b := 1)
    rw [sub_add_cancel] at h
    rw [h, hv i (j - 1) (by omega), mul_zero]
  exists_band := ⟨0, And.intro le_rfl le_rfl, inferInstance⟩

/-- Degenerate: `Gr^{(0)}` is the base point: every `Λ` with `Λ₀ ⊆ Λ ⊆ Λ₀` is `Λ₀`. Fails if the
band is shifted (`t^{N+1} Λ₀ ⊆ Λ`, or one bound dropped).
Catalogue: rt-con-bounded-sub-affine-grassmannian-gr. -/
theorem bounded_zero {Λ : LatticeGrassmannian R n} (h : Λ ∈ LatticeGrassmannian.bounded R n 0) :
    Λ.carrier = standardLattice R n 0 := by
  obtain ⟨h1, h2⟩ := h
  exact le_antisymm h2 h1

/-- The standard lattice `Λ₀ = K[[t]]^n` over a field is a point of `Gr^{(0)}(K)`. Fails if
`Gr^{(N)}` omits the base point.
Catalogue: rt-con-bounded-sub-affine-grassmannian-gr. -/
theorem standardPoint_mem_bounded (K : Type*) [Field K] :
    standardPoint K n ∈ LatticeGrassmannian.bounded K n 0 :=
  And.intro le_rfl le_rfl

/-- Characterisation (easiest instance): `Gr^{(N)} ⊆ Gr^{(N+1)}`. Fails if the bounds are swapped
(`t^{-N} Λ₀ ⊆ Λ ⊆ t^N Λ₀`: the pieces then shrink).
Catalogue: rt-con-bounded-sub-affine-grassmannian-gr. -/
theorem bounded_mono (N : ℕ) :
    LatticeGrassmannian.bounded R n N ⊆ LatticeGrassmannian.bounded R n (N + 1) := by
  intro Λ h
  obtain ⟨h1, h2⟩ := h
  exact And.intro (le_trans (standardLattice_anti R n (by omega)) h1)
    (le_trans h2 (standardLattice_anti R n (by omega)))

/-- Degenerate: `X_0 ⊆ {L₀}`. Fails if a bound is dropped (`L ⊆ L₀` alone allows `t L₀`).
Catalogue: rt-con-exhausting-filtration-x-n-x. -/
theorem latticeFiltration_zero {X : Set (Submodule R (Fin n → LaurentSeries R))}
    {L : Submodule R (Fin n → LaurentSeries R)} (h : L ∈ latticeFiltration R n X 0) :
    L = standardLattice R n 0 := by
  obtain ⟨-, h1, h2⟩ := h
  exact le_antisymm h2 h1

/-- Characterisation: the `X_N` increase, `X_N ⊆ X_{N+1}`. Fails if the bounds are swapped.
Catalogue: rt-con-exhausting-filtration-x-n-x. -/
theorem latticeFiltration_mono (X : Set (Submodule R (Fin n → LaurentSeries R))) (N : ℕ) :
    latticeFiltration R n X N ⊆ latticeFiltration R n X (N + 1) := by
  intro L h
  obtain ⟨hX, h1, h2⟩ := h
  exact And.intro hX (And.intro (le_trans (standardLattice_anti R n (by omega)) h1)
    (le_trans h2 (standardLattice_anti R n (by omega))))

/-- Degenerate: the base lattice `L₀`, when in `X`, lies in `X_0`. Fails if `X_0` is empty.
Catalogue: rt-con-exhausting-filtration-x-n-x. -/
theorem standardLattice_mem_latticeFiltration {X : Set (Submodule R (Fin n → LaurentSeries R))}
    (h : standardLattice R n 0 ∈ X) : standardLattice R n 0 ∈ latticeFiltration R n X 0 :=
  And.intro h (And.intro le_rfl le_rfl)

/-- The vector `(c t^m)` of `R((t))^1`. -/
abbrev tPowVec (R : Type*) [CommRing R] (m : ℤ) (c : R) : Fin 1 → LaurentSeries R :=
  fun _ => HahnSeries.single m c

/-- Exclusion (`t`-stability): over a field, the `K`-span of `t K[[t]]` and `t⁻¹` (in band `1`,
quotient projective) is not a point of `Gr_{GL_1}(K)`: `t · t⁻¹ = 1` is not in it. Fails if
`t`-stability (`t_mem`) is dropped.
Catalogue: rt-con-bounded-sub-affine-grassmannian-gr. -/
theorem not_exists_carrier_eq_tInv (K : Type*) [Field K] :
    ¬ ∃ Λ : LatticeGrassmannian K 1, Λ.carrier =
      standardLattice K 1 1 ⊔ Submodule.span K {tPowVec K (-1) 1} := by
  rintro ⟨Λ, hΛ⟩
  have hzero : ∀ w ∈ standardLattice K 1 1 ⊔ Submodule.span K {tPowVec K (-1) 1},
      (w 0).coeff 0 = 0 := by
    intro w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    simp only [Pi.add_apply, Pi.smul_apply, HahnSeries.coeff_add, HahnSeries.coeff_smul,
      ha 0 0 (by omega), HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ -1 by omega), smul_zero,
      add_zero]
  have hv : tPowVec K (-1) 1 ∈ Λ.carrier :=
    hΛ ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h1 := hzero _ (hΛ ▸ Λ.t_mem _ hv)
  simp only [tPowVec, HahnSeries.single_mul_single, mul_one] at h1
  norm_num at h1

/-- Exclusion (projectivity): over `ℤ`, `t ℤ[[t]] + 2ℤ` (`t`-stable, in band `1`) is not a point
of `Gr_{GL_1}(ℤ)`: `t^{-N} Λ₀ / Λ` has the `2`-torsion class of `1` for every `N`. Fails if the
projectivity of `t^{-N} Λ₀ / Λ` is dropped.
Catalogue: rt-con-bounded-sub-affine-grassmannian-gr. -/
theorem not_exists_carrier_eq_two :
    ¬ ∃ Λ : LatticeGrassmannian ℤ 1, Λ.carrier =
      standardLattice ℤ 1 1 ⊔ Submodule.span ℤ {tPowVec ℤ 0 2} := by
  rintro ⟨Λ, hΛ⟩
  obtain ⟨N, ⟨-, -⟩, hproj⟩ := Λ.exists_band
  have heven : ∀ w ∈ Λ.carrier, Even ((w 0).coeff 0) := by
    intro w hw
    rw [hΛ] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    simp only [Pi.add_apply, Pi.smul_apply, HahnSeries.coeff_add, HahnSeries.coeff_smul,
      ha 0 0 (by omega), tPowVec, HahnSeries.coeff_single_same, zero_add, smul_eq_mul]
    exact ⟨c, by ring⟩
  have hmem : tPowVec ℤ 0 1 ∈ standardLattice ℤ 1 (-N) := fun i j hj =>
    HahnSeries.coeff_single_of_ne (by omega)
  set Q := standardLattice ℤ 1 (-N) ⧸ Λ.carrier.comap (standardLattice ℤ 1 (-N)).subtype
  let e : Q := Submodule.Quotient.mk ⟨_, hmem⟩
  have he : e ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    intro h
    obtain ⟨c, hc⟩ := heven _ h
    simp only [Submodule.subtype_apply, tPowVec, HahnSeries.coeff_single_same] at hc
    omega
  have h2 : (2 : ℤ) • e = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, hΛ]
    refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
    ext i : 1
    simp only [one_smul, tPowVec, Submodule.subtype_apply, SetLike.val_smul, Pi.smul_apply]
    ext m
    rw [HahnSeries.coeff_smul]
    by_cases hm : m = 0
    · subst hm; simp only [HahnSeries.coeff_single_same, smul_eq_mul, mul_one]
    · simp only [HahnSeries.coeff_single_of_ne hm, smul_zero]
  have := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Q)
    (mem_nonZeroDivisors_of_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0))
  exact he (this (show (2 : ℤ) • e = (2 : ℤ) • 0 by rw [h2, smul_zero]))

end Lattice

section Approximation

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H] {W : Type*}
  {d : W → ℕ} (V : ∀ w, Bialgebra.MatrixCoefficients k H (d w))

/-- Degenerate: a reduced `G~κ` has no proper approximation: `(G~*κ)_red = (G~κ)_red` forces
`H* = H`. Fails if (12.11c) is weakened (e.g. to `H*` containing the nilpotents of `H`).
Catalogue: rt-con-finite-type-quotients-g-approximating-g. -/
theorem carrier_eq_top_of_isReduced [IsReduced H] (A : HopfAlgebra.FiniteTypeApproximation k H V) :
    A.carrier = ⊤ :=
  eq_top_iff.2 fun h _ => by
    obtain ⟨a, ha, hn⟩ := A.exists_nilpotent_sub h
    rwa [sub_eq_zero.1 hn.eq_zero]

/-- Degenerate: a `G~κ` of finite type is its own approximation (`H* = H`). Fails if (12.11a) asks
for a finite (rather than finite-type) `H*`, or for a proper quotient.
Catalogue: rt-con-finite-type-quotients-g-approximating-g. -/
theorem exists_top [Algebra.FiniteType k H] :
    ∃ A : HopfAlgebra.FiniteTypeApproximation k H V, A.carrier = ⊤ := by
  refine ⟨{
    carrier := ⊤
    comul_mem := fun a _ => ?_
    antipode_mem := fun _ _ => Algebra.mem_top
    fg := Algebra.FiniteType.out
    coeff_mem := fun _ _ _ => Algebra.mem_top
    exists_nilpotent_sub := fun h => ⟨h, Algebra.mem_top, by rw [sub_self]; exact IsNilpotent.zero⟩
    }, rfl⟩
  have : Set.image2 (fun x y : H => x ⊗ₜ[k] y) ((⊤ : Subalgebra k H) : Set H)
      ((⊤ : Subalgebra k H) : Set H) = {t | ∃ m n, m ⊗ₜ[k] n = t} := by
    ext t
    simp only [Algebra.coe_top, Set.mem_image2, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [this, TensorProduct.span_tmul_eq_top]
  exact Submodule.mem_top

end Approximation

section Curve

variable {X S : Scheme.{u}} (p : X ⟶ S)

/-- The trivial pair `(O^n, id)`, the degree-`0` point of `Gr^+_X(∞)(T)`. -/
def trivialBasedEmbedding (n : ℕ) (T : Over S) : BasedEmbedding p n T where
  L := SheafOfModules.free (R := ((Over.pullback p).obj T).left.ringCatSheaf) (ULift.{u} (Fin n))
  isLocallyFreeOfRank :=
    ⟨(SheafOfModules.free.generatingSections (ULift.{u} (Fin n))).localGeneratorsData,
      inferInstance, fun _ => ⟨Equiv.ulift⟩⟩
  t := 𝟙 _
  mono_fibre _ := @IsIso.mono_of_iso _ _ _ _ _
    (Iso.isIso_hom ((Scheme.Modules.pullback _).mapIso (Iso.refl _)))

/-- Test (degree `0`): `(O^n, id)` is a point of `Gr^+_X(∞)(T)` for every `T` (the empty
quotient, `Quot^0 = pt`). Fails if the rank of `L` is shifted away from `n`.
Catalogue: rt-def-scheme-gr-x-based-maps-rank-n-bundles. -/
theorem nonempty_basedEmbedding (n : ℕ) (T : Over S) : Nonempty (BasedEmbedding p n T) :=
  ⟨trivialBasedEmbedding p n T⟩

/-- Test (degree `0`): every automorphism `e` of `O^n` gives a based map `(O^n, e)` (the
trivialisations of `O^n`). Fails if the rank of `L` is shifted, or if `t` must be the identity.
Catalogue: rt-def-scheme-gr-x-based-maps-rank-n-bundles. -/
theorem exists_basedEmbedding_of_iso (n : ℕ) (T : Over S)
    (e : SheafOfModules.free (R := ((Over.pullback p).obj T).left.ringCatSheaf)
      (ULift.{u} (Fin n)) ≅ SheafOfModules.free (ULift.{u} (Fin n))) :
    ∃ a : BasedEmbedding p n T, HEq a.t e.hom :=
  ⟨{ trivialBasedEmbedding p n T with
     t := e.hom
     mono_fibre := fun _ => @IsIso.mono_of_iso _ _ _ _ _
       (Iso.isIso_hom ((Scheme.Modules.pullback _).mapIso e)) }, HEq.rfl⟩

/-- Degenerate (`k = 0`): the empty configuration with `(O^n, id)` is a point of `Gr^+_X(0)(T)`.
Fails if configurations must be nonempty or `t` must be a non-isomorphism.
Catalogue: rt-def-scheme-gr-x-k-pointed-based-maps. -/
theorem nonempty_pointedBasedEmbedding_zero (n : ℕ) (T : Over S) :
    Nonempty (PointedBasedEmbedding p n 0 T) :=
  ⟨{ toBasedEmbedding := trivialBasedEmbedding p n T
     points := ∅
     card_points := rfl
     disjoint := fun _ hx => absurd hx (Finset.notMem_empty _)
     isIso_off := fun U _ => Iso.isIso_hom ((Scheme.Modules.pullback U.ι).mapIso (Iso.refl _)) }⟩

/-- Degenerate (`k = 0`): on a point of `Gr^+_X(0)(T)`, `t : O^n → L` is an isomorphism on all of
`X_T`. Fails if the trivialisation is asked only on opens meeting some condition on the points
(`∃` in place of `∀`), or is dropped.
Catalogue: rt-def-scheme-gr-x-k-pointed-based-maps. -/
theorem isIso_of_pointedBasedEmbedding_zero {n : ℕ} {T : Over S}
    (a : PointedBasedEmbedding p n 0 T) :
    IsIso ((Scheme.Modules.pullback (⊤ : ((Over.pullback p).obj T).left.Opens).ι).map a.t) :=
  a.isIso_off ⊤ fun x hx => by
    rw [Finset.card_eq_zero.1 a.card_points] at hx
    exact absurd hx (Finset.notMem_empty x)

/-- The fibre `X_s = X ×_S Spec κ(s)` of `X_T` over a point `s ∈ T`. -/
abbrev fibre {T : Over S} (s : T.left) : Scheme.{u} :=
  ((Over.pullback p).obj (Over.mk (T.left.fromSpecResidueField s ≫ T.hom))).left

/-- Exclusion (fibrewise injectivity): for `n ≥ 1` and a point `s ∈ T` with `X_s` nonempty, no
point of `Gr^+_X(∞)(T)` has `t = 0` (vanishing on every open): `0 : O^n → L` is not injective on
`X_s`. Fails if `mono_fibre` is dropped (then `(O^n, 0)` is a point).
Catalogue: rt-def-scheme-gr-x-based-maps-rank-n-bundles. -/
theorem basedEmbedding_not_forall_app_eq_zero {n : ℕ} (hn : 0 < n) {T : Over S} (s : T.left)
    [Nonempty (fibre p s)] (a : BasedEmbedding p n T) :
    ¬ ∀ U, Scheme.Modules.Hom.app (M := SheafOfModules.free (ULift.{u} (Fin n))) (N := a.L)
      a.t U = 0 := by
  intro h0
  have ht : a.t = @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ (HasZeroMorphisms.zero _ _)) :=
    Scheme.Modules.hom_ext _ _ fun U => h0 U
  set f := ((Over.pullback p).map (Over.homMk
    (U := Over.mk (T.left.fromSpecResidueField s ≫ T.hom)) (T.left.fromSpecResidueField s)
      rfl)).left
  have hm : Mono ((Scheme.Modules.pullback f).map a.t) := a.mono_fibre s
  have hF : (Scheme.Modules.pullback f).map a.t = 0 := by
    rw [ht]; exact (Scheme.Modules.pullback f).map_zero _ _
  rw [hF] at hm
  have : (TopologicalSpace.Opens.map f.base).Final :=
    ⟨fun _ => isConnected_of_isTerminal _
      (IsTerminal.ofUniqueHom (Y := StructuredArrow.mk (Y := ⊤) (homOfLE le_top))
        (fun _ => StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _))
        (fun _ _ => StructuredArrow.ext _ _ (Subsingleton.elim _ _)))⟩
  have : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  have hz := (@IsZero.of_mono_zero _ _ _ _ _ hm).of_iso
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin n))).symm
  have hu : IsZero (SheafOfModules.unit (fibre p s).ringCatSheaf) :=
    haveI := Classical.decEq (ULift.{u} (Fin n))
    hz.of_mono (Sigma.ι (fun _ : ULift.{u} (Fin n) => SheafOfModules.unit (fibre p s).ringCatSheaf)
      (ULift.up ⟨0, hn⟩))
  have h1 := congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤) (hu.eq_of_src (𝟙 _) 0)
  have h2 := congrArg (fun φ => φ.hom (by exact (1 : Γ(fibre p s, ⊤)))) h1
  have : Nonempty (⊤ : (fibre p s).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  exact one_ne_zero (α := Γ(fibre p s, ⊤)) h2

variable (Δ : X.IdealSheafData) {T : Over S} (x : {x : T.left ⟶ X // x ≫ p = T.hom})

/-- Degenerate: `Δ + 0 · x = Δ` (the ideal of `Δ_T`). Fails under the convention
`x^{(n)} = V(I_x^{n+1})` (then `Δ + 0 · x = Δ + x`).
Catalogue: rt-def-stacks-m-n-scheme-m. -/
theorem divisorIdeal_zero :
    Bun.divisorIdeal p Δ x 0 = (pullback.snd Δ.subschemeι (pullback.snd T.hom p)).ker := by
  show _ * _ ^ 0 = _
  rw [pow_zero, mul_one]
  rfl

/-- Characterisation: `Δ + n x ⊆ Δ + (n+1) x` (ideals decrease), so the `M_{Δ,n}` form an inverse
system. Fails if the divisors shrink with `n`.
Catalogue: rt-def-stacks-m-n-scheme-m. -/
theorem divisorIdeal_succ_le (n : ℕ) : Bun.divisorIdeal p Δ x (n + 1) ≤ Bun.divisorIdeal p Δ x n :=
  Scheme.IdealSheafData.le_def.2 fun U => by
    simp only [Bun.divisorIdeal, Scheme.IdealSheafData.ideal_mul,
      Scheme.IdealSheafData.ideal_pow, Pi.mul_apply, Pi.pow_apply]
    exact Ideal.mul_mono_right (Ideal.pow_le_pow_right (Nat.le_succ n))

/-- A point of `M_Δ` gives a point of each `M_{Δ,n}` over the same bundle. -/
theorem exists_divisorTrivialization (𝒢 : Over X) [GrpObj 𝒢] (a : Bun.FormalTrivialization p 𝒢 Δ)
    (n : ℕ) : ∃ b : Bun.DivisorTrivialization p 𝒢 Δ n, b.toBun = a.toBun :=
  ⟨⟨a.toBun, a.x, a.triv n, a.triv_proj n⟩, rfl⟩

end Curve

end FunctorOfPointsSanity

namespace Given_7e894ca8

namespace GivenExample

def target : Prop :=
    ∃ (X : AlgebraicGeometry.Scheme.{0})
      (S : AlgebraicGeometry.Scheme.{0})
      (p : Quiver.Hom.{0, 1} X S)
      (n : Nat)
      (T : CategoryTheory.Over.{0, 1} S),
      LE.le.{0} 2 n ∧
      ∃ (s : AlgebraicGeometry.BasedEmbedding.{0} p n T),
      ¬ CategoryTheory.IsIso s.t

end GivenExample

namespace GivenExampleAux

open CategoryTheory Limits AlgebraicGeometry Opposite

noncomputable section

section General

variable {Y : Scheme.{u}}

/-- The restriction of a global function to an open subset. -/
def res (f : Γ(Y, ⊤)) (U : Y.Opens) : Γ(Y, U) :=
  Y.presheaf.map (homOfLE le_top : U ⟶ ⊤).op f

lemma res_map (f : Γ(Y, ⊤)) {U V : Y.Opens} (i : U ⟶ V) :
    Y.presheaf.map i.op (res f V) = res f U := by
  unfold res
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

lemma res_top (f : Γ(Y, ⊤)) : res f ⊤ = f := by
  unfold res
  have : (homOfLE le_top : (⊤ : Y.Opens) ⟶ ⊤) = 𝟙 _ := Subsingleton.elim _ _
  rw [this, op_id, Y.presheaf.map_id]
  rfl

/-- The global section of the structure sheaf (seen as a module over itself) attached to a
global function. -/
def sec (f : Γ(Y, ⊤)) : (SheafOfModules.unit Y.ringCatSheaf).sections :=
  PresheafOfModules.sectionsMk (fun U => (res f U.unop : Γ(Y, U.unop)))
    (by
      intro U V i
      exact res_map f i.unop)

/-- Multiplication by a global function, as an endomorphism of the structure sheaf. -/
def mulHom (f : Γ(Y, ⊤)) :
    SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf :=
  (SheafOfModules.unit Y.ringCatSheaf).unitHomEquiv.symm (sec f)

lemma mulHom_app (f : Γ(Y, ⊤)) (U : (Y.Opens)ᵒᵖ) (x : Γ(Y, U.unop)) :
    (mulHom f).val.app U x = (x * res f U.unop : Γ(Y, U.unop)) := by
  rfl

lemma res_ne_zero [IsIntegral Y] (f : Γ(Y, ⊤)) (hf : f ≠ 0) (U : Y.Opens) [Nonempty U] :
    res f U ≠ 0 := by
  intro h
  apply hf
  apply map_injective_of_isIntegral Y (homOfLE le_top : U ⟶ ⊤)
  rw [map_zero]
  exact h

/-- On an integral scheme, multiplication by a non-zero function is a monomorphism. -/
lemma mulHom_mono [IsIntegral Y] (f : Γ(Y, ⊤)) (hf : f ≠ 0) : Mono (mulHom f) := by
  apply (SheafOfModules.forget _).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro U (x : Γ(Y, U.unop)) (y : Γ(Y, U.unop)) hxy
  have hxy' : (x * res f U.unop : Γ(Y, U.unop)) = y * res f U.unop := hxy
  by_cases hU : Nonempty U.unop
  · exact mul_left_injective₀ (res_ne_zero f hf U.unop) hxy'
  · have hbot : U.unop = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      exact (hU ⟨⟨z, hz⟩⟩).elim
    have : Subsingleton Γ(Y, U.unop) := by
      rw [hbot]; infer_instance
    exact @Subsingleton.elim Γ(Y, U.unop) this x y

/-- If multiplication by `f` has a retraction, then `f` is a unit. -/
lemma isUnit_of_mulHom_comp (f : Γ(Y, ⊤))
    (h : SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (hh : mulHom f ≫ h = 𝟙 _) : IsUnit f := by
  let g : Γ(Y, ⊤) := h.val.app (op ⊤) (1 : Γ(Y, ⊤))
  have h1 : h.val.app (op ⊤) ((mulHom f).val.app (op ⊤) (1 : Γ(Y, ⊤))) = (1 : Γ(Y, ⊤)) :=
    congrArg (fun φ : SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf =>
      φ.val.app (op ⊤) (1 : Γ(Y, ⊤))) hh
  have h2 : (mulHom f).val.app (op ⊤) (1 : Γ(Y, ⊤)) = (f • (1 : Γ(Y, ⊤)) : Γ(Y, ⊤)) := by
    rw [mulHom_app, one_mul, smul_eq_mul, mul_one]
    exact res_top f
  rw [h2] at h1
  have h3 : h.val.app (op ⊤) (f • (1 : Γ(Y, ⊤)) : Γ(Y, ⊤)) = f * g :=
    (h.val.app (op ⊤)).hom.map_smul f (1 : Γ(Y, ⊤))
  have h4 : f * g = 1 := h3.symm.trans h1
  exact IsUnit.of_mul_eq_one g h4

/-- The diagonal endomorphism of a free module given by a global function. -/
def freeMulHom (f : Γ(Y, ⊤)) (I : Type u) :
    SheafOfModules.free (R := Y.ringCatSheaf) I ⟶ SheafOfModules.free (R := Y.ringCatSheaf) I :=
  Limits.Sigma.map (fun (_ : I) => mulHom f)

lemma freeMulHom_mono [IsIntegral Y] (f : Γ(Y, ⊤)) (hf : f ≠ 0) (I : Type u) [Finite I] :
    Mono (freeMulHom f I) := by
  have := mulHom_mono f hf
  have : HasFiniteBiproducts (SheafOfModules.{u} Y.ringCatSheaf) := Abelian.hasFiniteBiproducts
  unfold freeMulHom
  exact Limits.Sigma.map_mono _

lemma freeMulHom_not_isIso (f : Γ(Y, ⊤)) (hf : ¬ IsUnit f) (I : Type u) [Nonempty I] :
    ¬ IsIso (freeMulHom f I) := by
  intro hiso
  obtain ⟨i⟩ := ‹Nonempty I›
  apply hf
  let ι : SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.free (R := Y.ringCatSheaf) I :=
    SheafOfModules.ιFree i
  let codiag : SheafOfModules.free (R := Y.ringCatSheaf) I ⟶ SheafOfModules.unit Y.ringCatSheaf :=
    Sigma.desc (fun _ => 𝟙 _)
  have h1 : mulHom f ≫ ι = ι ≫ freeMulHom f I :=
    (Sigma.ι_map (fun (_ : I) => mulHom f) i).symm
  have h2 : ι ≫ codiag = 𝟙 _ := Sigma.ι_desc _ _
  apply isUnit_of_mulHom_comp f (ι ≫ inv (freeMulHom f I) ≫ codiag)
  rw [← Category.assoc, h1, Category.assoc, IsIso.hom_inv_id_assoc, h2]

/-- Pullback of modules along an isomorphism of schemes is an equivalence. -/
def pullbackEquivOfIso {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIso g] :
    Y.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pullback g) (Scheme.Modules.pullback (inv g))
    ((Scheme.Modules.pullbackId Y).symm ≪≫
      Scheme.Modules.pullbackCongr (IsIso.inv_hom_id g).symm ≪≫
      (Scheme.Modules.pullbackComp (inv g) g).symm)
    (Scheme.Modules.pullbackComp g (inv g) ≪≫
      Scheme.Modules.pullbackCongr (IsIso.hom_inv_id g) ≪≫ Scheme.Modules.pullbackId X)

lemma pullback_map_mono_of_isIso {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIso g] {M N : Y.Modules}
    (φ : M ⟶ N) [Mono φ] : Mono ((Scheme.Modules.pullback g).map φ) := by
  have : (Scheme.Modules.pullback g).IsEquivalence := (pullbackEquivOfIso g).isEquivalence_functor
  infer_instance

/-- The free module of rank `n` is locally free of rank `n`. -/
lemma free_isLocallyFreeOfRank (Y : Scheme.{u}) (n : ℕ) :
    Scheme.Modules.IsLocallyFreeOfRank n
      (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin n)) : Y.Modules) := by
  refine ⟨(SheafOfModules.free.generatingSections (ULift.{u} (Fin n))).localGeneratorsData,
    inferInstance, fun i => ⟨Equiv.ulift⟩⟩

/-- The canonical morphism from the spectrum of the residue field at a point of the
spectrum of a field is an isomorphism. -/
lemma isIso_fromSpecResidueField_of_field (k : Type u) [Field k] (s : Spec (CommRingCat.of k)) :
    IsIso ((Spec (CommRingCat.of k)).fromSpecResidueField s) := by
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  have hs : s.asIdeal.IsPrime := s.isPrime
  have : IsIso (CommRingCat.ofHom (algebraMap k s.asIdeal.ResidueField)) :=
    (s.asIdeal.algEquivResidueFieldOfField.toRingEquiv.toCommRingCatIso).isIso_hom
  infer_instance

lemma isIso_left_of_isIso {S : Scheme.{u}} {A B : Over S} (φ : A ⟶ B) [IsIso φ] : IsIso φ.left :=
  (Over.forget S).map_isIso φ

/-- If the inclusion of a point of `T` is an isomorphism, so is the inclusion of the fibre. -/
lemma isIso_fibre_map {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S) (s : T.left)
    [IsIso (T.left.fromSpecResidueField s)] :
    IsIso ((Over.pullback p).map (Over.homMk
      (U := Over.mk (T.left.fromSpecResidueField s ≫ T.hom)) (T.left.fromSpecResidueField s)
        rfl)).left := by
  have h1 : IsIso (Over.homMk (U := Over.mk (T.left.fromSpecResidueField s ≫ T.hom))
      (V := T) (T.left.fromSpecResidueField s) rfl) := by
    have h0 : IsIso ((Over.forget S).map (Over.homMk
        (U := Over.mk (T.left.fromSpecResidueField s ≫ T.hom))
        (V := T) (T.left.fromSpecResidueField s) rfl)) :=
      ‹IsIso (T.left.fromSpecResidueField s)›
    exact isIso_of_reflects_iso _ (Over.forget S)
  have h2 : IsIso ((Over.pullback p).map (Over.homMk
      (U := Over.mk (T.left.fromSpecResidueField s ≫ T.hom)) (V := T)
      (T.left.fromSpecResidueField s) rfl)) := inferInstance
  exact isIso_left_of_isIso _

end General

section Concrete

/-- The base: the spectrum of the rationals. -/
abbrev S₀ : Scheme.{0} := Spec (CommRingCat.of ℚ)

/-- The affine line over the base. -/
abbrev X₀ : Scheme.{0} := Spec (CommRingCat.of (Polynomial ℚ))

/-- The structure morphism of the affine line. -/
abbrev p₀ : X₀ ⟶ S₀ :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* Polynomial ℚ))

/-- The test scheme: the base itself. -/
abbrev T₀ : Over S₀ := Over.mk (𝟙 S₀)

/-- The total space `X ×_S T`. -/
abbrev Y₀ : Scheme.{0} := ((Over.pullback p₀).obj T₀).left

/-- The projection from the total space to the affine line. -/
abbrev q₀ : Y₀ ⟶ X₀ := pullback.snd (𝟙 S₀) p₀

instance isIso_q₀ : IsIso q₀ := by
  unfold q₀
  infer_instance

instance nonempty_Y₀ : Nonempty Y₀ := by
  obtain ⟨x⟩ : Nonempty X₀ := inferInstance
  exact ⟨(inv q₀) x⟩

instance isIntegral_Y₀ : IsIntegral Y₀ := isIntegral_of_isOpenImmersion q₀

instance isIso_q₀_appTop : IsIso q₀.appTop := inferInstanceAs (IsIso (q₀.app ⊤))

/-- The ring of global functions of the total space is the polynomial ring. -/
def e₀ : CommRingCat.of (Polynomial ℚ) ≅ Γ(Y₀, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).symm ≪≫ asIso q₀.appTop

/-- The coordinate function on the total space. -/
def f₀ : Γ(Y₀, ⊤) := e₀.hom (Polynomial.X : Polynomial ℚ)

lemma f₀_ne_zero : f₀ ≠ 0 := by
  intro h
  have h' : e₀.commRingCatIsoToRingEquiv (Polynomial.X : Polynomial ℚ) = 0 := h
  rw [map_eq_zero_iff _ e₀.commRingCatIsoToRingEquiv.injective] at h'
  exact Polynomial.X_ne_zero h'

lemma f₀_not_isUnit : ¬ IsUnit f₀ := by
  intro h
  have h' : IsUnit (e₀.commRingCatIsoToRingEquiv (Polynomial.X : Polynomial ℚ)) := h
  rw [isUnit_map_iff] at h'
  exact Polynomial.not_isUnit_X h'

theorem solution_aux : GivenExample.target := by
  refine ⟨X₀, S₀, p₀, 2, T₀, le_refl 2,
    ⟨⟨SheafOfModules.free (ULift.{0} (Fin 2)), free_isLocallyFreeOfRank Y₀ 2,
      freeMulHom f₀ (ULift.{0} (Fin 2)), ?_⟩, ?_⟩⟩
  · intro s
    have h1 : IsIso (T₀.left.fromSpecResidueField s) := isIso_fromSpecResidueField_of_field ℚ s
    have h2 := isIso_fibre_map p₀ T₀ s
    have h3 := freeMulHom_mono f₀ f₀_ne_zero (ULift.{0} (Fin 2))
    exact @pullback_map_mono_of_isIso _ _ _ h2 _ _ _ h3
  · exact freeMulHom_not_isIso f₀ f₀_not_isUnit _

end Concrete

end

end GivenExampleAux

theorem GivenExample.solution : GivenExample.target := GivenExampleAux.solution_aux

/-- The closed term that `GivenExample.solution` above gives for `BasedEmbedding`, read off its proof
term and written out. -/
noncomputable def example_BasedEmbedding :=
  Exists.choose (And.right (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (GivenExample.solution)))))))

end Given_7e894ca8

namespace FunctorOfPointsSanity

/-- Agreement (one point, no curve): over the index `P = Unit` with `κ = k`, evaluation at the
point is an equivalence `AdelicAffineGrassmannian k H (fun _ => k) R ≃ Gr_G(R ⊗[k] k)`. Pins that
the body is the cofinite restricted product of the local Grassmannians over a caller-chosen index,
with the base point as the restricting set: nothing ties `P` to the closed points of a curve, and
its one-point case is the local `Gr_G`. Fails if the restriction forces every component to the
base point (restriction along `⊤`: evaluation is then not onto).
Catalogue: rt-def-set-gr-x-g-g-functor-points. -/
theorem adelic_unit_equiv (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
    (R : Type*) [CommRing R] [Algebra k R] :
    ∃ e : AdelicAffineGrassmannian k H (fun _ : Unit => k) R ≃ AffineGrassmannian k H (R ⊗[k] k),
      ∀ f, e f = f () :=
  ⟨{ toFun := fun f => f ()
     invFun := fun y => ⟨fun _ => y, by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot⟩
     left_inv := fun f => DFunLike.ext _ _ fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

end FunctorOfPointsSanity
