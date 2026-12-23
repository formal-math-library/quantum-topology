import Canon.AlgebraicGeometry.AffineGrassmannian.Representability
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry CategoryTheory

namespace RepresentabilitySanity

section Polynomial

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- Every polynomial arc `g ∈ L^+G` fixes the base point of `Gr' = LG/L^+G`.
Catalogue: rt-def-polynomial-loop-grassmannian-gr. -/
theorem polynomialArc_mk_eq_one (g : PolynomialArcGroup k H R) :
    (QuotientGroup.mk (PolynomialArcGroup.toPolynomialLoopGroup k H R g) :
      PolynomialAffineGrassmannian k H R) = QuotientGroup.mk 1 :=
  QuotientGroup.eq.mpr ⟨g⁻¹, by simp⟩

/-- `j : Gr' → Gr` is `LG`-equivariant: `j(f · x) = f · j(x)`.
Catalogue: rt-def-polynomial-loop-grassmannian-gr. -/
theorem toAffineGrassmannian_smul (g : PolynomialLoopGroup k H R)
    (x : PolynomialAffineGrassmannian k H R) :
    PolynomialAffineGrassmannian.toAffineGrassmannian k H R (g • x) =
      PolynomialLoopGroup.toLoopGroup k H R g •
        PolynomialAffineGrassmannian.toAffineGrassmannian k H R x := by
  refine QuotientGroup.induction_on x fun y => ?_
  change (QuotientGroup.mk (PolynomialLoopGroup.toLoopGroup k H R (g * y)) :
      AffineGrassmannian k H R) =
    QuotientGroup.mk (PolynomialLoopGroup.toLoopGroup k H R g *
      PolynomialLoopGroup.toLoopGroup k H R y)
  rw [map_mul]

/-- The point `z ∈ 𝔾_m(k[z, z⁻¹]) = LG`. -/
def zLoop : PolynomialLoopGroup k (LaurentPolynomial k) k :=
  toUnits (toConv (AlgHom.id k (LaurentPolynomial k)))

/-- For `G = 𝔾_m` over a nontrivial ring, `j` sends `z · L^+G` to `t · G(O) ≠ G(O)`.
Catalogue: rt-def-polynomial-loop-grassmannian-gr. -/
theorem toAffineGrassmannian_zLoop_ne_one [Nontrivial k] :
    PolynomialAffineGrassmannian.toAffineGrassmannian k (LaurentPolynomial k) k
      (QuotientGroup.mk (zLoop k)) ≠ QuotientGroup.mk 1 := by
  intro h
  have h' : (QuotientGroup.mk
      (PolynomialLoopGroup.toLoopGroup k (LaurentPolynomial k) k (zLoop k)) :
      AffineGrassmannian k (LaurentPolynomial k) k) = QuotientGroup.mk 1 := h
  obtain ⟨g, hg⟩ := QuotientGroup.eq.mp h'.symm
  rw [inv_one, one_mul] at hg
  have hT := congrArg (fun u : LoopGroup k (LaurentPolynomial k) k =>
    (u : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)).ofConv (LaurentPolynomial.T 1)) hg
  let φ : LaurentPolynomial k →ₐ[k] PowerSeries k :=
    (g : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)).ofConv
  have hR : LaurentPolynomial.toLaurentSeriesAlgHomOf k k (LaurentPolynomial.T 1) =
      HahnSeries.single 1 1 := by
    show LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  change HahnSeries.ofPowerSeries ℤ k (φ (LaurentPolynomial.T 1)) =
    LaurentPolynomial.toLaurentSeriesAlgHomOf k k (LaurentPolynomial.T 1) at hT
  rw [hR] at hT
  have hc : PowerSeries.constantCoeff (φ (LaurentPolynomial.T 1)) = 0 := by
    have h1 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (φ (LaurentPolynomial.T 1)) 0
    rw [Nat.cast_zero, hT, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    rw [← h1]
    exact HahnSeries.coeff_single_of_ne (by decide)
  have hu : φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]; simp
  have := congrArg PowerSeries.constantCoeff hu
  simp [hc] at this

/-- Agreement: at `R = k` the map `z ↦ t` of `LG → G(K)` is `AffineGrassmannian.Basic`'s
`k[T, T⁻¹] → k((t))`, `T ↦ t` (both send `T n` to `t ^ n`).
Catalogue: rt-def-polynomial-loop-grassmannian-gr. -/
theorem toLaurentSeriesAlgHomOf_self :
    LaurentPolynomial.toLaurentSeriesAlgHomOf k k = LaurentPolynomial.toLaurentSeriesAlgHom k := by
  have hB (n : ℤ) : LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T n) =
      HahnSeries.single n 1 := by
    rw [LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T,
      AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
    rfl
  have hP : LaurentPolynomial.toLaurentSeriesAlgHomOf k k (LaurentPolynomial.T 1) =
      HahnSeries.single 1 1 := by
    show LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  have hN : LaurentPolynomial.toLaurentSeriesAlgHomOf k k (LaurentPolynomial.T (-1)) =
      HahnSeries.single (-1) 1 := by
    show LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T (-1)) = _
    rw [LaurentPolynomial.eval₂_T, zpow_neg_one]
    rfl
  have hA (n : ℤ) : LaurentPolynomial.toLaurentSeriesAlgHomOf k k (LaurentPolynomial.T n) =
      HahnSeries.single n 1 := by
    induction n using Int.induction_on with
    | zero => rw [LaurentPolynomial.T_zero, map_one, HahnSeries.single_zero_one]
    | succ n ih =>
      rw [LaurentPolynomial.T_add, map_mul, ih, hP, HahnSeries.single_mul_single, mul_one]
    | pred n ih =>
      rw [sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, ih, hN,
        HahnSeries.single_mul_single, mul_one]
  exact AddMonoidAlgebra.algHom_ext (fun n => (hA n).trans (hB n).symm) (Subsingleton.elim _ _)

end Polynomial

section Outside

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The stabiliser in `G(K_x)` of the base point of `M = G(K_x)/G(O_out)` is `G(O_out)`.
Catalogue: rt-def-ind-variety-m-g-g. -/
theorem stabilizer_outsideQuotient {A : Type*} [CommRing A] [Algebra k A] {R : Type*}
    [CommRing R] [Algebra k R] (ι : A →ₐ[k] LaurentSeries R) :
    MulAction.stabilizer (LoopGroup k H R)
      (QuotientGroup.mk 1 : OutsideQuotient k H ι) = (pointsMap k H ι).range :=
  MulAction.stabilizer_quotient _

/-- Test (`X = ℙ¹`, `x = ∞`, `O_out = k[t⁻¹]`, `G = 𝔾_m`, `k` a field): `t ∉ G(O_out) = kˣ`,
so `t · G(O_out)` is not the base point of `M`.
Catalogue: rt-def-ind-variety-m-g-g. -/
theorem outsideQuotient_tPow_ne_one (k : Type*) [Field k] :
    (QuotientGroup.mk (AffineGrassmannian.tPow k (LaurentPolynomial k) (BialgHom.id k _)) :
      OutsideQuotient k (LaurentPolynomial k) (LaurentSeries.ofPolynomialInvAlgHom k k)) ≠
      QuotientGroup.mk 1 := by
  intro h
  obtain ⟨g, hg⟩ := QuotientGroup.eq.mp h.symm
  rw [inv_one, one_mul] at hg
  have hT := congrArg (fun u : LoopGroup k (LaurentPolynomial k) k =>
    (u : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)).ofConv (LaurentPolynomial.T 1)) hg
  let φ : LaurentPolynomial k →ₐ[k] Polynomial k :=
    (g : WithConv (LaurentPolynomial k →ₐ[k] Polynomial k)).ofConv
  change LaurentSeries.ofPolynomialInvAlgHom k k (φ (LaurentPolynomial.T 1)) =
    LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T 1) at hT
  have hu : IsUnit (φ (LaurentPolynomial.T 1)) :=
    IsUnit.of_mul_eq_one (φ (LaurentPolynomial.T (-1)))
      (by rw [← map_mul, ← LaurentPolynomial.T_add]; simp)
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp hu
  have hL : LaurentSeries.ofPolynomialInvAlgHom k k (Polynomial.C c) = HahnSeries.C c := by
    show Polynomial.eval₂ HahnSeries.C (HahnSeries.single (-1) 1) (Polynomial.C c) = _
    exact Polynomial.eval₂_C _ _
  have hR : LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T 1) =
      HahnSeries.single 1 1 := by
    rw [LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T,
      AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
    rfl
  rw [← hc, hL, hR] at hT
  have := congrArg (fun x : LaurentSeries k => x.coeff 1) hT
  simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (show (1 : ℤ) ≠ 0 by decide)] at this

end Outside

section Fibre

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra (PowerSeries k) H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- Every arc `g ∈ L^+G_x` fixes the base point of `Gr_{G,x}`.
Catalogue: rt-not-fibre-notation-gr-g-x-lg-x-rational-point-x. -/
theorem fibreArc_mk_eq_one (g : FibreArcGroup k H R) :
    (QuotientGroup.mk (FibreArcGroup.toFibreLoopGroup k H R g) :
      FibreAffineGrassmannian k H R) = QuotientGroup.mk 1 :=
  QuotientGroup.eq.mpr ⟨g⁻¹, by simp⟩

/-- The `k[[t]]`-algebra map `k[[t]][T, T⁻¹] → R((t))`, `T ↦ t`: the point `t` of the constant
`𝔾_m` over the formal disc. -/
def fibreT : LaurentPolynomial (PowerSeries k) →ₐ[PowerSeries k] LaurentSeries R :=
  AddMonoidAlgebra.lift (PowerSeries k) (LaurentSeries R) ℤ
    { toFun := fun n => HahnSeries.single n.toAdd 1
      map_one' := by simp only [toAdd_one, HahnSeries.single_zero_one]
      map_mul' := fun a b => by simp only [toAdd_mul, HahnSeries.single_mul_single, mul_one] }

/-- For the constant `𝔾_m` over the disc and `R` nontrivial, `t · L^+G_x ≠ L^+G_x` in
`Gr_{G,x}(R)`, since `t ∉ R[[t]]^×`.
Catalogue: rt-not-fibre-notation-gr-g-x-lg-x-rational-point-x. -/
theorem fibre_t_ne_one [Nontrivial R] :
    (QuotientGroup.mk (Points.ofAlgHom (PowerSeries k) _ (fibreT k R)) :
      FibreAffineGrassmannian k (LaurentPolynomial (PowerSeries k)) R) ≠ QuotientGroup.mk 1 := by
  intro h
  obtain ⟨g, hg⟩ := QuotientGroup.eq.mp h.symm
  rw [inv_one, one_mul] at hg
  have hT := congrArg (fun u : FibreLoopGroup k (LaurentPolynomial (PowerSeries k)) R =>
    (u : WithConv (LaurentPolynomial (PowerSeries k) →ₐ[PowerSeries k] LaurentSeries R)).ofConv
      (LaurentPolynomial.T 1)) hg
  let φ : LaurentPolynomial (PowerSeries k) →ₐ[PowerSeries k] PowerSeries R :=
    (g : WithConv (LaurentPolynomial (PowerSeries k) →ₐ[PowerSeries k] PowerSeries R)).ofConv
  have hR : fibreT k R (LaurentPolynomial.T 1) = HahnSeries.single 1 1 := by
    rw [fibreT, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one,
      one_mul]
    rfl
  change HahnSeries.ofPowerSeries ℤ R (φ (LaurentPolynomial.T 1)) =
    fibreT k R (LaurentPolynomial.T 1) at hT
  rw [hR] at hT
  have hc : PowerSeries.constantCoeff (φ (LaurentPolynomial.T 1)) = 0 := by
    have h1 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (φ (LaurentPolynomial.T 1)) 0
    rw [Nat.cast_zero, hT, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    rw [← h1]
    exact HahnSeries.coeff_single_of_ne (by decide)
  have hu : φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]; simp
  have := congrArg PowerSeries.constantCoeff hu
  simp [hc] at this

end Fibre

section LieStar

/-- The Galois connection `⌊n/2⌋ ≤ m ↔ n ≤ 2m + 1` on `ℤ`. -/
theorem toyGc : GaloisConnection (fun n : ℤ => n / 2) (fun m : ℤ => 2 * m + 1) := fun n m => by
  show n / 2 ≤ m ↔ n ≤ 2 * m + 1
  omega

end LieStar

end RepresentabilitySanity
