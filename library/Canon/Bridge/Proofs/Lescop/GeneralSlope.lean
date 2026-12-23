/-
Walker's surgery formula for every slope, from the formula for the slopes `m μ + λ`.
-/
import Canon.Casson.Walker
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SurgeryCoreTube
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.SurgerySplitHomology
import Canon.Lemmas.NumberTheory.DedekindReciprocity
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Walker's surgery formula from integral slopes

Let `lam` be a function of oriented rational homology spheres that is invariant under
orientation-preserving diffeomorphisms and satisfies Walker's surgery formula for the slopes
`m μ + λ`.  Then it satisfies the formula for every slope.

The proof is by induction on the coefficient of `λ` in the slope `b`.  For `|q| ≥ 2` the slope
`b = p μ + q λ` has two neighbours `b₁` with `⟨b₁, b⟩ = 1` and a smaller coefficient of `λ`; they
differ by `± b`, so one of them is not the rational longitude and gives a rational homology
sphere `N₁`.  In the tube around the core of the new solid torus of `N₁` the slope `b` is integral
(`Manifold3.IsOrientedDehnSurgery.exists_coreTube`), and the right-hand side of the formula is
additive along `μ, b₁, b` by the Plücker relation.

## Main results

* `Manifold3.IsOrientedDehnSurgery.isRationalHomologySphere_of_bracket_ne_zero`,
  `Manifold3.IsOrientedDehnSurgery.bracket_ne_zero`: a surgery on a knot of a rational homology
  sphere gives a rational homology sphere exactly away from the rational longitude.
* `Casson.IsWalkerInvariant.surgeryFormula_of_integral`: the surgery formula for every slope.
-/

open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace Casson.IsWalkerInvariant

/-! ### The right-hand side for two slopes -/

/-- The right-hand side of Walker's formula for the slopes `a` and `b`. -/
def slopeJump (x y a b : ℤ × ℤ) (δ : ℕ) (Γ : ℚ) : ℚ :=
  -signedDedekindSum (bracket x a) (bracket y a) + signedDedekindSum (bracket x b) (bracket y b) +
    ((((δ : ℚ) ^ 2 - 1) / 12) + Γ) *
      ((bracket a b : ℚ) / (((δ : ℚ) * bracket a y) * ((δ : ℚ) * bracket b y)))

/-- Walker's right-hand side is the one for the meridian and `b`. -/
theorem surgeryJump_eq_slopeJump (x y b : ℤ × ℤ) (δ : ℕ) (Γ : ℚ) :
    surgeryJump x y b δ Γ = slopeJump x y (1, 0) b δ Γ :=
  rfl

/-- A slope against itself gives zero. -/
theorem slopeJump_self (x y a : ℤ × ℤ) (δ : ℕ) (Γ : ℚ) : slopeJump x y a a δ Γ = 0 := by
  simp [slopeJump, bracket, mul_comm]

/-- The signed Dedekind sum of a pair and of its negative agree. -/
theorem signedDedekindSum_neg_neg (h k : ℤ) :
    signedDedekindSum (-h) (-k) = signedDedekindSum h k := by
  simp [signedDedekindSum, dedekindSum_neg, Int.sign_neg]

/-- The bracket is odd in its first argument. -/
theorem bracket_neg_left (a b : ℤ × ℤ) : bracket (-a) b = -bracket a b := by
  simp [bracket]
  ring

/-- The bracket is odd in its second argument. -/
theorem bracket_neg_right (a b : ℤ × ℤ) : bracket a (-b) = -bracket a b := by
  simp [bracket]
  ring

/-- A slope and its negative give the same right-hand side. -/
theorem slopeJump_neg (x y a b : ℤ × ℤ) (δ : ℕ) (Γ : ℚ) :
    slopeJump x y a (-b) δ Γ = slopeJump x y a b δ Γ := by
  simp only [slopeJump, bracket_neg_right, bracket_neg_left, signedDedekindSum_neg_neg,
    Int.cast_neg, mul_neg, neg_div_neg_eq]

/-- The right-hand sides add up, by the Plücker relation of the brackets. -/
theorem slopeJump_add_slopeJump {x y a b c : ℤ × ℤ} {δ : ℕ} (Γ : ℚ) (hδ : 0 < δ)
    (ha : bracket a y ≠ 0) (hb : bracket b y ≠ 0) (hc : bracket c y ≠ 0) :
    slopeJump x y a b δ Γ + slopeJump x y b c δ Γ = slopeJump x y a c δ Γ := by
  have hP : (bracket a b : ℚ) * bracket c y + bracket b c * bracket a y =
      bracket a c * bracket b y := by
    simp only [bracket]
    push_cast
    ring
  have hδ' : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have ha' : (bracket a y : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (bracket b y : ℚ) ≠ 0 := by exact_mod_cast hb
  have hc' : (bracket c y : ℚ) ≠ 0 := by exact_mod_cast hc
  have hF : (bracket a b : ℚ) / (((δ : ℚ) * bracket a y) * ((δ : ℚ) * bracket b y)) +
      (bracket b c : ℚ) / (((δ : ℚ) * bracket b y) * ((δ : ℚ) * bracket c y)) =
      (bracket a c : ℚ) / (((δ : ℚ) * bracket a y) * ((δ : ℚ) * bracket c y)) := by
    field_simp
    linear_combination hP
  simp only [slopeJump]
  linear_combination (((δ : ℚ) ^ 2 - 1) / 12 + Γ) * hF

/-- The coordinates of `z` in the basis `b₁`, `a₁` with `⟨b₁, a₁⟩ = 1`. -/
def inBasis (b₁ a₁ z : ℤ × ℤ) : ℤ × ℤ :=
  (bracket z a₁, bracket b₁ z)

/-- The coordinates in a basis give the pair back. -/
theorem inBasis_spec {b₁ a₁ : ℤ × ℤ} (h : bracket b₁ a₁ = 1) (z : ℤ × ℤ) :
    (bracket z a₁ * b₁.1 + bracket b₁ z * a₁.1, bracket z a₁ * b₁.2 + bracket b₁ z * a₁.2) =
      z := by
  simp only [bracket] at h ⊢
  exact Prod.ext (by linear_combination z.1 * h) (by linear_combination z.2 * h)

/-- A change to a basis of determinant one keeps the bracket. -/
theorem bracket_inBasis {b₁ a₁ : ℤ × ℤ} (h : bracket b₁ a₁ = 1) (z w : ℤ × ℤ) :
    bracket (inBasis b₁ a₁ z) (inBasis b₁ a₁ w) = bracket z w := by
  simp only [inBasis, bracket] at h ⊢
  linear_combination (z.1 * w.2 - z.2 * w.1) * h

/-- The right-hand side for the meridian, written in another basis. -/
theorem surgeryJump_inBasis {b₁ a₁ : ℤ × ℤ} (h : bracket b₁ a₁ = 1) (x y b : ℤ × ℤ) (δ : ℕ)
    (Γ : ℚ) :
    surgeryJump (inBasis b₁ a₁ x) (inBasis b₁ a₁ y) (inBasis b₁ a₁ b) δ Γ =
      slopeJump x y b₁ b δ Γ := by
  have h₁ : inBasis b₁ a₁ b₁ = (1, 0) :=
    Prod.ext h (by simp [inBasis, bracket, mul_comm])
  rw [surgeryJump_eq_slopeJump, ← h₁]
  simp only [slopeJump, bracket_inBasis h]

/-! ### Classes of the boundary torus -/

section Torus

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The class of a combination of two pairs is that combination of their classes. -/
theorem torusClass_combination (k l : ℤ) (a c : ℤ × ℤ) :
    torusClass T (k * a.1 + l * c.1, k * a.2 + l * c.2) =
      k • torusClass T a + l • torusClass T c := by
  simp only [torusClass, map_mul, map_zpow, ofMul_mul, ofMul_zpow]
  module

variable {x y : ℤ × ℤ} {δ : ℕ}

/-- A multiple of the class of `b` in terms of the class of the meridian, in the presence of a
rational longitude. -/
theorem IsLongitude.smul_torusClass (h : IsLongitude (torusClass T) x y δ) (z : ℤ × ℤ) :
    (δ : ℤ) • torusClass T z = ((δ : ℤ) * bracket z y) • torusClass T x := by
  have hy : (δ : ℤ) • torusClass T y = 0 := by
    rw [natCast_zsmul, ← h.2.2, addOrderOf_nsmul_eq_zero]
  have hxy : x.1 * y.2 - x.2 * y.1 = 1 := h.1
  have hz : (bracket z y * x.1 + bracket x z * y.1, bracket z y * x.2 + bracket x z * y.2) = z := by
    simp only [bracket]
    exact Prod.ext (by linear_combination z.1 * hxy) (by linear_combination z.2 * hxy)
  conv_lhs => rw [← hz, torusClass_combination, smul_add, smul_smul, smul_comm, hy, smul_zero,
    add_zero]

end Torus

end Casson.IsWalkerInvariant

/-- A quotient of a finitely many cosets of `⟨u⟩` is finite when a non-zero power of `u` is in
the subgroup. -/
theorem Subgroup.finite_quotient_zpowers_of_zpow_mem {A : Type*} [CommGroup A] {u g : A}
    [Finite (A ⧸ Subgroup.zpowers u)] {k : ℤ} (hk : k ≠ 0) (hu : u ^ k ∈ Subgroup.zpowers g) :
    Finite (A ⧸ Subgroup.zpowers g) := by
  refine Finite.of_surjective (fun c : (A ⧸ Subgroup.zpowers u) × Fin k.natAbs =>
    (QuotientGroup.mk (c.1.out * u ^ (c.2 : ℤ)) : A ⧸ Subgroup.zpowers g)) fun a => ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨i, hi⟩ : ∃ i : ℤ, u ^ i = (QuotientGroup.mk a : A ⧸ Subgroup.zpowers u).out⁻¹ * a :=
    Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))
  have h1 := Int.emod_nonneg i hk
  have h2 := Int.emod_lt i hk
  refine ⟨(QuotientGroup.mk a, ⟨(i % k).toNat, by omega⟩), QuotientGroup.eq.2 ?_⟩
  simp only [Int.toNat_of_nonneg h1]
  have h3 : ((QuotientGroup.mk a : A ⧸ Subgroup.zpowers u).out * u ^ (i % k))⁻¹ * a =
      (u ^ k) ^ (i / k) := by
    rw [mul_inv_rev, mul_assoc, ← hi, ← zpow_neg, ← zpow_add, ← zpow_mul]
    congr 1
    linear_combination -(Int.emod_add_mul_ediv i k)
  rw [h3]
  exact Subgroup.zpow_mem _ hu _

namespace Manifold3

open Casson.IsWalkerInvariant

variable {M N : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1}
  {T : Knot.Tube K} {b x y : ℤ × ℤ} {δ : ℕ}

/-- The complement of a knot in a rational homology sphere is path-connected. -/
theorem IsRationalHomologySphere.pathConnectedSpace_complement
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier) (T : Knot.Tube K) :
    PathConnectedSpace K.complement := by
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M.carrier
  refine isPathConnected_iff_pathConnectedSpace.1 ?_
  rw [Knot.Tube.coe_complement_eq_compl_range K]
  exact T.isPathConnected_compl_range 0

/-- A surgery on a knot with path-connected complement is a rational homology sphere exactly
when the class of the slope leaves finitely many cosets in the first homology of the
complement. -/
theorem IsOrientedDehnSurgery.isRationalHomologySphere_iff_finite_quotient
    [PathConnectedSpace K.complement]
    (hs : IsOrientedDehnSurgery M.orientation T (fun _ => b.1) (fun _ => b.2) N.orientation) :
    IsRationalHomologySphere (𝓡 3) N.carrier ↔
      Finite (Abelianization (FundamentalGroup K.complement (T.basePoint 0)) ⧸
        Subgroup.zpowers (torusClass T b).toMul) := by
  obtain ⟨z, ⟨E⟩⟩ := hs.exists_mulEquiv_quotient_normalClosure (T.torusLoop 0 b.1 b.2)
    fun _ => rfl
  have : ConnectedSpace N.carrier := by
    obtain ⟨_, -, e, h, r, s, he, -, -, hhs, -, hcov, -, hglue⟩ := hs
    exact SurgeryData.connectedSpace he.continuous (hhs 0).continuous hcov hglue
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) N.carrier
  let g := fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 b.1 b.2))
  have hg : Abelianization.of g = (torusClass T b).toMul := by
    show Abelianization.of (fromPath _) = _
    rw [T.fromPath_torusLoop 0 b.1 b.2]
    rfl
  have hH : IsRationalHomologySphere (𝓡 3) N.carrier ↔
      Finite (Abelianization (FundamentalGroup N.carrier z)) := by
    let H := Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv z
    constructor
    · intro hN
      have := hN.2.2.2.2.2
      have : Finite (Additive (Abelianization (FundamentalGroup N.carrier z))) :=
        Finite.of_equiv _ H.symm.toEquiv
      exact Finite.of_equiv _ Additive.toMul
    · intro hF
      have : Finite (Additive (Abelianization (FundamentalGroup N.carrier z))) :=
        Finite.of_equiv _ Additive.ofMul
      exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
        Finite.of_equiv _ H.toEquiv⟩
  rw [hH, ← hg]
  let π₁ := QuotientGroup.lift (Subgroup.normalClosure {g})
    ((QuotientGroup.mk' (Subgroup.zpowers (Abelianization.of g))).comp Abelianization.of)
    (Subgroup.normalClosure_le_normal (by
      intro g' hg'
      rw [Set.mem_singleton_iff.1 hg']
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)))
  let π₂ := Abelianization.lift (Abelianization.of.comp
    (E.symm.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.normalClosure {g}))))
  constructor
  · intro hF
    refine Finite.of_surjective (Abelianization.lift (π₁.comp E.toMonoidHom)) fun a => ?_
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨a, rfl⟩ : ∃ c, Abelianization.of c = a := QuotientGroup.mk_surjective a
    exact ⟨Abelianization.of (E.symm (QuotientGroup.mk a)), by simp [π₁]⟩
  · intro hF
    have h1 : Subgroup.zpowers (Abelianization.of g) ≤ π₂.ker := by
      rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
      have h2 : QuotientGroup.mk' (Subgroup.normalClosure {g}) g = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
      simp only [π₂, Abelianization.lift_apply_of, MonoidHom.comp_apply, h2, map_one]
    refine Finite.of_surjective (QuotientGroup.lift _ π₂ h1) fun a => ?_
    obtain ⟨a, rfl⟩ : ∃ c, Abelianization.of c = a := QuotientGroup.mk_surjective a
    obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective (E a)
    exact ⟨QuotientGroup.mk (Abelianization.of c), by
      simp only [π₂, QuotientGroup.lift_mk, Abelianization.lift_apply_of, MonoidHom.comp_apply]
      exact congrArg Abelianization.of ((congrArg E.symm hc).trans (E.symm_apply_apply a))⟩

/-- A surgery on a knot of a rational homology sphere along a slope other than the rational
longitude gives a rational homology sphere. -/
theorem IsOrientedDehnSurgery.isRationalHomologySphere_of_bracket_ne_zero
    (hs : IsOrientedDehnSurgery M.orientation T (fun _ => b.1) (fun _ => b.2) N.orientation)
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier) (hl : IsLongitude (torusClass T) x y δ)
    (hb : bracket b y ≠ 0) : IsRationalHomologySphere (𝓡 3) N.carrier := by
  have := hM.pathConnectedSpace_complement T
  refine hs.isRationalHomologySphere_iff_finite_quotient.2 ?_
  have := (IsOrientedDehnSurgery.isRationalHomologySphere_iff_finite_quotient
    (b := (1, 0)) (isOrientedDehnSurgery_one_zero M.orientation T hs.2.1)).1 hM
  refine Subgroup.finite_quotient_zpowers_of_zpow_mem (u := (torusClass T (1, 0)).toMul)
    (k := (δ : ℤ) * bracket b y) (mul_ne_zero (by exact_mod_cast hl.2.1.ne') hb)
    (Subgroup.mem_zpowers_iff.2 ⟨(δ : ℤ) * bracket (1, 0) y, ?_⟩)
  have h1 : ((δ : ℤ) * bracket (1, 0) y) • torusClass T b =
      ((δ : ℤ) * bracket b y) • torusClass T (1, 0) := by
    rw [mul_comm (δ : ℤ) (bracket (1, 0) y), mul_comm (δ : ℤ) (bracket b y), mul_smul, mul_smul,
      hl.smul_torusClass (z := b), hl.smul_torusClass (z := ((1, 0) : ℤ × ℤ)), smul_smul, smul_smul]
    congr 1
    ring
  exact congrArg Additive.toMul h1

/-- If a surgery on a knot gives a rational homology sphere and the group of the knot maps onto
`ℤ`, then the slope is not the rational longitude. -/
theorem IsOrientedDehnSurgery.bracket_ne_zero [PathConnectedSpace K.complement]
    (hs : IsOrientedDehnSurgery M.orientation T (fun _ => b.1) (fun _ => b.2) N.orientation)
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier) (hl : IsLongitude (torusClass T) x y δ)
    {φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ}
    (hφ : Function.Surjective φ) : bracket b y ≠ 0 := by
  intro hb
  have := hs.isRationalHomologySphere_iff_finite_quotient.1 hN
  have h0 : ∀ (A : Multiplicative ℤ) (n : ℤ), n ≠ 0 → A ^ n = 1 → A = 1 := fun A n hn hA => by
    have h1 : n * A.toAdd = 0 := by simpa using congrArg Multiplicative.toAdd hA
    exact toAdd_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hn)
  let c := (torusClass T b).toMul
  have hc : Abelianization.lift φ c = 1 := by
    refine h0 _ δ (by exact_mod_cast hl.2.1.ne') ?_
    rw [← map_zpow, ← toMul_zsmul, hl.smul_torusClass, hb, mul_zero, zero_smul, toMul_zero,
      map_one]
  let ρ := QuotientGroup.lift (Subgroup.zpowers c) (Abelianization.lift φ)
    (Subgroup.zpowers_le.2 hc)
  obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd 1)
  have h1 : IsOfFinOrder (φ g) := by
    have := (isOfFinOrder_of_finite
      (QuotientGroup.mk (Abelianization.of g) : _ ⧸ Subgroup.zpowers c))
    simpa [ρ] using ρ.isOfFinOrder this
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_zpow_eq_one.1 h1
  have h2 := h0 _ n hn hgn
  rw [hg] at h2
  exact one_ne_zero (Multiplicative.ofAdd.injective (h2.trans ofAdd_zero.symm))

/-- A homeomorphism of complements that carries the coordinates of one tube to those of another
by a matrix carries the classes of the boundary tori by the same matrix. -/
theorem exists_mulEquiv_meridianClass {Y M : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L}
    {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K} {p q r s : ℤ}
    (Φ : L.complement ≃ₜ K.complement)
    (hΦ : ∀ (i : Fin 1) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q : ℝ) * θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      (Φ y : M) = T' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ∃ ψ : FundamentalGroup L.complement (T.basePoint 0) ≃*
        FundamentalGroup K.complement (T'.basePoint 0),
      ψ (T.meridianClass 0 ^ p * T.parallelClass 0 ^ q) = T'.meridianClass 0 ∧
        ψ (T.meridianClass 0 ^ r * T.parallelClass 0 ^ s) = T'.parallelClass 0 := by
  have hbase : Φ (T.basePoint 0) = T'.basePoint 0 := by
    apply Subtype.ext
    have h := hΦ 0 (T.basePoint 0) 0 0 0 (by simp [Knot.Tube.basePoint])
    simpa [Knot.Tube.basePoint] using h
  refine ⟨MulEquiv.ofBijective (mapOfEq (Φ : C(L.complement, K.complement)) hbase)
    (by rw [mapOfEq, MonoidHom.coe_comp]
        exact (MulEquiv.bijective _).comp (map_homeomorph_bijective Φ _)), ?_, ?_⟩
  · show mapOfEq _ hbase _ = fromPath (Path.Homotopic.Quotient.mk (T'.torusLoop 0 1 0))
    rw [show T.meridianClass 0 ^ p * T.parallelClass 0 ^ q = _ from
      (T.fromPath_torusLoop 0 p q).symm, mapOfEq_apply]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext ?_))
    show (Φ (T.torusLoop 0 p q t) : M) = _
    rw [hΦ 0 _ 0 0 (2 * Real.pi * t) (by rw [T.coe_torusLoop]; simp),
      T'.coe_torusLoop]
    simp
  · show mapOfEq _ hbase _ = fromPath (Path.Homotopic.Quotient.mk (T'.torusLoop 0 0 1))
    rw [show T.meridianClass 0 ^ r * T.parallelClass 0 ^ s = _ from
      (T.fromPath_torusLoop 0 r s).symm, mapOfEq_apply]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext ?_))
    show (Φ (T.torusLoop 0 r s t) : M) = _
    rw [hΦ 0 _ (2 * Real.pi * t) 0 0 (by rw [T.coe_torusLoop]; simp),
      T'.coe_torusLoop]
    simp

end Manifold3

namespace Casson.IsWalkerInvariant

open Manifold3

/-- **Walker's formula for every slope.**  A function of oriented rational homology spheres
that is invariant under orientation-preserving diffeomorphisms and satisfies Walker's surgery
formula for all slopes `m μ + λ` satisfies it for every slope. -/
theorem surgeryFormula_of_integral
    {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → ℚ}
    (hinv : ∀ (M N : BordismB.ClosedOrientedManifold 3) (hM hN),
      M.orientation.Diffeomorphic N.orientation → lam M hM = lam N hN)
    (hunit : ∀ (M N : BordismB.ClosedOrientedManifold 3) (hM hN)
      (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (m : ℤ) (x y : ℤ × ℤ) (δ : ℕ)
      (φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ)
      (hφ : Function.Surjective φ) (Δ : AddMonoidAlgebra ℤ ℤ),
      IsOrientedDehnSurgery M.orientation T (fun _ => m) (fun _ => 1) N.orientation →
      IsLongitude (torusClass T) x y δ →
      Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.MultiModule φ hφ) Δ →
      lam N hN - lam M hM = surgeryJump x y (m, 1) δ (gamma Δ))
    (M N : BordismB.ClosedOrientedManifold 3) (hM hN) (K : Knot.Link (𝓡 3) M.carrier 1)
    (T : Knot.Tube K) (b x y : ℤ × ℤ) (δ : ℕ)
    (φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (Δ : AddMonoidAlgebra ℤ ℤ)
    (hs : IsOrientedDehnSurgery M.orientation T (fun _ => b.1) (fun _ => b.2) N.orientation)
    (hl : IsLongitude (torusClass T) x y δ)
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.MultiModule φ hφ) Δ) :
    lam N hN - lam M hM = surgeryJump x y b δ (gamma Δ) := by
  have := hM.pathConnectedSpace_complement T
  induction hn : b.2.natAbs using Nat.strong_induction_on generalizing b N with
  | _ n IH =>
    subst hn
    have hneg : IsOrientedDehnSurgery M.orientation T (fun _ => (-b).1) (fun _ => (-b).2)
        N.orientation := hs.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩
    obtain ⟨r, s, hdet⟩ : ∃ r s : ℤ, s * b.1 - b.2 * r = 1 := by
      obtain ⟨-, -, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := hs
      exact ⟨r 0, s 0, hdet 0⟩
    obtain ⟨p, q⟩ := b
    simp only at hdet IH hs hneg ⊢
    rcases eq_or_ne q 0 with rfl | hq
    · -- the meridian: the surgery gives `M` back
      have hp : p = 1 ∨ p = -1 := Int.eq_one_or_neg_one_of_mul_eq_one'
        (show p * s = 1 by linear_combination hdet) |>.imp And.left And.left
      have h10 : IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => 0) N.orientation := by
        rcases hp with rfl | rfl <;> [exact hs; simpa using hneg]
      obtain ⟨f, hf⟩ := (isOrientedDehnSurgery_one_zero M.orientation T hs.2.1).exists_diffeomorph
        h10
      rw [hinv M N hM hN ⟨f, hf⟩, sub_self, surgeryJump_eq_slopeJump]
      rcases hp with rfl | rfl
      · rw [slopeJump_self]
      · rw [show ((-1 : ℤ), (0 : ℤ)) = -(1, 0) from rfl, slopeJump_neg, slopeJump_self]
    rcases (le_or_gt q.natAbs 1) with hq1 | hq1
    · -- the integral slopes
      rcases (show q = 1 ∨ q = -1 by omega) with rfl | rfl
      · exact hunit M N hM hN K T p x y δ φ hφ Δ hs hl hΔ
      · rw [hunit M N hM hN K T (-p) x y δ φ hφ Δ (by simpa using hneg) hl hΔ,
          surgeryJump_eq_slopeJump, surgeryJump_eq_slopeJump, ← slopeJump_neg x y _ (p, -1)]
        rfl
    · -- a neighbouring slope with a smaller coefficient of the parallel
      have hb : bracket (p, q) y ≠ 0 := hs.bracket_ne_zero hN hl hφ
      have hμ : bracket (1, 0) y ≠ 0 := (IsOrientedDehnSurgery.bracket_ne_zero (b := (1, 0))
        (isOrientedDehnSurgery_one_zero M.orientation T hs.2.1) hM hl hφ)
      obtain ⟨u, v, huv, hv, huy⟩ : ∃ u v : ℤ, bracket (u, v) (p, q) = 1 ∧
          v.natAbs < q.natAbs ∧ bracket (u, v) y ≠ 0 := by
        have h1 := Int.emod_nonneg (-s) hq
        have h2 := Int.emod_lt (-s) hq
        have h3 := Int.emod_add_mul_ediv (-s) q
        have h4 : -s % q ≠ 0 := fun h => by
          have : q ∣ 1 := ⟨-r - p * (-s / q), by
            linear_combination (-1 : ℤ) * hdet + p * h3 - p * h⟩
          rcases Int.isUnit_iff.1 (isUnit_of_dvd_one this) with rfl | rfl <;> simp at hq1
        set k := -s / q with hk
        set v := -s % q with hv
        have hB : bracket (-r - k * p, v) (p, q) = 1 := by
          simp only [bracket]
          linear_combination hdet - p * h3
        by_cases hy : bracket (-r - k * p, v) y = 0
        · rcases lt_or_gt_of_ne hq with hq' | hq'
          · refine ⟨-r - k * p + p, v + q, ?_, by omega, ?_⟩
            · simp only [bracket] at hB ⊢
              linear_combination hB
            · simp only [bracket] at hy hb ⊢
              exact fun h => hb (by linear_combination h - hy)
          · refine ⟨-r - k * p - p, v - q, ?_, by omega, ?_⟩
            · simp only [bracket] at hB ⊢
              linear_combination hB
            · simp only [bracket] at hy hb ⊢
              exact fun h => hb (by linear_combination hy - h)
        · exact ⟨_, v, hB, by omega, hy⟩
      have hcop : IsCoprime u v := ⟨q, -p, by simp only [bracket] at huv; linear_combination huv⟩
      obtain ⟨N₁, h₁⟩ := exists_closed_isOrientedDehnSurgery M T hs.2.1
        (p := fun _ => u) (q := fun _ => v) fun _ => hcop
      have hN₁ := IsOrientedDehnSurgery.isRationalHomologySphere_of_bracket_ne_zero (b := (u, v))
        h₁ hM hl huy
      have hJ₁ := IH v.natAbs hv N₁ hN₁ (u, v) h₁ rfl
      -- the slope is integral in the tube around the new core
      obtain ⟨K₁, T', r', s', Φ, hd, -, hΦ, hiff⟩ := h₁.exists_coreTube
      obtain ⟨ψ, hψμ, hψl⟩ := exists_mulEquiv_meridianClass (T := T) (T' := T') (p := u) (q := v)
        (r := r' 0) (s := s' 0) Φ fun i => by
          rw [Subsingleton.elim i 0]
          exact hΦ 0
      have hba : bracket (u, v) (r' 0, s' 0) = 1 := by
        simp only [bracket]
        linear_combination hd 0
      set m : ℤ := bracket (p, q) (r' 0, s' 0) with hm
      have hbasis := inBasis_spec hba (p, q)
      simp only [huv, one_mul, Prod.mk.injEq] at hbasis
      have hs' : IsOrientedDehnSurgery N₁.orientation T' (fun _ => m) (fun _ => 1)
          N.orientation := by
        rw [hiff]
        convert hs using 1 <;> ext i <;> rw [Subsingleton.elim i 0]
        · linear_combination hbasis.1
        · linear_combination hbasis.2
      let Ψ := ψ.abelianizationCongr.toAdditive
      have hΨ : ∀ z, Ψ (torusClass T z) = torusClass T' (inBasis (u, v) (r' 0, s' 0) z) := by
        intro z
        conv_lhs => rw [← inBasis_spec hba z, torusClass_combination, map_add, map_zsmul,
          map_zsmul]
        rw [show Ψ (torusClass T (u, v)) = Additive.ofMul (Abelianization.of (T'.meridianClass 0))
            from congrArg (fun g => Additive.ofMul (Abelianization.of g)) hψμ,
          show Ψ (torusClass T (r' 0, s' 0)) =
              Additive.ofMul (Abelianization.of (T'.parallelClass 0))
            from congrArg (fun g => Additive.ofMul (Abelianization.of g)) hψl]
        simp only [torusClass, inBasis, map_mul, map_zpow, ofMul_mul, ofMul_zpow]
      have hl' : IsLongitude (torusClass T') (inBasis (u, v) (r' 0, s' 0) x)
          (inBasis (u, v) (r' 0, s' 0) y) δ :=
        ⟨(bracket_inBasis hba x y).trans hl.1, hl.2.1, by
          rw [← hΨ, AddEquiv.addOrderOf_eq]
          exact hl.2.2⟩
      have hφ' : Function.Surjective (φ.comp ψ.symm.toMonoidHom) :=
        hφ.comp ψ.symm.surjective
      have hΔ' : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ)
          (Alexander.MultiModule (φ.comp ψ.symm.toMonoidHom) hφ') Δ := by
        have h := (Alexander.isOrder_multiModule_congr φ hφ _ hφ' ψ
          (AddEquiv.refl ℤ) (fun g => by simp) Δ).2 hΔ
        have he : AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.refl ℤ) Δ = Δ :=
          AddMonoidAlgebra.mapDomain_id' Δ
        rwa [he] at h
      have hJ₂ := hunit N₁ N hN₁ hN K₁ T' m _ _ δ _ _ Δ hs' hl' hΔ'
      have hm' : (m, (1 : ℤ)) = inBasis (u, v) (r' 0, s' 0) (p, q) := by
        simp [inBasis, hm, huv]
      rw [hm', surgeryJump_inBasis hba] at hJ₂
      rw [surgeryJump_eq_slopeJump] at hJ₁ ⊢
      rw [← slopeJump_add_slopeJump (gamma Δ) hl.2.1 hμ huy hb]
      linarith

end Casson.IsWalkerInvariant

end
