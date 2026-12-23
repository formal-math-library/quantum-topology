import Canon.Analysis.SpecialFunctions.Elliptic.Torus
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.LinearAlgebra.Complex.Module
import Canon.Lemmas.Elliptic.Discriminant
import Canon.Lemmas.Elliptic.Fibres
import Canon.Lemmas.Manifold.QuotientManifold
import Mathlib.LinearAlgebra.Projectivization.Basic
noncomputable section

open Complex

namespace PeriodPair.Sanity

/-- The Gaussian period pair `(1, i)`, whose lattice is `ℤ[i] = ℤ + ℤ i`. -/
def gaussian : PeriodPair where
  ω₁ := 1
  ω₂ := I
  indep := coe_basisOneI ▸ basisOneI.linearIndependent

/-- Both periods are zero in `ℂ ⧸ Λ`. Catches a torus that quotients by a sublattice or by one
period only (a cylinder `ℂ ⧸ ℤ ω₁`), or no quotient at all.
Catalogue: qt-def-complex-torus-and-weierstrass-curve-of-a-lattice. -/
theorem torus_mk_ω_eq_zero (L : PeriodPair) :
    ((L.ω₁ : ℂ) : L.Torus) = 0 ∧ ((L.ω₂ : ℂ) : L.Torus) = 0 :=
  ⟨(QuotientAddGroup.eq_zero_iff _).mpr L.ω₁_mem_lattice,
    (QuotientAddGroup.eq_zero_iff _).mpr L.ω₂_mem_lattice⟩

/-- The half-periods `ω₁ / 2` and `ω₂ / 2` are non-zero (non-trivial `2`-torsion) in `ℂ ⧸ Λ`.
Catches a trivial quotient and a quotient by a lattice larger than `Λ`.
Catalogue: qt-def-complex-torus-and-weierstrass-curve-of-a-lattice. -/
theorem torus_mk_ω_div_two_ne_zero (L : PeriodPair) :
    ((L.ω₁ / 2 : ℂ) : L.Torus) ≠ 0 ∧ ((L.ω₂ / 2 : ℂ) : L.Torus) ≠ 0 := by
  simp only [Ne, QuotientAddGroup.eq_zero_iff]
  exact ⟨L.ω₁_div_two_notMem_lattice, L.ω₂_div_two_notMem_lattice⟩

/-- At the Gaussian lattice: in `ℂ ⧸ ℤ[i]` the point `i` is zero and `i / 2` is not.
Catches a torus built from the wrong lattice or a degenerate (trivial or unquotiented) carrier.
Catalogue: qt-def-complex-torus-and-weierstrass-curve-of-a-lattice. -/
theorem gaussian_torus_I :
    ((I : ℂ) : gaussian.Torus) = 0 ∧ ((I / 2 : ℂ) : gaussian.Torus) ≠ 0 :=
  ⟨(torus_mk_ω_eq_zero gaussian).2, (torus_mk_ω_div_two_ne_zero gaussian).2⟩

/-- A complex torus `ℂ ⧸ Λ` is compact. Catches a quotient by a rank-one subgroup (a cylinder)
or no quotient at all. Catalogue: qt-def-complex-torus-and-weierstrass-curve-of-a-lattice. -/
theorem compactSpace_torus (L : PeriodPair) : CompactSpace L.Torus := by
  refine ⟨?_⟩
  have h := IsZLattice.isCompact_range_of_periodic L.lattice
    (QuotientAddGroup.mk : ℂ → L.Torus) continuous_quot_mk fun z w hw => by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff w).mpr hw, add_zero]
  rwa [Set.range_eq_univ.mpr QuotientAddGroup.mk_surjective] at h

/-- Each chart of `ℂ ⧸ Λ` is a local inverse of the projection `ℂ → ℂ ⧸ Λ`: on the source of the
chart at `x`, projecting the chart's value gives back the point. Catches an atlas of charts that are
homeomorphisms onto open sets of `ℂ` but not local sections of the projection (translated,
reflected or rescaled charts).
Catalogue: qt-def-complex-torus-and-weierstrass-curve-of-a-lattice. -/
theorem torus_mk_chartAt_apply (L : PeriodPair) (x y : L.Torus) (hy : y ∈ (chartAt ℂ x).source) :
    ((chartAt ℂ x y : ℂ) : L.Torus) = y := by
  unfold chartAt instChartedSpaceTorus AddAction.instChartedSpaceQuotient
    IsLocalHomeomorph.chartedSpace IsLocalHomeomorph.chartedSpaceOfRightInverse at hy ⊢
  dsimp only at hy ⊢
  rw [chartAt_self_eq, OpenPartialHomeomorph.trans_refl] at hy ⊢
  exact IsLocalHomeomorph.apply_localInverseAt_of_mem _ hy

/-- The discriminant of `y² = x³ - (g₂ / 4) x - g₃ / 4` is `g₂³ - 27 g₃²`.
Catches a sign flip of `a₄`, the unscaled `y² = x³ - g₂ x - g₃`, and `g₂`, `g₃` swapped.
Catalogue: qt-def-complex-torus-and-weierstrass-curve-of-a-lattice. -/
theorem weierstrassCurve_Δ (L : PeriodPair) :
    L.weierstrassCurve.Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, weierstrassCurve]
  ring

/-- The curve of every lattice is smooth: its discriminant does not vanish, so it is an elliptic
curve. This fails for a curve with coefficients unrelated to a lattice, such as `y² = x³`. -/
theorem weierstrassCurve_isElliptic (L : PeriodPair) :
    L.weierstrassCurve.IsElliptic ∧ L.weierstrassCurve.Δ ≠ 0 := by
  have h : L.weierstrassCurve.Δ ≠ 0 := by
    rw [weierstrassCurve_Δ]
    exact L.g₂_cube_sub_g₃_sq_ne_zero
  exact ⟨⟨isUnit_iff_ne_zero.2 h⟩, h⟩

/-- The invariants `c₄ = 12 g₂` and `c₆ = 216 g₃` of the curve (so `1728 Δ = c₄³ - c₆²` is
`1728 (g₂³ - 27 g₃²)`). Unlike `Δ`, `c₆` sees the sign of `a₆`.
Catalogue: qt-def-complex-torus-and-weierstrass-curve-of-a-lattice. -/
theorem weierstrassCurve_c₄_c₆ (L : PeriodPair) :
    L.weierstrassCurve.c₄ = 12 * L.g₂ ∧ L.weierstrassCurve.c₆ = 216 * L.g₃ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, weierstrassCurve]
  constructor <;> ring

/-- For `z ∉ Λ` the point `(℘(z), ℘'(z) / 2)` lies on the curve: the map `ℂ ⧸ Λ → E` of the
source after `y ↦ 2y`. Catches any wrong coefficient, including a sign flip of `a₆`.
Catalogue: qt-def-complex-torus-and-weierstrass-curve-of-a-lattice. -/
theorem weierstrassCurve_equation_weierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassCurve.toAffine.Equation (L.weierstrassP z) (L.derivWeierstrassP z / 2) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [weierstrassCurve]
  linear_combination L.derivWeierstrassP_sq z hz / 4

/-- For `z ∉ Λ` the point `(℘ z, ℘' z / 2)` is a non-singular point of the curve. -/
theorem weierstrassCurve_nonsingular_weierstrassP (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) :
    L.weierstrassCurve.toAffine.Nonsingular (L.weierstrassP z) (L.derivWeierstrassP z / 2) := by
  have := (weierstrassCurve_isElliptic L).1
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular).1
    (weierstrassCurve_equation_weierstrassP L hz)

/-- The Gaussian curve carries the point `(℘ (1/2), 0)`, a root of the cubic: the half-periods
give points of order two. -/
theorem gaussian_weierstrassCurve_two_torsion :
    gaussian.weierstrassCurve.toAffine.Equation (gaussian.weierstrassP (1 / 2)) 0 := by
  have hz : (1 / 2 : ℂ) ∉ gaussian.lattice := gaussian.ω₁_div_two_notMem_lattice
  have hd : gaussian.derivWeierstrassP (1 / 2) = 0 := by
    rw [← CharZero.eq_neg_self_iff, ← gaussian.derivWeierstrassP_neg,
      ← gaussian.derivWeierstrassP_sub_coe (1 / 2) ⟨_, gaussian.ω₁_mem_lattice⟩]
    norm_num [gaussian]
  have h := weierstrassCurve_equation_weierstrassP gaussian hz
  rw [hd, zero_div] at h
  exact h

section Competitors

/-- Competitor: the cylinder `ℂ ⧸ ℤ ω₁`, the quotient by one period only, does not kill both
periods: at the Gaussian pair `(1, i)` the period `i` is no integer multiple of `1`. -/
theorem cylinder_mk_ω_ne_zero :
    ¬ ∀ L : PeriodPair, ((L.ω₁ : ℂ) : ℂ ⧸ (Submodule.span ℤ {L.ω₁}).toAddSubgroup) = 0 ∧
      ((L.ω₂ : ℂ) : ℂ ⧸ (Submodule.span ℤ {L.ω₁}).toAddSubgroup) = 0 := by
  intro h
  obtain ⟨n, hn⟩ :=
    Submodule.mem_span_singleton.mp ((QuotientAddGroup.eq_zero_iff _).mp (h gaussian).2)
  have him := congrArg Complex.im hn
  rw [zsmul_eq_mul] at him
  simp [gaussian] at him

/-- Competitor: the cylinder `ℂ ⧸ ℤ ω₁` is not compact: at the Gaussian pair `(1, i)` the
imaginary part is a continuous map of it onto `ℝ`. -/
theorem cylinder_not_compactSpace :
    ¬ ∀ L : PeriodPair, CompactSpace (ℂ ⧸ (Submodule.span ℤ {L.ω₁}).toAddSubgroup) := by
  intro h
  have hc := h gaussian
  have hker : (Submodule.span ℤ {gaussian.ω₁}).toAddSubgroup ≤
      (Complex.imAddGroupHom : ℂ →+ ℝ).ker := by
    intro z hz
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.mp hz
    simp [gaussian, AddMonoidHom.mem_ker]
  have hf : Continuous (QuotientAddGroup.lift _ Complex.imAddGroupHom hker) :=
    Continuous.quotient_lift Complex.continuous_im _
  have hsurj : Function.Surjective (QuotientAddGroup.lift _ Complex.imAddGroupHom hker) :=
    fun t => ⟨((t * I : ℂ) : ℂ ⧸ (Submodule.span ℤ {gaussian.ω₁}).toAddSubgroup), by simp⟩
  have : CompactSpace ℝ := hsurj.compactSpace hf
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ) this

/-- Competitor: the quotient by the larger lattice `ℤ (ω₁ / 2) + ℤ ω₂` kills the half-period
`ω₁ / 2`, which is non-zero in `ℂ ⧸ Λ`. -/
theorem halfLattice_mk_ω_div_two_eq_zero :
    ¬ ∀ L : PeriodPair,
      ((L.ω₁ / 2 : ℂ) : ℂ ⧸ (Submodule.span ℤ {L.ω₁ / 2, L.ω₂}).toAddSubgroup) ≠ 0 ∧
        ((L.ω₂ / 2 : ℂ) : ℂ ⧸ (Submodule.span ℤ {L.ω₁ / 2, L.ω₂}).toAddSubgroup) ≠ 0 :=
  fun h => (h gaussian).1 ((QuotientAddGroup.eq_zero_iff _).mpr
    (Submodule.subset_span (Set.mem_insert _ _)))

end Competitors

section Values

/-- The kernel of the projection `ℂ → ℂ ⧸ Λ` is the lattice: the class of `z` is zero exactly
when `z ∈ Λ`. Fails for a quotient by one period only (too few classes are zero) and for a
quotient by a finer lattice or by all of `ℂ` (too many are). -/
theorem torus_eq_zero_iff_mem_lattice (L : PeriodPair) (z : ℂ) (x : L.Torus)
    (hx : x = (z : L.Torus)) : x = 0 ↔ z ∈ L.lattice := by
  subst hx
  exact QuotientAddGroup.eq_zero_iff z

/-- Two complex numbers have the same class in `ℂ ⧸ Λ` exactly when they differ by an element
of `Λ`. -/
theorem torus_eq_iff_sub_mem_lattice (L : PeriodPair) (z w : ℂ) (x y : L.Torus)
    (hx : x = (z : L.Torus)) (hy : y = (w : L.Torus)) : x = y ↔ z - w ∈ L.lattice := by
  subst hx hy
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.eq_zero_iff (z - w)

/-- Every point of `ℂ ⧸ Λ` is the class of a complex number. -/
theorem torus_exists_eq_mk (L : PeriodPair) (x : L.Torus) : ∃ z : ℂ, x = (z : L.Torus) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨z, rfl⟩

/-- The projection `p : ℂ → ℂ ⧸ Λ` of the source: a continuous open surjective homomorphism of
groups with kernel `Λ`. -/
theorem torus_projection (L : PeriodPair) :
    ∃ p : ℂ →+ L.Torus, Continuous p ∧ IsOpenMap p ∧ Function.Surjective p ∧
      ∀ z : ℂ, p z = 0 ↔ z ∈ L.lattice :=
  ⟨QuotientAddGroup.mk' _, continuous_quot_mk, QuotientAddGroup.isOpenMap_coe,
    QuotientAddGroup.mk_surjective, fun z => QuotientAddGroup.eq_zero_iff z⟩

/-- The classes of the two periods are zero in `ℂ ⧸ Λ`. -/
theorem torus_period_eq_zero (L : PeriodPair) (x : L.Torus)
    (hx : x = ((L.ω₁ : ℂ) : L.Torus) ∨ x = ((L.ω₂ : ℂ) : L.Torus)) : x = 0 := by
  rcases hx with rfl | rfl
  · exact (QuotientAddGroup.eq_zero_iff _).mpr L.ω₁_mem_lattice
  · exact (QuotientAddGroup.eq_zero_iff _).mpr L.ω₂_mem_lattice

/-- The classes of the half-periods `ω₁ / 2` and `ω₂ / 2` are points of order two of `ℂ ⧸ Λ`:
not zero, with double zero. -/
theorem torus_half_period_ne_zero (L : PeriodPair) (x : L.Torus)
    (hx : x = ((L.ω₁ / 2 : ℂ) : L.Torus) ∨ x = ((L.ω₂ / 2 : ℂ) : L.Torus)) :
    x ≠ 0 ∧ x + x = 0 := by
  rcases hx with rfl | rfl
  · refine ⟨fun h => L.ω₁_div_two_notMem_lattice ((QuotientAddGroup.eq_zero_iff _).mp h), ?_⟩
    rw [← QuotientAddGroup.mk_add, add_halves]
    exact (QuotientAddGroup.eq_zero_iff _).mpr L.ω₁_mem_lattice
  · refine ⟨fun h => L.ω₂_div_two_notMem_lattice ((QuotientAddGroup.eq_zero_iff _).mp h), ?_⟩
    rw [← QuotientAddGroup.mk_add, add_halves]
    exact (QuotientAddGroup.eq_zero_iff _).mpr L.ω₂_mem_lattice

/-- Values in the Gaussian torus `ℂ ⧸ ℤ[i]`: the classes of `1 / 2` and `i / 2` are two
different points of order two. -/
theorem gaussian_torus_values (x y : gaussian.Torus)
    (hx : x = ((1 / 2 : ℂ) : gaussian.Torus)) (hy : y = ((I / 2 : ℂ) : gaussian.Torus)) :
    x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ x + x = 0 ∧ y + y = 0 := by
  subst hx hy
  have h1 : (1 / 2 : ℂ) ∉ gaussian.lattice := by
    simpa [gaussian] using gaussian.ω₁_div_two_notMem_lattice
  have h2 : (I / 2 : ℂ) ∉ gaussian.lattice := by
    simpa [gaussian] using gaussian.ω₂_div_two_notMem_lattice
  have h3 : (1 / 2 - I / 2 : ℂ) ∉ gaussian.lattice := by
    have h := (gaussian.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -1 / 2)).not.mpr
      (by norm_num)
    have e : (((1 / 2 : ℚ) : ℂ) * gaussian.ω₁ + ((-1 / 2 : ℚ) : ℂ) * gaussian.ω₂ : ℂ) =
        1 / 2 - I / 2 := by
      simp only [gaussian]
      push_cast
      ring
    rwa [e] at h
  refine ⟨fun h => h1 ((QuotientAddGroup.eq_zero_iff _).mp h),
    fun h => h2 ((QuotientAddGroup.eq_zero_iff _).mp h), fun h => h3 ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub] at h
    exact (QuotientAddGroup.eq_zero_iff _).mp h
  · rw [← QuotientAddGroup.mk_add, add_halves]
    exact (QuotientAddGroup.eq_zero_iff _).mpr gaussian.ω₁_mem_lattice
  · rw [← QuotientAddGroup.mk_add, add_halves]
    exact (QuotientAddGroup.eq_zero_iff _).mpr gaussian.ω₂_mem_lattice

/-- To give a function on `ℂ ⧸ Λ` is to give a function on `ℂ` that is unchanged under
translation by the elements of `Λ`. -/
theorem torus_exists_factor_iff_periodic (L : PeriodPair) (f : ℂ → ℂ) :
    (∃ g : L.Torus → ℂ, ∀ w : ℂ, g (w : L.Torus) = f w) ↔
      ∀ w : ℂ, ∀ l ∈ L.lattice, f (w + l) = f w := by
  constructor
  · rintro ⟨g, hg⟩ w l hl
    rw [← hg, ← hg, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff l).mpr hl, add_zero]
  · intro h
    refine ⟨Quotient.lift f fun a b hab => ?_, fun w => rfl⟩
    have hmem : -a + b ∈ L.lattice := QuotientAddGroup.leftRel_apply.mp hab
    have := h a (-a + b) hmem
    rw [add_neg_cancel_left] at this
    exact this.symm

/-- The Weierstrass function `℘` of `Λ` is a function on the torus `ℂ ⧸ Λ`. -/
theorem torus_exists_weierstrassP (L : PeriodPair) :
    ∃ g : L.Torus → ℂ, ∀ w : ℂ, g (w : L.Torus) = L.weierstrassP w :=
  (torus_exists_factor_iff_periodic L L.weierstrassP).mpr
    fun w l hl => L.weierstrassP_add_coe w ⟨l, hl⟩

end Values

section KernelCompetitors

/-- Competitor: for the cylinder `ℂ ⧸ ℤ ω₁` the kernel of the projection is smaller than the
lattice: at the Gaussian pair `(1, i)` the class of the period `i` is not zero. -/
theorem cylinder_eq_zero_iff_mem_lattice :
    ¬ ∀ (L : PeriodPair) (z : ℂ) (x : ℂ ⧸ (Submodule.span ℤ {L.ω₁}).toAddSubgroup),
      x = (z : ℂ ⧸ (Submodule.span ℤ {L.ω₁}).toAddSubgroup) → (x = 0 ↔ z ∈ L.lattice) := by
  intro h
  have h0 := (h gaussian I _ rfl).mpr gaussian.ω₂_mem_lattice
  obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.mp ((QuotientAddGroup.eq_zero_iff _).mp h0)
  have him := congrArg Complex.im hn
  rw [zsmul_eq_mul] at him
  simp [gaussian] at him

/-- Competitor: for the quotient of `ℂ` by all of `ℂ` the kernel of the projection is larger
than the lattice: the class of the half-period `ω₁ / 2` is zero. -/
theorem point_eq_zero_iff_mem_lattice :
    ¬ ∀ (L : PeriodPair) (z : ℂ) (x : ℂ ⧸ (⊤ : AddSubgroup ℂ)),
      x = (z : ℂ ⧸ (⊤ : AddSubgroup ℂ)) → (x = 0 ↔ z ∈ L.lattice) :=
  fun h => gaussian.ω₁_div_two_notMem_lattice ((h gaussian (gaussian.ω₁ / 2) _ rfl).mp
    ((QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_top _)))

/-- Competitor: for the finer lattice `ℤ (ω₁ / 2) + ℤ ω₂` the kernel of the projection is larger
than the lattice: the class of the half-period `ω₁ / 2` is zero. -/
theorem halfLattice_eq_zero_iff_mem_lattice :
    ¬ ∀ (L : PeriodPair) (z : ℂ) (x : ℂ ⧸ (Submodule.span ℤ {L.ω₁ / 2, L.ω₂}).toAddSubgroup),
      x = (z : ℂ ⧸ (Submodule.span ℤ {L.ω₁ / 2, L.ω₂}).toAddSubgroup) →
        (x = 0 ↔ z ∈ L.lattice) :=
  fun h => gaussian.ω₁_div_two_notMem_lattice ((h gaussian (gaussian.ω₁ / 2) _ rfl).mp
    ((QuotientAddGroup.eq_zero_iff _).mpr (Submodule.subset_span (Set.mem_insert _ _))))

end KernelCompetitors

end PeriodPair.Sanity

namespace PeriodPair.Sanity

open scoped Manifold ContDiff Topology

section Holomorphic

/-- The projection `p : ℂ → ℂ ⧸ Λ` is a local homeomorphism. -/
theorem torus_isLocalHomeomorph_mk (L : PeriodPair) :
    IsLocalHomeomorph ((↑) : ℂ → L.Torus) :=
  (isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd
    (G := L.lattice.toAddSubgroup.op) (E := ℂ)).isCoveringMap.isLocalHomeomorph

/-- Two complex numbers with the same class in `ℂ ⧸ Λ` are exchanged by a translation of `ℂ`
that commutes with the projection. -/
theorem torus_exists_translation (L : PeriodPair) (x y : ℂ) (h : (x : L.Torus) = y) :
    ∃ φ : ℂ → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ x ∧ φ x = y ∧
      ∀ᶠ z in 𝓝 x, ((φ z : ℂ) : L.Torus) = z := by
  refine ⟨fun z => z + (y - x), ?_, by ring, Filter.Eventually.of_forall fun z => ?_⟩
  · exact (contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)).contMDiffAt
  · have hxy : y - x ∈ L.lattice := by
      have := QuotientAddGroup.eq.mp h
      rwa [neg_add_eq_sub] at this
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff (y - x)).mpr hxy, add_zero]

/-- `ℂ ⧸ Λ` is a complex manifold: the transition maps between its charts are holomorphic. -/
theorem torus_isManifold (L : PeriodPair) : IsManifold 𝓘(ℂ) ω L.Torus :=
  PeriodPair.isManifold_torus L

/-- The projection `p : ℂ → ℂ ⧸ Λ` is a local biholomorphism. -/
theorem torus_isLocalDiffeomorph_mk (L : PeriodPair) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω ((↑) : ℂ → L.Torus) :=
  IsLocalHomeomorph.isLocalDiffeomorph_of_chartedSpaceOfRightInverse (torus_isLocalHomeomorph_mk L)
    (Quotient.mk_surjective
      (s := AddAction.orbitRel L.lattice.toAddSubgroup.op ℂ)).hasRightInverse.choose_spec
    rfl (torus_exists_translation L)

/-- Smoothness of maps out of the target of a surjective local diffeomorphism `q` is tested
through `q`: on an open set `U`, a map `e` is `C^n` exactly when `e ∘ q` is `C^n` on `q⁻¹(U)`. -/
theorem contMDiffOn_iff_comp_of_isLocalDiffeomorph {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*} [TopologicalSpace H₁]
    {I : ModelWithCorners 𝕜 E₁ H₁} {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {H₂ : Type*} [TopologicalSpace H₂]
    {J : ModelWithCorners 𝕜 E₂ H₂} {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]
    {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] {H₃ : Type*} [TopologicalSpace H₃]
    {K : ModelWithCorners 𝕜 E₃ H₃} {P : Type*} [TopologicalSpace P] [ChartedSpace H₃ P]
    {n : WithTop ℕ∞} {q : M → N} (hq : IsLocalDiffeomorph I J n q) (hs : Function.Surjective q)
    {U : Set N} (hU : IsOpen U) (e : N → P) :
    ContMDiffOn J K n e U ↔ ContMDiffOn I K n (e ∘ q) (q ⁻¹' U) := by
  constructor
  · intro h
    exact h.comp hq.contMDiff.contMDiffOn fun z hz => hz
  · intro h y hy
    obtain ⟨x, rfl⟩ := hs y
    have hp := hq x
    have hx : hp.localInverse (q x) = x := hp.localInverse_left_inv hp.localInverse_mem_target
    have h1 : ContMDiffAt I K n (e ∘ q) (hp.localInverse (q x)) := by
      rw [hx]
      exact h.contMDiffAt ((hU.preimage hq.contMDiff.continuous).mem_nhds hy)
    have h2 := h1.comp (q x) hp.localInverse_contMDiffAt
    refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hp.localInverse_eventuallyEq_right] with y hy
    simp only [Function.comp_apply, id] at hy ⊢
    rw [hy]

/-- Holomorphy of maps out of `ℂ ⧸ Λ` is tested through the projection `p`: on an open set `U`
of `ℂ ⧸ Λ`, a map `e` to a complex manifold is holomorphic exactly when `e ∘ p` is holomorphic on
`p⁻¹(U)`. -/
theorem torus_contMDiffOn_iff_comp_mk (L : PeriodPair) {E H N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace H] (J : ModelWithCorners ℂ E H) [TopologicalSpace N]
    [ChartedSpace H N] {U : Set L.Torus} (hU : IsOpen U) (e : L.Torus → N) :
    ContMDiffOn 𝓘(ℂ) J ω e U ↔
      ContMDiffOn 𝓘(ℂ) J ω (fun z : ℂ => e (z : L.Torus)) (((↑) : ℂ → L.Torus) ⁻¹' U) :=
  contMDiffOn_iff_comp_of_isLocalDiffeomorph (torus_isLocalDiffeomorph_mk L)
    QuotientAddGroup.mk_surjective hU e

/-- The form of the source: for an open set `U` of `ℂ ⧸ Λ`, a function `f` is holomorphic on `U`
exactly when `f ∘ p` is holomorphic on the open set `p⁻¹(U)` of `ℂ`. -/
theorem torus_contMDiffOn_iff_differentiableOn (L : PeriodPair) {U : Set L.Torus} (hU : IsOpen U)
    (f : L.Torus → ℂ) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f U ↔
      DifferentiableOn ℂ (fun z : ℂ => f (z : L.Torus)) (((↑) : ℂ → L.Torus) ⁻¹' U) := by
  rw [torus_contMDiffOn_iff_comp_mk L 𝓘(ℂ) hU f, contMDiffOn_iff_contDiffOn]
  exact ⟨fun h => h.differentiableOn (by simp),
    fun h => h.contDiffOn (hU.preimage continuous_quot_mk)⟩

/-- The complex structure is the only one for which `p` is a local biholomorphism: if a
bijection `Φ` carries `ℂ ⧸ Λ` to a complex manifold `N` in such a way that `Φ ∘ p` is a local
biholomorphism, then `Φ` is holomorphic in both directions. In particular the section of `p`
chosen in Mathlib's construction of the atlas does not matter. -/
theorem torus_contMDiff_of_isLocalDiffeomorph_comp_mk (L : PeriodPair) {N : Type*}
    [TopologicalSpace N] [ChartedSpace ℂ N] (Φ : L.Torus ≃ N)
    (h : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω fun z : ℂ => Φ (z : L.Torus)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Φ ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω Φ.symm := by
  constructor
  · exact contMDiffOn_univ.mp
      ((torus_contMDiffOn_iff_comp_mk L 𝓘(ℂ) isOpen_univ Φ).mpr h.contMDiff.contMDiffOn)
  · refine contMDiffOn_univ.mp ((contMDiffOn_iff_comp_of_isLocalDiffeomorph h
      (Φ.surjective.comp QuotientAddGroup.mk_surjective) isOpen_univ Φ.symm).mpr ?_)
    have hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω ((↑) : ℂ → L.Torus) :=
      (torus_isLocalDiffeomorph_mk L).contMDiff
    refine hp.contMDiffOn.congr fun z _ => ?_
    simp

/-- Every holomorphic function on the whole of `ℂ ⧸ Λ` is constant (Liouville): the torus is a
compact Riemann surface. -/
theorem torus_eq_of_contMDiff (L : PeriodPair) (f : L.Torus → ℂ)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) (x y : L.Torus) : f x = f y := by
  have := compactSpace_torus L
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hd : Differentiable ℂ (fun z : ℂ => f (z : L.Torus)) := by
    have := (torus_contMDiffOn_iff_differentiableOn L isOpen_univ f).mp hf.contMDiffOn
    simpa [differentiableOn_univ] using this
  have hb : Bornology.IsBounded (Set.range fun z : ℂ => f (z : L.Torus)) :=
    (isCompact_range hf.continuous).isBounded.subset (Set.range_comp_subset_range _ f)
  exact hd.apply_eq_apply_of_bounded hb z w

/-- The Weierstrass function `℘` of `Λ` is a holomorphic function on `ℂ ⧸ Λ` minus the origin, and
it is not continuous at the origin: a meromorphic function on the torus that is not holomorphic. -/
theorem torus_exists_weierstrassP_contMDiffOn (L : PeriodPair) :
    ∃ g : L.Torus → ℂ, (∀ w : ℂ, g (w : L.Torus) = L.weierstrassP w) ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω g {0}ᶜ ∧ ¬ ContinuousAt g 0 := by
  obtain ⟨g, hg⟩ := torus_exists_weierstrassP L
  have : IsClosed (L.lattice.toAddSubgroup : Set ℂ) := L.isClosed_lattice
  refine ⟨g, hg, (torus_contMDiffOn_iff_differentiableOn L isOpen_compl_singleton g).mpr ?_,
    fun hc => L.not_continuousAt_weierstrassP 0 (zero_mem _) ?_⟩
  · have hset : (((↑) : ℂ → L.Torus) ⁻¹' {0}ᶜ) = (L.lattice : Set ℂ)ᶜ := by
      ext z
      simp [QuotientAddGroup.eq_zero_iff]
    rw [hset, show (fun z : ℂ => g (z : L.Torus)) = L.weierstrassP from funext hg]
    exact L.differentiableOn_weierstrassP
  · rw [show L.weierstrassP = fun z : ℂ => g (z : L.Torus) from (funext hg).symm]
    exact ContinuousAt.comp (f := ((↑) : ℂ → L.Torus)) hc continuous_quot_mk.continuousAt

/-- At every point the map `z ↦ (℘ z : ℘' z / 2 : 1)` is a holomorphic immersion. Off the lattice
`℘` and `℘' / 2` are differentiable and their derivatives do not vanish together; at the origin
the coordinate `X / Y` of the chart about the point at infinity is `2 ℘ / ℘'`, which extends
holomorphically by `0` with derivative `-1`. It is the immersion used by
`torus_weierstrass_isomorphism`. -/
theorem torus_weierstrass_map_immersion (L : PeriodPair) :
    (∀ z ∉ L.lattice, DifferentiableAt ℂ L.weierstrassP z ∧
      DifferentiableAt ℂ L.derivWeierstrassP z ∧
      (deriv L.weierstrassP z ≠ 0 ∨ deriv L.derivWeierstrassP z ≠ 0)) ∧
    ∃ u : ℂ → ℂ, u 0 = 0 ∧ HasDerivAt u (-1) 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), u z = 2 * L.weierstrassP z / L.derivWeierstrassP z := by
  refine ⟨fun z hz => ⟨(L.analyticOnNhd_weierstrassP z hz).differentiableAt,
    (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt, ?_⟩, ?_⟩
  · by_contra! h
    have hd : L.derivWeierstrassP z = 0 := by simpa using h.1
    have hne : ∀ᶠ w in 𝓝[≠] z, L.derivWeierstrassP w ≠ 0 := by
      refine ((L.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero
        ).resolve_left fun h0 => ?_
      have heq := L.analyticOnNhd_derivWeierstrassP.eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const L.isConnected_compl_lattice.isPreconnected hz h0
      have hq : L.ω₁ / 4 ∉ L.lattice := fun hm => L.ω₁_div_two_notMem_lattice <| by
        convert add_mem hm hm using 1
        ring
      refine L.ω₁_div_two_notMem_lattice ?_
      convert (L.derivWeierstrassP_eq_zero_iff hq).1 (heq hq) using 1
      ring
    have hev : ∀ᶠ w in 𝓝[≠] z, deriv L.derivWeierstrassP w =
        6 * L.weierstrassP w ^ 2 - L.g₂ / 2 := by
      filter_upwards [hne, mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz)]
        with w hw hw'
      exact L.deriv_derivWeierstrassP hw' hw
    have hc : (0 : ℂ) = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
      have h1 := (L.analyticOnNhd_derivWeierstrassP z hz).deriv.continuousAt
      have h2 : ContinuousAt (fun w => 6 * L.weierstrassP w ^ 2 - L.g₂ / 2) z := by
        have := (L.analyticOnNhd_weierstrassP z hz).continuousAt
        fun_prop
      have := tendsto_nhds_unique ((h1.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
        (h2.tendsto.mono_left nhdsWithin_le_nhds)
      rwa [h.2] at this
    have hsq := L.derivWeierstrassP_sq z hz
    rw [hd] at hsq
    refine L.g₂_cube_sub_g₃_sq_ne_zero ?_
    have e2 : L.g₂ = 12 * L.weierstrassP z ^ 2 := by linear_combination 2 * hc
    have e3 : L.g₃ = -8 * L.weierstrassP z ^ 3 := by
      linear_combination hsq - L.weierstrassP z * e2
    rw [e2, e3]
    ring
  · let P := fun z => L.weierstrassPExcept 0 z
    let Q := fun z => L.derivWeierstrassPExcept 0 z
    refine ⟨fun z => z * (2 * (1 + z ^ 2 * P z) / (z ^ 3 * Q z - 2)), by simp, ?_, ?_⟩
    · have hP : DifferentiableAt ℂ P 0 := (L.analyticAt_weierstrassPExcept 0).differentiableAt
      have hQ : DifferentiableAt ℂ Q 0 := (L.analyticAt_derivWeierstrassPExcept 0).differentiableAt
      have hR : DifferentiableAt ℂ (fun z => 2 * (1 + z ^ 2 * P z) / (z ^ 3 * Q z - 2)) 0 :=
        DifferentiableAt.div (by fun_prop) (by fun_prop) (by norm_num)
      exact ((hasDerivAt_id (0 : ℂ)).mul hR.hasDerivAt).congr_deriv (by norm_num)
    · have hnhds := L.compl_lattice_sdiff_singleton_mem_nhds 0
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with z hz hz0
      have hz' : z ≠ 0 := hz0
      have e1 : L.weierstrassP z = P z + 1 / z ^ 2 := by
        simpa using (L.weierstrassPExcept_add ⟨0, zero_mem _⟩ z).symm
      have e2 : L.derivWeierstrassP z = Q z - 2 / z ^ 3 := by
        simpa using (L.derivWeierstrassPExcept_sub ⟨0, zero_mem _⟩ z).symm
      rw [e1, e2]
      field_simp
      ring

/-- On the target of a chart of `ℂ ⧸ Λ`, the inverse of the chart is the projection `p`. -/
theorem torus_chartAt_symm_apply (L : PeriodPair) (x : L.Torus) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) : (chartAt ℂ x).symm z = (z : L.Torus) := by
  have h := torus_mk_chartAt_apply L x _ ((chartAt ℂ x).map_target hz)
  rw [(chartAt ℂ x).right_inv hz] at h
  exact h.symm

/-- To give a meromorphic function on `ℂ ⧸ Λ` is to give a meromorphic function on `ℂ` that is
unchanged under translation by `Λ`: a function `g` on `ℂ ⧸ Λ` is meromorphic in every chart
exactly when `g ∘ p` is meromorphic on `ℂ`. -/
theorem torus_meromorphicOn_chart_iff (L : PeriodPair) (g : L.Torus → ℂ) :
    (∀ x : L.Torus, MeromorphicOn (fun z => g ((chartAt ℂ x).symm z)) (chartAt ℂ x).target) ↔
      Meromorphic fun z : ℂ => g (z : L.Torus) := by
  have key : ∀ (x : L.Torus) (z : ℂ), z ∈ (chartAt ℂ x).target →
      (fun w => g ((chartAt ℂ x).symm w)) =ᶠ[𝓝[≠] z] fun w : ℂ => g (w : L.Torus) := by
    intro x z hz
    refine Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds hz] with w hw
    rw [torus_chartAt_symm_apply L x hw]
  constructor
  · intro h z
    set x : L.Torus := (z : L.Torus) with hx
    set z' : ℂ := chartAt ℂ x x with hz'
    have hz't : z' ∈ (chartAt ℂ x).target := mem_chart_target ℂ x
    have hmem : z' - z ∈ L.lattice := by
      have h1 : ((z' : ℂ) : L.Torus) = (z : L.Torus) :=
        torus_mk_chartAt_apply L x x (mem_chart_source ℂ x)
      have := QuotientAddGroup.eq.mp h1.symm
      rwa [neg_add_eq_sub] at this
    have h1 : MeromorphicAt (fun w : ℂ => g (w : L.Torus)) z' := (h x z' hz't).congr (key x z' hz't)
    have h2 : (fun w : ℂ => g (w : L.Torus)) =
        (fun w : ℂ => g (w : L.Torus)) ∘ (· + (z' - z)) := by
      funext w
      simp only [Function.comp_apply]
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff (z' - z)).mpr hmem, add_zero]
    rw [h2, meromorphicAt_comp_add_const_iff_meromorphicAt, add_sub_cancel]
    exact h1
  · intro h x z hz
    exact (h z).congr (key x z hz).symm

/-- The correspondence of the source: the meromorphic functions on `ℂ ⧸ Λ` are the functions
induced by the meromorphic functions `f` on `ℂ` with `f (w + λ) = f w` for all `λ ∈ Λ`. -/
theorem torus_exists_meromorphic_factor_iff (L : PeriodPair) (f : ℂ → ℂ) :
    (∃ g : L.Torus → ℂ, (∀ w : ℂ, g (w : L.Torus) = f w) ∧
        ∀ x : L.Torus, MeromorphicOn (fun z => g ((chartAt ℂ x).symm z)) (chartAt ℂ x).target) ↔
      Meromorphic f ∧ ∀ w : ℂ, ∀ l ∈ L.lattice, f (w + l) = f w := by
  constructor
  · rintro ⟨g, hg, hm⟩
    refine ⟨?_, (torus_exists_factor_iff_periodic L f).mp ⟨g, hg⟩⟩
    rw [show f = fun z : ℂ => g (z : L.Torus) from (funext hg).symm]
    exact (torus_meromorphicOn_chart_iff L g).mp hm
  · rintro ⟨hf, hper⟩
    obtain ⟨g, hg⟩ := (torus_exists_factor_iff_periodic L f).mpr hper
    refine ⟨g, hg, (torus_meromorphicOn_chart_iff L g).mpr ?_⟩
    rw [show (fun z : ℂ => g (z : L.Torus)) = f from funext hg]
    exact hf

/-- The Weierstrass function `℘` of `Λ` induces a meromorphic function on `ℂ ⧸ Λ`. -/
theorem torus_exists_weierstrassP_meromorphic (L : PeriodPair) :
    ∃ g : L.Torus → ℂ, (∀ w : ℂ, g (w : L.Torus) = L.weierstrassP w) ∧
      ∀ x : L.Torus, MeromorphicOn (fun z => g ((chartAt ℂ x).symm z)) (chartAt ℂ x).target :=
  (torus_exists_meromorphic_factor_iff L L.weierstrassP).mpr
    ⟨L.meromorphic_weierstrassP, fun w l hl => L.weierstrassP_add_coe w ⟨l, hl⟩⟩

end Holomorphic

/-- `ℂ ⧸ Λ` is a torus: it is homeomorphic to the product of two circles, by the coordinates
of a point in the real basis `ω₁, ω₂`, read modulo integers. -/
theorem torus_homeomorph_prod_circle (L : PeriodPair) :
    Nonempty (L.Torus ≃ₜ AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := by
  let g : ℂ →+ AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    AddMonoidHom.prod
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
        (L.basis.coord 0).toAddMonoidHom)
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
        (L.basis.coord 1).toAddMonoidHom)
  have hg : ∀ z, g z = (((L.basis.repr z 0 : ℝ) : AddCircle (1 : ℝ)),
      ((L.basis.repr z 1 : ℝ) : AddCircle (1 : ℝ))) := fun _ => rfl
  have hsum : ∀ a b : ℝ, L.basis.repr (a * L.ω₁ + b * L.ω₂) 0 = a ∧
      L.basis.repr (a * L.ω₁ + b * L.ω₂) 1 = b := by
    intro a b
    rw [← Complex.real_smul, ← Complex.real_smul, ← L.basis_zero, ← L.basis_one]
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply]
    simp
  have hker : ∀ z, g z = 0 ↔ z ∈ L.lattice := by
    intro z
    rw [hg, Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff, PeriodPair.mem_lattice]
    constructor
    · rintro ⟨⟨m, hm⟩, n, hn⟩
      refine ⟨m, n, ?_⟩
      have h := L.basis.sum_repr z
      rw [Fin.sum_univ_two, L.basis_zero, L.basis_one, ← hm, ← hn] at h
      simpa [Complex.real_smul] using h
    · rintro ⟨m, n, rfl⟩
      obtain ⟨h0, h1⟩ := hsum m n
      simp only [Complex.ofReal_intCast] at h0 h1
      exact ⟨⟨m, by rw [h0]; simp⟩, n, by rw [h1]; simp⟩
  have hle : L.lattice.toAddSubgroup ≤ g.ker := fun z hz => (hker z).2 hz
  let F : L.Torus →+ AddCircle (1 : ℝ) × AddCircle (1 : ℝ) := QuotientAddGroup.lift _ g hle
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (QuotientAddGroup.eq_zero_iff _).2 ((hker z).1 hx)
  have hsurj : Function.Surjective F := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨((a * L.ω₁ + b * L.ω₂ : ℂ) : L.Torus), ?_⟩
    change g _ = _
    rw [hg, (hsum a b).1, (hsum a b).2]
  have hcont : Continuous F := by
    refine continuous_quot_lift _ ?_
    exact (continuous_quot_mk.comp (L.basis.coord 0).continuous_of_finiteDimensional).prodMk
      (continuous_quot_mk.comp (L.basis.coord 1).continuous_of_finiteDimensional)
  have := compactSpace_torus L
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hcont⟩


section Parametrisation

/-- The map of the source is a bijection of `ℂ ⧸ Λ` onto the points of the projective curve: the
class of `z ∉ Λ` goes to `(℘ z : ℘' z / 2 : 1)` and the class `0` to the point at infinity
`(0 : 1 : 0)`. Fails for the curve of a proportional or different lattice, for a wrong
coefficient, and for a quotient of `ℂ` by anything but `Λ`. -/
theorem torus_exists_bijective_point (L : PeriodPair) :
    ∃ Φ : L.Torus → L.weierstrassCurve.toAffine.Point, Function.Bijective Φ ∧ Φ 0 = 0 ∧
      ∀ (z : ℂ) (hz : z ∉ L.lattice), Φ (z : L.Torus) =
        .some _ _ (weierstrassCurve_nonsingular_weierstrassP L hz) := by
  classical
  let φ : ℂ → L.weierstrassCurve.toAffine.Point := fun z =>
    if hz : z ∈ L.lattice then 0 else .some _ _ (weierstrassCurve_nonsingular_weierstrassP L hz)
  have hper : ∀ z, ∀ l ∈ L.lattice, φ (z + l) = φ z := by
    intro z l hl
    by_cases hz : z ∈ L.lattice
    · simp only [φ, dif_pos hz, dif_pos (add_mem hz hl)]
    · have hzl : z + l ∉ L.lattice := fun h => hz (by simpa using sub_mem h hl)
      simp only [φ, dif_neg hz, dif_neg hzl]
      simp [L.weierstrassP_add_coe z ⟨l, hl⟩, L.derivWeierstrassP_add_coe z ⟨l, hl⟩]
  refine ⟨Quotient.lift φ fun a b hab => ?_, ⟨?_, ?_⟩, ?_, fun z hz => ?_⟩
  · have := hper a (-a + b) (QuotientAddGroup.leftRel_apply.mp hab)
    rwa [add_neg_cancel_left, eq_comm] at this
  · intro x y h
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    change φ a = φ b at h
    refine (torus_eq_iff_sub_mem_lattice L a b _ _ rfl rfl).2 ?_
    by_cases ha : a ∈ L.lattice <;> by_cases hb : b ∈ L.lattice <;>
      simp [φ, ha, hb] at h
    · exact sub_mem ha hb
    · rcases (L.weierstrassP_eq_iff hb ha).1 h.1.symm with h' | h'
      · exact h'
      · have hneg : L.derivWeierstrassP a = -L.derivWeierstrassP b := by
          have := L.derivWeierstrassP_add_coe (-b) ⟨_, h'⟩
          simpa [derivWeierstrassP_neg] using this
        have h0 : L.derivWeierstrassP a = 0 := CharZero.eq_neg_self_iff.1 (by rw [h.2] at hneg ⊢; exact hneg)
        convert sub_mem ((L.derivWeierstrassP_eq_zero_iff ha).1 h0) h' using 1
        ring
  · rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, by change φ 0 = 0; simp [φ]⟩
    · obtain ⟨z, hz, hzx⟩ := L.exists_weierstrassP_eq x
      have he := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at he
      simp only [weierstrassCurve] at he
      have hy : y ^ 2 = (L.derivWeierstrassP z / 2) ^ 2 := by
        rw [← hzx] at he
        linear_combination he - L.derivWeierstrassP_sq z hz / 4
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with e | e
      · exact ⟨(z : L.Torus), by change φ z = _; simp [φ, hz, hzx, e]⟩
      · refine ⟨((-z : ℂ) : L.Torus), ?_⟩
        change φ (-z) = _
        simp [φ, hz, hzx, e, derivWeierstrassP_neg, weierstrassP_neg, neg_div]
  · change φ 0 = 0
    simp [φ]
  · change φ z = _
    simp [φ, hz]

/-- The functions `℘` and `℘'` separate the points of the torus: off the lattice two classes are
equal exactly when both functions agree there. -/
theorem torus_eq_iff_weierstrassP_eq (L : PeriodPair) {z w : ℂ} (hz : z ∉ L.lattice)
    (hw : w ∉ L.lattice) : Torus.mk L z = Torus.mk L w ↔
      L.weierstrassP z = L.weierstrassP w ∧ L.derivWeierstrassP z = L.derivWeierstrassP w := by
  obtain ⟨Φ, hΦ, -, h⟩ := torus_exists_bijective_point L
  rw [← hΦ.1.eq_iff, Torus.mk, h z hz, h w hw, WeierstrassCurve.Affine.Point.some.injEq,
    div_left_inj' two_ne_zero]

/-- The torus and the curve depend only on the lattice, not on the periods that span it: two
period pairs with one lattice have one curve. -/
theorem weierstrassCurve_congr_lattice (L L' : PeriodPair) (h : L.lattice = L'.lattice) :
    L.weierstrassCurve = L'.weierstrassCurve := by
  have hG : ∀ n, L.G n = L'.G n := fun n => by
    unfold PeriodPair.G
    rw [h]
  simp only [weierstrassCurve, PeriodPair.g₂, PeriodPair.g₃, hG]

end Parametrisation

section Lattice

open scoped Topology

/-- The kernel of the projection to the torus is a discrete subgroup: each of its points has a
neighbourhood in `ℂ` that meets it in this point alone. -/
theorem torus_kernel_discrete (L : PeriodPair) (z : ℂ) (hz : (z : L.Torus) = 0) :
    ∃ U ∈ 𝓝 z, ∀ w ∈ U, (w : L.Torus) = 0 → w = z := by
  obtain ⟨U, hU, hUz⟩ := (discreteTopology_subtype_iff'.1
    (inferInstanceAs (DiscreteTopology L.lattice))) z ((QuotientAddGroup.eq_zero_iff z).1 hz)
  refine ⟨U, hU.mem_nhds (by simpa using (Set.ext_iff.1 hUz z).2 rfl |>.1), fun w hw h0 => ?_⟩
  exact (Set.ext_iff.1 hUz w).1 ⟨hw, (QuotientAddGroup.eq_zero_iff w).1 h0⟩

/-- The lattice killed by the projection is free of rank two, so the torus is a quotient by
`ℤ × ℤ` and not by a line of periods. -/
theorem torus_kernel_rank_two (L : PeriodPair) :
    ∃ e : (ℤ × ℤ) →+ ℂ, Function.Injective e ∧
      ∀ z : ℂ, (z : L.Torus) = 0 ↔ z ∈ Set.range e := by
  refine ⟨L.lattice.subtype.toAddMonoidHom.comp L.latticeEquivProd.symm.toLinearMap.toAddMonoidHom,
    fun a b h => L.latticeEquivProd.symm.injective (Subtype.ext h), fun z => ?_⟩
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨fun h => ⟨L.latticeEquivProd ⟨z, h⟩, by simp⟩,
    fun ⟨a, ha⟩ => ha ▸ (L.latticeEquivProd.symm a).2⟩

end Lattice

/-- The projection onto the torus is surjective, and two numbers have one image exactly when they
differ by an element of `Λ`: every period is killed and nothing else is. -/
theorem torus_proj_eq_iff :
    ∀ (L : PeriodPair), Function.Surjective (Torus.mk L) ∧
      ∀ z w : ℂ, Torus.mk L z = Torus.mk L w ↔ z - w ∈ L.lattice :=
  fun L => ⟨QuotientAddGroup.mk_surjective,
    fun z w => torus_eq_iff_sub_mem_lattice L z w _ _ rfl rfl⟩

section Isomorphism

open Filter
open scoped Topology LinearAlgebra.Projectivization

/-- The map `[z] ↦ (℘ z : ℘' z / 2 : 1)` is an isomorphism of Riemann surfaces from the torus onto
the projective curve: it is a bijection of `ℂ ⧸ Λ` onto the zero set of the homogeneous cubic in
`ℙ²(ℂ)`, and near every point it lifts to a holomorphic map `s` to `ℂ³` with `s` and `s'` linearly
independent, so it is a holomorphic immersion, the point at infinity included. -/
theorem torus_weierstrass_isomorphism (L : PeriodPair) :
    ∃ Ψ : L.Torus → ℙ ℂ (Fin 3 → ℂ), Function.Injective Ψ ∧
      (∀ (v : Fin 3 → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv ∈ Set.range Ψ ↔
        v 1 ^ 2 * v 2 = v 0 ^ 3 - L.g₂ / 4 * (v 0 * v 2 ^ 2) - L.g₃ / 4 * v 2 ^ 3) ∧
      (∀ (z : ℂ), z ∉ L.lattice → Ψ (z : L.Torus) = Projectivization.mk ℂ
        ![L.weierstrassP z, L.derivWeierstrassP z / 2, 1]
          (fun h ↦ one_ne_zero (congrFun h 2))) ∧
      ∀ z : ℂ, ∃ s : ℂ → Fin 3 → ℂ, AnalyticAt ℂ s z ∧
        LinearIndependent ℂ ![s z, deriv s z] ∧
        ∀ᶠ w in 𝓝 z, ∃ h : s w ≠ 0, Ψ (w : L.Torus) = Projectivization.mk ℂ (s w) h := by
  obtain ⟨Φ, hΦ, hΦ0, hΦz⟩ := torus_exists_bijective_point L
  let pt : L.weierstrassCurve.toAffine.Point → ℙ ℂ (Fin 3 → ℂ) := fun P ↦ match P with
    | .zero => Projectivization.mk ℂ ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1))
    | .some x y _ => Projectivization.mk ℂ ![x, y, 1] (fun h ↦ one_ne_zero (congrFun h 2))
  have hpt : Function.Injective pt := by
    rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e
    · rfl
    · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 e
      have h1 := congrFun ha 1
      have h2 := congrFun ha 2
      simp at h1 h2
      simp [h2] at h1
    · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 e
      have h1 := congrFun ha 1
      have h2 := congrFun ha 2
      simp at h1 h2
    · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 e
      have h2 : a = 1 := by simpa using congrFun ha 2
      subst h2
      have h0 : x' = x := by simpa using congrFun ha 0
      have h1 : y' = y := by simpa using congrFun ha 1
      subst h0 h1
      rfl
  have hcub : ∀ x y : ℂ, L.weierstrassCurve.toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - L.g₂ / 4 * x - L.g₃ / 4 := fun x y ↦ by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [weierstrassCurve]
    constructor <;> intro h <;> linear_combination h
  refine ⟨fun x ↦ pt (Φ x), hpt.comp hΦ.1, fun v hv ↦ ⟨?_, fun h ↦ ?_⟩, fun z hz ↦ ?_,
    fun z ↦ ?_⟩
  · rintro ⟨x, hx⟩
    rcases hP : Φ x with _ | ⟨a, b, hab⟩
    all_goals
      simp only [hP, pt] at hx
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 hx
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      have h2 := congrFun hc 2
      simp at h0 h1 h2
    · have hc0 : c ≠ 0 := fun e ↦ one_ne_zero (h1.symm.trans (by rw [e, zero_mul]))
      simp [h0.resolve_left hc0, h2.resolve_left hc0]
    · have e := (hcub a b).1 hab.1
      have hc0 : c ≠ 0 := fun e ↦ one_ne_zero (h2.symm.trans (by rw [e, zero_mul]))
      have hv2 : v 2 = c⁻¹ := eq_inv_of_mul_eq_one_right h2
      have hv0 : v 0 = c⁻¹ * a := by rw [← h0, inv_mul_cancel_left₀ hc0]
      have hv1 : v 1 = c⁻¹ * b := by rw [← h1, inv_mul_cancel_left₀ hc0]
      rw [hv0, hv1, hv2]
      linear_combination c⁻¹ ^ 3 * e
  · by_cases h2 : v 2 = 0
    · have h0 : v 0 = 0 := by simpa [h2] using h.symm
      have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2])
      refine ⟨0, ?_⟩
      show pt (Φ 0) = _
      rw [hΦ0]
      refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(v 1)⁻¹, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [h0, h1, h2]
    · have e : (v 1 / v 2) ^ 2 = (v 0 / v 2) ^ 3 - L.g₂ / 4 * (v 0 / v 2) - L.g₃ / 4 := by
        field_simp
        linear_combination 4 * h
      have := (weierstrassCurve_isElliptic L).1
      obtain ⟨x, hx⟩ := hΦ.2 (.some _ _
        (WeierstrassCurve.Affine.equation_iff_nonsingular.1 ((hcub _ _).2 e)))
      refine ⟨x, ?_⟩
      show pt (Φ x) = _
      rw [hx]
      refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(v 2)⁻¹, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [h2, div_eq_inv_mul]
  · show pt (Φ (z : L.Torus)) = _
    rw [hΦz z hz]
  · by_cases hz : z ∈ L.lattice
    · let P := fun w ↦ L.weierstrassPExcept 0 (w - z)
      let Q := fun w ↦ L.derivWeierstrassPExcept 0 (w - z)
      let s : ℂ → Fin 3 → ℂ := fun w i ↦ ![(w - z) * (1 + (w - z) ^ 2 * P w),
        ((w - z) ^ 3 * Q w - 2) / 2, (w - z) ^ 3] i
      have hsub : AnalyticAt ℂ (fun w : ℂ ↦ w - z) z := analyticAt_id.sub analyticAt_const
      have hP : AnalyticAt ℂ P z :=
        (L.analyticAt_weierstrassPExcept 0).comp_of_eq hsub (sub_self z)
      have hQ : AnalyticAt ℂ Q z :=
        (L.analyticAt_derivWeierstrassPExcept 0).comp_of_eq hsub (sub_self z)
      have hs : AnalyticAt ℂ s z := by
        refine AnalyticAt.pi fun i ↦ ?_
        fin_cases i
        · exact hsub.mul (analyticAt_const.add ((hsub.pow 2).mul hP))
        · exact (((hsub.pow 3).mul hQ).sub analyticAt_const).mul analyticAt_const
        · exact hsub.pow 3
      have d0 : HasDerivAt (fun w ↦ s w 0) 1 z := by
        refine (((hasDerivAt_id z).sub_const z).mul
          ((hasDerivAt_const z (1 : ℂ)).add ((((hasDerivAt_id z).sub_const z).pow 2).mul
            hP.differentiableAt.hasDerivAt))).congr_deriv ?_
        simp
      have d2 : HasDerivAt (fun w ↦ s w 2) 0 z := by
        refine (((hasDerivAt_id z).sub_const z).pow 3).congr_deriv ?_
        simp
      refine ⟨s, hs, ?_, ?_⟩
      · rw [LinearIndependent.pair_iff]
        intro a b hab
        have e0 : deriv s z 0 = 1 := by
          rw [deriv_pi fun i ↦ (differentiableAt_pi.1 hs.differentiableAt) i]
          exact d0.deriv
        have h0 := congrFun hab 0
        have h1 := congrFun hab 1
        simp [e0, s] at h0
        subst h0
        simp [s] at h1
        exact ⟨h1, rfl⟩
      · have hn : ∀ᶠ w in 𝓝 z, w - z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ :=
          (continuous_id.sub continuous_const).tendsto' z 0 (sub_self z)
            (L.compl_lattice_sdiff_singleton_mem_nhds 0)
        filter_upwards [hn, hs.continuousAt.eventually_ne (y := 0) fun h ↦ by
          simpa [s] using congrFun h 1] with w hw hne
        refine ⟨hne, ?_⟩
        show pt (Φ (w : L.Torus)) = _
        rw [show (w : L.Torus) = ((w - z : ℂ) : L.Torus) from
          (torus_eq_iff_sub_mem_lattice L _ _ _ _ rfl rfl).2 (by simpa using hz)]
        rcases eq_or_ne w z with rfl | hwz
        · rw [sub_self]
          show pt (Φ 0) = _
          rw [hΦ0]
          refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨-1, funext fun i ↦ ?_⟩
          fin_cases i <;> simp [s]
        · have h0 : w - z ≠ 0 := sub_ne_zero.2 hwz
          have hm : w - z ∉ L.lattice := fun h ↦ hw ⟨h, h0⟩
          rw [hΦz _ hm]
          have e1 : L.weierstrassP (w - z) = P w + 1 / (w - z) ^ 2 := by
            simpa using (L.weierstrassPExcept_add ⟨0, zero_mem _⟩ (w - z)).symm
          have e2 : L.derivWeierstrassP (w - z) = Q w - 2 / (w - z) ^ 3 := by
            simpa using (L.derivWeierstrassPExcept_sub ⟨0, zero_mem _⟩ (w - z)).symm
          refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
            ⟨((w - z) ^ 3)⁻¹, funext fun i ↦ ?_⟩
          fin_cases i <;> simp [s, e1, e2] <;> field_simp <;> ring
    · let s : ℂ → Fin 3 → ℂ := fun w i ↦
        ![L.weierstrassP w, L.derivWeierstrassP w / 2, 1] i
      have hs : AnalyticAt ℂ s z := by
        refine AnalyticAt.pi fun i ↦ ?_
        fin_cases i
        · exact L.analyticOnNhd_weierstrassP z hz
        · exact (L.analyticOnNhd_derivWeierstrassP z hz).mul analyticAt_const
        · exact analyticAt_const
      refine ⟨s, hs, ?_, ?_⟩
      · rw [LinearIndependent.pair_iff]
        intro a b hab
        have e : deriv s z = ![deriv L.weierstrassP z, deriv L.derivWeierstrassP z / 2, 0] := by
          rw [deriv_pi fun i ↦ (differentiableAt_pi.1 hs.differentiableAt) i]
          funext i
          fin_cases i <;> simp [s, deriv_div_const]
        have h0 := congrFun hab 0
        have h1 := congrFun hab 1
        have h2 := congrFun hab 2
        simp [e, s] at h0 h1 h2
        subst h2
        simp at h0 h1
        refine ⟨rfl, ?_⟩
        rcases ((torus_weierstrass_map_immersion L).1 z hz).2.2 with h | h
        · exact h0.resolve_right (by simpa using h)
        · exact h1.resolve_right (by simpa using h)
      · filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
        refine ⟨fun h ↦ one_ne_zero (congrFun h 2), ?_⟩
        show pt (Φ (w : L.Torus)) = _
        rw [hΦz w hw]

end Isomorphism

end PeriodPair.Sanity
