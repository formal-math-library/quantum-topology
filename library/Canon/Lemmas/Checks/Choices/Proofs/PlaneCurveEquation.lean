/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.Choices.JacobianIdeal
import Canon.Lemmas.FurtherTheory.NestedSeriesStrata
import Canon.Lemmas.Grassmannian.Coframe
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Agreement
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Push
import Canon.PlaneCurve.OblomkovShende.Proofs.Germ.Invariance
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Polar
import Canon.PlaneCurve.SingularityLink
import Canon.PlaneCurve.WeightSeries

/-!
# Plane curve germs: the equation and the coordinates are harmless

The series and numbers of a plane curve germ are defined by an equation `f` in `ℂ{x, y}`.  They
depend on the germ alone: if an automorphism `ρ` of `ℂ{x, y}` carries the ideal of `f` to that of
`g`, the series of the punctual and of the nested Hilbert schemes of `f` and `g` agree, as do
the weight polynomials of the schemes, and for reduced germs also the Milnor numbers.  In
particular a unit factor of the equation is harmless; it does not change the link either.

## Main results

* `Checks.PlaneCurveEquation.exists_homeomorph_nestedHilbertImage`: the schemes are biregular.
* `Checks.PlaneCurveEquation.hilbertSeries_eq`, `Checks.PlaneCurveEquation.nestedHilbertSeries_eq`.
* `Checks.PlaneCurveEquation.milnorNumber_eq`, `Checks.PlaneCurveEquation.nestedWeightSeries_eq`.
* `Checks.PlaneCurveEquation.isSingularityLink_iff_of_associated`.
-/

namespace Checks.PlaneCurveEquation

open AlgebraicTopology Module Module.Grassmannian PlaneCurve
open SkeinStructure.PlaneGerm (IsYRegular isYRegular_partialDeriv partialDeriv_mul)
open SkeinStructure.PlaneCurve (truncationEquiv exists_mem_nestedPairs_map
  exists_homeomorph_grassmannian finrank_add_of_dvd_partialDeriv eventually_partialDeriv_ne_zero
  exists_isOrder exists_unit_form_ne_zero exists_algEquiv_rotate form_axis rotate_axis
  eventually_germFun_mul eventually_germFun_unit_ne_zero norm_le_of_herm_le norm_sq_complexCoords)

open scoped Manifold

attribute [local instance] Grassmannian.classicalTopology

section Filtration

universe u v w

variable {K : Type u} [Field K]

/-- Filtrations that correspond under a linear equivalence have graded pieces of the same
dimension. -/
theorem finrank_gr_eq {A : Type v} {B : Type w} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] {F : IncreasingFiltration K A} {G : IncreasingFiltration K B} (φ : A ≃ₗ[K] B)
    (h : ∀ k a, φ a ∈ G k ↔ a ∈ F k) (k : ℕ) : finrank K (F.gr k) = finrank K (G.gr k) := by
  have hb : ∀ a, φ a ∈ G.below k ↔ a ∈ F.below k := by
    cases k with
    | zero => simp [IncreasingFiltration.below]
    | succ k => exact h k
  have hm : (F k).map (φ : A →ₗ[K] B) = G k := by
    ext b
    rw [Submodule.mem_map_equiv, ← h, φ.apply_symm_apply]
  refine (Submodule.Quotient.equiv _ _ (φ.ofSubmodules (F k) (G k) hm) ?_).finrank_eq
  ext ⟨b, hb'⟩
  rw [Submodule.mem_map_equiv]
  simpa using (hb (φ.symm b)).symm

/-- The same for the weight polynomials. -/
theorem weightPolynomial_eq {V : ℕ → Type v} {W : ℕ → Type w} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    {F : ∀ i, IncreasingFiltration K (V i)} {G : ∀ i, IncreasingFiltration K (W i)}
    (φ : ∀ i, V i ≃ₗ[K] W i) (h : ∀ i k a, φ i a ∈ G i k ↔ a ∈ F i k) :
    IncreasingFiltration.weightPolynomial F = IncreasingFiltration.weightPolynomial G := by
  simp only [IncreasingFiltration.weightPolynomial, fun i k => finrank_gr_eq (φ i) (h i) k]

end Filtration

variable (ρ : convergentSeries ≃ₐ[ℂ] convergentSeries) {f g : convergentSeries}

section Transport

variable (h : Ideal.span {g} = (Ideal.span {f}).map ρ)

include ρ h

/-- A change of coordinates carries the nested Hilbert schemes of a germ homeomorphically onto
those of its image, and by regular maps in both directions. -/
theorem exists_homeomorph_nestedHilbertImage (l m N : ℕ) :
    ∃ e : nestedHilbertImage f l m N ≃ₜ nestedHilbertImage g l m N,
      IsRegularPairMap _ _ e ∧ IsRegularPairMap _ _ e.symm := by
  have h' : Ideal.span {f} = (Ideal.span {g}).map ρ.symm := by
    rw [h]
    exact (Ideal.map_of_equiv (ρ : convergentSeries ≃+* convergentSeries)).symm
  set φ : Truncation f N ≃ₗ[ℂ] Truncation g N := (truncationEquiv ρ h N).toLinearEquiv
  have hφ : ∀ S : Submodule ℂ (Truncation f N),
      (S.map φ.toLinearMap).map (truncationEquiv ρ.symm h' N).toLinearEquiv.toLinearMap = S := by
    intro S
    refine (Submodule.map_comp _ _ S).symm.trans
      ((congrArg (S.map ·) (LinearMap.ext fun x => ?_)).trans S.map_id)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (ρ.symm_apply_apply a)
  obtain ⟨e₁, he₁⟩ := exists_homeomorph_grassmannian φ l
  obtain ⟨e₂, he₂⟩ := exists_homeomorph_grassmannian φ (l + m)
  let e := (e₁.prodCongr e₂).subtype (p := (· ∈ nestedHilbertImage f l m N))
    (q := (· ∈ nestedHilbertImage g l m N)) fun W => by
      constructor
      · rintro ⟨p, hp, h₁, h₂⟩
        obtain ⟨q, hq, hq₁, hq₂⟩ := exists_mem_nestedPairs_map ρ h (N := N) hp
        exact ⟨q, hq, by rw [hq₁, h₁]; exact (he₁ _).symm, by rw [hq₂, h₂]; exact (he₂ _).symm⟩
      · rintro ⟨p, hp, h₁, h₂⟩
        obtain ⟨q, hq, hq₁, hq₂⟩ := exists_mem_nestedPairs_map ρ.symm h' (N := N) hp
        refine ⟨q, hq, ?_, ?_⟩
        · rw [hq₁, h₁]
          exact (congrArg _ (he₁ W.1)).trans (hφ _)
        · rw [hq₂, h₂]
          exact (congrArg _ (he₂ W.2)).trans (hφ _)
  have hs₁ : ∀ P, (e₁.symm P).toSubmodule = P.toSubmodule.comap φ.toLinearMap := fun P => by
    rw [← e₁.apply_symm_apply P, he₁, e₁.symm_apply_apply]
    exact (Submodule.comap_map_eq_of_injective φ.injective _).symm
  have hs₂ : ∀ P, (e₂.symm P).toSubmodule = P.toSubmodule.comap φ.toLinearMap := fun P => by
    rw [← e₂.apply_symm_apply P, he₂, e₂.symm_apply_apply]
    exact (Submodule.comap_map_eq_of_injective φ.injective _).symm
  refine ⟨e, isRegularPairMap_of_comap _ φ.symm.toLinearMap (fun W => ?_) fun W => ?_,
    isRegularPairMap_of_comap _ φ.toLinearMap (fun W => hs₁ _) fun W => hs₂ _⟩
  · exact (he₁ _).trans (Submodule.map_equiv_eq_comap_symm φ _)
  · exact (he₂ _).trans (Submodule.map_equiv_eq_comap_symm φ _)

/-- **The series of the nested Hilbert schemes** do not depend on the equation of the curve nor on
the coordinates. -/
theorem nestedHilbertSeries_eq : nestedHilbertSeries g = nestedHilbertSeries f := by
  have key : ∀ l m, eulerCharacteristic (nestedHilbertSpace g l m) =
      eulerCharacteristic (nestedHilbertSpace f l m) :=
    SkeinStructure.PlaneCurve.eulerCharacteristic_nestedHilbertSpace_eq ρ h
  simp only [nestedHilbertSeries, key]

/-- **The series of the punctual Hilbert schemes** does not depend on the equation of the curve nor
on the coordinates. -/
theorem hilbertSeries_eq : hilbertSeries g = hilbertSeries f := by
  rw [← FurtherTheory.nestedHilbertSeries_eq_hilbertSeries, nestedHilbertSeries_eq ρ h,
    FurtherTheory.nestedHilbertSeries_eq_hilbertSeries]

/-- **The weight polynomials of the nested Hilbert schemes** do not depend on the equation of the
curve nor on the coordinates. -/
theorem weightPolynomial_nestedWeightFiltration_eq (l m : ℕ) :
    IncreasingFiltration.weightPolynomial (nestedWeightFiltration g l m) =
      IncreasingFiltration.weightPolynomial (nestedWeightFiltration f l m) := by
  have := finite_truncation f (l + m)
  have := finite_truncation g (l + m)
  obtain ⟨e, he, he'⟩ := exists_homeomorph_nestedHilbertImage ρ h l m (l + m)
  let φ := fun i => singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ i e.toHomotopyEquiv
  have hf : nestedWeightFiltration f l m = _ := funext (FurtherNotions.weightFiltration_ofPair
    (isZariskiClosedPair_nestedHilbertImage le_rfl))
  have hg : nestedWeightFiltration g l m = _ := funext (FurtherNotions.weightFiltration_ofPair
    (isZariskiClosedPair_nestedHilbertImage le_rfl))
  rw [hf, hg]
  refine weightPolynomial_eq φ fun i k c => ⟨fun hc => ?_, fun hc =>
    FurtherNotions.WeightFiltration.map_mem_vanishingFiltration (g := e.toHomotopyEquiv.toFun) he hc⟩
  rw [← (φ i).symm_apply_apply c]
  exact FurtherNotions.WeightFiltration.map_mem_vanishingFiltration (g := e.toHomotopyEquiv.invFun)
    he' hc

/-- The sum of the weight polynomials over the nested Hilbert schemes does not depend on the
equation of the curve nor on the coordinates. -/
theorem nestedWeightSum_eq :
    nestedWeightSum g (nestedWeightFiltration g) =
      nestedWeightSum f (nestedWeightFiltration f) := by
  simp only [nestedWeightSum, weightPolynomial_nestedWeightFiltration_eq ρ h]

end Transport

/-- A unit factor does not change the Milnor number of a reduced germ regular in `y`. -/
theorem milnorNumber_mul_unit_of_isYRegular {n : ℕ} (hf : IsYRegular (n + 1) f)
    (hsq : Squarefree f) (u : convergentSeriesˣ) : milnorNumber (f * u) = milnorNumber f := by
  have key : ∀ a : convergentSeries, IsYRegular (n + 1) a → Squarefree a →
      finrank ℂ (convergentSeries ⧸ Ideal.span {a, partialDeriv 1 a}) = milnorNumber a + n :=
    fun a ha ha' => (finrank_add_of_dvd_partialDeriv (ha.constantCoeff_eq_zero n.succ_pos)
      (eventually_partialDeriv_ne_zero ha ha') n _ (isYRegular_partialDeriv ha) dvd_rfl).2.2.2.2
  have hu : IsYRegular 0 (u : convergentSeries) :=
    ⟨fun j hj => absurd hj j.not_lt_zero, by
      simpa using (u.isUnit.map (MvPowerSeries.constantCoeff.comp
        convergentSeries.val.toRingHom)).ne_zero⟩
  have hspan : Ideal.span {f * u, partialDeriv 1 (f * u)} = Ideal.span {f, partialDeriv 1 f} := by
    have hinv := u.mul_inv
    refine le_antisymm (Ideal.span_le.2 (Set.pair_subset_iff.2 ⟨?_, ?_⟩))
      (Ideal.span_le.2 (Set.pair_subset_iff.2 ⟨?_, ?_⟩)) <;>
      rw [SetLike.mem_coe, Ideal.mem_span_pair]
    · exact ⟨u, 0, by ring⟩
    · exact ⟨partialDeriv 1 (u : convergentSeries), u, by rw [partialDeriv_mul]; ring⟩
    · exact ⟨(u⁻¹ : convergentSeriesˣ), 0, by linear_combination f * hinv⟩
    · refine ⟨-(u⁻¹ : convergentSeriesˣ) ^ 2 * partialDeriv 1 (u : convergentSeries),
        (u⁻¹ : convergentSeriesˣ), ?_⟩
      rw [partialDeriv_mul]
      linear_combination (partialDeriv 1 f -
        (u⁻¹ : convergentSeriesˣ) * partialDeriv 1 (u : convergentSeries) * f) * hinv
  have h1 := key _ (hf.mul hu) (hsq.squarefree_of_dvd (Associated.dvd' ⟨u, rfl⟩))
  rw [hspan, key f hf hsq] at h1
  omega

/-- **The Milnor number** of a reduced germ does not depend on the equation of the curve nor on the
coordinates. -/
theorem milnorNumber_eq (h : Ideal.span {g} = (Ideal.span {f}).map ρ)
    (hf0 : MvPowerSeries.constantCoeff f.1 = 0) (hf : Squarefree f) :
    milnorNumber g = milnorNumber f := by
  have : IsDomain (MvPowerSeries (Fin 2) ℂ) := NoZeroDivisors.to_isDomain _
  have hsq : ∀ (σ : convergentSeries ≃ₐ[ℂ] convergentSeries) {a : convergentSeries},
      Squarefree a → Squarefree (σ a) := fun σ a ha z hz => by
    obtain ⟨z, rfl⟩ := σ.surjective z
    exact (ha z ((map_dvd_iff σ).1 (by rwa [map_mul]))).map σ
  have h0 : ∀ (σ : convergentSeries ≃ₐ[ℂ] convergentSeries) {a : convergentSeries},
      MvPowerSeries.constantCoeff a.1 = 0 → MvPowerSeries.constantCoeff (σ a).1 = 0 :=
    fun σ a ha => constantCoeff_eq_zero_of_mem_origin (SkeinStructure.PlaneCurve.map_origin σ ▸
      Ideal.mem_map_of_mem σ (mem_origin_of_constantCoeff_eq_zero ha))
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u, rfl⟩ := h.symm
  obtain ⟨n, hn⟩ := exists_isOrder (hsq ρ hf).ne_zero
  obtain ⟨w, hw, hform⟩ := exists_unit_form_ne_zero hn
  obtain ⟨σ, hσ⟩ := exists_algEquiv_rotate hw
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := Nat.exists_eq_succ_of_ne_zero (hn.pos (h0 ρ hf0)).ne'
  have hreg : IsYRegular (l + 1) (σ (ρ f)) :=
    ⟨fun j hj => ((hσ _).2.2 _ hn).1 _ (by simpa using hj), by
      rw [← form_axis, (hσ _).2.1, rotate_axis]
      exact hform⟩
  have := milnorNumber_mul_unit_of_isYRegular hreg (hsq σ (hsq ρ hf))
    (Units.map (σ : convergentSeries →* convergentSeries) u)
  rw [Units.coe_map, MonoidHom.coe_coe, ← map_mul] at this
  rwa [JacobianIdeal.milnorNumber_algEquiv, JacobianIdeal.milnorNumber_algEquiv,
    JacobianIdeal.milnorNumber_algEquiv] at this

/-- **The series of the weight polynomials** of a reduced germ does not depend on the equation of
the curve nor on the coordinates. -/
theorem nestedWeightSeries_eq (h : Ideal.span {g} = (Ideal.span {f}).map ρ)
    (hf0 : MvPowerSeries.constantCoeff f.1 = 0) (hf : Squarefree f) :
    nestedWeightSeries g = nestedWeightSeries f := by
  rw [nestedWeightSeries, nestedWeightSeries, milnorNumber_eq ρ h hf0 hf, nestedWeightSum_eq ρ h]

/-- **The link of a singularity** does not depend on the equation of the curve. -/
theorem isSingularityLink_iff_of_associated (h : Associated f g) {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsSingularityLink f L ↔ IsSingularityLink g L := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_germFun_mul f u).and (eventually_germFun_unit_ne_zero u))
  have hz : ∀ ε : ℝ, 0 < ε → ε < δ → zeroLocus (f * u) ε = zeroLocus f ε := by
    intro ε hε hεδ
    ext p
    have hp : ‖((ε : ℂ) * complexCoords (p : EuclideanSpace ℝ (Fin 4)) 0,
        (ε : ℂ) * complexCoords (p : EuclideanSpace ℝ (Fin 4)) 1)‖ < δ := by
      have h1 : ‖(complexCoords (p : EuclideanSpace ℝ (Fin 4)) 0, complexCoords (p : _) 1)‖ ≤ 1 :=
        norm_le_of_herm_le zero_le_one (by rw [norm_sq_complexCoords, norm_eq_of_mem_sphere p])
      rw [← smul_eq_mul, ← smul_eq_mul, ← Prod.smul_mk, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hε.le]
      exact (mul_le_of_le_one_right hε.le h1).trans_lt hεδ
    obtain ⟨h1, h2⟩ := hball _ (mem_ball_zero_iff.2 hp)
    exact (Iff.of_eq (congrArg (· = 0) h1)).trans (mul_eq_zero.trans (or_iff_left h2))
  have hL : ∀ ε : ℝ, 0 < ε → ε < δ → ∀ L' : Knot.Link (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      IsLinkAtRadius (f * u) ε L' ↔ IsLinkAtRadius f ε L' := fun ε h1 h2 L' => by
    rw [IsLinkAtRadius, IsLinkAtRadius, hz ε h1 h2]
  constructor
  · rintro ⟨ε₀, h0, h⟩
    refine ⟨min ε₀ δ, lt_min h0 hδ, fun ε h1 h2 => ?_⟩
    obtain ⟨L', h3, h4⟩ := h ε h1 (h2.trans_le (min_le_left _ _))
    exact ⟨L', (hL ε h1 (h2.trans_le (min_le_right _ _)) L').2 h3, h4⟩
  · rintro ⟨ε₀, h0, h⟩
    refine ⟨min ε₀ δ, lt_min h0 hδ, fun ε h1 h2 => ?_⟩
    obtain ⟨L', h3, h4⟩ := h ε h1 (h2.trans_le (min_le_left _ _))
    exact ⟨L', (hL ε h1 (h2.trans_le (min_le_right _ _)) L').1 h3, h4⟩

end Checks.PlaneCurveEquation
