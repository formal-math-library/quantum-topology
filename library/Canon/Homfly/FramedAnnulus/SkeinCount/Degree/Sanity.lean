import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold.Sanity
import Canon.Homfly.FramedAnnulus.SkeinCount.Degree
import Canon.Homfly.FramedAnnulus.SkeinCount.Winding
import Canon.Lemmas.FurtherProofs.SkeinCount.Degree
import Canon.Lemmas.FurtherProofs.SkeinCount.KnotBrane

/-!
# Tests for the winding number and the degree

For a solid torus in the resolved conifold the homomorphism exists, and it is unique up to the
choice of the splitting.  Its first number is the winding number of the boundary of curves, and a
holomorphic parametrisation of the zero section has the value `(0, 2)`.
-/

noncomputable section

open AlgebraicTopology ConifoldTransition JHolomorphic Metric Set Topology
open scoped Manifold ContDiff

namespace SkeinCount.DegreeSanity

variable {X : Type} [TopologicalSpace X] {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
  {i : thickening Homfly.Annulus.region → X}
  {d d' : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}

/-- Every solid torus in the resolved conifold has such a homomorphism. -/
theorem exists_isDegree (he : IsEmbedding e) (hr : range e = resolvedConifold)
    (hi : IsEmbedding i) : ∃ d, IsDegree e i d := by
  obtain ⟨u, hu, hc⟩ := exists_coreDisc he hr hi.continuous
  obtain ⟨d, hd, -⟩ := SkeinCount.exists_isDegree he hr hi hu hc 0
  exact ⟨d, hd⟩

/-- **The Lagrangian of a knot**: every framed knot has one in the resolved conifold, and there is
such a homomorphism for it. -/
theorem exists_isDegree_of_knot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsAsymptoticToConeForm η)
    {σ : SymplecticForm 𝓘(ℝ, E) X} (hX : IsResolvedConifold η e σ)
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (i : thickening Homfly.Annulus.region → X)
      (d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ),
      IsKnotLagrangian η (fun t => spherePoint (K.toFun 0 t))
        (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) (e ∘ i) ∧ IsDegree e i d := by
  obtain ⟨i, hi, -⟩ := exists_isKnotLagrangian hη hX K
  obtain ⟨d, hd⟩ := exists_isDegree hX.isSmoothEmbedding.isEmbedding hX.range_eq
    (FurtherProofs.OoguriVafa.isSmoothEmbedding_of_isKnotLagrangian hX hi).1.isEmbedding
  exact ⟨i, d, hi, hd⟩

/-- Another one is the first plus a multiple of the winding number in the second place. -/
theorem isDegree_iff (hd : IsDegree e i d) :
    IsDegree e i d' ↔ ∃ m : ℤ, ∀ A, d' A = d A + (0, m * (d A).1) := by
  refine ⟨fun hd' => hd.exists_eq_add hd', fun ⟨m, hm⟩ => ?_⟩
  obtain ⟨he, hr, hi, P, u, hP, hPz, hdP, hu, hc, hdu⟩ := hd
  exact ⟨he, hr, hi, P, u, hP, hPz, by simp [hm, hdP], hu, hc, by simp [hm, hdu]⟩

/-- The negative of such a homomorphism is not of this kind: the orientations count. -/
theorem not_isDegree_neg (hd : IsDegree e i d) : ¬ IsDegree e i (-d) := by
  rintro ⟨-, -, hi, -, u, -, -, -, hu, hc, h⟩
  obtain ⟨g, hg⟩ := exists_torusHomotopyEquiv hi
  have h1 := (hd.turn_boundary hg _).symm.trans (turn_coreDisc hg hu hc)
  rw [show (d (discClass (range i) u)).1 = -1 by simpa [neg_eq_iff_eq_neg] using h] at h1
  have := Real.two_pi_pos
  norm_num at h1
  linarith

/-- The two numbers determine the class. -/
theorem injective (hd : IsDegree e i d) : Function.Injective d :=
  hd.injective

/-- A class without boundary has an even second number, as its degree over `ℂP¹` is an integer. -/
theorem even_snd (hd : IsDegree e i d) (A) (hA : (d A).1 = 0) : Even (d A).2 := by
  obtain ⟨h, hh⟩ := exists_torusHomotopyEquiv hd.2.2.1
  obtain ⟨P, hP, -⟩ := existsUnique_zeroSection hd.1 hd.2.1
  obtain ⟨hx, y, hdy, -, hxy⟩ := hd.exists_basis hh hP
  obtain ⟨k, rfl⟩ := hxy A
  have h2 : k.2 = 0 := by simpa [hx, hdy] using hA
  exact ⟨k.1, by simp [hx, h2, mul_two]⟩

/-- The value on the zero section, parametrised by the inverse of the stereographic projection. -/
theorem apply_zeroSection (hd : IsDegree e i d) {P : OnePoint ℂ → X} (hP : Continuous P)
    (h : ∀ z : ℂ, e (P z) = (![2 * z.re / (1 + ‖z‖ ^ 2), -2 * z.im / (1 + ‖z‖ ^ 2),
      (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)], 0)) :
    d ((relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅) (subset_univ (range i))
      (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P)) = (0, 2) := by
  obtain ⟨k, hk⟩ := exists_torusHomotopyEquiv hd.2.2.1
  obtain ⟨Q, hQ, hQu⟩ := existsUnique_zeroSection hd.1 hd.2.1
  obtain rfl := hQu P hP fun z => by
    rw [h]
    exact ⟨sphereVector_mem z, mulVec_lineProjection_iff.2 rfl⟩
  exact (hd.exists_basis hk hQ).1

/-- **The splitting by a disc that caps the core**, as in the source: for each such disc `D` one
homomorphism has the value `(w, 2k)` on every class `k[ℂP¹] + w[D]`. -/
theorem existsUnique_of_coreDisc (he : IsEmbedding e) (hr : range e = resolvedConifold)
    (hi : IsEmbedding i) {P : OnePoint ℂ → X} (hP : Continuous P)
    (h : ∀ z : ℂ, e (P z) = (![2 * z.re / (1 + ‖z‖ ^ 2), -2 * z.im / (1 + ‖z‖ ^ 2),
      (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)], 0)) {u : ℂ → X} (hu : ContinuousOn u (closedBall 0 1))
    (hc : ∀ t : ℝ, ∃ h, u (Complex.exp (t * Complex.I)) =
      i ⟨Braid.ClosedBraid.cyl (3 / 2, 0) t, h⟩) :
    ∃! d, IsDegree e i d ∧ ∀ k w : ℤ,
      d (k • (relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅) (subset_univ (range i))
        (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P) + w • discClass (range i) u) =
          (w, 2 * k) := by
  obtain ⟨d, hd, hdu⟩ := SkeinCount.exists_isDegree he hr hi hu hc 0
  refine ⟨d, ⟨hd, fun k w => ?_⟩, fun d' hd' => ?_⟩
  · rw [map_add, map_zsmul, map_zsmul, apply_zeroSection hd hP h, hdu]
    simp [mul_comm]
  · obtain ⟨m, hm⟩ := hd.exists_eq_add hd'.1
    have h1 := hd'.2 0 1
    rw [zero_smul, zero_add, one_smul, hm, hdu] at h1
    obtain rfl : m = 0 := by simpa using congrArg Prod.snd h1
    exact AddMonoidHom.ext fun A => (hm A).trans (by simp)

/-- This parametrisation is holomorphic: it satisfies the Cauchy-Riemann equation. -/
theorem holomorphic_zeroSection (z : ℂ) {f : ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (h : ∀ z : ℂ, f z = (![2 * z.re / (1 + ‖z‖ ^ 2), -2 * z.im / (1 + ‖z‖ ^ 2),
      (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)], 0)) :
    ∃ v, HasDerivAt (fun t : ℝ => f (z + t)) v 0 ∧
      HasDerivAt (fun t : ℝ => f (z + t * Complex.I)) (complexStructure (f z) v) 0 := by
  obtain ⟨v, h1, h2⟩ := exists_hasDerivAt_lineVector z
  rw [show f = fun z => (lineVector z, 0) from funext h]
  refine ⟨(v, 0), h1.prodMk (hasDerivAt_const _ _), ?_⟩
  have h3 := h2.prodMk (hasDerivAt_const (0 : ℝ) (0 : Fin 2 → Fin 2 → ℂ))
  exact h3.congr_deriv (Prod.ext rfl (smul_zero _).symm)

/-- A disc whose boundary runs `n` times along the core of the torus has first number `n`. -/
theorem fst_discClass (hd : IsDegree e i d) {u : ℂ → X} (hu : ContinuousOn u (closedBall 0 1))
    {n : ℤ}
    (hc : ∀ t : ℝ, ∃ h,
      u (Complex.exp (t * Complex.I)) = i ⟨Braid.ClosedBraid.cyl (3 / 2, 0) (n * t), h⟩) :
    (d (discClass (range i) u)).1 = n := by
  obtain ⟨h, hh⟩ := exists_torusHomotopyEquiv hd.2.2.1
  have := (hd.turn_boundary hh _).symm.trans (turn_disc hh hu hc)
  exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' this

/-- The boundary link of a curve winds as often as the first number of its class says. -/
theorem hasWinding_boundary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
    (hd : IsDegree e i d) {u : S → X} {A} (hA : HasClass (range i) u A)
    {v : ∀ m : thickening Homfly.Annulus.region, TangentSpace (𝓡 3) m}
    {D : Homfly.ClosedLink Homfly.Annulus.region} (hD : IsBoundaryLink i v u D) :
    HasWinding D (d A).1 :=
  hd.winding_boundary hA hD

/-- **Neither a thickened conifold nor a flattened torus:** both identifications are injective. -/
theorem injective_of_isDegree (hd : IsDegree e i d) : Function.Injective e ∧ Function.Injective i :=
  ⟨hd.1.injective, hd.2.2.1.injective⟩

end SkeinCount.DegreeSanity

namespace Supplements.DegreeSanity

open AlgebraicTopology ConifoldTransition SkeinCount SkeinCount.ConifoldSanity
open SkeinCount.DegreeSanity Set
open scoped Manifold ContDiff

/-- **The degree for every framed knot**: on the resolved conifold with zero sections of a given
area the knot has a Lagrangian solid torus, and this has a degree. -/
theorem exists_isDegree_of_framedKnot {t : ℝ} (ht : 0 < t)
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ)
      (σ : SymplecticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) ConifoldProduct)
      (i : thickening Homfly.Annulus.region → ConifoldProduct)
      (d : relativeHomology ℤ (univ : Set ConifoldProduct) (range i) (subset_univ _) 2 →+ ℤ × ℤ),
      IsResolvedConifold η ConifoldProduct.embed σ ∧ zeroSectionArea η = t ∧
        IsKnotLagrangian η (fun t => spherePoint (K.toFun 0 t))
          (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t))
          (ConifoldProduct.embed ∘ i) ∧
        IsDegree ConifoldProduct.embed i d := by
  obtain ⟨η, σ, h, ha⟩ := exists_isResolvedConifold_of_area ht
  obtain ⟨i, d, hi, hd⟩ := exists_isDegree_of_knot h.isAsymptoticToConeForm h K
  exact ⟨η, σ, i, d, h, ha, hi, hd⟩

end Supplements.DegreeSanity

end
