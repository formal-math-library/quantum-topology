/-
Tests and examples for the Hermitian forms of the SO(3) theory.
-/
import Canon.FurtherTheorems.IntegralForm
import Canon.Bordism.Extended.Sanity
import Canon.Lemmas.Checks.PointStateSpace.EmptySurface
import Canon.Lemmas.FurtherTheorems.IntegralForm.Hermitian
import Canon.Lemmas.FurtherTheorems.IntegralForm.SignValues
import Canon.Lemmas.WRT.ClosedValueIntegral
import Canon.WRT.BandedPoints.Sanity
import Canon.WRT.IntegralLattice
import Canon.WRT.SkeinHermitianForm.Sanity

/-!
# Tests for the forms `⟨ , ⟩` and `( , )` and the number `𝒟`

`FurtherTheorems.IntegralForm.IsPairingForm`, the form `⟨ , ⟩`:

* On a surface with colours up to one the form has the values `⟨N₁ ∪ -N₂⟩` of the source, and where
  `θ_p` is an invariant this formula alone determines it.
* Values: the ball has the norm `⟨S³⟩`; two solid tori with or without their cores pair to `⟨S³⟩`
  times the coefficients of the `S`-matrix; closed 3-manifolds pair to `⟨M⟩ ⟨-N⟩`.
* With a point of colour two: two strands and their full twist below this point.
* At `p = 3` and both roots `exp (± π i / 3)` there is a form on every surface with colours up to
  one.
* The zero form and the other multiples of the form are not the form.

`FurtherTheorems.IntegralForm.sphereInv`, the number `𝒟`: it is the inverse of the value of the
3-sphere, its square is `-p / (A² - A⁻²)²`, and at `p = 5` and `A = exp (π i / 5)` it is
`2 sin (π / 5)`.

`FurtherTheorems.IntegralForm.IsHermitianForm`, the form `( , )`:

* The form is Hermitian.
* The ball has the norm one, where `⟨S³⟩` need not be integral.
* On the sphere it is `D` times the form of `WRT.IsBHMVHermitianForm`.
* It is integral on the lattice `S_p` where `θ_p` is an invariant.
-/

namespace FurtherTheorems.IntegralFormSanity

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace IntegralForm Set

noncomputable section

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}
  {B : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P →ₛₗ[starRingEnd ℂ] ℂ}

/-! ### Colours up to one -/

/-- **The formula of the source.** When no colour exceeds one, the form `⟨ , ⟩` pairs two
3-manifolds with tangles to every value of the first glued to the second with the opposite
orientation. -/
theorem pairing_mk_mk (hB : IsPairingForm p A P B) (hP : ∀ i, P.colour i ≤ 1)
    (F G : PointFilling P) {z : ℂ} (hz : F.IsGluedValue p A G.2.1.reverse G.2.2.1 z) :
    B (mk p A F) (mk p A G) = z := by
  have h := hB.2.2 (Finsupp.single G 1) (fun T hT => by
      obtain ⟨i, hi⟩ := BandedPointsSanity.exists_two_le_colour hT
      exact absurd (hP i) (by omega)) F z
    ⟨fun _ => z, fun G' hG' => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hG')]
      exact hz, by simp⟩
  simpa using h

/-- The form `( , )` pairs them to `𝒟` times this value. -/
theorem apply_mk_mk (hB : IsHermitianForm p A P B) (hP : ∀ i, P.colour i ≤ 1)
    (F G : PointFilling P) {z : ℂ} (hz : F.IsGluedValue p A G.2.1.reverse G.2.2.1 z) :
    B (mk p A F) (mk p A G) = (eta p A)⁻¹ * z := by
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  exact congrArg ((eta p A)⁻¹ * ·) (pairing_mk_mk hB₀ hP F G hz)

/-- The form `( , )` is Hermitian, as the number `𝒟` is real. -/
theorem conj_apply (hp : p ≠ 0) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hB : IsHermitianForm p A P B) (x y : PointStateSpace p A P) :
    starRingEnd ℂ (B x y) = B y x :=
  (hB.isSymm hp hA).eq y x

/-- A surface without banded points: a 3-manifold with a framed link. -/
def filling {E : ExtendedSurface} (hE : IsEmpty E.surface.carrier) (M : ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) :
    PointFilling (BandedPoints.empty S) :=
  ⟨⟨E, hE⟩, M, L, BandedPointsSanity.isTangle_empty_of_framedLink M L⟩

/-- A 3-manifold read backwards twice is the same test manifold. -/
theorem isGluedValue_reverse_reverse {F : PointFilling P} {E' : ExtendedSurface}
    {N : ExtendedBordismB S E'} {K : Set N.toBordismB.carrier} {z : ℂ}
    (h : F.IsGluedValue p A N K z) : F.IsGluedValue p A N.reverse.reverse K z := by
  obtain ⟨V, w⟩ := N
  show F.IsGluedValue p A (⟨V.reverse.reverse, - -w⟩ : ExtendedBordismB S E') K z
  rw [neg_neg]
  exact (PointFilling.isGluedValue_congr (BordismB.reverse_reverse V) HEq.rfl).2 h

/-! ### Values -/

/-- The ball glues with its mirror image to the 3-sphere. -/
theorem exists_isGluedValue_ball (p : ℕ) (A : ℂˣ) :
    ∃ F : PointFilling (BandedPoints.empty extendedTwoSphere),
      F.IsGluedValue p A F.2.1.reverse F.2.2.1 (eta p A) := by
  obtain ⟨W, j₁, j₂, -, hG⟩ := exists_isGluing_extendedSphere_ball
  refine ⟨filling (E := ExtendedSurface.empty) inferInstance W.reverse ∅, ?_⟩
  have h0 := TQFTSanity.isExtendedValue_extendedSphere p A 0
  rw [zpow_zero, one_mul] at h0
  exact isGluedValue_reverse_reverse (N := W) ⟨extendedSphere 0, ∅, j₁, j₂, hG, by
    simp only [filling, Skein.FramedLink.coe_empty, image_empty, empty_union]
    exact (image_empty j₂).symm, h0⟩

/-- Value in genus zero. The ball has the norm `⟨S³⟩` for the form `⟨ , ⟩` and the norm one for
`( , )`. -/
theorem exists_ball_norm (p : ℕ) (A : ℂˣ) :
    ∃ F : PointFilling (BandedPoints.empty extendedTwoSphere),
      (∀ B, IsPairingForm p A (BandedPoints.empty extendedTwoSphere) B →
        B (mk p A F) (mk p A F) = eta p A) ∧
      (eta p A ≠ 0 → ∀ B, IsHermitianForm p A (BandedPoints.empty extendedTwoSphere) B →
        B (mk p A F) (mk p A F) = 1) := by
  obtain ⟨F, hF⟩ := exists_isGluedValue_ball p A
  exact ⟨F, fun B hB => pairing_mk_mk hB (fun i => i.elim0) _ _ hF, fun hη B hB => by
    rw [apply_mk_mk hB (fun i => i.elim0) _ _ hF, inv_mul_cancel₀ hη]⟩

/-- Link with the skein-theoretic form. On the sphere the form is `D` times that of
`WRT.IsBHMVHermitianForm`: the ball, which glues with its mirror image to the 3-sphere, has the
norms `1` and `1 / D`. -/
theorem exists_ball_norm_eq_mul_form (hodd : Odd p) (hp : 3 ≤ p) (hA : IsPrimitiveRoot A (2 * p)) :
    ∃ (F : PointFilling (BandedPoints.empty extendedTwoSphere))
      (s : HeegaardSplitting (Manifold.sphereOrientation 2) 0)
      (B' : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ),
      F.IsGluedValue p A F.2.1.reverse F.2.2.1 (eta p A) ∧ IsBHMVHermitianForm s p A B' ∧
        ∀ B, IsHermitianForm p A (BandedPoints.empty extendedTwoSphere) B →
          B (mk p A F) (mk p A F) = ((√p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ : ℝ) : ℂ) *
            B' (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) := by
  obtain ⟨F, hF⟩ := exists_isGluedValue_ball p A
  obtain ⟨s, B', hB', h⟩ := SkeinHermitianFormSanity.exists_form_hemisphere hodd hp hA
  have hη := (eta_ne_zero_and_kappa_ne_zero hodd hp A
    (Or.inl (IsPrimitiveRoot.coe_units_iff.2 hA))).1
  refine ⟨F, s, B', hF, hB', fun B hB => ?_⟩
  have hD : √p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ = ‖eta p A‖⁻¹ := by
    rw [eta, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_div]
  rw [apply_mk_mk hB (fun i => i.elim0) _ _ hF, inv_mul_cancel₀ hη, h, hD, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hη), Complex.ofReal_one]

/-- Values in genus one. Let the 3-sphere be the union of the solid tori `F` and `-G`.  Then `F`
and `G`, alone or with their cores, pair to `⟨S³⟩` times the Kauffman brackets of the empty link, of
the cores, which are unknots, and of the Hopf link: the coefficients of the `S`-matrix. -/
theorem exists_torus_values (p : ℕ) (A : ℂˣ) :
    ∃ (F F' G G' : PointFilling (BandedPoints.empty flatTorusExtended)) (a b : ℤ),
      ∀ B, IsPairingForm p A (BandedPoints.empty flatTorusExtended) B →
        B (mk p A F) (mk p A G) = eta p A ∧
        B (mk p A F') (mk p A G) = eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
        B (mk p A F) (mk p A G') = eta p A * (((twistFactor A 1 ^ b : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
        B (mk p A F') (mk p A G') = eta p A * (((twistFactor A 1 ^ a : ℂˣ) : ℂ) *
          (-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) * (((twistFactor A 1 ^ b : ℂˣ) : ℂ) *
            (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) := by
  obtain ⟨H, N, j₁, j₂, L, K, Λ₁, Λ₂, Λ₃, a, b, hG, -, h₁, h₂, h₃, hp₁, hp₂, hp₃⟩ :=
    exists_torusCores p A
  obtain ⟨X₁, hX₁, hv₁⟩ := BandedPointsSanity.isExtendedValue_sphere_of_isPairValue hp₁
  obtain ⟨X₂, hX₂, hv₂⟩ := BandedPointsSanity.isExtendedValue_sphere_of_isPairValue hp₂
  obtain ⟨X₃, hX₃, hv₃⟩ := BandedPointsSanity.isExtendedValue_sphere_of_isPairValue hp₃
  have h0 := TQFTSanity.isExtendedValue_extendedSphere p A 0
  rw [zpow_zero, one_mul] at h0
  let fill (M : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) :
    PointFilling (BandedPoints.empty flatTorusExtended) :=
      filling (E := ExtendedSurface.empty) inferInstance H M
  let opp (M : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) :
    PointFilling (BandedPoints.empty flatTorusExtended) :=
      filling (E := ExtendedSurface.empty) inferInstance N.reverse M
  have key (M : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier)
      (M' : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
      (X : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier) (z : ℂ)
      (hX : (X : Set (BordismB.sphere 2).carrier) = j₁ '' M ∪ j₂ '' M')
      (hz : IsExtendedValue p A (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) X (eta p A * z))
      (B : _) (hB : IsPairingForm p A (BandedPoints.empty flatTorusExtended) B) :
      B (mk p A (fill M)) (mk p A (opp M')) = eta p A * z :=
    pairing_mk_mk hB (fun i => i.elim0) _ _
      (isGluedValue_reverse_reverse (N := N) ⟨⟨BordismB.sphere 2, 0⟩, X, j₁, j₂, hG, hX, hz⟩)
  refine ⟨fill ∅, fill L, opp ∅, opp K, a, b, fun B hB => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (key _ _ ∅ 1 (by simp [Skein.FramedLink.coe_empty]) ((mul_one (eta p A)).symm ▸ h0)
      B hB).trans (mul_one _)
  · exact key _ _ X₁ _ (by simp [Skein.FramedLink.coe_empty, hX₁, h₁]) hv₁ B hB
  · exact key _ _ X₂ _ (by simp [Skein.FramedLink.coe_empty, hX₂, h₂]) hv₂ B hB
  · exact key _ _ X₃ _ (hX₃.trans h₃) hv₃ B hB

/-- Value of the weights. On the empty surface the empty 3-manifolds of weights `n` and `m` pair to
`κ ^ (n - m)`. -/
theorem pairing_emptyFilling (p : ℕ) (A : ℂˣ)
    (B : PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₛₗ[starRingEnd ℂ] ℂ)
    (hB : IsPairingForm p A (BandedPoints.empty ExtendedSurface.empty) B) (n m : ℤ) :
    B (mk p A (PointFilling.emptyFilling n)) (mk p A (PointFilling.emptyFilling m)) =
      kappa p A ^ (n - m) :=
  pairing_mk_mk hB (fun i => i.elim0) _ _ (isGluedValue_emptyFilling p A n m)

/-- For the form `( , )` they pair to `𝒟 κ ^ (n - m)`. -/
theorem apply_emptyFilling (p : ℕ) (A : ℂˣ)
    (B : PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₛₗ[starRingEnd ℂ] ℂ)
    (hB : IsHermitianForm p A (BandedPoints.empty ExtendedSurface.empty) B) (n m : ℤ) :
    B (mk p A (PointFilling.emptyFilling n)) (mk p A (PointFilling.emptyFilling m)) =
      (eta p A)⁻¹ * kappa p A ^ (n - m) :=
  apply_mk_mk hB (fun i => i.elim0) _ _ (isGluedValue_emptyFilling p A n m)

/-- Value on closed 3-manifolds. Two closed 3-manifolds with framed links, of invariants `x` and
`y`, have the empty surface as boundary and pair to `x ȳ`. -/
theorem pairing_closed (hodd : Odd p) (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {B : PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsPairingForm p A (BandedPoints.empty ExtendedSurface.empty) B)
    {E E' : ExtendedSurface} (hE : IsEmpty E.surface.carrier) (hE' : IsEmpty E'.surface.carrier)
    {M : ExtendedBordismB E ExtendedSurface.empty} {N : ExtendedBordismB E' ExtendedSurface.empty}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier} {x y : ℂ}
    (hx : IsExtendedValue p A M L x) (hy : IsExtendedValue p A N K y) :
    B (mk p A (filling hE M L)) (mk p A (filling hE' N K)) = x * starRingEnd ℂ y :=
  pairing_mk_mk hB (fun i => i.elim0) _ _ ((Checks.PointVectors.isGluedValue_iff
    (eta_ne_zero_and_kappa_ne_zero hodd hp A (Or.inl hA)).2 (filling hE M L) (L := L) rfl
    (N := N.reverse) (K := K) _).2 ⟨x, _, hx, isExtendedValue_reverse hodd hp hA hy, rfl⟩)

/-! ### Non-examples -/

/-- Non-example. The zero form is not the form of the sphere. -/
theorem not_isPairingForm_zero (p : ℕ) (A : ℂˣ) (hη : eta p A ≠ 0) :
    ¬ IsPairingForm p A (BandedPoints.empty extendedTwoSphere) 0 := fun h => by
  obtain ⟨F, hF, -⟩ := exists_ball_norm p A
  exact hη (hF 0 h).symm

/-- Non-example. No other multiple of the form of the sphere is its form.  So the form `( , )` is
not the form `⟨ , ⟩` unless `𝒟 = 1`. -/
theorem eq_one_of_isPairingForm_smul (p : ℕ) (A : ℂˣ) (hη : eta p A ≠ 0) {B : _}
    (hB : IsPairingForm p A (BandedPoints.empty extendedTwoSphere) B) {c : ℂ}
    (hc : IsPairingForm p A (BandedPoints.empty extendedTwoSphere) (c • B)) : c = 1 := by
  obtain ⟨F, hF, -⟩ := exists_ball_norm p A
  have h := hF _ hc
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hF B hB, smul_eq_mul] at h
  exact mul_right_cancel₀ hη (h.trans (one_mul _).symm)

/-! ### A point of colour two -/

/-- Where `θ_p` has one value, the difference of two 3-manifolds that pair alike with every turnback
pairs with `F` to the difference of the two values. -/
theorem pairing_sub (hu : HasUniqueValues p A) (hB : IsPairingForm p A P B)
    {F G G' : PointFilling P} {z z' : ℂ} (hz : F.IsGluedValue p A G.2.1.reverse G.2.2.1 z)
    (hz' : F.IsGluedValue p A G'.2.1.reverse G'.2.2.1 z')
    (hT : ∀ T : PointFilling P, T.HasTurnback → ∀ w,
      T.IsGluedValue p A G.2.1.reverse G.2.2.1 w ↔ T.IsGluedValue p A G'.2.1.reverse G'.2.2.1 w) :
    B (mk p A F) (mk p A G - mk p A G') = z - z' := by
  classical
  have hE := G.1.2
  have hE' := G'.1.2
  by_cases hG : G = G'
  · subst hG
    rw [hu.isGluedValue_unique F hz hz', sub_self, sub_self, map_zero]
  have hsum (v : PointFilling P → ℂ) : (Finsupp.single G (1 : ℂ) - Finsupp.single G' 1).sum
      (fun H c => starRingEnd ℂ c * v H) = v G - v G' := by
    rw [Finsupp.sum_sub_index (fun H c d => by rw [map_sub, sub_mul]),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), map_one, one_mul,
      one_mul]
  have h := hB.2.2 (Finsupp.single G 1 - Finsupp.single G' 1) (fun T hT' w ⟨v, hv, hw⟩ => ?_) F
    (z - z') ⟨fun H => if H = G then z else z', fun H hH => ?_, ?_⟩
  · rwa [Finsupp.sum_sub_index (fun H c d => sub_smul c d _), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), one_smul, one_smul] at h
  · have h1 := hv G (by simp [Finsupp.single_eq_of_ne hG])
    have h2 := hv G' (by simp [Finsupp.single_eq_of_ne' hG])
    rw [hw, hsum, hu.isGluedValue_unique T ((hT T hT' _).1 h1) h2, sub_self]
  · by_cases hH' : H = G
    · subst hH'
      simpa using hz
    · obtain rfl : H = G' := by
        by_contra h'
        simp [Finsupp.single_eq_of_ne hH', Finsupp.single_eq_of_ne h'] at hH
      simpa [hH'] using hz'
  · rw [hsum, if_pos rfl, if_neg (Ne.symm hG)]

open FurtherTheory BallTangle BallPoints StrandBand CGP.UnitBall in
/-- Value with a point of colour two. On the sphere with points of colours two, one and one let `F`
be the ball with strands from the first point to the others, and `G` the same with a full twist
below the point of colour two.  Turnbacks do not see the twist, and the difference of `G` and `F`
pairs with `F` to `⟨S³⟩` times that of a Hopf link and an unlink, which is not zero. -/
theorem exists_pairing_colour_two (hodd : Odd p) (h5 : 5 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hu : HasUniqueValues p A) :
    ∃ (P : BandedPoints extendedTwoSphere) (F G : PointFilling P) (a b : ℤ),
      (∃ i, P.colour i = 2) ∧ ∀ B, IsPairingForm p A P B →
        B (mk p A F) (mk p A G - mk p A F) = eta p A * (((twistFactor A 1 ^ b : ℂˣ) : ℂ) *
          ((-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) -
            ((twistFactor A 1 ^ a : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2) ∧
        B (mk p A F) (mk p A G - mk p A F) ≠ 0 := by
  have hη := (eta_ne_zero_and_kappa_ne_zero hodd (by omega) A (Or.inl hA)).1
  obtain ⟨f, hf⟩ := exists_isAbsProfile
  obtain ⟨φ, c1, c2, c3, c4⟩ := exists_halfInterval
  have hφ : IsHalfInterval φ := ⟨c1, c2, c3, c4⟩
  obtain ⟨M, ψ, j₁, j₂, hψ, hd, hR, h0, hglue, hj₁, hj₂, -⟩ := exists_model_halves
  obtain ⟨a, Λ, hΛ, hpv⟩ := exists_value_untwisted p A hf
  obtain ⟨b, Λ', hΛ', hpv'⟩ := exists_value_twisted p A hf
  obtain ⟨L, hL, hv⟩ := BandedPointsSanity.isExtendedValue_sphere_of_isPairValue hpv
  obtain ⟨L', hL', hv'⟩ := BandedPointsSanity.isExtendedValue_sphere_of_isPairValue hpv'
  rw [hΛ] at hL
  rw [hΛ'] at hL'
  let F : PointFilling (points hφ) := BallTangle.filling M hf hφ
  let G : PointFilling (points hφ) := ⟨⟨ExtendedSurface.empty, inferInstance⟩, ⟨M.W, 0⟩,
    strands M f twisting, isTangle_strands M hf isTurn_twisting hφ⟩
  have hco (H : PointFilling (points hφ)) (K : Set M.W.reverse.carrier) (z : ℂ) :
      H.IsGluedValue p A (⟨M.W.reverse, -0⟩ :
        ExtendedBordismB SpherePoints.sphereSurface ExtendedSurface.empty) K z ↔
      H.IsGluedValue p A (coBall M) K z := by
    rw [neg_zero]
  have hsub : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      SpherePoints.sphereSurface.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have hG : F.2.1.IsGluing (coBall M) (⟨BordismB.sphere 2, 0⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) j₁ j₂ := by
    obtain ⟨β, hβ, -⟩ := SpherePoints.sphereSurface.isLagrangian
    refine ⟨hglue, β, hβ, ?_⟩
    rw [LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β
      (fun a _ b _ => by rw [Subsingleton.elim a 0]; simp)
      (fun x _ _ _ _ => by rw [Subsingleton.elim x 0]; exact zero_mem _)]
    rfl
  have hval {η : ℝ → ℝ} (hη' : IsTurn η) (hout : ∀ u ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      Real.cos (η u) = 1 ∧ Real.sin (η u) = 0)
      {L : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier} {v : ℂ}
      (hL : (L : Set (BordismB.sphere 2).carrier) = s3Diffeo '' Skein.bandSet (band f η hf))
      (hv : IsExtendedValue p A (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L v) :
      F.IsGluedValue p A (coBall M) (strands M f η) v := by
    refine ⟨(⟨BordismB.sphere 2, 0⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty), L, j₁, j₂, hG, ?_, hv⟩
    subst hj₁ hj₂
    exact hL.trans (image_union_eq M hf hη' hout hψ hd hR h0).symm
  refine ⟨points hφ, F, G, a, b, ⟨(0 : Fin 3), rfl⟩, fun B hB => ?_⟩
  have h := pairing_sub hu hB (F := F) (G := G) (G' := F)
    ((hco _ _ _).2 (hval isTurn_twisting (fun u hu => twisting_trivial_outer hu) hL' hv'))
    ((hco _ _ _).2 (hval isTurn_zero (fun u _ => by simp) hL hv))
    (fun T hT w => (hco _ _ _).trans
      ((isGluedValue_iff_of_hasTurnback M p A hf hφ hT w).symm.trans (hco _ _ _).symm))
  rw [← mul_sub] at h
  exact ⟨h, h ▸ mul_ne_zero hη (sub_ne_zero.2 (hopf_ne_unlink hodd h5 A hA a b).symm)⟩

/-! ### Existence and uniqueness -/

/-- Example. Where `θ_p` has one value and no colour exceeds one there is such a form. -/
theorem exists_isPairingForm (hodd : Odd p) (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hu : HasUniqueValues p A) (hP : ∀ i, P.colour i ≤ 1) : ∃ B, IsPairingForm p A P B := by
  obtain ⟨B, hB, hn, hv⟩ := exists_gluedPairing (P := P) hodd hp hA hu fun T hT => by
    obtain ⟨i, hi⟩ := BandedPointsSanity.exists_two_le_colour hT
    exact absurd (hP i) (by omega)
  refine ⟨B, hB, hn, fun a _ F z ⟨v, hv', hz⟩ => ?_⟩
  rw [hz, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun G hG => ?_
  rw [map_smulₛₗ, hv F G _ (hv' G hG), smul_eq_mul]

/-- Example. At `p = 3` and `A = exp (π i / 3)`, where all invariants are `1`, every surface with
colours up to one has a form, and it pairs all 3-manifolds to `1`. -/
theorem exists_isPairingForm_three (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) (S : ExtendedSurface)
    (P : BandedPoints S) (hP : ∀ i, P.colour i ≤ 1) :
    ∃ B, IsPairingForm 3 A P B ∧ ∀ F G : PointFilling P,
      (∃ z, F.IsGluedValue 3 A G.2.1.reverse G.2.2.1 z) → B (mk 3 A F) (mk 3 A G) = 1 := by
  obtain ⟨B, hB⟩ := exists_isPairingForm (by decide) le_rfl (isPrimitiveRoot_three hA)
    (hasUniqueValues_three hA) hP
  refine ⟨B, hB, fun F G ⟨z, hz⟩ => ?_⟩
  rw [pairing_mk_mk hB hP F G hz]
  obtain ⟨X, LX, j₁, j₂, -, -, h⟩ := hz
  exact eq_one_of_isExtendedValue_three hA h

/-- Example. At `p = 3` and `A = exp (-π i / 3)`, where the 3-sphere has the invariant `-1` and the
weight changes the sign, every surface with colours up to one has a form. -/
theorem exists_isPairingForm_signRoot (S : ExtendedSurface) (P : BandedPoints S)
    (hP : ∀ i, P.colour i ≤ 1) : ∃ B, IsPairingForm 3 signRoot P B :=
  exists_isPairingForm (by decide) le_rfl isPrimitiveRoot_signRoot hasUniqueValues_signRoot hP

/-- Every closed extended 3-manifold with a framed link has a value. -/
def HasValues (p : ℕ) (A : ℂˣ) : Prop :=
  ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
    (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
    ∃ v, IsExtendedValue p A X L v

/-- Where all values exist, `F` has one glued to `-G`. -/
theorem HasValues.exists_isGluedValue (hex : HasValues p A) (F G : PointFilling P) :
    ∃ z, F.IsGluedValue p A G.2.1.reverse G.2.2.1 z := by
  have := F.1.2
  have := G.1.2
  obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_isGluing F.2.1 G.2.1.reverse
  obtain ⟨LX, hLX⟩ := BandedPoints.IsTangle.exists_framedLink_union hX.1 F.2.2.2 G.2.2.2
  obtain ⟨w, hw⟩ := hex _ _ X LX
  exact ⟨w, X, LX, j₁, j₂, hX, hLX, hw⟩

/-- **The definition of the source.** Where `θ_p` is an invariant and no colour exceeds one, the
form `⟨ , ⟩` is the one with `⟨[N₁], [N₂]⟩ = ⟨N₁ ∪ -N₂⟩`: this formula determines it, and it is then
Hermitian and nonsingular. -/
theorem isPairingForm_iff (hodd : Odd p) (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hu : HasUniqueValues p A) (hex : HasValues p A) (hP : ∀ i, P.colour i ≤ 1) :
    IsPairingForm p A P B ↔ ∀ (F G : PointFilling P) (z : ℂ),
      F.IsGluedValue p A G.2.1.reverse G.2.2.1 z → B (mk p A F) (mk p A G) = z := by
  refine ⟨fun hB F G z hz => pairing_mk_mk hB hP F G hz, fun h => ?_⟩
  obtain ⟨B', hB'⟩ := exists_isPairingForm hodd hp hA hu hP
  suffices h' : B = B' from h' ▸ hB'
  refine hom_ext fun F => LinearMap.ext fun y => ?_
  refine Submodule.span_induction (p := fun y _ => B (mk p A F) y = B' (mk p A F) y) ?_ (by simp)
    (fun x x' _ _ h h' => by simp [h, h']) (fun c x _ h => by simp [h])
    (span_range_mk (p := p) (A := A) (P := P) ▸ Submodule.mem_top : y ∈ _)
  rintro _ ⟨G, rfl⟩
  obtain ⟨z, hz⟩ := hex.exists_isGluedValue F G
  rw [h F G z hz, pairing_mk_mk hB' hP F G hz]

/-! ### The number `𝒟` -/

/-- **The number `𝒟` is the inverse of the value of the 3-sphere.** -/
theorem isExtendedValue_sphereInv (p : ℕ) (A : ℂˣ) :
    IsExtendedValue p A (extendedSphere 0) ∅ (sphereInv p A)⁻¹ := by
  have h := TQFTSanity.isExtendedValue_extendedSphere p A 0
  rwa [zpow_zero, one_mul, ← inv_inv (eta p A)] at h

/-- Value. The square of `𝒟` is `-p / (A² - A⁻²)²`. -/
theorem sphereInv_sq (p : ℕ) (A : ℂˣ) :
    sphereInv p A ^ 2 = -p / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 := by
  rw [sphereInv, eta, inv_div, div_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast, neg_one_mul]

/-- Value. At `p = 5` and `A = exp (π i / 5)` the number `𝒟` is `2 sin (π / 5)`. -/
theorem sphereInv_five (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 5)) :
    sphereInv 5 A = (2 * Real.sin (Real.pi / 5) : ℝ) := by
  have h1 : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 =
      Complex.I * (2 * Real.sin (2 * (Real.pi / 5)) : ℝ) := by
    rw [Units.val_inv_eq_inv_val, hA, ← Complex.exp_neg, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]
    push_cast
    rw [show (2 : ℂ) * (Real.pi * Complex.I / 5) = 2 * (Real.pi / 5) * Complex.I by ring,
      show (2 : ℂ) * -(Real.pi * Complex.I / 5) = -(2 * (Real.pi / 5)) * Complex.I by ring]
    linear_combination (Complex.exp (2 * (Real.pi / 5) * Complex.I) -
      Complex.exp (-(2 * (Real.pi / 5)) * Complex.I)) * Complex.I_sq
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sin (Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (Real.pi / 5) := by
    rw [Real.cos_pi_div_five]
    positivity
  have h2 : √5 = 2 * Real.sin (Real.pi / 5) * (2 * Real.sin (2 * (Real.pi / 5))) := by
    rw [Real.sin_two_mul]
    have := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [Real.cos_pi_div_five] at this ⊢
    linear_combination (-(2 + 2 * √5)) * this + (√5 + 3) / 8 * h5
  have h3 : Real.sin (2 * (Real.pi / 5)) ≠ 0 := by
    rw [Real.sin_two_mul]
    positivity
  rw [sphereInv, eta, inv_div, h1, mul_div_mul_left _ _ Complex.I_ne_zero, ← Complex.ofReal_div,
    Nat.cast_ofNat, h2, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero h3)]

/-- Values. At `p = 3` the number `𝒟` is `1` for the root `exp (π i / 3)` and `-1` for the other. -/
theorem sphereInv_three (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    sphereInv 3 A = 1 ∧ sphereInv 3 signRoot = -1 := by
  rw [sphereInv, sphereInv, eta_three_of_coe_eq A (by exact_mod_cast hA), eta_three]
  norm_num

/-! ### Integrality -/

/-- Property. **The form `( , )` is integral**: on the lattice `S_p` of a connected surface with
colours up to one its values lie in `O_p`. -/
theorem apply_mem_integralRing [Fact p.Prime] (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hη : eta p A ≠ 0) (hex : HasValues p A) [ConnectedSpace S.surface.carrier]
    (hP : ∀ i, P.colour i ≤ 1) (hB : IsHermitianForm p A P B) {x y : PointStateSpace p A P}
    (hx : x ∈ connectedLattice p A P) (hy : y ∈ connectedLattice p A P) :
    B x y ∈ integralRing p A := by
  refine Submodule.span_induction (p := fun x _ => B x y ∈ integralRing p A) ?_ (by simp)
    (fun x x' _ _ h h' => by
      rw [map_add, LinearMap.add_apply]
      exact add_mem h h')
    (fun c x _ h => by
      show B ((c : ℂ) • x) y ∈ _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_mem c.2 h) hx
  rintro _ ⟨F, hF, rfl⟩
  refine Submodule.span_induction (p := fun y _ => B (mk p A F) y ∈ integralRing p A) ?_ (by simp)
    (fun x x' _ _ h h' => by
      rw [map_add]
      exact add_mem h h')
    (fun c x _ h => by
      show B (mk p A F) ((c : ℂ) • x) ∈ _
      rw [map_smulₛₗ, smul_eq_mul]
      exact mul_mem (conj_mem_integralRing (by omega) hA c.2) h) hy
  rintro _ ⟨G, hG, rfl⟩
  obtain ⟨z, hz⟩ := hex.exists_isGluedValue F G
  rw [apply_mk_mk hB hP F G hz]
  obtain ⟨X, LX, j₁, j₂, hg, -, h⟩ := hz
  have hX : ConnectedSpace X.toBordismB.carrier := by
    obtain ⟨s⟩ : Nonempty S.surface.carrier := inferInstance
    have : ConnectedSpace G.2.1.reverse.toBordismB.carrier := hG
    refine connectedSpace_iff_univ.2 ?_
    rw [← hg.1.range_union]
    exact (isConnected_range hg.1.continuous_left).union
      ⟨_, mem_range_self _, _, (hg.1.seam s).symm⟩ (isConnected_range hg.1.continuous_right)
  obtain ⟨x, hx, rfl⟩ := KirbyColour.exists_eq_eta_mul_of_isExtendedValue hA (by omega)
    (coe_mem_integralRing (by omega) hA) I_mem_integralRing hX h
  rwa [inv_mul_cancel_left₀ hη]

end

end FurtherTheorems.IntegralFormSanity
