import Canon.GukovManolescu.KnotSurgery
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgerySplit
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.LensSpace.OrientedModel
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Bridge
import Canon.Lemmas.Manifold3.TorusKnotSurgery.OrientedLens
import Canon.Lemmas.Manifold3.TorusKnotSurgery.ZeroFramedSphere
import Canon.Lemmas.Manifold3.TrivialSurgery
import Canon.Lemmas.Manifold3.UnknotTwistCoefficient
import Canon.Lemmas.Manifold3.UnknotTwistSurgery
import Canon.Lemmas.Surgery.UnknotTwistedTube
import Canon.Manifold3.LensSpace

/-!
# Tests of rational surgery on knots

The surgery `1 / 0` gives the 3-sphere back by the identity and the surgery `-1` on the unknot by
the twist, which is a surgery of slope `-1` alone, not `+1`. No map exhibits a manifold as a surgery
with both orientations, and no constant map exhibits anything as a surgery. The integers `p` and `r`
are coprime, and `(p, r)`, `(- p, - r)` give one surgery. The curve with `p` meridians and `r`
Seifert longitudes bounds a disc in the new solid torus, and the first homology is cyclic of order
`|p|`, so that the 3-sphere is no surgery `0` or `2` on a knot. The surgery `p / r` on the unknot is
the lens space `L(|p|, r)`, and the oriented surgeries `- p / q`, `p > 0`, on it are exactly the
oriented lens spaces `L(p, q)`.
-/

namespace GukovManolescu.KnotSurgeryTests

open scoped Manifold ContDiff
open Metric

/-- The surgery `1 / 0` is trivial. -/
theorem isKnotSurgery_one_zero (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Knot.Tube K)
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3)) :
    IsKnotSurgery K 1 0 (Manifold.sphereOrientation 3) id := by
  refine ⟨U, ?_⟩
  simpa [Pi.one_def, Pi.zero_def] using
    Manifold3.isSurgeryMap_id_one_zero (Manifold.sphereOrientation 3) U hU

/-- The surgery `-1` on the unknot gives the 3-sphere, by the twist. -/
theorem isKnotSurgery_unknot_neg_one :
    IsKnotSurgery Knot.SphereTube.greatCircle (-1) 1 (Manifold.sphereOrientation 3)
      Manifold3.UnknotSurgery.unknotTwist := by
  refine ⟨Knot.SphereTube.tube (-1), ?_⟩
  rw [Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  simpa [Pi.one_def, Pi.zero_def] using Manifold3.UnknotSurgery.isSurgeryMap_unknotTwist

/-- The sign of the slope: the twist exhibits the 3-sphere as a surgery `p / r` on the unknot
only if `p / r = -1`.  The surgery `+1` is given by the opposite twist. -/
theorem add_eq_zero_of_isKnotSurgery_unknotTwist {p r : ℤ}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsKnotSurgery Knot.SphereTube.greatCircle p r o Manifold3.UnknotSurgery.unknotTwist) :
    p + r = 0 := by
  obtain ⟨U, hU⟩ := h
  have := hU.coefficient_unknotTwist
  linarith

/-- The twist is not the surgery `+1`, with either choice of the two signs. -/
theorem not_isKnotSurgery_unknot_one
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsKnotSurgery Knot.SphereTube.greatCircle 1 1 o Manifold3.UnknotSurgery.unknotTwist ∧
      ¬ IsKnotSurgery Knot.SphereTube.greatCircle (-1) (-1) o
        Manifold3.UnknotSurgery.unknotTwist :=
  ⟨fun h => by simpa using add_eq_zero_of_isKnotSurgery_unknotTwist h,
    fun h => by simpa using add_eq_zero_of_isKnotSurgery_unknotTwist h⟩

/-- The coefficient is the fraction: the pairs `(p, r)` and `(- p, - r)` give one surgery. -/
theorem isKnotSurgery_neg_neg {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {p r : ℤ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → M} (h : IsKnotSurgery K p r o ψ) :
    IsKnotSurgery K (-p) (-r) o ψ := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U, ?_⟩
  convert hU.neg_coefficient 0 using 1 <;> funext i <;> rw [Subsingleton.elim i 0] <;> simp
  ring

/-- Only coprime `p`, `r` occur. -/
theorem isCoprime_of_isKnotSurgery {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p r : ℤ}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsKnotSurgery K p r o ψ) :
    IsCoprime p r := by
  obtain ⟨U, -, -, g, a, b, -, -, -, -, -, -, hdet, -⟩ := h
  refine ⟨b 0, -(a 0) - b 0 * (U.corePair 0).sphereLinkingNumber 0 1, ?_⟩
  have := hdet 0
  linear_combination this

theorem not_isKnotSurgery_two_two (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : ¬ IsKnotSurgery K 2 2 o ψ := fun h => by
  have := Int.isCoprime_iff_gcd_eq_one.1 (isCoprime_of_isKnotSurgery h)
  norm_num at this

/-- Whatever manifold `M` the surgery `p / r` gives, its first homology is cyclic of order `|p|`
(infinite for `p = 0`), as for the lens space `L(p, r)` of the unknot. -/
theorem nonempty_abelianization_mulEquiv_zmod_of_isKnotSurgery
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p r : ℤ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → M}
    (h : IsKnotSurgery K p r o ψ) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃* Multiplicative (ZMod p.natAbs)) := by
  obtain ⟨U, hU⟩ := h
  have e := hU.isOrientedDehnSurgery.nonempty_abelianization_mulEquiv_zmod_sphereLinkingNumber x
  rwa [sub_add_cancel] at e

/-- The surgeries that give the 3-sphere have coefficients `± 1 / r`: the first homology has
order `|p|`. -/
theorem natAbs_eq_one_of_isKnotSurgery {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p r : ℤ}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsKnotSurgery K p r o ψ) :
    p.natAbs = 1 := by
  obtain ⟨U, hU⟩ := h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := inferInstance
  obtain ⟨E⟩ :=
    hU.isOrientedDehnSurgery.nonempty_abelianization_mulEquiv_zmod_sphereLinkingNumber x
  have : Subsingleton (Abelianization (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x)) :=
    (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x))).subsingleton
  have h1 := (E.toEquiv.trans Multiplicative.toAdd).symm.subsingleton
  rw [ZMod.subsingleton_iff, sub_add_cancel] at h1
  exact h1

/-- No surgery with coefficient `0` gives the 3-sphere. -/
theorem not_isKnotSurgery_zero (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : ¬ IsKnotSurgery K 0 1 o ψ := fun h => by
  simpa using natAbs_eq_one_of_isKnotSurgery h

/-- The gluing: on some tube with linking number `k` of the parallel, the image of the curve with
`p - r k` meridians and `r` parallels bounds a smooth disc in the surgered manifold. -/
theorem exists_disc_of_isKnotSurgery
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p r : ℤ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → M}
    (h : IsKnotSurgery K p r o ψ) :
    ∃ (U : Knot.Tube K) (D : ℂ → M),
      U.PreservesOrientation (Manifold.sphereOrientation 3) ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ D ∧
        ∀ θ : ℝ, D (Complex.exp ((θ : ℂ) * Complex.I)) = ψ (U 0 ((r : ℝ) * θ,
          Complex.exp (((((p - r * (U.corePair 0).sphereLinkingNumber 0 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) *
            Complex.I))) := by
  obtain ⟨U, -, hU, g, a, b, -, -, -, hg, -, -, -, hglue, -⟩ := h
  refine ⟨U, fun w => g 0 (0, w), hU,
    (hg 0).comp (contDiff_const.prodMk contDiff_id).contMDiff, fun θ => ?_⟩
  have := hglue 0 ⟨_, U.mem_complement 0 ((r : ℝ) * θ) (Complex.exp_ne_zero
    (((((p - r * (U.corePair 0).sphereLinkingNumber 0 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I))⟩
    0 0 θ (by simp)
  simpa using this.symm

/-- The surgery `p / r`, `p ≠ 0`, on the unknot is the lens space `L(|p|, r)`. -/
theorem nonempty_homeomorph_lensSpace_of_isKnotSurgery_greatCircle {p r : ℤ} (hp : p ≠ 0)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → M}
    (h : IsKnotSurgery Knot.SphereTube.greatCircle p r o ψ) :
    Nonempty (Manifold3.LensSpace p.natAbs r ≃ₜ M) := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, (U.corePair 0).sphereLinkingNumber 0 1 = k := ⟨_, rfl⟩
  have hd := U.isDehnSurgery_of_sphereLinkingNumber_eq (Knot.SphereTube.tube k) hU.2.1
    (fun i => Knot.SphereTube.preserves_sphereOrientation k i)
    (fun i => by
      rw [Fin.fin_one_eq_zero i, hk, Knot.SphereTube.sphereLinkingNumber_corePair_tube])
    (Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery
      hU.isOrientedDehnSurgery)
  rw [hk, Surgery.Unknot.isDehnSurgery_tube_iff] at hd
  simp only [show p - r * k + k * r = p by ring] at hd
  have hpr : IsCoprime p r := hd.isCoprime 0
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg p
  · have h1 := (Surgery.Unknot.isDehnSurgery_tube_iff_isDehnFilling 0 _ r).1 hd
    rw [zero_mul, add_zero] at h1
    exact (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff n
      (Nat.pos_of_ne_zero (by simpa using hp)) r hpr).1 h1
  · have h1 := (Surgery.Unknot.isDehnSurgery_tube_iff_isDehnFilling 0 (n : ℤ) (-r)).1
      (hd.of_neg fun _ => Or.inr ⟨(neg_neg _).symm, rfl⟩)
    rw [zero_mul, add_zero] at h1
    obtain ⟨f⟩ := (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff n
      (Nat.pos_of_ne_zero (by simpa using hp)) (-r)
      (by simpa using hpr.neg_neg)).1 h1
    obtain ⟨g, -⟩ := Manifold3.ComplexSphere.exists_homeomorph_of_modEq_neg
      (f := Manifold3.LensSpace.mk n r) (g := Manifold3.LensSpace.mk n (-r))
      isQuotientMap_quotient_mk' isQuotientMap_quotient_mk' (Circle.exp_two_pi_div_pow_self _)
      (fun _ _ => Quotient.eq) (fun _ _ => Quotient.eq) (m := r) (m' := -r) (Int.ModEq.refl _)
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact ⟨g.trans f⟩

/-- The map is part of the surgery: it is injective off the knot, so it is not constant. -/
theorem not_isKnotSurgery_const {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {p r : ℤ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (x : M) :
    ¬ IsKnotSurgery K p r o (fun _ => x) := by
  rintro ⟨U, -, -, g, a, b, he, -⟩
  have h1 := he.injective (a₁ := ⟨_, U.mem_complement 0 0 (w := 1) one_ne_zero⟩)
    (a₂ := ⟨_, U.mem_complement 0 0 (w := 2) (by norm_num)⟩) rfl
  exact absurd (U.injective (congrArg Subtype.val h1)).2.1 (by norm_num)

/-- The map determines the orientation of the result: it exhibits the manifold with the other
orientation as no surgery on `K`. -/
theorem not_isKnotSurgery_neg {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {p r p' r' : ℤ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → M} (h : IsKnotSurgery K p r o ψ) :
    ¬ IsKnotSurgery K p' r' (-o) ψ := by
  rintro ⟨U', hU'⟩
  obtain ⟨U, hU⟩ := h
  have hx := U.mem_complement 0 0 (w := 1) one_ne_zero
  exact (hU.contMDiffAt_preservesAt hx).2.not_neg (hU'.contMDiffAt_preservesAt hx).2

/-- The surgery `- p / q`, `p > 0`, on the unknot is the lens space `L(p, q)`, oriented as the quotient
of the boundary of the unit ball of `ℂ²`. -/
theorem exists_isKnotSurgery_greatCircle_iff {p : ℕ} (hp : 0 < p) {q : ℤ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} :
    (∃ ψ, IsKnotSurgery Knot.SphereTube.greatCircle (-p) q o ψ) ↔
      Manifold3.IsOrientedLensSpace p q o := by
  have h0 : (Knot.SphereTube.tube 0).IsZeroFramed :=
    (Knot.Tube.isZeroFramed_iff_corePair _).2 fun i => by
      rw [Fin.fin_one_eq_zero i, Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  have key : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] {o' : Manifold.Orientation (𝓡 3) N},
      Manifold3.IsOrientedLensSpace p q o' → Manifold3.IsOrientedDehnSurgery
        (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) (fun _ => -(p : ℤ)) (fun _ => q) o' :=
    fun h => (FarFloer.LensSpace.isOrientedDehnSurgery_tube_zero h).neg_coefficients
      (Fin.forall_fin_one.2 (by simp))
  constructor
  · rintro ⟨ψ, U, hU⟩
    have h := hU.twist fun _ => -(U.corePair 0).sphereLinkingNumber 0 1
    rw [show (fun _ : Fin 1 => -(p : ℤ) - q * (U.corePair 0).sphereLinkingNumber 0 1 -
      -(U.corePair 0).sphereLinkingNumber 0 1 * q) = fun _ => -(p : ℤ) by funext; ring] at h
    have h1 := h.isOrientedDehnSurgery.of_isZeroFramed_sphere
      ((Knot.Tube.isZeroFramed_iff_corePair _).2 fun i => by
        rw [Fin.fin_one_eq_zero i,
          Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hU.2.1,
          add_neg_cancel]) h0 fun i => Knot.SphereTube.preserves_sphereOrientation 0 i
    have hpq : IsCoprime (p : ℤ) q := by
      obtain ⟨-, -, g, a, b, -, -, -, -, -, -, hdet, -⟩ := h
      exact ⟨-b 0, -a 0, by linear_combination hdet 0⟩
    obtain ⟨N, _, _, _, o', hN⟩ := Manifold3.exists_isOrientedLensSpace hp hpq
    obtain ⟨φ, hφ⟩ := (key hN).exists_diffeomorph h1
    obtain ⟨hp', π, hπ, ho⟩ := hN
    have hπs : ContMDiff (𝓡 3) (𝓡 3) ∞ π := by
      rw [show Manifold3.complexCoordinates = Manifold3.coordSphere from
        funext fun _ => Subtype.ext rfl] at hπ
      exact (Manifold3.isLocalDiffeomorph_of_comp_coordSphere hπ).contMDiff
    exact ⟨hp', φ ∘ π, hπ.comp_diffeomorph φ, fun x => (hφ (π x)).comp (ho x)
      ((φ.contMDiff _).mdifferentiableAt (by simp)) ((hπs x).mdifferentiableAt (by simp))⟩
  · intro h
    obtain ⟨ψ, hψ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 (key h)
    refine ⟨ψ, Knot.SphereTube.tube 0, ?_⟩
    rwa [Knot.SphereTube.sphereLinkingNumber_corePair_tube, mul_zero, sub_zero]

end GukovManolescu.KnotSurgeryTests
