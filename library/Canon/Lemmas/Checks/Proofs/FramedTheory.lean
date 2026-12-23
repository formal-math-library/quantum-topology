/-
A quantum field theory with framed links that sees the framing.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.SphereValue
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.EmptySource
import Canon.Lemmas.Skein.ProjectiveSpace.Transfer
import Canon.Lemmas.Skein.TubeBandFraming
import Canon.WRT.TQFT.Proofs

/-!
# A theory that sees the framing

In the theory of Blanchet, Habegger, Masbaum and Vogel at a root of unity of order `2p` with `p ≥ 5`
two framings of one knot in the 3-sphere have different maps.  So `BordismB.ExtendedLinkTQFT` is not
a notion of theories in which the map of a link forgets its framing.

## Main results

* `Checks.FramedTheory.exists_linkMap_ne`
-/

open scoped Manifold ContDiff
open BordismB Set Metric WRT FurtherTheory.TwistEigenvalue

noncomputable section

namespace Checks.FramedTheory

/-- The 3-sphere as an extended bordism from the empty surface to itself, of weight zero. -/
abbrev sphereBordism : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty :=
  ⟨BordismB.sphere 2, 0⟩

/-- The cylinder over the empty surface. -/
abbrev emptyCylinder : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty :=
  ExtendedBordismB.cylinder _ ExtendedSurface.empty.isLagrangian ExtendedSurface.empty.isLagrangian

/-- The 3-sphere is a gluing of the cylinder over the empty surface and of itself. -/
theorem isGluing_sphereBordism
    (r : emptyCylinder.toBordismB.carrier → (BordismB.sphere 2).carrier) :
    emptyCylinder.IsGluing sphereBordism sphereBordism r id := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      ExtendedSurface.empty.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_of_isEmpty _ _ 1
  obtain ⟨β, hβ, -⟩ := ExtendedSurface.empty.isLagrangian
  refine ⟨ShortProofs.TuraevViroExtended.Pieces.isGluing_id_of_isEmpty _ r, β, hβ, ?_⟩
  rw [Subsingleton.elim (sphereBordism.toBordismB.pullLagrangian ExtendedSurface.empty.lagrangian)
    ExtendedSurface.empty.lagrangian, LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _
      fun b _ b' _ => by rw [Subsingleton.elim b 0, map_zero, LinearMap.zero_apply]]
  rfl

/-- The great circle of the 3-sphere. -/
def greatCircle : Set (BordismB.sphere 2).carrier :=
  CGP.UnitBall.s3Diffeo '' ⋃ j, range (Knot.SphereTube.greatCircle j)

/-- The great circle has for every integer `k` a framing with the value `η μ^k δ`. -/
theorem exists_isFramingOf_isExtendedValue (p : ℕ) (A : ℂˣ) (k : ℤ) :
    ∃ Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier, Λ.IsFramingOf greatCircle ∧
      IsExtendedValue p A sphereBordism Λ (eta p A * (((twistFactor A 1 ^ k : ℂˣ) : ℂ) *
        (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) := by
  obtain ⟨B, hB, hv⟩ := exists_isPairValue_coreBand p A k one_pos
  obtain ⟨L, hL, hz⟩ := exists_isExtendedValue_sphere hv 0
  rw [zpow_zero, one_mul] at hz
  refine ⟨L, ?_, hz⟩
  have hBT : B = (Knot.SphereTube.tube k).band (Function.Embedding.refl (Fin 1)) := by
    refine Skein.FramedLink.ext (hB.trans ?_)
    ext x
    constructor
    · rintro ⟨t, s, hs, rfl⟩
      exact ⟨0, t, s, hs, rfl⟩
    · rintro ⟨i, t, s, hs, rfl⟩
      exact ⟨t, s, hs, rfl⟩
  have ho : (Manifold.sphereOrientation (2 + 1)).Preserves (BordismB.sphere 2).orientation
      CGP.UnitBall.s3Diffeo := Manifold.ModelChange.preserves_equiv _ _ _
  have h := ((Knot.SphereTube.tube k).isFramingOf_band (Function.Embedding.refl (Fin 1))).map
    CGP.UnitBall.s3Diffeo.contMDiff CGP.UnitBall.s3Diffeo.injective ho
  rw [← hBT] at h
  rwa [show L = B.map CGP.UnitBall.s3Diffeo from Skein.FramedLink.ext (hL.trans
    (Skein.FramedLink.coe_map CGP.UnitBall.s3Diffeo.contMDiff CGP.UnitBall.s3Diffeo.injective ho
      B).symm)]

/-- The values of the framings `0` and `1` of the great circle are different. -/
theorem value_ne {p : ℕ} (hp : 5 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p) :
    eta p A * (((twistFactor A 1 ^ (0 : ℤ) : ℂˣ) : ℂ) *
        (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ≠
      eta p A * (((twistFactor A 1 ^ (1 : ℤ) : ℂˣ) : ℂ) *
        (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  have key : ∀ m : ℕ, 0 < m → m < 10 → (A : ℂ) ^ m ≠ 1 := fun m h0 h1 h => by
    have := Nat.le_of_dvd h0 (orderOf_dvd_of_pow_eq_one (x := A) (Units.ext (by simpa using h)))
    omega
  have h0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hη : eta p A ≠ 0 := by
    rw [eta, Units.val_inv_eq_inv_val]
    refine div_ne_zero (fun h => key 4 (by norm_num) (by norm_num) ?_)
      (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))))
    field_simp at h
    linear_combination h
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := fun h => by
    rw [Units.val_inv_eq_inv_val] at h
    field_simp at h
    exact key 8 (by norm_num) (by norm_num) (by linear_combination ((A : ℂ) ^ 4 - 1) * (-h))
  intro h
  have h1 := mul_right_cancel₀ hδ (mul_left_cancel₀ hη h)
  rw [zpow_zero, zpow_one, Units.val_one, twistFactor] at h1
  refine key 6 (by norm_num) (by norm_num) ?_
  simp only [pow_one, neg_mul, one_mul, Units.val_neg, Units.val_pow_eq_pow_val] at h1
  linear_combination (1 - (A : ℂ) ^ 3) * (-h1)

/-- **A theory that sees the framing exists**: at a root of unity of order `2p`, `p ≥ 5`, two
framings of one knot in the 3-sphere have different maps in the theory of Blanchet, Habegger,
Masbaum and Vogel. -/
theorem exists_linkMap_ne {p : ℕ} (hp : 5 ≤ p) (A : ℂˣ) (hA : orderOf A = 2 * p) :
    ∃ (Z : ExtendedLinkTQFT (StateSpace p A)) (K : Set (BordismB.sphere 2).carrier)
      (Λ Λ' : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier),
      Λ.IsFramingOf K ∧ Λ'.IsFramingOf K ∧
        Z.linkMap sphereBordism Λ ≠ Z.linkMap sphereBordism Λ' := by
  obtain ⟨-, -, ⟨Z, hmk, -, hval⟩, -⟩ := exists_tqft_proved p (by omega) A hA
  obtain ⟨Λ, hΛ, hz⟩ := exists_isFramingOf_isExtendedValue p A 0
  obtain ⟨Λ', hΛ', hz'⟩ := exists_isFramingOf_isExtendedValue p A 1
  refine ⟨Z, greatCircle, Λ, Λ', hΛ, hΛ', fun h => value_ne hp hA ?_⟩
  let r : emptyCylinder.toBordismB.carrier → (BordismB.sphere 2).carrier := fun w =>
    isEmptyElim (BordismB.cylinderDiffeomorph _ w).2
  have key : ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier,
      Z.linkMap sphereBordism L (StateSpace.mk p A emptyCylinder ∅) =
        StateSpace.mk p A sphereBordism L := fun L =>
    hmk _ _ sphereBordism L _ emptyCylinder ∅ sphereBordism L r id (isGluing_sphereBordism r) (by
      rw [image_id]
      simp)
  rw [← hval _ _ _ _ hz, ← hval _ _ _ _ hz', ← key, h, key]

end Checks.FramedTheory
