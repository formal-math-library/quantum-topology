/-
Walker's surgery formula for the slopes `m μ + λ`, for the value read from Lescop's invariant.
-/
import Canon.Bridge.Proofs.Lescop.KnotExteriorGamma
import Canon.Bridge.Proofs.Lescop.KnotPresentationSlide
import Canon.Bridge.Proofs.Lescop.UnitSurgery

/-!
# Walker's formula for integral slopes

A knot in a rational homology sphere is presented by a framed link of the sphere in which no
meridian dies in the homology of the exterior.  There the rational longitude and the number `Γ`
of the Alexander polynomial are read from the linking matrix and Lescop's sum, and the change of
`2 F / det E` with the framing of the knot is Walker's jump.

## Main results

* `Lescop.walkerValue_sub_eq_surgeryJump_of_unit`: Walker's surgery formula for the slopes
  `m μ + λ`.
-/

noncomputable section

open scoped Manifold
open Matrix Metric FundamentalGroup

namespace Lescop

/-- **Walker's surgery formula for the slopes `m μ + λ`.** -/
theorem walkerValue_sub_eq_surgeryJump_of_unit (M N : BordismB.ClosedOrientedManifold 3) (hM hN)
    (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (m : ℤ) (x y : ℤ × ℤ) (δ : ℕ)
    (φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (Δ : AddMonoidAlgebra ℤ ℤ)
    (hs : Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => m) (fun _ => 1) N.orientation)
    (hl : Casson.IsWalkerInvariant.IsLongitude (Casson.IsWalkerInvariant.torusClass T) x y δ)
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.MultiModule φ hφ) Δ) :
    walkerValue N hN - walkerValue M hM =
      Casson.IsWalkerInvariant.surgeryJump x y (m, 1) δ
        (Casson.IsWalkerInvariant.gamma Δ) := by
  obtain ⟨P, hP⟩ := exists_knotPresentation_meridians_ne_one M hM T hs.2.1 hφ
  have hD : ((P.link.sublink Fin.castSuccEmb).linkingMatrix
      fun i => P.framing i.castSucc).det ≠ 0 :=
    P.isSurgery.isRationalHomologySphere_iff_det_ne_zero.1 hM
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace P.link.complement := isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube P.tube)
  let p : ∀ i : Fin P.n, Path (P.tube.basePoint i.castSucc) (P.tube.basePoint (Fin.last P.n)) :=
    fun i => PathConnectedSpace.somePath _ _
  obtain ⟨-, hv⟩ := toAdd_meridians_of_presentation P.preserves P.framing_eq p
    P.groupHom_surjective P.groupHom_meridianClass (P.groupHom_ker p)
    (by rwa [linkingMatrix_castSucc]) hφ
  have hw0 : ∀ i, ((((P.link.sublink Fin.castSuccEmb).linkingMatrix
      fun i => P.framing i.castSucc).map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
        fun k => (lastLinking P.link k : ℚ)) i ≠ 0 := fun i h0 => by
    have h := hv i
    simp only [linkingMatrix_castSucc, linkingMatrix_castSucc_last] at h
    rw [h0, neg_zero, zero_mul, Int.cast_eq_zero] at h
    exact hP i (p i) (toAdd_eq_zero.1 h)
  have hg : ∀ ζ : Finset (Fin (P.n + 1)) → ℚ, (∀ J : Finset (Fin (P.n + 1)), J.Nonempty →
      IsZeta (P.link.sublink (J.orderEmbOfFin rfl).toEmbedding) (ζ J)) → _ := fun ζ hζ =>
    gamma_eq_of_presentation P.preserves P.framing_eq p P.groupHom_surjective
      P.groupHom_meridianClass P.groupHom_parallelClass (P.groupHom_ker p) hD hζ hw0 hl hφ hΔ
  obtain ⟨ζ, hζ, -⟩ := (isFormulaValue_iff_formulaSum _ _).1
    (wellDefined.1 (P.n + 1) ⟨P.link, P.framing⟩).exists.choose_spec
  exact walkerValue_sub_eq_surgeryJump P.link P.framing m hM hN P.isSurgery
    (P.isSurgery_knot m N hs) hl.2.1.ne' hl.1 (hg ζ hζ).1 (hg ζ hζ).2.1
    fun ζ' hζ' => (hg ζ' hζ').2.2

end Lescop
