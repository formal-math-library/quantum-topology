/-
Smooth families of embeddings of a surface as isotopies of morphisms of surfaces.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.Manifold.Orientation.Family
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth families of embeddings give isotopies

Let `H t`, `t ∈ ℝ`, be a smooth family of embeddings of a surface in itself with `H 0` the
identity.  Then `H 1` underlies a morphism of surfaces that is joined to the identity: the maps
`H t` preserve every orientation, and for a framing the differentials of the `H (t τ)`,
`0 ≤ τ ≤ 1`, read in the framing, are homotopies of framings that depend continuously on `t`.

* `FactorizationHomology.Surface.exists_hom_joined`: the morphism joined to the identity.
-/

universe u

open CategoryTheory Set Filter Topology Module Bundle
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

namespace Surface

variable {s : Bool}

/-- The differential of a member of a family, read in a framing. -/
def familyDifferential (M : Surface.{u} true) (F : ℝ → M → M) (q : ℝ × M) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    ((M.framing (F q.1 q.2)).symm.toLinearMap ∘ₗ
      (mfderiv M.corners M.corners (F q.1) q.2).toLinearMap ∘ₗ (M.framing q.2).toLinearMap)

/-- The differential of a member of a family in a framing, applied to a vector. -/
theorem familyDifferential_apply (M : Surface.{u} true) (F : ℝ → M → M) (q : ℝ × M)
    (v : EuclideanSpace ℝ (Fin 2)) :
    familyDifferential M F q v = (M.framing (F q.1 q.2)).symm
      (mfderiv M.corners M.corners (F q.1) q.2 (M.framing q.2 v)) :=
  rfl

/-- The differentials of a smooth family, read in a framing, depend continuously on the time
and the point. -/
theorem continuous_familyDifferential (M : Surface.{u} true) {F : ℝ → M → M}
    (hF : ContMDiff (𝓘(ℝ).prod M.corners) M.corners ∞ (Function.uncurry F)) :
    Continuous (familyDifferential M F) := by
  refine continuous_clm_apply.2 fun v => ?_
  have : IsManifold M.corners 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h0 : Continuous fun t : ℝ => (TotalSpace.mk' ℝ t 0 : TangentBundle 𝓘(ℝ) ℝ) :=
    (contMDiff_zeroSection (n := ∞) (IB := 𝓘(ℝ)) ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _)).continuous
  have hsec : Continuous fun q : ℝ × M =>
      (⟨q.2, M.framing q.2 v⟩ : TangentBundle M.corners M) :=
    M.isTangentFraming_framing.1.comp (continuous_snd.prodMk continuous_const)
  have hx : Continuous fun q : ℝ × M => tangentMap (𝓘(ℝ).prod M.corners) M.corners
      (Function.uncurry F) ((equivTangentBundleProd 𝓘(ℝ) ℝ M.corners M).symm
        (TotalSpace.mk' ℝ q.1 0, ⟨q.2, M.framing q.2 v⟩)) :=
    (hF.continuous_tangentMap (by simp)).comp
      ((contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
        ((h0.comp continuous_fst).prodMk hsec))
  refine (continuous_snd.comp (M.isTangentFraming_framing.2.comp hx)).congr fun q => ?_
  have hcomp : mfderiv M.corners M.corners (F q.1) q.2 =
      (mfderiv (𝓘(ℝ).prod M.corners) M.corners (Function.uncurry F) (q.1, q.2)).comp
        (mfderiv M.corners (𝓘(ℝ).prod M.corners) (fun x : M => (q.1, x)) q.2) :=
    mfderiv_comp q.2 (hF.mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [familyDifferential_apply, hcomp, mfderiv_prod_right]
  rfl

/-- A smooth family of embeddings of a surface in itself that starts at the identity ends at
the underlying map of a morphism of surfaces that is joined to the identity. -/
theorem exists_hom_joined {M : Surface.{u} s} {F : ℝ → M → M}
    (hF : ContMDiff (𝓘(ℝ).prod M.corners) M.corners ∞ (Function.uncurry F))
    (hemb : ∀ t, Function.Injective (F t) ∧ IsLocalDiffeomorph M.corners M.corners ∞ (F t))
    (h0 : ∀ x, F 0 x = x) :
    ∃ f : M ⟶ M, (∀ x, Hom.toContinuousMap f x = F 1 x) ∧ Joined (𝟙 M) f := by
  have hc : ∀ t, Continuous (F t) := fun t =>
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have h0' : F 0 = id := funext h0
  have hjoint : Continuous fun q : unitInterval × M => F q.1 q.2 :=
    hF.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  cases s with
  | false =>
    have hpr : ∀ t, M.orientation.Preserves M.orientation (F t) := fun t =>
      Manifold.Orientation.preserves_of_family M.orientation hF
        (fun t p => ((hemb t).2 p |>.mfderivToContinuousLinearEquiv (by simp)).bijective)
        (by rw [h0']; exact fun x => Manifold.Orientation.preservesAt_id _ x) t
    let e : unitInterval → OrientedEmbedding M M := fun t =>
      ⟨⟨F t, hc t⟩, hemb t, hpr t⟩
    have he : Continuous e :=
      Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ hjoint) _
    refine ⟨e 1, fun x => rfl, ⟨⟨⟨e, he⟩, ?_, rfl⟩⟩⟩
    exact Subtype.ext (ContinuousMap.ext h0)
  | true =>
    let A : ℝ × M → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      familyDifferential M F
    have hu : ∀ q, IsUnit (A q) := fun q => by
      have hb : Function.Bijective (A q) :=
        (M.framing (F q.1 q.2)).symm.bijective.comp
          ((((hemb q.1).2 q.2).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
            (M.framing q.2).bijective)
      exact ⟨ContinuousLinearEquiv.toUnit
        (LinearEquiv.ofBijective (A q).toLinearMap hb).toContinuousLinearEquiv, rfl⟩
    have hA1 : ∀ p, A (0, p) = 1 := fun p => by
      ext1 v
      rw [familyDifferential_apply]
      change (M.framing (F 0 p)).symm (mfderiv M.corners M.corners (F 0) p (M.framing p v)) = v
      rw [h0', mfderiv_id]
      exact (M.framing p).symm_apply_apply v
    have hUc : Continuous fun q : ℝ × M => (hu q).unit :=
      Units.isOpenEmbedding_val.isInducing.continuous_iff.2 (continuous_familyDifferential M hF)
    have hK : Continuous fun q : unitInterval × (M × unitInterval) =>
        (hu (q.1 * (1 - q.2.2 : ℝ), q.2.1)).unit :=
      hUc.comp (((continuous_subtype_val.comp continuous_fst).mul (continuous_const.sub
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).prodMk
        (continuous_fst.comp continuous_snd))
    let e : unitInterval → FramedEmbedding M M := fun t =>
      ⟨(⟨F t, hc t⟩, ⟨fun q => (hu ((t : ℝ) * (1 - (q.2 : ℝ)), q.1)).unit,
          hK.comp (continuous_const.prodMk continuous_id)⟩),
        hemb t, fun p v => by
          change A ((t : ℝ) * (1 - (((0 : unitInterval) : ℝ))), p) v = _
          rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, mul_one]
          rfl,
        fun p => Units.ext <| by
          change A ((t : ℝ) * (1 - (((1 : unitInterval) : ℝ))), p) = 1
          rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, mul_zero, hA1]⟩
    have he : Continuous e :=
      Continuous.subtype_mk ((ContinuousMap.continuous_of_continuous_uncurry _ hjoint).prodMk
        (ContinuousMap.continuous_of_continuous_uncurry _ hK)) _
    refine ⟨e 1, fun x => rfl, ⟨⟨⟨e, he⟩, ?_, rfl⟩⟩⟩
    refine FramedEmbedding.ext (ContinuousMap.ext h0) (ContinuousMap.ext fun q => Units.ext ?_)
    change A ((((0 : unitInterval) : ℝ)) * (1 - (q.2 : ℝ)), q.1) = 1
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_mul, hA1]

end Surface

end FactorizationHomology
