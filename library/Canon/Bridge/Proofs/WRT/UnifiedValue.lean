/-
Habiro's surgery formula for the unified invariant of an integral homology sphere.
-/
import Canon.Bridge.Proofs.WRT.LinkPresentation
import Canon.Bridge.Proofs.WRT.ManifoldValue
import Canon.Bridge.Proofs.WRT.UnifiedSurgeryValue
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SplitPresentation
import Canon.WRT.UnifiedSurgery

/-!
# The surgery formula for the unified invariant

Every integral homology sphere is surgery on an admissible framed link, so Habiro's formula has a
value on it, and every value of the formula interpolates the invariants of Witten, Reshetikhin and
Turaev at the roots of unity.

## Main results

* `Kirby.exists_isAdmissible_isSurgery`: admissible presentations with their zero-framed copies.
* `WRT.exists_isUnifiedSurgeryValue`: the formula has a value.
* `WRT.IsUnifiedSurgeryValue.isValue_iff`: a value interpolates the invariants.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Metric

universe u

namespace Knot.FramedLink

/-- Reading a framed link of period one in period `2π` and back keeps its framing numbers. -/
theorem framingNumber_toPeriodOneFramed_ofPeriodOneFramed {n : ℕ} (F : Canon.SpatialFramedLink)
    (e : Fin n ≃ Fin F.numComponents) (i : Fin n) :
    (ofPeriodOneFramed F e).toPeriodOneFramed.framingNumber i = F.framingNumber (e i) := by
  have h : ∀ t : ℝ, (2 * π)⁻¹ * (2 * π * t) = t := fun t =>
    inv_mul_cancel_left₀ (by positivity) t
  have hc : (ofPeriodOneFramed F e).toPeriodOneFramed.curve i = F.curve (e i) :=
    funext fun t => congrArg (F.curve (e i)) (h t)
  have hp : (ofPeriodOneFramed F e).toPeriodOneFramed.pushOff i = F.pushOff (e i) :=
    funext fun ε => funext fun t => by
      show F.curve (e i) _ + ε • F.framing (e i) _ = _
      rw [h t]
      rfl
  unfold Canon.SpatialFramedLink.framingNumber
  rw [hc, hp]

end Knot.FramedLink

namespace WRT

open Knot

/-- A framed link of period one with diagonal linking matrix and entries `±1` is admissible in the
sphere, and its zero-framed copy prepares it for the twist colours. -/
theorem exists_isTwistLink_of_linkingMatrix_eq_diagonal (F : Canon.SpatialFramedLink)
    {w : Fin F.numComponents → ℤ} (hw : ∀ i, w i = 1 ∨ w i = -1)
    (hdiag : F.linkingMatrix = Matrix.diagonal w) :
    DehnSurgery.IsAdmissible (IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere ∧
      ∃ (K : FramedLink (EuclideanSpace ℝ (Fin 3)) F.numComponents)
        (s : Fin F.numComponents → ℤˣ),
        IsTwistLink K s (IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere := by
  have hf : ∀ i, F.framingNumber i = w i := fun i => by
    have h := congrFun₂ hdiag i i
    rwa [Canon.SpatialFramedLink.linkingMatrix, dif_pos rfl, Matrix.diagonal_apply_eq] at h
  have hlm := IntFramedLink.linkingMatrix_toSphere_ofPeriodOne F (Equiv.refl _)
  refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, ?_⟩
  · have h := congrFun₂ hlm i j
    rw [Matrix.submatrix_apply, hdiag, Matrix.diagonal_apply_ne _ (by simpa using hij)] at h
    simpa [Knot.Link.linkingMatrix, hij] using h
  · show F.framingNumber i = 1 ∨ F.framingNumber i = -1
    exact (hf i) ▸ hw i
  obtain ⟨g, hg, hg0⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply F.toLink fun _ => 0
  refine ⟨FramedLink.ofPeriodOneFramed ⟨F.toLink, g, hg⟩ (Equiv.refl _),
    fun i => -(Int.isUnit_iff.2 (hw i)).unit, Link.IsotopicB.refl _, fun i => ?_, fun i => ?_⟩
  · exact ((FramedLink.ofPeriodOneFramed ⟨F.toLink, g, hg⟩ (Equiv.refl _)).component
      i).isSelfLinkingNumber_iff_framingNumber.2
        ((FramedLink.framingNumber_toPeriodOneFramed_ofPeriodOneFramed _ _ i).trans (hg0 i))
  · rw [Units.val_neg, neg_neg, IsUnit.unit_spec]
    exact hf i

end WRT

namespace Kirby

/-- An oriented integral homology sphere is surgery on an admissible framed link that has a
zero-framed copy in space. -/
theorem exists_isAdmissible_isSurgery (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      DehnSurgery.IsAdmissible L ∧ IsSurgery L M o ∧
        ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) (s : Fin m → ℤˣ),
          WRT.IsTwistLink K s L := by
  obtain ⟨T, Φ, hΦ⟩ := o.exists_orientedHomologySphere_other hM
  have : ConnectedSpace T.carrier := T.isIntegralHomologySphere.connectedSpace
  obtain ⟨F, w, hw, hdiag, N, hN, g, hg⟩ :=
    T.toClosedOrientedManifold.exists_isPresentedBy_diagonal_units T.isIntegralHomologySphere
  have : ConnectedSpace N.carrier := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨Ψ, hΨ⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ g hg
  obtain ⟨hadm, htw⟩ := WRT.exists_isTwistLink_of_linkingMatrix_eq_diagonal F hw hdiag
  exact ⟨_, _, hadm, ((hN.isSurgery_ofPeriodOne (Equiv.refl _)).of_diffeomorphic
    ⟨Ψ, (Manifold.Orientation.preserves_ofOther_iff N.orientation T.orientation Ψ).2 hΨ⟩
      ).of_diffeomorphic ⟨Φ.symm, hΦ.diffeomorph_symm⟩, htw⟩

end Kirby

namespace WRT

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)

/-- Habiro's formula has a value on every oriented integral homology sphere. -/
theorem exists_isUnifiedSurgeryValue (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ J : HabiroRingB, IsUnifiedSurgeryValue M o J := by
  obtain ⟨m, L, hL, hS, K, s, hK⟩ := Kirby.exists_isAdmissible_isSurgery M o hM
  obtain ⟨J, hJ, -⟩ := hK.exists_isCompletedJonesValue hL
  exact ⟨J, hM, m, L, hL, hS, K, s, hK, hJ⟩

variable {M o}

/-- A value of Habiro's formula on an integral homology sphere has as its evaluation at each root
of unity the only value there of the invariant of Witten, Reshetikhin and Turaev. -/
theorem IsUnifiedSurgeryValue.isValue_iff {J : HabiroRingB} (h : IsUnifiedSurgeryValue M o J)
    (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ) (hA : (A : ℂ) ^ 4 = ζ)
    (hprim : IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ)) (t : ℂ) :
    IsValue (orderOf ζ) A M o t ↔ t = HabiroRingB.eval ζ hζ J := by
  obtain ⟨hM, m, L, hL, hS, K, s, hK, hJ⟩ := h
  obtain ⟨J', hJ', hval⟩ := hK.exists_isCompletedJonesValue hL
  obtain rfl := isCompletedJonesValue_unique hJ hJ'
  obtain ⟨T, Φ, hΦ⟩ := o.exists_orientedHomologySphere_other hM
  have key : ∀ {u : ℂ}, IsValue (orderOf ζ) A M o u →
      T.IsWRTInvariant (orderOf ζ) (-A) u := fun h =>
    h.isWRTInvariant_of_diffeomorph
      (exists_isSurgery_and_isWRTInvariant_of_isLinkValue (orderOf_pos_iff.2 hζ) hprim) hΦ
  have hv : IsValue (orderOf ζ) A M o (HabiroRingB.eval ζ hζ J) :=
    ⟨m, L, hS, (hval ζ hζ A hA hprim _).2 rfl⟩
  exact ⟨fun ht => (key ht).unique (key hv), fun ht => ht ▸ hv⟩

end WRT

end
