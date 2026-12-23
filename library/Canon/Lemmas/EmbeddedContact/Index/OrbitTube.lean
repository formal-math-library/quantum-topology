/-
Coordinates near a closed orbit in which a given motion is a translation.
-/
import Canon.Lemmas.EmbeddedContact.Ends.PulledStructure
import Canon.Lemmas.EmbeddedContact.Ends.Variation
import Canon.Lemmas.EmbeddedContact.Index.FrameCoord
import Canon.Lemmas.EmbeddedContact.Index.Push
import Canon.Lemmas.EmbeddedContact.Index.Volume
import Canon.Lemmas.EmbeddedContact.Stable.Contact
import Canon.Lemmas.Manifold.SmoothFlow

/-!
# Coordinates near a closed orbit

Let `P` be a motion of a contact three-manifold with an initial velocity in the contact planes.
Near a closed orbit on which this velocity has no zeros there are coordinates `(θ, w)`, `θ` an angle
and `w` a complex number, in which the orbit is `w = 0` and the motion takes it to `w = t`.

## Main definitions

* `EmbeddedContact.IsOrbitTube α γ T Ψ`: the map `Ψ` gives coordinates near the orbit `γ`.

## Main results

* `EmbeddedContact.exists_isOrbitTube`: the coordinates for a motion.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {P : ℝ → M → M}
  {γ : ℝ → M} {T : ℝ}

variable (α γ T) in
/-- The map `Ψ` gives coordinates `(θ, w)` near the orbit `γ` of period `T`, which is `w = 0`.  They
are positive along it. -/
structure IsOrbitTube (Ψ : ℝ × ℂ → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ
  map_add_one (θ : ℝ) (w : ℂ) : Ψ (θ + 1, w) = Ψ (θ, w)
  map_zero (θ : ℝ) : Ψ (θ, 0) = γ (T * θ)
  volume_pos (θ : ℝ) : 0 < volume α (Ψ (θ, 0)) ![(1, 0), (0, Ends.modelDeriv Ψ (θ, 0) (1, 0)),
    (0, Ends.modelDeriv Ψ (θ, 0) (0, 1)), (0, Ends.modelDeriv Ψ (θ, 0) (0, Complex.I))]

/-- The initial velocity of a motion is a smooth vector field. -/
theorem IsMotion.contMDiff_field (hP : IsMotion P ψ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M) := by
  have h1 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞ fun x : M =>
      (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 3) M).symm
        ((⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ), ⟨x, 0⟩) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3))))
  refine ((hP.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp h1).congr fun x => ?_
  let v : EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun r : ℝ × M => P r.1 r.2) (0, x) (1, 0)
  have hv : v = ψ x := by
    refine (mfderiv_prod_eq_add_apply (hP.contMDiff.mdifferentiable (by simp) _)).trans ?_
    refine (congrArg₂ (· + ·) ?_ (_root_.map_zero _)).trans (add_zero (ψ x))
    exact (congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => B 1)
      (hP.hasMFDerivAt x).mfderiv).trans (one_smul ℝ (ψ x))
  exact ((congrArg (fun y => (⟨y, v⟩ : TangentBundle (𝓡 3) M)) (hP.map_zero x)).trans
    (congrArg (Bundle.TotalSpace.mk x) hv)).symm

/-- A vector of the contact plane from its coordinates. -/
theorem frameCoord_smul_add (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {y : M}
    (hψ : α y (fun _ => ψ y) = 0 ∧ ψ y ≠ 0) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : α y (fun _ => v) = 0) :
    (frameCoord α J ψ y v).re • (show EuclideanSpace ℝ (Fin 3) from ψ y) +
      (frameCoord α J ψ y v).im • (show EuclideanSpace ℝ (Fin 3) from J y (ψ y)) = v := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ y
  let a : EuclideanSpace ℝ (Fin 3) := ψ y
  have ha : A a = 0 := (hA _).symm.trans hψ.1
  obtain ⟨p, q, hpq⟩ := h.exists_eq_add ha hψ.2 v
  have h1 := h.planeCoord_add ha hψ.2 p q (A v)
  rw [← hpq] at h1
  rw [show A v = 0 from (hA _).symm.trans hv, zero_smul, add_zero] at hpq
  rw [(frameCoord_eq ψ y v).trans h1]
  exact hpq.symm

/-- **Coordinates near a closed orbit** in which a given motion takes the orbit to `w = t`.  Across
the orbit they are those of the frame `(ψ, J ψ)`. -/
theorem exists_isOrbitTube [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hP : IsMotion P ψ) (hγ : IsReebOrbit α γ T)
    (hψ : IsFrameOn α ψ (range γ)) :
    ∃ Ψ, IsOrbitTube α γ T Ψ ∧ (∀ θ a : ℝ, Ψ (θ, a) = P a (γ (T * θ))) ∧
      ∀ (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)), α (γ (T * θ)) (fun _ => v) = 0 →
        Ends.modelDeriv Ψ (θ, 0) (0, frameCoord α J ψ (γ (T * θ)) v) = v := by
  have hψ' := (isStableStructure_of_isContactForm hα hJ).contMDiff_complex hP.contMDiff_field
  obtain ⟨R, hR, hR0, hRc, -⟩ := Manifold.exists_contMDiff_flow hψ' (K := univ) isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hγs := contMDiff_trajectory hα hγ.2.1
  let Ψ (q : ℝ × ℂ) : M := P q.2.re (R q.2.im (γ (T * q.1)))
  have hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℂ => T * q.1 :=
      (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℂ => T * q.1).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℂ => q.2.re :=
      (Complex.reCLM.contDiff.comp contDiff_snd).contMDiff
    have h3 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℂ => q.2.im :=
      (Complex.imCLM.contDiff.comp contDiff_snd).contMDiff
    exact hP.contMDiff.comp (h2.prodMk (hR.comp (h3.prodMk (hγs.comp h1))))
  have hΨr (θ a : ℝ) : Ψ (θ, a) = P a (γ (T * θ)) := by simp [Ψ, hR0]
  have h0 (θ : ℝ) : Ψ (θ, 0) = γ (T * θ) := by
    simpa [hP.map_zero] using hΨr θ 0
  -- the derivative of the coordinates along a line
  have hline (θ : ℝ) (v : ℝ × ℂ) (c : ℝ → M) (w : EuclideanSpace ℝ (Fin 3))
      (hc : ∀ t : ℝ, Ψ ((θ, 0) + t • v) = c t)
      (hw : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight w)) :
      Ends.modelDeriv Ψ (θ, 0) v = w := by
    have h1 : HasFDerivAt (fun t : ℝ => ((θ, 0) + t • v : ℝ × ℂ))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const v).const_add _
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ ((θ, 0) + (0 : ℝ) • v)
        (Ends.modelDeriv Ψ (θ, 0)) := by
      rw [zero_smul, add_zero]
      exact (hΨ.mdifferentiable (by simp) _).hasMFDerivAt
    have h3 : Ψ ∘ (fun t : ℝ => (θ, 0) + t • v) = c := funext hc
    have h4 : Ends.modelDeriv Ψ (θ, 0) ((1 : ℝ) • v) = (1 : ℝ) • w := DFunLike.congr_fun
      (hasMFDerivAt_unique (h3 ▸ h2.comp (0 : ℝ) h1.hasMFDerivAt) hw) (1 : ℝ)
    rwa [one_smul, one_smul] at h4
  let w (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := ψ (γ (T * θ))
  let w' (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := J (γ (T * θ)) (ψ (γ (T * θ)))
  have e2 (θ : ℝ) : Ends.modelDeriv Ψ (θ, 0) (0, 1) = w θ :=
    hline θ (0, 1) (fun t => P t (γ (T * θ))) _ (fun t => by rw [← hΨr]; simp) (hP.hasMFDerivAt _)
  have e3 (θ : ℝ) : Ends.modelDeriv Ψ (θ, 0) (0, Complex.I) = w' θ := by
    refine hline θ (0, Complex.I) (fun t => R t (γ (T * θ))) _ (fun t => ?_) ?_
    · simp [Ψ, hP.map_zero]
    · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => R t (γ (T * θ))) 0
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from
            J (R 0 (γ (T * θ))) (ψ (R 0 (γ (T * θ)))))) := hRc (γ (T * θ)) 0
      rwa [hR0] at h1
  refine ⟨Ψ, ⟨hΨ, fun θ v => ?_, h0, fun θ => ?_⟩, hΨr, fun θ v hv => ?_⟩
  · simp only [Ψ]
    rw [mul_add, mul_one, hγ.2.2.1]
  · let y := γ (T * θ)
    let R' : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (T * θ) (1 : ℝ)
    have e1 : Ends.modelDeriv Ψ (θ, 0) (1, 0) = T • R' := by
      refine hline θ (1, 0) (fun t => γ (T * (θ + t))) _ (fun t => ?_) ?_
      · rw [← h0]
        simp
      · let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (T * θ)
        have h1 : HasFDerivAt (fun t : ℝ => T * (θ + t)) (T • ContinuousLinearMap.id ℝ ℝ) 0 :=
          ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_add θ).const_mul T
        have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ (T * (θ + 0)) L := by
          rw [add_zero]
          exact (hγs.mdifferentiable (by simp) _).hasMFDerivAt
        have h3 : L.comp (T • ContinuousLinearMap.id ℝ ℝ) =
            (ContinuousLinearMap.id ℝ ℝ).smulRight (T • R') :=
          ContinuousLinearMap.ext_ring ((L.map_smul T 1).trans (one_smul ℝ (T • R')).symm)
        exact h3 ▸ h2.comp (0 : ℝ) h1.hasMFDerivAt
    obtain ⟨h1, h2⟩ := hψ y (mem_range_self _)
    have h3 : 0 < Manifold.extDeriv (𝓡 3) α y ![w θ, w' θ] := (hJ.2.2.2 y (ψ y) h1).2 h2
    have h4 (v : EuclideanSpace ℝ (Fin 3)) : α y ![v] = α y (fun _ => v) :=
      congrArg (α y) (funext fun i => by fin_cases i; rfl)
    have h5 : α y (fun _ => T • R') = T := by
      refine ((α y).toMultilinearMap.map_smul_univ (fun _ => T) fun _ => R').trans ?_
      have h6 : α y (fun _ => R') = 1 := (hγ.2.1.2 (T * θ)).1
      simpa using congrArg (T * ·) h6
    rw [e1, e2, e3, h0, volume_line]
    refine lt_of_lt_of_eq (mul_pos hγ.1 h3) (Eq.trans ?_ (Manifold.wedgeOne_apply_two (I := 𝓡 3)
      (M := M) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) y (T • R') (w θ)
        (w' θ)).symm)
    rw [h4, h4, h4, h5, h1, hJ.2.2.1 y (ψ y)]
    simp
  · have h1 (z : ℂ) : ((0, z) : ℝ × ℂ) = z.re • (0, 1) + z.im • (0, Complex.I) := by simp
    rw [h1, map_add, map_smul, map_smul, e2, e3]
    exact frameCoord_smul_add hα hJ (hψ _ (mem_range_self _)) hv

end EmbeddedContact
