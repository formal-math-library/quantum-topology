import Canon.Lemmas.Export.CGP.SphereGluing.Moves
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Base
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.MeridianMove
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.TreeMove

/-!
# Surgery on a star of three circles

Let a link in the 3-sphere consist of an unknot framed `-1` and two meridians of it, framed `-2`
and `-3`.  The surgery on it is the 3-sphere, wherever the link lies.

## Main results

* `Disproofs.GukovManolescu.exists_diffeomorph_meridian_greatCircle`
* `Disproofs.GukovManolescu.exists_isSurgeryMap_of_diffeomorph`
* `Disproofs.GukovManolescu.exists_isSurgeryMap_star`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot Plumbing Manifold3

noncomputable section

namespace Disproofs.GukovManolescu

/-- A meridian circle of an oriented tube in the 3-sphere can be moved onto the great circle. -/
theorem exists_diffeomorph_meridian_greatCircle {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (A : Tube L)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3)) (i : Fin n) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
        ∀ t : ℝ, Φ (A i (0, Complex.exp (t * Complex.I))) = SphereTube.greatCircle 0 t := by
  obtain ⟨Φ, hΦ, h⟩ := exists_diffeomorph_meridian A (SphereTube.tube 0) hA
    (SphereTube.preservesOrientation_tube 0) i 0
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ :=
    (SphereTube.greatCircle_isotopic_torusKnot_one 0 (by simp)).symm.exists_diffeomorph_family_sphere
  have hψo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ 1) :=
    Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1
  refine ⟨Φ.trans (ψ 1), fun x => (hψo _).comp (hΦ x) ((ψ 1).mdifferentiable (by simp) _)
    (Φ.mdifferentiable (by simp) _), fun t => ?_⟩
  rw [← hψ1 0 t, SphereTube.torusKnot_apply_eq_tube]
  refine congrArg (ψ 1) ((h t).trans ?_)
  simp

/-- **A surgery carried along a diffeomorphism.**  If a diffeomorphism that preserves orientation
carries a link to another, with the same framings, the surgeries are the same. -/
theorem exists_isSurgeryMap_of_diffeomorph {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (hL : ∀ i t, Φ (L i t) = L' i t) {T : Tube L} {T' : Tube L'}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = (T'.corePair i).sphereLinkingNumber 0 1)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T' 0 1 o g) :
    ∃ g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g' := by
  let A : Tube L' := (T.mapDiffeo Φ).copy L' fun i t => (hL i t).symm
  have hA : A.PreservesOrientation (Manifold.sphereOrientation 3) := hT.mapDiffeo hΦ
  obtain ⟨Ξ, hΞ, h⟩ := Export.SphereGluing.exists_isotopicRefl_tube A T' hA hg.2.1 fun i => by
    rw [← hf, Export.SphereGluing.sphereLinkingNumber_corePair_of_eq Φ hΦ fun p => rfl]
  have hΞo := Export.SphereGluing.preserves_of_isotopicRefl hΞ (Manifold.sphereOrientation 3)
  exact ⟨_, Export.SphereGluing.isSurgeryMap_comp_of_eqOn hg hT (Φ.trans Ξ)
    (fun x => (hΞo _).comp (hΦ x) (Ξ.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _))
    h⟩

/-- The weights of the star: its centre and its two leaves. -/
def starWeight : Fin 3 → ℤ := ![-1, -2, -3]

/-- The model of the star, in the first stage of the plumbing of the trefoil. -/
theorem exists_modelStar :
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3) (T : Tube L)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsMeridianTree L (fun _ => 0) ∧ (∀ t, L 0 t = SphereTube.greatCircle 0 t) ∧
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = starWeight i) ∧
      IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 (Manifold.sphereOrientation 3) g := by
  have h0 := TorusModel.isStage_base (a := 2) (b := 3) (α := 1) (β := 1) (by norm_num)
  have h1 := (h0.neg_coefficient 2 (by simp)).neg_coefficient 3 (by simp)
  obtain ⟨T₁, h2⟩ := h1.exists_twist 2 (by simp) (by simp [TorusModel.baseQ])
  obtain ⟨T₂, h3⟩ := h2.exists_twist 3 (by simp) (by simp [TorusModel.baseQ])
  refine ⟨_, T₂.sublink (skipOne 2), TorusModel.baseMap 2 3 1 1,
    isMeridianTree_sublink h3.tree _ (by decide) fun i hi => ?_, fun t => ?_, fun i => ?_, ?_⟩
  · exact ⟨Nat.pos_of_ne_zero hi, rfl⟩
  · exact TorusModel.baseLink_zero t
  · have := h3.framing (skipOne 2 i) (skipOne_ne_one 2 i)
    refine (congrArg (fun K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 =>
      K.sphereLinkingNumber 0 1) (Link.ext fun _ _ => rfl)).trans (this.trans ?_)
    fin_cases i <;> simp [skipOne_val, TorusModel.baseW, TorusModel.baseP, starWeight]
  · have := h3.surgery
    refine cast ?_ this
    congr 1
    · funext i
      fin_cases i <;> simp [skipOne_val, TorusModel.baseP]
    · funext i
      fin_cases i <;> simp [skipOne_val, TorusModel.baseQ]

/-- **The surgery on a star** whose first component can be moved onto the great circle. -/
theorem exists_isSurgeryMap_star {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (h : IsMeridianTree L fun _ => 0)
    (h0 : ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
        ∀ t, Φ (L 0 t) = SphereTube.greatCircle 0 t)
    {T : Tube L} (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hw : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = starWeight i) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 (Manifold.sphereOrientation 3) g := by
  obtain ⟨L', T', g, h', h0', hw', hg⟩ := exists_modelStar
  obtain ⟨Φ₀, hΦ₀, e⟩ := h0
  obtain ⟨Φ, hΦ, hL⟩ := exists_diffeomorph_of_isMeridianTree h h'
    ⟨Φ₀, hΦ₀, fun t => (e t).trans (h0' t).symm⟩
  exact exists_isSurgeryMap_of_diffeomorph hΦ hL hT (fun i => (hw i).trans (hw' i).symm) hg

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
