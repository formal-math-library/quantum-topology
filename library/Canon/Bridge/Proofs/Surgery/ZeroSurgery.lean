/-
Zero surgery on a knot of the 3-sphere in the two parts of the library.
-/
import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Lemmas.DehnSurgery.ConjugateTube
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Other.Proofs.Knot.SurgeryCoefficient

/-!
# Zero surgery in the two parts of the library

A Dehn surgery with coefficient `0/1` measured in a zero-framed tube of a knot is the other
part of the library's zero surgery on the image of the knot: conjugate the disc coordinate if the tube reverses
orientation, which changes neither the exterior nor the parallel. Such a surgery in any universe is
homeomorphic to one in the lowest one.

## Main results

* `Manifold3.IsDehnSurgery.isZeroSurgery`
* `Manifold3.IsDehnSurgery.exists_homeomorph_isZeroSurgery`
-/

noncomputable section

open Set Topology Metric
open scoped Manifold unitInterval

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The image of the boundary parametrisation of the solid torus of a tube is the boundary
torus. -/
theorem range_solidTorus_boundaryMap (T : Tube K) :
    range (fun p => T.solidTorus (Canon.SolidTorus.boundaryMap p)) = T.boundaryTorus 0 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨(Complex.arg (p.1 : ℂ), (p.2 : ℂ)), ⟨mem_univ _, p.2.2⟩, rfl⟩
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(Circle.exp t, ⟨w, hw⟩), T.circleTube_exp 0 t w⟩

/-- The disc coordinate can be conjugated so that a tube preserves orientation; the parallel is
still null-homologous. -/
theorem IsZeroFramed.exists_conjOn {T : Tube K} (h : T.IsZeroFramed) :
    ∃ c : Fin 1 → Bool, (T.conjOn c).IsZeroFramed ∧
      (T.conjOn c).PreservesOrientation (Manifold.sphereOrientation 3) := by
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  refine ⟨c, fun i => ?_, hc⟩
  refine (abelianization_fromPath_eq_one_congr ((T.conjOn c).parallelLoop i) (T.parallelLoop i)
    fun s => ?_).2 (h i)
  exact Subtype.ext (T.conjOn_apply_one c i _)

end Knot.Tube

namespace Manifold3

universe u

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- Dehn surgery with coefficient `0/1` measured in a zero-framed tube of a knot is zero surgery
on the image of the knot in the other part of the library. -/
theorem IsDehnSurgery.isZeroSurgery {W : Type u} [TopologicalSpace W]
    (hW : IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) (hT : T.IsZeroFramed) :
    Canon.IsZeroSurgery K.carrier W := by
  obtain ⟨c, h0, ho⟩ := hT.exists_conjOn
  have hW' := hW.conjOn c
  revert hW' ho h0
  generalize T.conjOn c = R
  intro h0 ho hW'
  obtain ⟨j, g, cc, hcc, hj, hgc, hdisj, hcov, hinter, hbd, hmer⟩ := hW'.exists_via
  refine ⟨R.solidTorus, R.isOrientationPreservingTube_solidTorus ho,
    R.isSeifertFramed_solidTorus h0 ho, R.tubeCore_solidTorus, ?_⟩
  have hτ : Canon.IsTube R.solidTorus := R.isTube_solidTorus
  let φ : Canon.knotExterior R.solidTorus ≃ₜ R.exterior :=
    Homeomorph.setCongr R.knotExterior_solidTorus
  let e : Unit → Canon.Torus → Canon.knotExterior R.solidTorus := fun _ p =>
    hτ.isTubeFamily.boundaryTorus () p
  have he : ∀ i, IsEmbedding (e i) := fun i =>
    IsEmbedding.of_comp (g := Subtype.val) (hτ.isEmbedding.continuous.comp
      Canon.SolidTorus.continuous_boundaryMap |>.subtype_mk _) continuous_subtype_val
      (hτ.isEmbedding.comp (Canon.SolidTorus.continuous_boundaryMap.isClosedEmbedding
        fun p q h => Prod.ext (congrArg (fun x : Canon.SolidTorus => x.1) h)
          (Subtype.ext (congrArg (fun x : Canon.SolidTorus => (x.2 : ℂ)) h))).isEmbedding)
  have himg : ∀ i, φ '' range (e i) = Subtype.val ⁻¹' R.boundaryTorus 0 := fun i => by
    rw [← R.range_solidTorus_boundaryMap]
    ext y
    simp only [mem_image, mem_range, mem_preimage, exists_exists_eq_and]
    exact exists_congr fun p => Subtype.ext_iff
  have hglue : IsDehnFillingGluing (fun x => j (φ x)) (fun _ : Unit => g 0)
      (fun i => range (e i))
      (fun i u => e i (Canon.torusCurve 0 1 u)) := by
    refine ⟨hj.comp φ.isClosedEmbedding, fun _ => hgc 0,
      fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun i => ?_, fun i => ?_,
      fun i u => ?_⟩
    · rw [show (fun x => j (φ x)) = j ∘ φ from rfl, φ.surjective.range_comp, iUnion_const]
      rw [← hcov]
      exact congrArg _ (ciSup_unique (s := fun i => range (g i))).symm
    · rw [show (fun x => j (φ x)) = j ∘ φ from rfl, φ.surjective.range_comp, image_comp, himg i]
      exact hinter 0
    · rw [show (fun x => j (φ x)) = j ∘ φ from rfl, image_comp, himg i]
      exact hbd 0
    · refine (hmer 0 u).trans (congrArg j (Subtype.ext ((hcc 0 u).trans ?_)))
      show tubeCurve R 0 0 1 u =
        R.solidTorus (Canon.SolidTorus.boundaryMap (Canon.torusCurve 0 1 u))
      simp [tubeCurve, Canon.torusCurve, Knot.Tube.solidTorus_boundaryMap]
  exact ⟨hτ.isTubeFamily, _, _, hglue.isDehnFillingBy he (fun _ => rfl) (fun _ _ => rfl)
    fun _ => Canon.Slope.ofCoprime_isRepresentedBy (Rat.isCoprime_num_den 0) rfl⟩

/-- Dehn surgery with coefficient `0/1` measured in a zero-framed tube of a knot, in any universe,
is homeomorphic to a zero surgery on the image of the knot in the lowest one. -/
theorem IsDehnSurgery.exists_homeomorph_isZeroSurgery {W : Type u} [TopologicalSpace W]
    (hW : IsDehnSurgery T (fun _ => 0) (fun _ => 1) W) (hT : T.IsZeroFramed) :
    ∃ (N : Type) (_ : TopologicalSpace N), Nonempty (W ≃ₜ N) ∧
      IsDehnSurgery T (fun _ => 0) (fun _ => 1) N ∧ Canon.IsZeroSurgery K.carrier N := by
  obtain ⟨N, _, hN⟩ := exists_isDehnSurgery T (p := fun _ => 0) (q := fun _ => 1)
    fun _ => isCoprime_zero_left.2 isUnit_one
  exact ⟨N, _, hW.nonempty_homeomorph hN, hN, hN.isZeroSurgery hT⟩

end Manifold3
