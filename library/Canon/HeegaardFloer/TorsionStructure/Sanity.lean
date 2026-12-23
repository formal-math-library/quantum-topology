/-
Tests for torsion Spin^c structures and their images.
-/
import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.FloerTheory.TorsionGrading.SelfConjugate
import Canon.Lemmas.HeegaardFloer.ChernPairingPushforward
import Canon.Lemmas.HeegaardFloer.SphereCirclePairing
import Canon.Lemmas.HeegaardFloer.TiltedRadialField
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.SphereCircleVolume
import Canon.Lemmas.Manifold.CircleValuedRealisation
import Canon.Lemmas.Manifold.TorusSlab
import Canon.Manifold3.RationalHomologySphere.Sanity

/-!
# Tests for torsion `Spin^c` structures

* Torsion first Chern class: every structure of the three-sphere and of every rational homology
  sphere, on `S² × S¹` the class of the frame but not that of the radial field, and on the
  three-torus the class of a coordinate field but not that of the pillowcase field.  A structure
  has it exactly when its conjugate has, and orientation preserving diffeomorphisms keep it.
* One positive frame and one smooth field of the structure decide; for a homology class dual to half
  the first Chern class the condition is that it has finite order.  The class of the Chern form
  counts, not the form: for a field of the class of the frame it need not vanish.
* A diffeomorphism carries every structure to exactly one, the identity every structure to itself,
  not the frame class to the radial one, and compositions compose.
-/

noncomputable section

namespace FloerAnalysis.TorsionStructureSanity

open scoped Manifold ContDiff
open Set HeegaardFloer

section Torsion

/-- Example: every structure of the three-sphere has torsion first Chern class. -/
theorem hasTorsionChernClass_sphere
    (t : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    HasTorsionChernClass (Manifold.sphereOrientation 3) t :=
  hasTorsionChernClass_of_isRationalHomologySphere _
    Manifold3.RationalHomologySphereSanity.isRationalHomologySphere_sphere.1 t

/-- Property: on a rational homology sphere every structure has torsion first Chern class. -/
theorem hasTorsionChernClass_rationalHomologySphere {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (s : Manifold.VectorFieldClass (𝓡 3) M) : HasTorsionChernClass o s :=
  hasTorsionChernClass_of_isRationalHomologySphere o hM s

/-- Property: a structure has torsion first Chern class exactly when its conjugate, the class of
the opposite fields, has: conjugation changes the sign of the first Chern class. -/
theorem hasTorsionChernClass_conj_iff {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace.MetrizableSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (s : Manifold.VectorFieldClass (𝓡 3) M) :
    HasTorsionChernClass o (SmoothEulerStructure.conj s) ↔ HasTorsionChernClass o s :=
  FloerTheory.TorsionGrading.hasTorsionChernClass_conj_iff o s

section Frame

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (o : Manifold.Orientation (𝓡 3) M) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : M) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)

/-- Property: one positive frame and one smooth field of the structure decide, whichever they
are. -/
theorem hasTorsionChernClass_mk_iff
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))) :
    HasTorsionChernClass o (Manifold.VectorFieldClass.mk u hu) ↔
      ∀ θ : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ → (∀ x, ‖θ x‖ = 1) →
        SeibergWitten.IsTuraevClass.degree o he θ u = 0 := by
  refine ⟨fun h θ hθ hθ1 => h e he u hu θ ho rfl hsm hθ hθ1, fun h e' he' u' hu' θ ho' hs hsm' hθ
    hθ1 => ?_⟩
  borelize M
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  rw [← h θ hθ hθ1]
  exact (SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_homologous o he' ho' hθ hθ1 hsm'
    hu'.2.1 hsm hu.2.1 (Quotient.exact hs)).trans
    (SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_frames o he' ho' he ho hθ hθ1 hsm hu.2.1)

/-- Property: if the homology class `g` is dual to half the first Chern class of the structure, the
structure has torsion first Chern class exactly when `g` has finite order. -/
theorem hasTorsionChernClass_iff_isOfFinAddOrder
    {g : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (hg : SeibergWitten.IsTuraevClass o he u g) :
    HasTorsionChernClass o (Manifold.VectorFieldClass.mk u hu) ↔ IsOfFinAddOrder g := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  rw [hasTorsionChernClass_mk_iff o he hu hg.2.2.1 hg.2.2.2.1]
  refine ⟨fun h => ?_, fun h θ hθ hθ1 => ?_⟩
  · have h0 := Manifold.mk_eq_mk_of_forall_isWindingHom (𝓡 3) (c := 0) (c' := g)
      fun F α hF hα => by
        have h1 := hg.2.2.2.2.2 F α hF hα
        rw [h F hF hα.2.1] at h1
        rw [map_zero]
        exact_mod_cast h1
    simpa using (AddCommGroup.mem_torsion _).1 (QuotientAddGroup.eq.1 h0)
  · obtain ⟨α, hα⟩ := AlgebraicTopology.exists_isWindingHom_of_continuous hθ.continuous hθ1
    rw [hg.2.2.2.2.2 θ α hθ hα, (isOfFinAddOrder_iff_eq_zero _).1 (α.isOfFinAddOrder h),
      Int.cast_zero]

end Frame

section Torus

open Manifold.FlatTorus

/-- Example with first Betti number three: the class of a coordinate field of the three-torus. -/
theorem hasTorsionChernClass_torusFrame :
    HasTorsionChernClass (orientation 3) frameClass :=
  fun _ he _ hu _ ho hs hsm hθ hθ1 =>
    degree_of_homologous_frame he ho hθ hθ1 hsm hu.2.1 0 (Quotient.exact hs)

/-- Non-example: the class of the pillowcase field of the three-torus, which turns twice over the
sphere along the first two coordinates. -/
theorem not_hasTorsionChernClass_pillowClass :
    ¬ HasTorsionChernClass (orientation 3) pillowClass := fun h => by
  obtain ⟨α, hα, h1⟩ := exists_windingHom_torusPhase_single (2 : Fin 3)
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (torusPhase (Pi.single 2 1 : Fin 3 → ℤ)) :=
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)
  have h0 := h torusFrame isLocalFrameOn_torusFrame _ isRelativeVectorField_pillowField _
    (orientation_torusFrame 3) rfl SeibergWitten.contMDiff_pillowField hθ hα.2.1
  rw [degree_eq_two_mul_windingHom isLocalFrameOn_torusFrame (orientation_torusFrame 3) hθ hα.2.1
    SeibergWitten.contMDiff_pillowField SeibergWitten.pillowField_ne_zero
    (SmoothEulerStructure.Homologous.of_isRelativeVectorField isRelativeVectorField_pillowField) hα,
    h1] at h0
  norm_num at h0

end Torus

section Diffeomorphism

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {Y' : Type}
  [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}

/-- A structure which an orientation preserving diffeomorphism carries to one with torsion first
Chern class has torsion first Chern class. -/
theorem HasTorsionChernClass.of_isCarriedBy (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    (hs : IsCarriedBy Φ s s') (h : HasTorsionChernClass o' s') : HasTorsionChernClass o s := by
  intro e he u hu θ ho hus hsm hθ hθ1
  have hsm' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, Manifold.pushField (𝓡 3) (𝓡 3) Φ u y⟩ : TangentBundle (𝓡 3) Y')) := by
    have h' := Manifold.contMDiffOn_pushField Φ.injective Φ.isLocalDiffeomorph isOpen_univ
      hsm.contMDiffOn
    rw [image_univ, Φ.surjective.range_eq] at h'
    exact contMDiffOn_univ.1 h'
  have he' := Manifold.isLocalFrameOn_pushFrame Φ he
  rw [← SeibergWitten.degree_pushforward Φ hΦ he he' (pushField_diffeomorph_apply Φ u) hsm hu.2.1
    hsm' (isRelativeVectorField_pushField Φ hu).2.1 hθ hθ1]
  exact h _ he' _ (isRelativeVectorField_pushField Φ hu) _
    (fun y => Manifold.orientation_pushFrame finrank_euclideanSpace_fin finrank_euclideanSpace_fin
      Φ hΦ he he' ho y)
    (mk_pushField_eq_of_isCarriedBy Φ hs hu hus) hsm' (hθ.comp Φ.symm.contMDiff) fun _ => hθ1 _

/-- Property: orientation preserving diffeomorphisms carry the structures with torsion first Chern
class to those with torsion first Chern class. -/
theorem hasTorsionChernClass_iff_of_isCarriedBy (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    (hs : IsCarriedBy Φ s s') : HasTorsionChernClass o' s' ↔ HasTorsionChernClass o s :=
  ⟨HasTorsionChernClass.of_isCarriedBy Φ hΦ hs,
    HasTorsionChernClass.of_isCarriedBy Φ.symm hΦ.diffeomorph_symm (IsCarriedBy.symm Φ hs)⟩

end Diffeomorphism

open SphereCircleModel Manifold3.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Example with first Betti number one: on `S² × S¹` the class of the frame is torsion. -/
theorem hasTorsionChernClass_frameClass :
    HasTorsionChernClass SphereCircleModel.orientation SphereCircleModel.frameClass := by
  intro e he u hu θ ho hus hsm hθ hθ1
  borelize Space
  have : LocallyConnectedSpace Space :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) Space
  have hv := SmoothEulerStructure.isRelativeVectorField_frame
    SphereCircleModel.isLocalFrameOn_frame 0
  unfold SeibergWitten.IsTuraevClass.degree
  rw [SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_homologous _ he ho hθ hθ1 hsm hu.2.1
      (SphereCircleModel.contMDiff_frame 0) hv.2.1 (Quotient.exact hus),
    SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_frames _ he ho
      SphereCircleModel.isLocalFrameOn_frame (fun _ => rfl) hθ hθ1
      (SphereCircleModel.contMDiff_frame 0) hv.2.1]
  exact SeibergWitten.integral_wedgeOne_halfChernForm_of_direction_const _
    SphereCircleModel.isLocalFrameOn_frame _ _ (Pi.single 0 1) fun y => congrFun
      (SeibergWitten.direction_frame_eq SphereCircleModel.isLocalFrameOn_frame 0) y

/-- Non-example: the class of the radial field of `S² × S¹`, of Euler number two on the sphere, is
not torsion. -/
theorem not_hasTorsionChernClass_radialClass :
    ¬ HasTorsionChernClass SphereCircleModel.orientation radialClass := fun h => by
  have := h SphereCircleModel.frame SphereCircleModel.isLocalFrameOn_frame radialField _
    (circlePow 1) (fun _ => rfl) rfl contMDiff_radialField (contMDiff_circlePow 1)
    (fun p => Circle.norm_coe _)
  rw [FloerAnalysis.SpinAdmissible.degree_circlePow_radialField] at this
  norm_num at this

/-- Example: the class counts, not the form.  A structure with torsion first Chern class contains
fields whose Chern form is not zero. -/
theorem exists_halfChernForm_ne_zero : ∃ (u : (p : Space) → TangentSpace (𝓡 3) p)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
    HasTorsionChernClass SphereCircleModel.orientation (Manifold.VectorFieldClass.mk u hu) ∧
      SeibergWitten.IsHalfChernClass.halfChernForm SphereCircleModel.isLocalFrameOn_frame u ≠ 0 :=
  ⟨tiltedField 0, isRelativeVectorField_tiltedField 0,
    (mk_tiltedField 0).symm ▸ hasTorsionChernClass_frameClass, halfChernForm_tiltedField_ne_zero⟩

/-- So the two classes differ. -/
theorem frameClass_ne_radialClass : SphereCircleModel.frameClass ≠ radialClass := fun h =>
  not_hasTorsionChernClass_radialClass (h ▸ hasTorsionChernClass_frameClass)

end Torsion

section Carried

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {Y' : Type} [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']

/-- Example: the identity carries every structure to itself. -/
theorem isCarriedBy_id (s : Manifold.VectorFieldClass (𝓡 3) Y) : IsCarriedBy id s s := by
  induction s using Quotient.ind with
  | _ u =>
    refine ⟨u.1, u.2, u.1, u.2, rfl, rfl, fun q => ?_⟩
    simp [mfderiv_id]

/-- The identity carries a structure to no other. -/
theorem eq_of_isCarriedBy_id {s s' : Manifold.VectorFieldClass (𝓡 3) Y}
    (h : IsCarriedBy (id : Y → Y) s s') : s = s' := by
  obtain ⟨u, hu, u', hu', rfl, rfl, huu'⟩ := h
  obtain rfl : u' = u := funext fun q => by simpa [mfderiv_id] using huu' q
  rfl

/-- Property: a diffeomorphism carries every structure to exactly one. -/
theorem existsUnique_isCarriedBy (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
    (s : Manifold.VectorFieldClass (𝓡 3) Y) : ∃! s', IsCarriedBy Φ s s' := by
  obtain ⟨s', hs'⟩ := exists_isCarriedBy Φ s
  exact ⟨s', hs', fun _ h => IsCarriedBy.eq Φ h hs'⟩

/-- Property: compositions compose. -/
theorem isCarriedBy_comp {Y'' : Type} [TopologicalSpace Y'']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y''] [IsManifold (𝓡 3) ∞ Y'']
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (Ψ : Y' ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'') {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'} {s'' : Manifold.VectorFieldClass (𝓡 3) Y''}
    (h : IsCarriedBy Φ s s') (h' : IsCarriedBy Ψ s' s'') : IsCarriedBy (Φ.trans Ψ) s s'' := by
  obtain ⟨u, hu, u', hu', hs, hs', hq⟩ := h
  refine ⟨u, hu, _, isRelativeVectorField_pushField Ψ hu', hs,
    mk_pushField_eq_of_isCarriedBy Ψ h' hu' hs', fun q => ?_⟩
  have hc := mfderiv_comp_apply (f := Φ) (g := Ψ) q (Ψ.mdifferentiable (by simp) _)
    (Φ.mdifferentiable (by simp) q) (u q)
  refine (pushField_diffeomorph_apply Ψ u' (Φ q)).trans ?_
  rw [hq q]
  exact hc.symm

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

open SphereCircleModel Manifold3.SphereCircle in
/-- Non-example: the identity of `S² × S¹` does not carry the class of the frame to that of the
radial field. -/
theorem not_isCarriedBy_radialClass :
    ¬ IsCarriedBy (id : SphereCircleModel.Space → SphereCircleModel.Space)
      SphereCircleModel.frameClass radialClass := fun h =>
  frameClass_ne_radialClass (eq_of_isCarriedBy_id h)

end Carried

end FloerAnalysis.TorsionStructureSanity

end
