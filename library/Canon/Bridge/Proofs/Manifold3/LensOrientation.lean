import Canon.Bridge.Proofs.Manifold3.LensKnot
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.SphereOrientation

/-!
# Orientations of cyclic quotients of the three-sphere

A rotation `(z, w) ↦ (a z, b w)` of the sphere of `ℂ²` is the square of another, so it preserves
every orientation of the sphere, and an orientation of the sphere goes down to a manifold which
is a quotient of the sphere by rotations.

## Main result

* `Manifold3.ComplexSphere.nonempty_manifoldOrientation_of_rot`
-/

noncomputable section

open Set Metric Filter Topology Canon
open scoped Manifold ContDiff

namespace Manifold3.ComplexSphere

attribute [local instance] fact_finrank_real

/-- The unit sphere of `ℂ²` has an orientation, that of the sphere of `ℝ⁴`. -/
theorem nonempty_manifoldOrientation :
    Nonempty (ManifoldOrientation (𝓡 3) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : ∀ i, ContDiff ℝ ∞ fun x : EuclideanSpace ℂ (Fin 2) => x i := fun i =>
    ((EuclideanSpace.proj i : _ →L[ℂ] ℂ).restrictScalars ℝ).contDiff
  have h₁ : ContMDiff (𝓡 3) (𝓡 3) ∞ AxisLink.toThree := by
    have h : ContDiff ℝ ∞ AxisLink.toFour := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact Complex.reCLM.contDiff.comp (hc 1)
      · exact Complex.imCLM.contDiff.comp (hc 1)
      · exact Complex.imCLM.contDiff.comp (hc 0)
      · exact Complex.reCLM.contDiff.comp (hc 0)
    exact (h.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere fun x =>
      (AxisLink.toThree x).2
  have h₂ : ContMDiff (𝓡 3) (𝓡 3) ∞ AxisLink.toThree.symm := by
    have h : ContDiff ℝ ∞ AxisLink.ofFour := by
      refine (PiLp.contDiff_toLp (𝕜 := ℝ)).comp (contDiff_pi.2 fun i => ?_)
      have hr : ∀ j, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => (y j : ℂ) := fun j =>
        Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
      fin_cases i
      · exact (hr 3).add ((hr 2).mul contDiff_const)
      · exact (hr 0).add ((hr 1).mul contDiff_const)
    exact (h.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere fun x =>
      (AxisLink.toThree.symm x).2
  let Φ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ UnitSphere 3 :=
    ⟨AxisLink.toThree.toEquiv, h₁, h₂⟩
  exact ⟨(ManifoldOrientation.sphere 3).comap Φ (Φ.contMDiff.of_le (by simp))
    fun x => bijective_differential (Φ.isLocalDiffeomorph x) (by simp)⟩

/-- The differentials of a rotation are bijective. -/
theorem bijective_differential_rot (a b : Circle)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Function.Bijective (differential (𝓡 3) (𝓡 3) (rot a b) x) := by
  let Φ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨⟨rot a b, rot a⁻¹ b⁻¹, fun y => by rw [← rot_mul]; simp, fun y => by rw [← rot_mul]; simp⟩,
      (contMDiff_rot a b).of_le le_top, (contMDiff_rot a⁻¹ b⁻¹).of_le le_top⟩
  exact bijective_differential (n := ∞) (Φ.isLocalDiffeomorph x) (by simp)

/-- Rotations preserve orientations: they are squares of rotations. -/
theorem isOrientationPreserving_rot
    (o : ManifoldOrientation (𝓡 3) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) (a b : Circle) :
    IsOrientationPreserving o o (rot a b) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨t, rfl⟩ := Circle.exp_surjective b
  let g : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    rot (Circle.exp (s / 2)) (Circle.exp (t / 2))
  have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g := (contMDiff_rot _ _).of_le le_top
  have hgd : MDifferentiable (𝓡 3) (𝓡 3) g := hg.mdifferentiable (by simp)
  have heq : g ∘ g = rot (Circle.exp s) (Circle.exp t) := by
    funext x
    refine (rot_eq_iff.2 ⟨?_, ?_⟩).symm <;>
      simp only [g, Function.comp_apply, rot_zero, rot_one, ← mul_assoc, ← Circle.coe_mul,
        ← Circle.exp_add, add_halves]
  have hb : ∀ x, Function.Bijective (differential (𝓡 3) (𝓡 3) g x) :=
    bijective_differential_rot _ _
  rw [← heq]
  have hc := connectedSpace
  by_cases h : ∃ x, PreservesOrientationAt o o g x
  · obtain ⟨x, hx⟩ := h
    have hp : IsOrientationPreserving o o g := fun y => hx.of_isPreconnected isPreconnected_univ
      (fun z _ => (hg.of_le (by simp)) z) (fun z _ => hb z) (mem_univ x) (mem_univ y)
    exact hp.comp hp hgd hgd
  · have hr : IsOrientationPreserving o (-o) g := fun x =>
      (preservesOrientationAt_or_neg (hb x)).resolve_left fun h' => h ⟨x, h'⟩
    have hr' : IsOrientationPreserving (-o) o g := by
      have := isOrientationPreserving_neg_neg_iff.2 hr
      rwa [neg_neg] at this
    exact hr'.comp hr hgd hgd

/-- **A quotient of the sphere by rotations is orientable.** -/
theorem nonempty_manifoldOrientation_of_rot {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} (hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π)
    (hs : Function.Surjective π)
    (hfib : ∀ x y, π x = π y → ∃ a b, rot a b x = y ∧ ∀ z, π (rot a b z) = π z) :
    Nonempty (ManifoldOrientation (𝓡 3) M) := by
  obtain ⟨o⟩ := nonempty_manifoldOrientation
  have hb : ∀ x, Function.Bijective (differential (𝓡 3) (𝓡 3) π x) := fun x =>
    bijective_differential (hπ x) (by simp)
  have hπd : MDifferentiable (𝓡 3) (𝓡 3) π := hπ.mdifferentiable (by simp)
  let p := fun y => pushOrientation (LinearEquiv.ofBijective
    (differential (𝓡 3) (𝓡 3) π (Function.surjInv hs y)).toLinearMap (hb _))
      (o.orient (Function.surjInv hs y))
  have hp : ∀ x, PreservesOrientation (differential (𝓡 3) (𝓡 3) π x).toLinearMap (o.orient x)
      (p (π x)) := fun x => by
    obtain ⟨a, b, hab, hinv⟩ := hfib x _ (Function.surjInv_eq hs (π x)).symm
    have hrd : MDifferentiableAt (𝓡 3) (𝓡 3) (rot a b) x :=
      (contMDiff_rot a b).mdifferentiable (by simp) x
    have hd : differential (𝓡 3) (𝓡 3) π x =
        (differential (𝓡 3) (𝓡 3) π (rot a b x)).comp (differential (𝓡 3) (𝓡 3) (rot a b) x) := by
      rw [← differential_comp (hπd _) hrd, show π ∘ rot a b = π from funext hinv]
    rw [hd, ContinuousLinearMap.toLinearMap_comp]
    have h' : PreservesOrientation (differential (𝓡 3) (𝓡 3) π (rot a b x)).toLinearMap
        (o.orient (rot a b x)) (p (π x)) := by
      rw [hab]
      exact preservesOrientation_push _ _
    exact (isOrientationPreserving_rot o a b x).comp h'
  refine ⟨ManifoldOrientation.ofMap (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) p
    fun z => ⟨o, π, Function.surjInv hs z, Function.surjInv_eq hs z,
      (hπ.contMDiff.of_le (by simp)) _, (hπ.isLocalHomeomorph.map_nhds_eq _).ge,
      Filter.Eventually.of_forall hp⟩⟩

end Manifold3.ComplexSphere

end
