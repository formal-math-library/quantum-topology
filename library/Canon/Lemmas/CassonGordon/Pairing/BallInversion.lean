/-
The reflection of a punctured ball in its middle sphere.
-/
import Canon.Lemmas.CassonGordon.Model.PolarBall
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The inversion of a punctured ball

In the polar coordinates `(u, t)` of the punctured ball of radius `r` the inversion is
`(u, t) ↦ (u, -t)`: stretch to the punctured space, invert in the unit sphere, shrink back.  It is
smooth, commutes with linear isometries and reverses the orientation.

## Main definitions and results

* `CassonGordon.ballInversion`, `CassonGordon.ballInversion_polarBall`.
* `CassonGordon.preservesAt_neg_ballInversion`: it reverses the orientation.
-/

open Set Metric Real Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {Γ : Type} [CommGroup Γ]
  {R : Γ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))} {r : ℝ}

/-- The inversion of the punctured ball of radius `r`. -/
def ballInversion (r : ℝ) (w : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  shrink r (EuclideanGeometry.inversion 0 1 (stretch r w))

/-- The inversion of the space on a point `e^t u`. -/
theorem inversion_polarPoint (p : RotSphere R × ℝ) :
    EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1 (polarPoint p) =
      polarPoint (p.1, -p.2) := by
  have h := (exp_pos p.2).ne'
  simp only [EuclideanGeometry.inversion_def, dist_zero_right, norm_polarPoint, vsub_eq_sub,
    sub_zero, vadd_eq_add, add_zero]
  rw [polarPoint, polarPoint, smul_smul, exp_neg]
  congr 1
  field_simp

/-- In polar coordinates the inversion changes the sign of the time. -/
theorem ballInversion_polarBall (hr : 0 < r) (p : RotSphere R × ℝ) :
    ballInversion r (polarBall hr p) = polarBall hr (p.1, -p.2) := by
  rw [ballInversion, stretch_polarBall, inversion_polarPoint, shrink_polarPoint hr]

/-- A stretched point of the punctured ball is not the origin. -/
theorem stretch_ne_zero (w : puncturedBall r) :
    stretch r (w : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
  smul_ne_zero (inv_ne_zero (sub_pos.2 (norm_mem_Ioo w).2).ne') (mem_puncturedBall.1 w.2).2

/-- The inversion of the space keeps the origin out. -/
theorem inversion_ne_zero {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1 v ≠ 0 := by
  simpa [EuclideanGeometry.inversion_eq_center'] using hv

/-- Shrinking and stretching are inverse. -/
theorem stretch_shrink (hr : 0 < r) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    stretch r (shrink r v) = v := by
  obtain ⟨p, rfl⟩ := exists_polarPoint_eq
    (R := (1 : Unit →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)))) hv
  rw [shrink_polarPoint hr, stretch_polarBall]

/-- A shrunk point is in the punctured ball. -/
theorem shrink_mem (hr : 0 < r) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    shrink r v ∈ puncturedBall r := by
  obtain ⟨p, rfl⟩ := exists_polarPoint_eq
    (R := (1 : Unit →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)))) hv
  rw [shrink_polarPoint hr]
  exact (polarBall hr p).2

/-- Stretching and shrinking are inverse. -/
theorem shrink_stretch (w : puncturedBall r) :
    shrink r (stretch r (w : EuclideanSpace ℝ (Fin 4))) = w := by
  have hr : 0 < r := (norm_mem_Ioo w).1.trans (norm_mem_Ioo w).2
  obtain ⟨p, rfl⟩ := (polarBall
    (R := (1 : Unit →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)))) hr).surjective w
  rw [stretch_polarBall, shrink_polarPoint hr]

/-- The inversion keeps the punctured ball. -/
theorem ballInversion_mem (w : puncturedBall r) :
    ballInversion r (w : EuclideanSpace ℝ (Fin 4)) ∈ puncturedBall r :=
  shrink_mem ((norm_mem_Ioo w).1.trans (norm_mem_Ioo w).2) (inversion_ne_zero (stretch_ne_zero w))

/-- The inversion is smooth on the punctured ball. -/
theorem contDiffAt_ballInversion (w : puncturedBall r) :
    ContDiffAt ℝ ∞ (ballInversion r) (w : EuclideanSpace ℝ (Fin 4)) :=
  have h : ContDiffAt ℝ ∞ (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (stretch r (w : EuclideanSpace ℝ (Fin 4))) :=
    contDiffAt_const.inversion contDiffAt_const contDiffAt_id (stretch_ne_zero w)
  have h' : ContDiffAt ℝ ∞
      (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1 ∘ stretch r)
      (w : EuclideanSpace ℝ (Fin 4)) :=
    ContDiffAt.comp (f := stretch r) (g := EuclideanGeometry.inversion 0 1) _ h
      (contDiffAt_stretch w)
  ContDiffAt.comp (g := shrink r)
    (f := EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1 ∘ stretch r) _
    (contDiffAt_shrink r (inversion_ne_zero (stretch_ne_zero w))) h'

/-- The inversion commutes with linear isometries. -/
theorem ballInversion_map (f : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (w : EuclideanSpace ℝ (Fin 4)) : ballInversion r (f w) = f (ballInversion r w) := by
  simp [ballInversion, shrink, stretch, EuclideanGeometry.inversion_def, norm_smul]

/-- Shrinking is a local diffeomorphism off the origin. -/
theorem isLocalDiffeomorphAt_shrink (hr : 0 < r) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (shrink r) v := by
  let Ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)) ∞ :=
    { toFun := shrink r
      invFun := stretch r
      source := {z | z ≠ 0}
      target := puncturedBall r
      map_source' := fun _ hz => shrink_mem hr hz
      map_target' := fun w hw => stretch_ne_zero ⟨w, hw⟩
      left_inv' := fun _ hz => stretch_shrink hr hz
      right_inv' := fun w hw => shrink_stretch ⟨w, hw⟩
      open_source := isOpen_ne
      open_target := (puncturedBall r).isOpen
      contMDiffOn_toFun := fun _ hz =>
        (contDiffAt_shrink r hz).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := fun w hw =>
        (contDiffAt_stretch ⟨w, hw⟩).contMDiffAt.contMDiffWithinAt }
  exact ⟨Ψ, hv, fun _ _ => rfl⟩

/-- **The inversion of the punctured ball reverses the orientation.** -/
theorem preservesAt_neg_ballInversion
    (oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))))) (w : puncturedBall r) :
    (Orientation.ofModel (𝓡 4) oE).PreservesAt (-(Orientation.ofModel (𝓡 4) oE))
      (ballInversion r) (w : EuclideanSpace ℝ (Fin 4)) := by
  set o := Orientation.ofModel (𝓡 4) oE
  have hr : 0 < r := (norm_mem_Ioo w).1.trans (norm_mem_Ioo w).2
  set v := stretch r (w : EuclideanSpace ℝ (Fin 4))
  have hv : v ≠ 0 := stretch_ne_zero w
  set x := EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1 v
  have hx : x ≠ 0 := inversion_ne_zero hv
  have hpre : IsPreconnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
    (isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0).isConnected.isPreconnected
  -- the sign of shrinking, and of stretching as its inverse
  have hd1 : MDifferentiableAt (𝓡 4) (𝓡 4) (stretch r) (w : EuclideanSpace ℝ (Fin 4)) :=
    (contDiffAt_stretch w).contMDiffAt.mdifferentiableAt (by simp)
  have hdv : MDifferentiableAt (𝓡 4) (𝓡 4) (shrink r) v :=
    (contDiffAt_shrink r hv).contMDiffAt.mdifferentiableAt (by simp)
  have hdx : MDifferentiableAt (𝓡 4) (𝓡 4) (shrink r) x :=
    (contDiffAt_shrink r hx).contMDiffAt.mdifferentiableAt (by simp)
  have hid : o.PreservesAt o (shrink r ∘ stretch r) (w : EuclideanSpace ℝ (Fin 4)) :=
    (Orientation.preservesAt_id o _).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((puncturedBall r).isOpen.mem_nhds w.2)
        fun z hz => (shrink_stretch ⟨z, hz⟩).symm)
  have hdi : MDifferentiableAt (𝓡 4) (𝓡 4)
      (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1) v :=
    mdifferentiableAt_inversion hv
  have hdc : MDifferentiableAt (𝓡 4) (𝓡 4)
      (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1 ∘ stretch r)
      (w : EuclideanSpace ℝ (Fin 4)) := MDifferentiableAt.comp (f := stretch r) _ hdi hd1
  rcases Orientation.forall_preservesAt_or_forall_neg o o (n := ∞) (by simp) hpre
      (fun z hz => isLocalDiffeomorphAt_shrink (r := r) hr hz) with hs | hs
  · have ht : o.PreservesAt o (stretch r) (w : EuclideanSpace ℝ (Fin 4)) :=
      Orientation.PreservesAt.of_comp_left (g := shrink r) (hs v hv) hid hdv hd1
    exact Orientation.PreservesAt.comp (hs x hx).neg
      (Orientation.PreservesAt.comp (f := stretch r)
        (Orientation.preservesAt_neg_inversion oE hv) ht hdi hd1)
      hdx hdc
  · have hs' : ∀ z ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))), (-o).PreservesAt o (shrink r) z :=
      fun z hz => Orientation.preservesAt_neg_left_iff.2 (hs z hz)
    have ht : o.PreservesAt (-o) (stretch r) (w : EuclideanSpace ℝ (Fin 4)) :=
      Orientation.PreservesAt.of_comp_left (g := shrink r) (hs' v hv) hid hdv hd1
    have hi : (-o).PreservesAt o
        (EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 4)) 1) v :=
      Orientation.preservesAt_neg_left_iff.2 (Orientation.preservesAt_neg_inversion oE hv)
    exact Orientation.PreservesAt.comp (hs x hx)
      (Orientation.PreservesAt.comp (f := stretch r) hi ht hdi hd1)
      hdx hdc

end CassonGordon
