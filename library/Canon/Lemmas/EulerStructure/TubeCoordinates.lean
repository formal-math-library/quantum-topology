/-
Vector fields in the coordinates of a tube.
-/
import Canon.Lemmas.EulerStructure.TubeProfile
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.TangentPullback

/-!
# Vector fields in the coordinates of a tube

A tube about a link turns a vector field near the link into a function with values in `ℝ × ℂ`.

* `Knot.Tube.coords`: the coordinates of a field.
* `Knot.Tube.continuousOn_coords`: they are continuous.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L) (i : Fin n)
  {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The coordinates in the tube of the field `u` at the point `T i p`. -/
def coords (u : ∀ x : M, TangentSpace (𝓡 3) x) (p : ℝ × ℂ) : ℝ × ℂ :=
  (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p).inverse (u (T i p))

/-- The differential of a tube as a linear equivalence. -/
def derivEquiv (p : ℝ × ℂ) : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p
  (LinearEquiv.ofBijective D.toLinearMap (T.mfderiv_self_bijective i p)).toContinuousLinearEquiv

/-- The coordinates through the linear equivalence. -/
theorem coords_eq_symm (p : ℝ × ℂ) :
    T.coords i u p = (T.derivEquiv i p).symm (u (T i p)) := by
  show ((T.derivEquiv i p : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3))).inverse _ = _
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

/-- The coordinates give the vector back. -/
theorem mfderiv_coords (p : ℝ × ℂ) :
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p (T.coords i u p) :
      EuclideanSpace ℝ (Fin 3)) = u (T i p) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, T.coords_eq_symm i p]
  exact (T.derivEquiv i p).apply_symm_apply _

/-- The coordinates of the image of a vector are that vector. -/
theorem coords_of_eq {p v : ℝ × ℂ}
    (h : u (T i p) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p v) : T.coords i u p = v := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  rw [T.coords_eq_symm i p, h]
  exact (T.derivEquiv i p).symm_apply_apply v

/-- The coordinates vanish exactly on the zero vector. -/
theorem coords_eq_zero_iff {p : ℝ × ℂ} : T.coords i u p = 0 ↔ u (T i p) = 0 := by
  rw [T.coords_eq_symm i p]
  exact (T.derivEquiv i p).symm.map_eq_zero_iff

/-- The coordinates are periodic along the core. -/
theorem coords_add_int_mul (t : ℝ) (k : ℤ) (w : ℂ) :
    T.coords i u (t + k * (2 * Real.pi), w) = T.coords i u (t, w) := by
  refine T.coords_of_eq i ?_
  rw [T.mfderiv_add_int_mul i t k w, T.mfderiv_coords, T.apply_add_int_mul]

/-- The coordinates of a family of fields along a map are continuous. -/
theorem continuousOn_coords [IsManifold (𝓡 3) ∞ M] {X : Type*} [TopologicalSpace X] {S : Set X}
    {p : X → ℝ × ℂ} {F : X → ∀ x : M, TangentSpace (𝓡 3) x} (hp : ContinuousOn p S)
    (hF : ContinuousOn (fun z => (⟨T i (p z), F z (T i (p z))⟩ : TangentBundle (𝓡 3) M)) S) :
    ContinuousOn (fun z => T.coords i (F z) (p z)) S := by
  have h := Manifold.continuousOn_inverse_mfderiv (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓡 3)
    (f := T i) (γ := p) (σ := fun z => F z (T i (p z)))
    (fun a _ => ((T.contMDiff_self i).of_le (by simp)).contMDiffAt)
    (fun a _ => Manifold.isInvertible_mfderiv_of_bijective (T.mfderiv_self_bijective i (p a))) hp hF
  exact ((continuous_snd.comp
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).continuous).comp_continuousOn h :)

end Knot.Tube
