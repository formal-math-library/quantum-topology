/-
Vectors of the old and of the new tube in the coordinates of the new solid tori.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Coordinates
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Frame

/-!
# Vectors of the boundary tori in the coordinates of the new solid tori

At corresponding points of the old tube and of a directed tube of the result of surgery the
surgery map carries the vector `(-γ - s α, w (β + α I))` to `(α, w' (β + γ I))`: radial vectors
stay radial and the longitude and the meridian change places.  On the boundary tori a field with
constant coordinates in either tube has constant coordinates in the new solid tori.

## Main results

* `Knot.Tube.mfderiv_surgery_tube`: the rule at corresponding points.
* `Knot.Tube.SpaceReading.coordField_solidTubes`: coordinates of a vector of the directed tube.
* `Knot.Tube.SpaceReading.coordField_of_tube`: coordinates of a field carried by the surgery.
-/

noncomputable section

open scoped Manifold ContDiff Real ComplexConjugate
open Set Function Metric Canon

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Link (𝓡 3) M n} {T' : Tube K} {s : Fin n → ℤ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The surgery map on vectors at corresponding points of the two tubes.** -/
theorem mfderiv_surgery_tube
    (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
    (j : Fin n) (t a θ α β γ : ℝ)
    (hφ : MDifferentiableAt (𝓡 3) (𝓡 3) φ
      (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)))) :
    (mfderiv (𝓡 3) (𝓡 3) φ
        (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j)
          (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))
          (-γ - (s j : ℝ) * α, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I) *
            ((β : ℂ) + (α : ℂ) * Complex.I))) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I))
        (α, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I) * ((β : ℂ) + (γ : ℂ) * Complex.I)) := by
  let A : ℝ → ℝ × ℂ := fun x => (t + x * α,
    Complex.exp (((a + x * β : ℝ) : ℂ) + ((θ + x * γ : ℝ) : ℂ) * Complex.I))
  let B : ℝ → ℝ × ℂ := fun x => (-(θ + x * γ) - (s j : ℝ) * (t + x * α),
    Complex.exp (((a + x * β : ℝ) : ℂ) + ((t + x * α : ℝ) : ℂ) * Complex.I))
  have hlin : ∀ c d : ℝ, HasDerivAt (fun x : ℝ => c + x * d) d 0 := fun c d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have hexp : ∀ c d : ℝ, HasDerivAt
      (fun x : ℝ => Complex.exp (((a + x * β : ℝ) : ℂ) + ((c + x * d : ℝ) : ℂ) * Complex.I))
      (Complex.exp ((a : ℂ) + (c : ℂ) * Complex.I) * ((β : ℂ) + (d : ℂ) * Complex.I)) 0 :=
    fun c d => by
      simpa using (((hlin a β).ofReal_comp).add
        (((hlin c d).ofReal_comp).mul_const Complex.I)).cexp
  have hA : HasDerivAt A
      (α, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I) * ((β : ℂ) + (γ : ℂ) * Complex.I)) 0 :=
    (hlin t α).prodMk (hexp θ γ)
  have hB : HasDerivAt B (-γ - (s j : ℝ) * α,
      Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I) * ((β : ℂ) + (α : ℂ) * Complex.I)) 0 := by
    exact ((hlin θ γ).neg.sub ((hlin t α).const_mul (s j : ℝ))).prodMk (hexp t α)
  have eA : A 0 = (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) := by simp [A]
  have eB : B 0 = (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)) := by
    simp [B]
  have hT' := ((T'.contMDiff_self j).mdifferentiableAt (x := A 0) (by simp)).hasMFDerivAt
  have hT := ((T.contMDiff_self j).mdifferentiableAt (x := B 0) (by simp)).hasMFDerivAt
  have hφ' : HasMFDerivAt (𝓡 3) (𝓡 3) φ (T j (B 0)) (mfderiv (𝓡 3) (𝓡 3) φ (T j (B 0))) :=
    (eB.symm ▸ hφ : MDifferentiableAt (𝓡 3) (𝓡 3) φ (T j (B 0))).hasMFDerivAt
  have h1 := HasMFDerivAt.comp (0 : ℝ) hT' hA.hasFDerivAt.hasMFDerivAt
  have h2 := HasMFDerivAt.comp (0 : ℝ) (HasMFDerivAt.comp (B 0) hφ' hT) hB.hasFDerivAt.hasMFDerivAt
  rw [show (fun q => T' j q) ∘ A = (φ ∘ T j) ∘ B from funext fun x => hs j _ _ _] at h1
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) (1 : ℝ)
  rw [eA, eB] at h3
  have h4 : (mfderiv (𝓡 3) (𝓡 3) φ _
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) _ ((1 : ℝ) • (-γ - (s j : ℝ) * α,
        Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I) * ((β : ℂ) + (α : ℂ) * Complex.I)))) :
      EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) _ ((1 : ℝ) • (α,
        Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I) * ((β : ℂ) + (γ : ℂ) * Complex.I))) := h3
  rw [one_smul, one_smul] at h4
  exact h4

namespace SpaceReading

variable (S : T.SpaceReading)

/-- The coordinates of a vector of the directed tube at a point of a new solid torus. -/
theorem coordField_solidTubes {o : ManifoldOrientation (𝓡 3) M}
    (g : S.link.toLink.IsSurgeryGluing o S.tube (φ ∘ S.toDiffeo.symm) (S.solidTubes T' s))
    (j : Fin n) (t : ℝ) (z : ℂ) (α : ℝ) (η : ℂ) {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : (X (T' j (2 * π * t, discPoint (s j) t z)) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) (2 * π * t, discPoint (s j) t z)
        (α, discPoint (s j) t z * η)) :
    Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j)) X (t, z) =
      FieldDegree.vec (α / (2 * π)) (z * solidCoeff (s j) z α η) := by
  have e : S.solidTubes T' s (S.index j) =
      fun p => T'.compress j (flipChange (s j) p) := by
    funext p
    rw [solidTubes, Equiv.symm_apply_apply]
  refine Link.IsSurgeryGluing.coordField_eq g ?_
  rw [e]
  exact (congrArg (fun q => (X q : EuclideanSpace ℝ (Fin 3)))
    (congrFun (compress_flipChange T' j (s j)) (t, z))).trans
    (hX.trans (mfderiv_compress_flipChange T' j (s j) t z α η).symm)

/-- The surgery map is a local diffeomorphism on the exterior of the tube. -/
theorem isLocalDiffeomorphAt_surgery {o : ManifoldOrientation (𝓡 3) M}
    (g : S.link.toLink.IsSurgeryGluing o S.tube (φ ∘ S.toDiffeo.symm) (S.solidTubes T' s))
    {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hq : q ∈ T.exterior) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ q := by
  have hmem : S.toDiffeo q ∉ S.link.toLink.sphereImage := by
    rintro ⟨x, hx, e⟩
    obtain ⟨i, b, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, rfl⟩ := S.index.surjective i
    rw [Knot.toSphereThree_eq_stereoInv, ← S.hasTubeFramings.1.core, S.stereoInv_tube,
      compressDisc_zero] at e
    exact hq (mem_iUnion.2 ⟨j, _, ⟨mem_univ _, mem_ball_self one_pos⟩, S.toDiffeo.injective e⟩)
  rw [show φ = (φ ∘ S.toDiffeo.symm) ∘ S.toDiffeo from
    funext fun x => congrArg φ (S.toDiffeo.symm_apply_apply x).symm]
  exact (S.toDiffeo.isLocalDiffeomorph q).comp (hg := g.exterior_localDiffeomorph _ hmem)

/-- Points of the boundary tori lie in the exterior. -/
theorem apply_mem_exterior (j : Fin n) (x : ℝ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    T j (x, w) ∈ T.exterior := fun h => by
  obtain ⟨i, ⟨b, z⟩, ⟨-, hz⟩, e⟩ := mem_iUnion.1 h
  rw [mem_ball_zero_iff, (T.injective e).2.1] at hz
  exact absurd hz (not_lt.2 hw)

/-- **A field with constant coordinates on the boundary tori of the old tube, carried by the
surgery, has constant coordinates on those of the new solid tori.** -/
theorem coordField_of_tube {o : ManifoldOrientation (𝓡 3) M}
    (g : S.link.toLink.IsSurgeryGluing o S.tube (φ ∘ S.toDiffeo.symm) (S.solidTubes T' s))
    (hs : ∀ (j : Fin n) (t a θ : ℝ), T' j (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (T j (-θ - (s j : ℝ) * t, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
    {Y : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hXY : ∀ y ∈ T.exterior,
      (X (φ y) : EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ y (Y y))
    (j : Fin n) (α β γ : ℝ)
    (hY : ∀ (x : ℝ) (w : ℂ), ‖w‖ = 1 → (Y (T j (x, w)) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (x, w)
        (-γ - (s j : ℝ) * α, w * ((β : ℂ) + (α : ℂ) * Complex.I)))
    (t : ℝ) {z : ℂ} (hz : ‖z‖ = 1 / 8) :
    Link.IsSurgeryGluing.coordField (S.solidTubes T' s (S.index j)) X (t, z) =
      FieldDegree.vec (α / (2 * π))
        (z * solidCoeff (s j) z α ((β : ℂ) + (γ : ℂ) * Complex.I)) := by
  have hw : ‖discPoint (s j) t z‖ = 1 := by rw [norm_discPoint, hz, compressRadius_eighth]
  have hexp : Complex.exp (((0 : ℝ) : ℂ) + (Complex.arg (discPoint (s j) t z) : ℂ) * Complex.I) =
      discPoint (s j) t z := by
    have h := Complex.norm_mul_exp_arg_mul_I (discPoint (s j) t z)
    rw [hw, Complex.ofReal_one, one_mul] at h
    rw [Complex.ofReal_zero, zero_add, h]
  refine S.coordField_solidTubes g j t z α _ ?_
  set w := discPoint (s j) t z
  have he : ‖Complex.exp (((0 : ℝ) : ℂ) + ((2 * π * t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    simp [Complex.norm_exp]
  have hmem := apply_mem_exterior (T := T) j (-Complex.arg w - (s j : ℝ) * (2 * π * t)) he.ge
  have h := mfderiv_surgery_tube hs j (2 * π * t) 0 (Complex.arg w) α β γ
    ((S.isLocalDiffeomorphAt_surgery g hmem).contMDiffAt.mdifferentiableAt (by simp))
  rw [← hY _ _ he, ← hXY _ hmem, hexp] at h
  rw [← h, ← hs, hexp]

end SpaceReading

end Knot.Tube
