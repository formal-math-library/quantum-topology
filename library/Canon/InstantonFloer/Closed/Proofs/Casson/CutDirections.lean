/-
The directions in which the values on the cuts move with given velocities.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.VelocityFields
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.CutValueDirection

/-!
# Directions of the values on the cuts

For parameters whose values on the cuts are unit quaternions times exponentials of imaginary parts
of small quaternions, there are directions, linear in a tuple of velocities and continuous in the
parameter, in which the tuples of values move with these velocities translated from the left: the
two halves of the slots of the surface move the two sides and fix the time and the times.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_directions`: one side.
* `FarTopology.InstantonClosed.Casson.exists_slotDirections`: both sides, on the slots.
-/

open Set Filter Topology InstantonFloer.Closed Canon.CassonHeegaard
open scoped Quaternion ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {Q : Type*} [TopologicalSpace Q] {g : ℕ}

/-- The exponential of an imaginary part is a unit. -/
theorem norm_exp_im (X : ℍ[ℝ]) : ‖NormedSpace.exp X.im‖ = 1 := by
  have h := Quaternion.normSq_exp X.im
  rw [Quaternion.re_im, NormedSpace.exp_zero, one_pow, Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (NormedSpace.exp X.im)]

/-- The imaginary part is not larger than the quaternion. -/
theorem norm_im_le (X : ℍ[ℝ]) : ‖X.im‖ ≤ ‖X‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
    ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', Quaternion.normSq_def']
  simp [sq_nonneg]

/-- **The directions of one side**: along the lines in them the tuples of values move with the
given velocities. -/
theorem exists_directions {X : Q → Fin g → ℍ[ℝ]} (hX : Continuous X)
    (hn : ∀ q i, ‖X q i‖ < 1) :
    ∃ L : Q → (Fin g × Fin 3 → ℝ) →ₗ[ℝ] (Fin g → ℍ[ℝ]), (∀ f, Continuous fun q => L q f) ∧
      ∀ (q : Q) (f : Fin g × Fin 3 → ℝ) (a : Fin g → ℍ[ℝ]), (∀ i, ‖a i‖ = 1) →
        ∀ t : ℝ → SUTwoTuple (Fin g), (∀ r i, (t r i : Matrix (Fin 2) (Fin 2) ℂ) =
          Quaternion.toMatrix (a i * NormedSpace.exp (X q i + r • L q f i).im)) →
          HasTangents t ∧ velocity t = f := by
  obtain ⟨L, hLc, hL⟩ := exists_valueDirection
  have hmem : ∀ q i, (X q i).im.re = 0 ∧ ‖(X q i).im‖ < 1 := fun q i =>
    ⟨Quaternion.re_im _, (norm_im_le _).trans_lt (hn q i)⟩
  let D : Q → (Fin g × Fin 3 → ℝ) →ₗ[ℝ] (Fin g → ℍ[ℝ]) := fun q =>
    LinearMap.pi fun i => (L (X q i).im).toLinearMap ∘ₗ imQuaternion ∘ₗ
      LinearMap.funLeft ℝ ℝ (fun l : Fin 3 => (i, l))
  refine ⟨D, fun f => continuous_pi fun i => ?_, fun q f a ha t ht => ?_⟩
  · exact ((hLc.comp_continuous
      (Quaternion.continuous_im.comp ((continuous_apply i).comp hX)) fun q => hmem q i).clm_apply
      continuous_const)
  set ζ : Fin g → ℍ[ℝ] := fun i => imQuaternion fun l => f (i, l)
  have hζ : ∀ i, (ζ i).re = 0 := fun i => rfl
  have hu : ∀ (r : ℝ) i, a i * NormedSpace.exp (X q i + (r : ℝ) • D q f i).im ∈ unitary ℍ[ℝ] :=
    fun r i => by
    have h1 : ‖a i * NormedSpace.exp (X q i + r • D q f i).im‖ = 1 := by
      rw [norm_mul, ha i, norm_exp_im, one_mul]
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩
    · rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h1]; simp
    · rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h1]; simp
  set u : ℝ → Fin g → unitary ℍ[ℝ] := fun r i => ⟨_, hu r i⟩
  have htu : t = fun r i => unitaryMatrix (u r i) :=
    funext fun r => funext fun i => Subtype.ext (ht r i)
  have hd : ∀ i, HasDerivAt (fun r => (u r i : ℍ[ℝ])) ((u 0 i : ℍ[ℝ]) * ζ i) 0 := fun i => by
    obtain ⟨hre, h⟩ := hL _ (hmem q i).1 (hmem q i).2 (ζ i) (hζ i)
    have h' : HasDerivAt (fun r : ℝ => a i * NormedSpace.exp ((X q i).im + r • D q f i).im)
        (a i * (NormedSpace.exp (X q i).im * ζ i)) 0 := h.const_mul (a i)
    refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
    · show a i * NormedSpace.exp (X q i + r • D q f i).im = _
      congr 2
    · show _ = a i * NormedSpace.exp (X q i + (0 : ℝ) • D q f i).im * ζ i
      rw [zero_smul, add_zero, mul_assoc]
  subst htu
  refine ⟨fun i => ⟨_, hasTangent_unitaryMatrix (hd i)⟩, funext fun ⟨i, l⟩ => ?_⟩
  have key : ∀ v : Fin 3 → ℝ, imCoords (imQuaternion v) = v := fun v => by
    funext k
    fin_cases k <;> rfl
  have h := congrArg imCoords (velocity_unitaryMatrix_eq hζ hd i)
  simp only [ζ, key] at h
  exact congrFun h l

variable {N : ℕ}

/-- **The directions on the slots**: the halves of a vector of the slots move the two sides, and
the time and the times of the layers stay. -/
theorem exists_slotDirections {θ : Q → ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)}
    (hθ : Continuous θ) (hU : ∀ q i, ‖(θ q).2.1 i‖ < 1) (hV : ∀ q i, ‖(θ q).2.2.1 i‖ < 1) :
    ∃ L : Q → Slots g →ₗ[ℝ] ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ),
      (∀ f, Continuous fun q => L q f) ∧
      (∀ q f (r : ℝ), (θ q + r • L q f).1 = (θ q).1 ∧
        (θ q + r • L q f).2.2.2 = (θ q).2.2.2) ∧
      ∀ (q : Q) (f : Slots g) (a : Fin g → ℍ[ℝ]), (∀ i, ‖a i‖ = 1) →
        ∀ t : ℝ → SUTwoTuple (Fin g),
          ((∀ r i, (t r i : Matrix (Fin 2) (Fin 2) ℂ) =
              Quaternion.toMatrix (a i * NormedSpace.exp ((θ q + r • L q f).2.1 i).im)) →
            HasTangents t ∧ velocity t = fun p => f.ofLp (pairSlot.symm (Sum.inl p))) ∧
          ((∀ r i, (t r i : Matrix (Fin 2) (Fin 2) ℂ) =
              Quaternion.toMatrix (a i * NormedSpace.exp ((θ q + r • L q f).2.2.1 i).im)) →
            HasTangents t ∧ velocity t = fun p => f.ofLp (pairSlot.symm (Sum.inr p))) := by
  obtain ⟨LU, hLUc, hLU⟩ := exists_directions (X := fun q => (θ q).2.1)
    (continuous_fst.comp (continuous_snd.comp hθ)) hU
  obtain ⟨LV, hLVc, hLV⟩ := exists_directions (X := fun q => (θ q).2.2.1)
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hθ))) hV
  let half : (Fin g × Fin 3 → (Fin g × Fin 2) × Fin 3) → Slots g →ₗ[ℝ] (Fin g × Fin 3 → ℝ) :=
    fun σ => LinearMap.funLeft ℝ ℝ σ ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap
  let L : Q → Slots g →ₗ[ℝ] ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ) := fun q =>
    (0 : Slots g →ₗ[ℝ] ℝ).prod (((LU q) ∘ₗ half fun p => pairSlot.symm (Sum.inl p)).prod
      (((LV q) ∘ₗ half fun p => pairSlot.symm (Sum.inr p)).prod 0))
  refine ⟨L, fun f => ?_, fun q f r => ⟨?_, ?_⟩, fun q f a ha t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · exact continuous_const.prodMk ((hLUc _).prodMk ((hLVc _).prodMk continuous_const))
  · simp [L]
  · simp [L]
  · exact hLU q _ a ha t fun r i => by rw [ht r i]; rfl
  · exact hLV q _ a ha t fun r i => by rw [ht r i]; rfl

end FarTopology.InstantonClosed.Casson

end
