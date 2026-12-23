import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Growth of the norm of a linear representation with closed image

A continuous homomorphism from a `σ`-compact group to `GL_n(ℂ)`, with compact kernel and with image
closed among all `n × n` matrices, is proper. Hence the norm `‖σ(g)‖ = tr(σ(g)ᴴ σ(g))^{1/2}` tends
to infinity as `g` leaves every compact set. Without the closed image this fails: the norm `|x|` of
the tautological representation of the non-zero reals tends to `0` as `x` does.

## Main results

* `ComplementaryLemmas.isProperMap_of_isCompact_ker`: properness of a surjection with compact kernel.
* `ComplementaryLemmas.isCompact_preimage_of_isClosed_range`: properness in the algebra of matrices.
* `ComplementaryLemmas.tendsto_sqrt_trace_cocompact`: the norm tends to infinity.
* `ComplementaryLemmas.not_tendsto_abs_units_cocompact`: the height `|x|` on the non-zero reals does not.
-/

open Filter Function Set Topology
open scoped Matrix Pointwise

namespace ComplementaryLemmas

section Proper

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [BaireSpace H]

/-- A continuous surjective homomorphism with compact kernel, from a `σ`-compact group to a
Hausdorff Baire group, is a proper map. -/
theorem isProperMap_of_isCompact_ker (f : G →* H) (hf : Continuous f) (hs : Surjective f)
    (hk : IsCompact (f.ker : Set G)) : IsProperMap f := by
  have hopen : IsOpenMap f := f.isOpenMap_of_sigmaCompact hs hf
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hf, fun C hC => ?_, fun y => ?_⟩
  · have h1 : IsClosed (C * (f.ker : Set G)) := hC.mul_right_of_isCompact hk
    have h2 : f '' C = (f '' (C * (f.ker : Set G))ᶜ)ᶜ := by
      ext y
      refine ⟨?_, fun hy => ?_⟩
      · rintro ⟨c, hc, rfl⟩ ⟨g, hg, hgc⟩
        refine hg ⟨c, hc, c⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hgc, inv_mul_cancel]
      · obtain ⟨g, rfl⟩ := hs y
        by_contra h
        refine hy ⟨g, ?_, rfl⟩
        rintro ⟨c, hc, k, hk', hck⟩
        exact h ⟨c, hc, by rw [← hck, map_mul, (MonoidHom.mem_ker).1 hk', mul_one]⟩
    rw [h2]
    exact (hopen _ h1.isOpen_compl).isClosed_compl
  · obtain ⟨g, rfl⟩ := hs y
    have h3 : f ⁻¹' {f g} = (fun k => g * k) '' (f.ker : Set G) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_image, SetLike.mem_coe, MonoidHom.mem_ker]
      refine ⟨fun hx => ⟨g⁻¹ * x, by rw [map_mul, map_inv, hx, inv_mul_cancel],
        mul_inv_cancel_left _ _⟩, ?_⟩
      rintro ⟨k, hk', rfl⟩
      rw [map_mul, hk', mul_one]
    rw [h3]
    exact hk.image (continuous_const_mul g)

end Proper

section Matrix

variable {n : ℕ}

/-- The inclusion of `GL_n(ℂ)` in the algebra of matrices is a topological embedding. -/
theorem isEmbedding_generalLinearGroup_coe :
    IsEmbedding (Units.val : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) := by
  refine Units.isEmbedding_val_mk' (f := fun A => A⁻¹) (fun A hA => ?_)
    fun u => (Matrix.coe_units_inv u).symm
  have hd : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero
  have h1 : ContinuousAt (fun B : Matrix (Fin n) (Fin n) ℂ => B.det⁻¹ • B.adjugate) A :=
    ((continuous_id.matrix_det).continuousAt.inv₀ hd).smul
      (continuous_id.matrix_adjugate).continuousAt
  refine (h1.congr (Eventually.of_forall fun B => ?_)).continuousWithinAt
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SigmaCompactSpace G]

/-- A continuous homomorphism `σ : G → GL_n(ℂ)` with compact kernel, whose image is closed among all
matrices, is proper as a map to the matrices. -/
theorem isCompact_preimage_of_isClosed_range (σ : G →* GL (Fin n) ℂ) (hσ : Continuous σ)
    (hk : IsCompact (σ.ker : Set G))
    (hc : IsClosed (range fun g => (σ g : Matrix (Fin n) (Fin n) ℂ)))
    {K : Set (Matrix (Fin n) (Fin n) ℂ)} (hK : IsCompact K) :
    IsCompact ((fun g => (σ g : Matrix (Fin n) (Fin n) ℂ)) ⁻¹' K) := by
  have hR : IsClosedEmbedding
      fun x : σ.range => ((x : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    refine ⟨isEmbedding_generalLinearGroup_coe.comp .subtypeVal, ?_⟩
    convert hc using 1
    ext A
    constructor
    · rintro ⟨⟨_, g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨σ g, g, rfl⟩, rfl⟩
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
  have : LocallyCompactSpace σ.range := hR.locallyCompactSpace
  have : T2Space σ.range := hR.isEmbedding.t2Space
  have hker : IsCompact (σ.rangeRestrict.ker : Set G) := by rwa [MonoidHom.ker_rangeRestrict]
  have hp : IsProperMap σ.rangeRestrict := isProperMap_of_isCompact_ker _
    (hσ.subtype_mk _) σ.rangeRestrict_surjective hker
  exact hp.isCompact_preimage (hR.isCompact_preimage hK)

/-- `tr(Aᴴ A)` is the sum of the squares of the absolute values of the entries of `A`. -/
theorem re_trace_conjTranspose_mul_self {m : Type*} [Fintype m] (A : Matrix m m ℂ) :
    (Matrix.trace (Aᴴ * A)).re = ∑ j, ∑ i, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- An entry of `A` is at most `tr(Aᴴ A)^{1/2}`. -/
theorem norm_entry_le_sqrt_trace (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖A i j‖ ≤ √(Matrix.trace (Aᴴ * A)).re := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [re_trace_conjTranspose_mul_self]
  calc ‖A i j‖ ^ 2 ≤ ∑ l, ‖A l j‖ ^ 2 :=
        Finset.single_le_sum (f := fun l => ‖A l j‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
    _ ≤ ∑ k, ∑ l, ‖A l k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => ∑ l, ‖A l k‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- The norm `tr(σ(g)ᴴ σ(g))^{1/2}` of a continuous representation `σ : G → GL_n(ℂ)` with compact
kernel and with image closed among all matrices tends to infinity as `g` leaves every compact
set. -/
theorem tendsto_sqrt_trace_cocompact (σ : G →* GL (Fin n) ℂ) (hσ : Continuous σ)
    (hk : IsCompact (σ.ker : Set G))
    (hc : IsClosed (range fun g => (σ g : Matrix (Fin n) (Fin n) ℂ))) :
    Tendsto (fun g => √(Matrix.trace
      ((σ g : Matrix (Fin n) (Fin n) ℂ)ᴴ * (σ g : Matrix (Fin n) (Fin n) ℂ))).re)
      (cocompact G) atTop := by
  refine tendsto_atTop.2 fun r => ?_
  have hK : IsCompact (univ.pi fun _ => univ.pi fun _ => Metric.closedBall (0 : ℂ) r :
      Set (Matrix (Fin n) (Fin n) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  filter_upwards [(isCompact_preimage_of_isClosed_range σ hσ hk hc hK).compl_mem_cocompact]
    with g hg
  by_contra hlt
  refine hg fun i _ j _ => ?_
  rw [mem_closedBall_zero_iff]
  exact (norm_entry_le_sqrt_trace _ i j).trans (not_le.1 hlt).le

end Matrix

/-- The height `|x|` on the non-zero reals, the norm of the tautological representation, does not
tend to infinity: it is small near `0`, while the inverse is bounded on every compact set. -/
theorem not_tendsto_abs_units_cocompact :
    ¬ Tendsto (fun x : ℝˣ => |(x : ℝ)|) (cocompact ℝˣ) atTop := fun h => by
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (h.eventually_ge_atTop 2)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun x : ℝˣ => ((x⁻¹ : ℝˣ) : ℝ))
    Units.continuous_coe_inv.continuousOn
  have hpos : (0 : ℝ) < |C| + 2 := by positivity
  let x : ℝˣ := (Units.mk0 (|C| + 2) hpos.ne')⁻¹
  have hx : x ∈ K := by
    by_contra hx
    have h1 : 2 ≤ |(x : ℝ)| := hKs hx
    have h2 : |(x : ℝ)| = (|C| + 2)⁻¹ := by
      simp only [x, Units.val_inv_eq_inv_val, Units.val_mk0, abs_inv, abs_of_pos hpos]
    have h3 : (|C| + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg C])
    linarith
  have h4 := hC x hx
  simp only [x, inv_inv, Units.val_mk0, Real.norm_eq_abs, abs_of_pos hpos] at h4
  linarith [le_abs_self C]

end ComplementaryLemmas
