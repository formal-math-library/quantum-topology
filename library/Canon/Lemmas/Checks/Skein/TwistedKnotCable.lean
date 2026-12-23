/-
Two parallel copies of a framed knot of a thickened surface are in general not its square.
-/
import Canon.Skein.CableOf
import Canon.Lemmas.Skein.LensSpace.ShellKernel
import Canon.Lemmas.Skein.ProjectiveSpace.Transfer

/-!
# Parallel copies and powers of a framed knot

For a curve on a surface `F`, framed vertically, the class in the skein algebra of `F` of `k`
parallel copies is the `k`-th power of the class of the curve.  For a framed knot of `F × ℝ` that
does not lie on a level this fails: parallel copies follow the framing, whereas the product stacks
one copy on top of the other.

The example here is the core of the annulus `S¹ × ℝ` with one twist in its framing, the image `K`
of the curve `(1, 1)` of a torus around the core.  If `α` is the class of the core, then the class
of `K` is `-A⁻³ α`, with square `A⁻⁶ α²`, and two parallel copies of `K` have the class
`A⁻⁸ α² + 1 - A⁻⁸`.

## Main results

* `Checks.TwistedKnotCable.exists_isCableOf_two`: the two classes.
* `Checks.TwistedKnotCable.exists_isCableOf_two_mk_ne_sq`: they differ as soon as `A² ≠ 1`.
-/

open Set Function Skein Skein.QuantumTorus
open scoped Manifold ContDiff

noncomputable section

namespace Checks.TwistedKnotCable

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Two parallel copies of the curve `(1, 1)` of the torus, pushed into the solid torus, are
`A⁻⁸ α² + 1 - A⁻⁸`, where `α` is the longitude. -/
theorem solidTorusClass_twist_sq :
    solidTorusClass R A (threaded A detForm (1, 1) ^ 2) =
      (((A⁻¹ : Rˣ) : R) ^ 8) • solidTorusClass R A (threaded A detForm (1, 0) ^ 2) +
        (1 - ((A⁻¹ : Rˣ) : R) ^ 8) • solidTorusClass R A 1 := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have h0 := solidTorusClass_mul_twist R A (threaded A detForm (1, 1))
  have h1 := solidTorusClass_mul_twist R A (threaded A detForm (1, 0))
  have h2 := solidTorusClass_mul_meridian R A 1
  have e1 := threaded_pair_mul R A 1 1 1 0
  have e2 := threaded_pair_mul R A 1 0 1 1
  have e3 := threaded_pair_neg R A 0 1
  norm_num at e1 e2 e3
  rw [e3] at e2
  rw [one_mul] at h2
  rw [e1, map_add, map_smul, map_smul, h2] at h0
  rw [e2, map_add, map_smul, map_smul, h2] at h1
  rw [pow_two (threaded A detForm (1, 1)), pow_two (threaded A detForm (1, 0)), h0]
  generalize solidTorusClass R A (threaded A detForm (2, 1)) = u at h1 ⊢
  generalize solidTorusClass R A 1 = v at h1 ⊢
  generalize solidTorusClass R A (threaded A detForm (1, 0) * threaded A detForm (1, 0)) = w
    at h1 ⊢
  generalize ((A⁻¹ : Rˣ) : R) = b at hA h1 ⊢
  have hu : u = b • ((A : R) • u + b • -((A : R) ^ 2 + b ^ 2) • v) +
      (b ^ 2 * ((A : R) ^ 2 + b ^ 2)) • v := by
    match_scalars
    · linear_combination -hA
    · ring
  rw [h1] at hu
  rw [hu]
  match_scalars
  · ring
  · linear_combination ((A : R) ^ 2 * b ^ 2 + (1 - b ^ 4) * ((A : R) * b) + 1) * hA

/-- There are a framed knot `K` of the thickened annulus and a framed link `L` made of two parallel
copies of `K` such that the square of the class of `K` is `A⁻⁶ α²` and the class of `L` is
`A⁻⁸ α² + 1 - A⁻⁸`, where `α` is the class of the core circle of the annulus. -/
theorem exists_isCableOf_two :
    ∃ K L : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ),
      L.IsCableOf 2 K ∧ IsConnected (K : Set ((Circle × ℝ) × ℝ)) ∧
      SkeinModule.mk (thickenedOrientation annulusOrientation) R A K ^ 2 =
        (((A⁻¹ : Rˣ) : R) ^ 6) •
          curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ))) ^ 2 ∧
      SkeinModule.mk (thickenedOrientation annulusOrientation) R A L =
        (((A⁻¹ : Rˣ) : R) ^ 8) •
            curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ))) ^ 2 +
          (1 - ((A⁻¹ : Rˣ) : R) ^ 8) • 1 := by
  -- the curve of slope `(1, 1)` of the torus, its vertical annulus and two parallel copies of it
  have hγ := Torus.contMDiff_slopeParam 1 1
  have hγp := Torus.periodic_slopeParam 1 1
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (Torus.slopeParam 1 1) t ≠ 0 :=
    fun t => Torus.mfderiv_slopeParam_ne_zero (Or.inl one_ne_zero) t
  have hinj : ∀ t t', Torus.slopeParam 1 1 t = Torus.slopeParam 1 1 t' → ∃ k : ℤ, t' = t + k :=
    fun t t' e => (Torus.slopeParam_eq_iff isCoprime_one_left).1 e
  have hint : ∀ t, ((𝓡 1).prod (𝓡 1)).IsInteriorPoint (Torus.slopeParam 1 1 t) :=
    fun t => BoundarylessManifold.isInteriorPoint
  have hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand (Torus.slopeParam 1 1) (fun _ => 0) 1 :=
    isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => Torus.slopeParam 1 1)
      (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos) (fun _ => hγ) (fun _ => hγp)
      (fun _ => himm) (fun _ => hinj) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ => hint)
  obtain ⟨K, hK⟩ := exists_framedLink_prod_parallelStrip hγ hγp himm hinj hint 1
  obtain ⟨L, hL⟩ := exists_framedLink_prod_parallelStrip hγ hγp himm hinj hint 2
  have hK' : (K : Set ((Circle × Circle) × ℝ)) = range (Torus.slopeParam 1 1) ×ˢ Icc (-1) 1 := by
    rw [hK, parallelStrip_one]
    congr 1
    ext t
    simp only [mem_ofPred_eq, mem_Icc, abs_le]
  have hKL : L.IsCableOf 2 K := by
    refine ⟨1, _, hb, ?_, FramedLink.ext ?_⟩
    · rw [hK', bandSet_verticalBand_const_const (fun _ : Fin 1 => Torus.slopeParam 1 1) 0 one_pos,
        iUnion_const]
      norm_num
    · rw [hL, coe_cable hb]
      ext ⟨x, y⟩
      simp only [mem_prod, mem_range, mem_ofPred_eq, verticalBand_apply, Prod.mk.injEq, zero_add,
        one_mul]
      exact ⟨fun ⟨⟨s, hs⟩, hy⟩ => ⟨0, s, y, hy, hs, rfl⟩,
        fun ⟨_, s, t, ht, hs, hy⟩ => ⟨⟨s, hs⟩, hy ▸ ht⟩⟩
  -- their classes in the skein algebra of the torus
  have h1 : SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A K =
      torusThreaded R A (1, 1) := by
    rw [torusThreaded_of_isCoprime R A isCoprime_one_left]
    exact (curveClass_eq_mk_of_coe_eq _ R A (by rw [hK', range_slopeParam_eq_torusCurve])).symm
  have h2 : SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L =
      torusThreaded R A (1, 1) ^ 2 := by
    rw [← h1]
    exact mk_prod_parallelStrip_eq_pow Surface.torusOrientation R A hγ hγp himm hinj hint hK' 2 L hL
  -- the images in the solid torus
  have hj := Lens.contMDiff_shell
  have hji := Lens.injective_shell
  have hjo := Lens.preserves_shell
  obtain ⟨Φ, hΦ⟩ := Lens.exists_linearEquiv_solidTorusSkein R A (torusIdentification R A)
    (torusIdentification_torusThreaded R A)
  have hpow (k : ℕ) : Φ (solidTorusClass R A (threaded A detForm (1, 0) ^ k)) =
      curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ))) ^ k := by
    rw [solidTorusClass_apply, ← torusIdentification_torusThreaded, ← map_pow, hΦ,
      Lens.map_shell_torusThreaded_one_zero_pow]
  have hval (k : ℕ) : SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation annulusOrientation) R A Lens.shell (torusThreaded R A (1, 1) ^ k) =
        Φ (solidTorusClass R A (threaded A detForm (1, 1) ^ k)) := by
    rw [solidTorusClass_apply, ← torusIdentification_torusThreaded, ← map_pow, hΦ]
  refine ⟨K.map Lens.shell, L.map Lens.shell, hKL.map hj hji hjo, ?_, ?_, ?_⟩
  · rw [FramedLink.coe_map hj hji hjo, hK']
    exact ((isConnected_range hγ.continuous).prod (isConnected_Icc (by norm_num))).image _
      hj.continuous.continuousOn
  · have h := solidTorusClass_mul_twist R A 1
    have h' := hval 1
    have h0 := hpow 1
    rw [pow_one] at h0
    rw [one_mul, one_mul] at h
    rw [pow_one, pow_one, h, map_smul, h0, pow_one] at h'
    rw [← SkeinModule.map_mk hj hji hjo, h1, h', pow_two, smul_mul_assoc, mul_smul_comm, smul_smul,
      pow_two]
    ring_nf
  · rw [← SkeinModule.map_mk hj hji hjo, h2, hval, solidTorusClass_twist_sq, map_add, map_smul,
      map_smul, hpow]
    have h := hpow 0
    rw [pow_zero, pow_zero] at h
    rw [h]

/-- **Parallel copies are not powers.**  If `A² ≠ 1`, there are a framed knot `K` of the thickened
annulus and a framed link `L` made of two parallel copies of `K` whose class is not the square of
the class of `K`. -/
theorem exists_isCableOf_two_mk_ne_sq (hA : (A : R) ^ 2 ≠ 1) :
    ∃ K L : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ),
      L.IsCableOf 2 K ∧ IsConnected (K : Set ((Circle × ℝ) × ℝ)) ∧
      SkeinModule.mk (thickenedOrientation annulusOrientation) R A L ≠
        SkeinModule.mk (thickenedOrientation annulusOrientation) R A K ^ 2 := by
  obtain ⟨K, L, hKL, hK, h1, h2⟩ := exists_isCableOf_two R A
  refine ⟨K, L, hKL, hK, fun h => hA ?_⟩
  obtain ⟨b, hb⟩ := exists_basis_annulus_core_pow R A
  have h0 : (1 : SkeinAlgebra annulusOrientation R A) = b 0 := by rw [hb, pow_zero]
  rw [h1, h2, ← hb, h0] at h
  have h3 := congrArg (fun x => b.repr x 2) h
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (two_ne_zero : (2 : ℕ) ≠ 0), smul_eq_mul,
    mul_one, mul_zero, add_zero] at h3
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  calc (A : R) ^ 2 = (A : R) ^ 2 * ((A : R) * ((A⁻¹ : Rˣ) : R)) ^ 6 := by rw [hA, one_pow, mul_one]
    _ = (A : R) ^ 8 * ((A⁻¹ : Rˣ) : R) ^ 6 := by ring
    _ = ((A : R) * ((A⁻¹ : Rˣ) : R)) ^ 8 := by rw [← h3, mul_pow]
    _ = 1 := by rw [hA, one_pow]

end Checks.TwistedKnotCable
