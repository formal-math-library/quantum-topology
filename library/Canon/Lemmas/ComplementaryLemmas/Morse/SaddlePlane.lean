/-
A plane beside a saddle point.
-/
import Canon.Lemmas.Links2.Morse.LevelSurface
import Canon.Lemmas.Links2.Morse.LinearField
import Canon.Lemmas.Links2.Morse.MorseChart

/-!
# A plane beside a saddle point

The function `-x² + y² + z²` on `ℝ³` has one critical point, of index one, at the origin, and the
standard linear field `(-x, y, z)` is gradient-like for it. The plane `x = 1` is transverse to the field,
whose trajectories cross it towards the side of the origin.

## Main definition

* `ComplementaryLemmas.Morse.sidePlane`: the plane.
-/

open Manifold Module Published2.Morse Set
open scoped Manifold ContDiff

namespace ComplementaryLemmas.Morse

/-! ### The saddle point -/

private theorem saddle_eq : (fun v : EuclideanSpace ℝ (Fin 3) =>
    ∑ i : Fin 3, if (i : ℕ) < 1 then -v i ^ 2 else v i ^ 2) =
      fun v => -v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 :=
  funext fun v => by simp [Fin.sum_univ_three]

private theorem mfderiv_saddle (v w : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun v : EuclideanSpace ℝ (Fin 3) => -v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) v w =
      (2 * (-v 0 * w 0 + v 1 * w 1 + v 2 * w 2) : ℝ) := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i) v := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt
  have h₁ := ((((hp 0).pow 2).neg.add ((hp 1).pow 2)).add ((hp 2).pow 2)).hasMFDerivAt.mfderiv
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L w) h₁).trans ?_
  simp
  ring

/-- The origin is the only critical point. -/
theorem eq_zero_of_isCriticalPoint_saddle {p : EuclideanSpace ℝ (Fin 3)}
    (hp : IsCriticalPoint (𝓡 3) (fun v : EuclideanSpace ℝ (Fin 3) =>
      ∑ i : Fin 3, if (i : ℕ) < 1 then -v i ^ 2 else v i ^ 2) p) : p = 0 := by
  rw [saddle_eq] at hp
  have h : ∀ w : EuclideanSpace ℝ (Fin 3), (2 * (-p 0 * w 0 + p 1 * w 1 + p 2 * w 2) : ℝ) = 0 :=
    fun w => (mfderiv_saddle p w).symm.trans (DFunLike.congr_fun hp.2 w)
  ext i
  have := h (EuclideanSpace.single i 1)
  fin_cases i <;> simpa using this

/-- The coordinates are a Morse chart of index one. -/
theorem isMorseChart_saddle : IsMorseChart (𝓡 3) (fun v : EuclideanSpace ℝ (Fin 3) =>
    ∑ i : Fin 3, if (i : ℕ) < 1 then -v i ^ 2 else v i ^ 2) 0 1 (.refl _) :=
  ⟨⟨contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl⟩, by norm_num, fun v _ => by simp⟩

/-- The standard linear field is gradient-like. -/
theorem isGradientLike_saddle : IsGradientLike (𝓡 3) (fun v : EuclideanSpace ℝ (Fin 3) =>
    ∑ i : Fin 3, if (i : ℕ) < 1 then -v i ^ 2 else v i ^ 2) fun v => standardField 1 v := by
  refine ⟨ContDiff.contMDiff (.sum fun i _ => by split_ifs <;> fun_prop),
    contMDiff_vectorSpace_iff_contDiff.2 ?_, fun v hv => ?_, fun v hv => ?_⟩
  · refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [standardField] <;> fun_prop
  · have hv0 : v ≠ 0 := fun h => hv (h ▸ isMorseChart_saddle.isNondegenerateCriticalPointB.2.1)
    rw [saddle_eq]
    have h : (0 : ℝ) < 2 * ‖v‖ ^ 2 := mul_pos two_pos (pow_pos (norm_pos_iff.2 hv0) 2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    refine h.trans_eq (Eq.trans ?_ (mfderiv_saddle v (standardField 1 v)).symm)
    simp [standardField]
    ring
  · obtain rfl := eq_zero_of_isCriticalPoint_saddle hv
    exact ⟨3, 1, _, isMorseChart_saddle, isMorseChart_saddle.toIsCentredChart, by norm_num, fun v _ =>
      DFunLike.congr_fun (mfderiv_id (I := 𝓡 3)) (standardField 1 v)⟩

/-! ### The plane -/

/-- The plane `x = 1`. -/
def sidePlane (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[1, p.1, p.2]

/-- The image is the plane. -/
theorem range_sidePlane : range sidePlane = {v | v 0 = 1} := by
  ext v
  refine ⟨?_, fun h => ⟨(v 1, v 2), ?_⟩⟩
  · rintro ⟨p, rfl⟩
    rfl
  · ext i
    fin_cases i
    exacts [h.symm, rfl, rfl]

private theorem contDiff_sidePlane : ContDiff ℝ ∞ sidePlane :=
  contDiff_piLp' 2 fun i => by
    fin_cases i
    exacts [contDiff_const, contDiff_fst, contDiff_snd]

/-- The plane is embedded. -/
theorem isEmbedding_sidePlane : Topology.IsEmbedding sidePlane :=
  .of_leftInverse (f := fun v => (v 1, v 2)) (fun _ => rfl) (by fun_prop) contDiff_sidePlane.continuous

/-- The plane is transverse to the standard linear field. -/
theorem isTransversalSection_sidePlane :
    Published2.VectorField.IsTransversalSection 𝓘(ℝ, ℝ × ℝ) (𝓡 3) sidePlane
      fun v => standardField 1 v := by
  have hg : ∀ v : EuclideanSpace ℝ (Fin 3), HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - 1)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0) v := fun v =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0).hasFDerivAt.sub_const 1
  refine isTransversalSection_of_comp_eq_zero (fun v => (hg v).hasMFDerivAt.mdifferentiableAt)
    (fun v hv => ?_) contDiff_sidePlane.contMDiff (fun p => ?_) (by simp) fun p => sub_self (1 : ℝ)
  · have h₁ : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun v : EuclideanSpace ℝ (Fin 3) => v 0 - 1) v
        (standardField 1 v) = (-v 0 : ℝ) := congrArg
      (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (standardField 1 v)) (hg v).hasMFDerivAt.mfderiv
    rw [h₁, sub_eq_zero.1 hv]
    exact neg_ne_zero.2 (one_ne_zero (α := ℝ))
  · have h₁ : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => (v 1, v 2))
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1).prod
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2)) (sidePlane p) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1).hasFDerivAt.prodMk
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).hasFDerivAt
    have h₂ := (h₁.comp p (contDiff_sidePlane.differentiable (by simp) p).hasFDerivAt).unique
      (hasFDerivAt_id p)
    rw [mfderiv_eq_fderiv]
    exact Function.LeftInverse.injective (g := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1).prod
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2)) (DFunLike.congr_fun h₂)

/-- The trajectory through the point `(1, 0, 0)` of the plane goes to the saddle point. -/
theorem sidePlane_mem_stableManifold :
    sidePlane 0 ∈ stableManifold (I := 𝓡 3) (fun v => standardField 1 v) 0 := by
  have h := stableManifold_linear (n := 3) (ε := ![-1, 1, 1]) (by simp [Fin.forall_fin_succ])
  have h₁ : (fun v : EuclideanSpace ℝ (Fin 3) => (WithLp.toLp 2 fun i =>
      (![-1, 1, 1] : Fin 3 → ℝ) i * v i : EuclideanSpace ℝ (Fin 3))) = fun v => standardField 1 v := by
    funext v
    ext i
    fin_cases i <;> simp [standardField]
  rw [← h₁]
  refine h.superset fun i hi => ?_
  fin_cases i
  · norm_num at hi
  · rfl
  · rfl

end ComplementaryLemmas.Morse
