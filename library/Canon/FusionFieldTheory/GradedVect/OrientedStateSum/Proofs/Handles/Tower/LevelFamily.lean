/-
A family of embeddings from the graph of a function on space to an embedding with a height.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Cells
import Canon.Lemmas.FusionFieldTheory.Closed.FamilyExtension
import Canon.Lemmas.FusionFieldTheory.Closed.SeamEmbedding
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# From the graph of a function on space to an embedding with a height

Let a manifold be embedded with the coordinates `0`, `0` and a height, and let its part below the
height three quarters lie in space so that a function `T` on space is a positive multiple of the
height on the band round zero. A family of embeddings runs from one that is the graph of `T` up to
the height two thirds to the given one; on the band its last coordinate is a positive multiple of
the height at every time, and above the band it stays positive.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_levelFamily`: the family.
-/

open Set Function Topology Filter HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

namespace Handles.Tower

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The coordinates in the ambient space of the point of the graph over a point of space. -/
def levelCoords (T : EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    (Fin 1 → ℝ) × (Fin 3 → ℝ) :=
  ((heightPoint T q).1, (heightPoint T q).2.1)

/-- The coordinates of the graph depend smoothly on the point. -/
theorem contDiff_levelCoords {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (levelCoords T) := by
  refine (contDiff_pi.2 fun _ => contDiff_piLp_apply 2).prodMk (contDiff_pi.2 fun i => ?_)
  fin_cases i <;> [exact contDiff_piLp_apply 2; exact contDiff_piLp_apply 2; exact hT]

/-- The differential of the coordinates of the graph. -/
theorem hasFDerivAt_levelCoords {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hT : ContDiff ℝ ∞ T) (q : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (levelCoords T)
      ((ContinuousLinearMap.pi fun _ : Fin 1 => EuclideanSpace.proj 2).prod
        (heightTangent T q)) q := by
  refine (hasFDerivAt_pi.2 fun _ => ?_).prodMk (hasFDerivAt_pi'.2 fun i => ?_)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  · fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    · exact ((hT.differentiable (by simp)) q).hasFDerivAt

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A map into space that is an immersion stays one on the graph of a function. -/
theorem injective_mfderiv_levelCoords_comp {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hT : ContDiff ℝ ∞ T) {Ψ : M → EuclideanSpace ℝ (Fin 3)} {m : M}
    (hΨ : MDifferentiableAt (𝓡∂ 3) (𝓡 3) Ψ m) (hd : Injective (mfderiv (𝓡∂ 3) (𝓡 3) Ψ m)) :
    Injective
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 3 → ℝ)) (fun x => levelCoords T (Ψ x)) m) := by
  have h := (hasFDerivAt_levelCoords hT (Ψ m)).hasMFDerivAt.comp m hΨ.hasMFDerivAt
  change Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 3 → ℝ)) (levelCoords T ∘ Ψ) m)
  rw [h.mfderiv]
  refine fun v w hvw => hd ?_
  have h1 := congrFun (congrArg Prod.fst hvw) 0
  have h2 := congrFun (congrArg Prod.snd hvw) 0
  have h3 := congrFun (congrArg Prod.snd hvw) 1
  exact PiLp.ext fun i => by fin_cases i <;> [exact h3; exact h2; exact h1]

/-- **From the graph of a function on space to an embedding with a height.** -/
theorem exists_levelFamily {R' : ℕ} {j : M → (Fin R' → ℝ) × (Fin 3 → ℝ)}
    (hj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) ∞ j) (hji : Injective j)
    (hjd : ∀ m, Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j m))
    (hjc : ∀ m, (j m).2 0 = 0 ∧ (j m).2 1 = 0)
    (hjreg : ∀ m, |(j m).2 2| < 2 / 3 →
      ∃ v, (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R' → ℝ) × (Fin 3 → ℝ)) j m v).2 2 ≠ 0)
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) {a : ℝ} (ha : 0 < a)
    (hK : IsCompact {q | T q ≤ a}) (hside : ∀ q, T q ≤ a → |q 0| < 2 ∧ |q 1| < 2)
    {Ψ : M → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ∀ m, (j m).2 2 < 3 / 4 →
      ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ Ψ m ∧ Injective (mfderiv (𝓡∂ 3) (𝓡 3) Ψ m))
    (hΨi : InjOn Ψ {m | (j m).2 2 < 3 / 4})
    (hband : ∀ m, |(j m).2 2| < 3 / 4 → T (Ψ m) = a * (j m).2 2)
    (hlow : ∀ m, (j m).2 2 ≤ -(3 / 4) → T (Ψ m) ≤ -(a * (3 / 4))) :
    ∃ (R : ℕ) (J : (Fin 1 → ℝ) → M → (Fin R → ℝ) × (Fin 3 → ℝ)) (U : Set M),
      1 ≤ R ∧ R' ≤ R ∧
      ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞
        (fun p : (Fin 1 → ℝ) × M => J p.1 p.2) ∧
      (∀ t, Injective (J t)) ∧
      (∀ t m, Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J t) m)) ∧
      Bornology.IsBounded (range fun p : (Fin 1 → ℝ) × M => (J p.1 p.2).1) ∧
      (IsOpen U ∧ {m | (j m).2 2 ≤ 2 / 3} ⊆ U ∧ U ⊆ {m | (j m).2 2 < 3 / 4}) ∧
      (∀ m ∈ U, J (fun _ => 0) m = padProd 1 R 3 (levelCoords T (Ψ m))) ∧
      (J (fun _ => 1) = fun m => padProd R' R 3 (j m)) ∧
      (∀ t m, |(J t m).2 0| ≤ (1 - Real.smoothTransition (t 0)) * 2 ∧
        |(J t m).2 1| ≤ (1 - Real.smoothTransition (t 0)) * 2) ∧
      (∀ t m, (J t m).2 2 = (1 - Real.smoothTransition (t 0)) * (J (fun _ => 0) m).2 2 +
        Real.smoothTransition (t 0) * (j m).2 2) ∧
      (∀ m, 2 / 3 < (j m).2 2 → min a 1 * (2 / 3) ≤ (J (fun _ => 0) m).2 2) ∧
      ∀ t m, |(j m).2 2| < 2 / 3 →
        (J t m).2 2 =
            ((1 - Real.smoothTransition (t 0)) * a + Real.smoothTransition (t 0)) * (j m).2 2 ∧
          ∃ v, (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J t) m v).2 2 ≠ 0 := by
  classical
  let f : M → ℝ := fun m => (j m).2 2
  have hfc : Continuous f := (continuous_apply 2).comp (continuous_snd.comp hj.continuous)
  let V : Set M := {m | f m < 3 / 4}
  have hle : ∀ m ∈ V, T (Ψ m) ≤ a := fun m hm => by
    rcases le_or_gt (f m) (-(3 / 4)) with h | h
    · linarith [hlow m h]
    · rw [hband m (abs_lt.2 ⟨h, hm⟩)]
      exact mul_le_of_le_one_right ha.le (by
        change f m ≤ 1
        change f m < 3 / 4 at hm
        linarith)
  have hB : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 3 → ℝ)) ∞
      (fun p : ℝ × M => levelCoords T (Ψ p.2)) (univ ×ˢ V) := fun p hp =>
    (((contDiff_levelCoords hT).contMDiff.contMDiffAt).comp p
      ((hΨ _ hp.2).1.comp p contMDiffAt_snd)).contMDiffWithinAt
  obtain ⟨R₀, J₀, χ, U, h1R, hR'₀, -, hJ₀, hJ₀i, hJ₀d, -, -, -, hχ01, hχV, hJ₀2, hU, hKU, hUV,
      hJ₀U⟩ := exists_family_extension (F := ℝ) hj hji hjd hj hji hjd
    (μ := fun _ => 1 / 2) contDiff_const (fun _ => ⟨by norm_num, by norm_num⟩)
    (V := V) (K := {m | f m ≤ 2 / 3}) (isOpen_lt hfc continuous_const)
    (isClosed_le hfc continuous_const).isCompact
    (fun m (hm : f m ≤ 2 / 3) => show f m < 3 / 4 by linarith)
    (JB := fun _ m => levelCoords T (Ψ m)) hB
    (fun _ m hm m' hm' h => hΨi hm hm' (PiLp.ext fun i => by
      fin_cases i <;> [exact congrFun (congrArg Prod.snd h) 1;
        exact congrFun (congrArg Prod.snd h) 0; exact congrFun (congrArg Prod.fst h) 0]))
    (fun _ m hm => injective_mfderiv_levelCoords_comp hT
      ((hΨ m hm).1.mdifferentiableAt (by simp)) (hΨ m hm).2)
    (((hK.image (contDiff_levelCoords hT).continuous.fst).isBounded).subset (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨Ψ p.2, hle _ hp.2, rfl⟩))
    (fun t h => absurd h (by norm_num)) (fun t h => absurd h (by norm_num))
  let j₀ : M → (Fin R₀ → ℝ) × (Fin 3 → ℝ) := J₀ 0
  have hj₀ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R₀ → ℝ) × (Fin 3 → ℝ)) ∞ j₀ :=
    (hJ₀.comp (contMDiff_const.prodMk contMDiff_id) :)
  obtain ⟨R, J, χ', -, h0R, h₀R, hR'R, hJ, hJi, hJd, hJb, hJ0, hJ1, -, hχ'V, hJ2, -⟩ :=
    exists_family_extension (F := Fin 1 → ℝ) hj₀ (hJ₀i 0) (hJ₀d 0) hj hji hjd
    (μ := fun t => Real.smoothTransition (t 0))
    (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 1)))
    (fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (V := (∅ : Set M)) (K := ∅) isOpen_empty isCompact_empty (empty_subset _)
    (JB := fun _ _ => (0 : (Fin 0 → ℝ) × (Fin 3 → ℝ))) contMDiffOn_const
    (fun t => injOn_empty _) (fun t m hm => hm.elim)
    (by simp) (fun t _ m hm => hm.elim) (fun t _ m hm => hm.elim)
  have hJt : ∀ t m, (J t m).2 =
      (1 - Real.smoothTransition (t 0)) • (j₀ m).2 + Real.smoothTransition (t 0) • (j m).2 :=
    fun t m => by
      rw [hJ2 t m, hχ'V m (notMem_empty m)]
      simp
  have hJ0' : ∀ m, (J (fun _ => 0) m).2 = (j₀ m).2 := fun m => by
    rw [hJt]
    simp
  have hj₀2 : ∀ m, (j₀ m).2 = χ m • (levelCoords T (Ψ m)).2 + (1 - χ m) • (j m).2 := fun m => by
    refine (hJ₀2 0 m).trans ?_
    rw [← add_smul]
    norm_num
  have hside₀ : ∀ m, |(j₀ m).2 0| ≤ 2 ∧ |(j₀ m).2 1| ≤ 2 := fun m => by
    rw [hj₀2]
    by_cases hm : m ∈ V
    · obtain ⟨hx, hy⟩ := hside _ (hle m hm)
      have hc := hχ01 m
      simp only [levelCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hjc m).1, (hjc m).2,
        mul_zero, add_zero]
      rw [abs_mul, abs_mul, abs_of_nonneg hc.1]
      exact ⟨(mul_le_of_le_one_left (abs_nonneg _) hc.2).trans hy.le,
        (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans hx.le⟩
    · simp [hχV m hm, (hjc m).1, (hjc m).2]
  have hU₀ : ∀ m ∈ U, j₀ m = padProd 1 R₀ 3 (levelCoords T (Ψ m)) := fun m hm => (hJ₀U 0 m hm).2
  have hline : ∀ t m, |f m| < 2 / 3 → (J t m).2 2 =
      ((1 - Real.smoothTransition (t 0)) * a + Real.smoothTransition (t 0)) * f m :=
    fun t m hm => by
    have hmU : m ∈ U := hKU (show f m ≤ 2 / 3 by linarith [(abs_lt.1 hm).2])
    rw [hJt, hj₀2, (hJ₀U 0 m hmU).1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (levelCoords T (Ψ m)).2 2 = a * f m from hband m (hm.trans (by norm_num))]
    ring
  refine ⟨R, J, U, h1R.trans h₀R, hR'R, hJ, hJi, hJd, hJb, ⟨hU, hKU, hUV⟩, fun m hm => ?_,
    hJ1 _ (by simp), fun t m => ?_, fun t m => ?_, fun m hm => ?_, fun t m hm => ⟨hline t m hm, ?_⟩⟩
  · rw [congrFun (hJ0 _ (by simp)) m, hU₀ m hm]
    exact extendZeroProd_injective R 3 (((extendZeroProd_padProd h₀R 3 _).trans
      (extendZeroProd_padProd h1R 3 _)).trans (extendZeroProd_padProd (h1R.trans h₀R) 3 _).symm)
  · have h0 := Real.smoothTransition.nonneg (t 0)
    have h1 := Real.smoothTransition.le_one (t 0)
    rw [hJt]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hjc m).1, (hjc m).2, mul_zero, add_zero,
      abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
    exact ⟨mul_le_mul_of_nonneg_left (hside₀ m).1 (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left (hside₀ m).2 (sub_nonneg.2 h1)⟩
  · rw [hJt, hJ0']
    rfl
  · rw [hJ0', hj₀2]
    change _ ≤ χ m * T (Ψ m) + (1 - χ m) * f m
    have hmin := mul_nonneg (sub_nonneg.2 (min_le_left a 1)) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hmin' := mul_nonneg (sub_nonneg.2 (min_le_right a 1)) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    by_cases hmV : m ∈ V
    · rw [hband m (abs_lt.2 ⟨by linarith, hmV⟩)]
      have h1 : min a 1 * (2 / 3) ≤ a * f m := by nlinarith
      have h2 : min a 1 * (2 / 3) ≤ f m := by
        change 2 / 3 < f m at hm
        linarith
      have hc := hχ01 m
      nlinarith [hc.1, hc.2]
    · rw [hχV m hmV]
      change 2 / 3 < f m at hm
      linarith
  · let ρ : ∀ N, (Fin N → ℝ) × (Fin 3 → ℝ) →L[ℝ] ℝ := fun N =>
      (ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.snd ℝ _ _)
    let cc : ℝ := (1 - Real.smoothTransition (t 0)) * a + Real.smoothTransition (t 0)
    have hc : 0 < cc := by
      rcases (Real.smoothTransition.nonneg (t 0)).lt_or_eq with h | h
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)) ha.le) h
      · simp [cc, ← h, ha]
    have hJtm : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J t) m :=
      (hJ.comp (contMDiff_const.prodMk contMDiff_id) :
        ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞ (J t)).mdifferentiableAt (by simp)
    have he : (ρ R ∘ J t) =ᶠ[𝓝 m] ((cc • ρ R') ∘ j) := by
      filter_upwards [(isOpen_lt hfc.abs continuous_const).mem_nhds hm] with x hx
      exact hline t x hx
    obtain ⟨v, hv⟩ := hjreg m hm
    refine ⟨v, ne_of_eq_of_ne ((mfderiv_linear_comp (ρ R) hJtm v).symm.trans ?_)
      (mul_ne_zero hc.ne' hv)⟩
    rw [he.mfderiv_eq]
    exact mfderiv_linear_comp (cc • ρ R') (hj.mdifferentiableAt (by simp)) v

end Handles.Tower

end FusionFieldTheory
