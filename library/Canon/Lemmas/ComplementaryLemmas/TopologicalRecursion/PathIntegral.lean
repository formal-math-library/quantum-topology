/-
Integrals of functions with a primitive along paths in the plane.
-/
import Canon.Analysis.Complex.TopologicalRecursion.BakerAkhiezer

/-!
# Path integrals by primitives

The integrals `TopologicalRecursion.pathIntegral` and `TopologicalRecursion.iteratedPathIntegral`
along a continuously differentiable path, or along two such paths in a row, are differences of a
primitive and products of such differences.
-/

noncomputable section

namespace ComplementaryLemmas.PathIntegral

open TopologicalRecursion Set

variable {U : Set ℂ} {a b c : U}

/-- A path in `U` along which functions are integrated by their primitives: for `f` continuous on
the path and `F` with `F' = f` at its points, `f` is integrable along the path and its integral is
the difference of the values of `F` at the ends. -/
def IsPrimitivePath (γ : Path a b) : Prop :=
  ∀ f F : ℂ → ℂ, ContinuousOn f (range fun t => (γ t : ℂ)) →
    (∀ t, HasDerivAt F (f (γ t)) (γ t)) →
      CurveIntegrable (fun p => f p • ContinuousLinearMap.id ℂ ℂ)
        (γ.map continuous_subtype_val) ∧ pathIntegral γ f = F b - F a

/-- Continuously differentiable paths integrate by primitives. -/
theorem isPrimitivePath_of_contDiffOn (γ : Path a b)
    (hγ : ContDiffOn ℝ 1 (γ.map continuous_subtype_val).extend (Icc 0 1)) :
    IsPrimitivePath γ := by
  intro f F hf hF
  set δ := γ.map continuous_subtype_val with hδ
  have hint : CurveIntegrable (fun p => f p • ContinuousLinearMap.id ℂ ℂ) δ :=
    ContinuousOn.curveIntegrable_of_contDiffOn (s := range fun t => (γ t : ℂ))
      (hf.smul continuousOn_const) hγ fun t => ⟨t, rfl⟩
  refine ⟨hint, ?_⟩
  have hext : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s, δ.extend t = (γ s : ℂ) := fun t ht =>
    ⟨⟨t, ht⟩, by rw [Path.extend_apply _ ht]; rfl⟩
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F ∘ δ.extend)
    (f' := curveIntegralFun (fun p => f p • ContinuousLinearMap.id ℂ ℂ) δ) zero_le_one
    (fun t ht => ?_) (fun t ht => ?_) hint
  · rw [pathIntegral, curveIntegral_def, key]
    simp
  · obtain ⟨s, hs⟩ := hext t ht
    have h1 : ContinuousAt F (δ.extend t) := hs ▸ (hF s).continuousAt
    exact h1.comp_continuousWithinAt (hγ.continuousOn t ht)
  · obtain ⟨s, hs⟩ := hext t (Ioo_subset_Icc_self ht)
    have hnhds : Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have h1 : HasDerivAt δ.extend (derivWithin δ.extend (Icc 0 1) t) t := by
      rw [derivWithin_of_mem_nhds hnhds]
      exact ((hγ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
        hnhds).hasDerivAt
    have h2 : HasDerivAt F (f (δ.extend t)) (δ.extend t) := hs ▸ hF s
    rw [curveIntegralFun_def]
    exact (h2.scomp_of_eq t h1 rfl).congr_deriv (by simp [mul_comm])

/-- Straight segments integrate by primitives. -/
theorem isPrimitivePath_of_eq_segment (γ : Path a b)
    (hγ : γ.map continuous_subtype_val = Path.segment (a : ℂ) b) : IsPrimitivePath γ := by
  refine isPrimitivePath_of_contDiffOn γ ?_
  rw [hγ]
  have h : ContDiff ℝ 1 fun t : ℝ => (t : ℂ) * (b - a) + a :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).add contDiff_const
  exact h.contDiffOn.congr fun t ht => by
    rw [Path.eqOn_extend_segment _ _ ht]
    simp [AffineMap.lineMap_apply]

/-- Constant paths integrate by primitives. -/
theorem isPrimitivePath_refl (a : U) : IsPrimitivePath (Path.refl a) :=
  isPrimitivePath_of_contDiffOn _ <| by
    have : ⇑((Path.refl a).map continuous_subtype_val).extend = fun _ => (a : ℂ) := rfl
    rw [this]
    exact contDiffOn_const

/-- Two paths in a row integrate by primitives if both do. -/
theorem IsPrimitivePath.trans {γ : Path a b} {δ : Path b c} (hγ : IsPrimitivePath γ)
    (hδ : IsPrimitivePath δ) : IsPrimitivePath (γ.trans δ) := by
  intro f F hf hF
  have hr := Path.trans_range γ δ
  have h1 : ∀ t, ∃ s, ((γ.trans δ) s : ℂ) = γ t := fun t => by
    obtain ⟨s, hs⟩ : γ t ∈ range (γ.trans δ) := hr ▸ Or.inl ⟨t, rfl⟩
    exact ⟨s, congrArg Subtype.val hs⟩
  have h2 : ∀ t, ∃ s, ((γ.trans δ) s : ℂ) = δ t := fun t => by
    obtain ⟨s, hs⟩ : δ t ∈ range (γ.trans δ) := hr ▸ Or.inr ⟨t, rfl⟩
    exact ⟨s, congrArg Subtype.val hs⟩
  obtain ⟨i1, e1⟩ := hγ f F (hf.mono (range_subset_iff.2 h1)) fun t => by
    obtain ⟨s, hs⟩ := h1 t
    exact hs ▸ hF s
  obtain ⟨i2, e2⟩ := hδ f F (hf.mono (range_subset_iff.2 h2)) fun t => by
    obtain ⟨s, hs⟩ := h2 t
    exact hs ▸ hF s
  rw [pathIntegral] at e1 e2 ⊢
  rw [Path.map_trans, curveIntegral_trans i1 i2, e1, e2]
  exact ⟨i1.trans i2, by ring⟩

/-- The integral along a path reads only the values on the path. -/
theorem pathIntegral_congr (γ : Path a b) {f g : ℂ → ℂ} (h : ∀ t, f (γ t) = g (γ t)) :
    pathIntegral γ f = pathIntegral γ g := by
  rw [pathIntegral, pathIntegral, curveIntegral_def, curveIntegral_def]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hs : (γ.map continuous_subtype_val).extend t = γ ⟨t, ht⟩ := by
    rw [Path.extend_apply _ ht]
    rfl
  simp only [curveIntegralFun_def, hs, h]

/-- Constants come out of the integral along a path. -/
theorem pathIntegral_const_mul (γ : Path a b) (k : ℂ) (f : ℂ → ℂ) :
    pathIntegral γ (fun p => k * f p) = k * pathIntegral γ f := by
  rw [pathIntegral, pathIntegral, ← smul_eq_mul, ← curveIntegral_fun_smul]
  congr 1
  funext p
  exact mul_smul _ _ _

/-- The iterated integral along a path reads only the values on the path. -/
theorem iteratedPathIntegral_congr (γ : Path a b) :
    ∀ (l : ℕ) {v w : (Fin l → ℂ) → ℂ}, (∀ s : Fin l → unitInterval,
      v (fun i => γ (s i)) = w fun i => γ (s i)) →
        iteratedPathIntegral γ l v = iteratedPathIntegral γ l w
  | 0, v, w, h => by
    simp only [iteratedPathIntegral]
    convert h Fin.elim0 using 2
  | l + 1, v, w, h => by
    simp only [iteratedPathIntegral]
    refine pathIntegral_congr γ fun t => iteratedPathIntegral_congr γ l fun s => ?_
    convert h (Fin.cons t s) using 2 <;>
      exact funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- The iterated integral of a product of functions of one variable is a power. -/
theorem iteratedPathIntegral_prod (γ : Path a b) (f : ℂ → ℂ) :
    ∀ (l : ℕ) (k : ℂ), iteratedPathIntegral γ l (fun z => k * ∏ i, f (z i)) =
      k * pathIntegral γ f ^ l
  | 0, k => by simp [iteratedPathIntegral]
  | l + 1, k => by
    simp only [iteratedPathIntegral, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h : ∀ p, iteratedPathIntegral γ l (fun ps => k * (f p * ∏ i, f (ps i))) =
        k * pathIntegral γ f ^ l * f p := fun p => by
      simp only [← mul_assoc]
      rw [iteratedPathIntegral_prod γ f l (k * f p)]
      ring
    simp only [h]
    rw [pathIntegral_const_mul, pow_succ, mul_assoc]

end ComplementaryLemmas.PathIntegral
