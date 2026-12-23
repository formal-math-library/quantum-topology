/-
The motion of the sphere between two diagrams that agree in a disc, fixing that disc.
-/
import Canon.Braid.Yamada.Proofs.AgreeInDisc

/-!
# A motion that fixes the disc of agreement

`Diagram.PlaneDiagram.sphereIsotopic_of_agreeInDisc` moves two diagrams that agree in a disc onto
each other on the sphere.  To follow the region of the pole the motion itself is needed: it is
supported, in the coordinate of that proof, in the open unit disc, hence fixes the closed disc of
agreement.

## Main results

* `LowDimensionalTopology.exists_sphereFamily_of_agreeInDisc`: the motion.
-/

open scoped Manifold ContDiff Topology ComplexConjugate RealInnerProductSpace
open Set Filter Metric Complex Diagram Diagram.PlaneDiagram

noncomputable section

namespace LowDimensionalTopology

variable {k : ℕ}

/-- **A motion fixing the disc of agreement.**  For two diagrams with all crossings in a disc,
every component of the first meeting it, which agree near their points of the closed disc and
cross its circle transversally, an isotopy of the sphere fixes the closed disc and carries the
first onto the second, with the overcrossings, up to changes of parameter. -/
theorem exists_sphereFamily_of_agreeInDisc {D D' : PlaneDiagram k}
    {c : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 0 < ρ) (hcr : ∀ p ∈ D.crossings, p ∈ ball c ρ)
    (hcr' : ∀ p ∈ D'.crossings, p ∈ ball c ρ) (hmeet : ∀ i, ∃ t, D i t ∈ ball c ρ)
    (hmem : ∀ i t, D i t ∈ closedBall c ρ ↔ D' i t ∈ closedBall c ρ)
    (hagree : ∀ i t, D i t ∈ closedBall c ρ →
      D i =ᶠ[𝓝 t] D' i ∧ (D.IsOver i t ↔ D'.IsOver i t))
    (htr : ∀ i t, ‖D i t - c‖ = ρ → ⟪D i t - c, deriv (D i) t⟫ ≠ 0) :
    ∃ (Ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (χ : Fin k → ℝ → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Ψ x.1 x.2) ∧
      Ψ 0 = Diffeomorph.refl _ _ _ ∧
      (∀ z ∈ closedBall c ρ, Ψ 1 (toTwoSphere z) = toTwoSphere z) ∧
      (∀ i, IsCircleReparam (χ i)) ∧
      (∀ i t, Ψ 1 (toTwoSphere (D i t)) = toTwoSphere (D' i (χ i t))) ∧
      ∀ i t, D'.IsOver i (χ i t) ↔ D.IsOver i t := by
  obtain ⟨o, hob, ho⟩ := exists_mem_ball_notMem D D' c hρ
  set d := complexPlane.symm (c - o) with hd
  set P := ρ ^ 2 - normSq d with hP
  have hP0 : 0 < P := by
    rw [hP, normSq_eq_norm_sq, hd, LinearIsometryEquiv.norm_map, sub_pos, norm_sub_rev,
      ← dist_eq_norm]
    exact pow_lt_pow_left₀ hob dist_nonneg two_ne_zero
  have hρ' := hρ.ne'
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ'
  have hPC : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hP0.ne'
  let ζ : EuclideanSpace ℝ (Fin 2) → ℂ := fun z => complexPlane.symm (z - o)
  have hζ0 : ∀ {z}, z ≠ o → ζ z ≠ 0 := fun {z} h h' =>
    h (sub_eq_zero.1 ((LinearIsometryEquiv.map_eq_zero_iff _).1 h'))
  have hζd : ∀ z, normSq (ζ z - d) = ‖z - c‖ ^ 2 := fun z => by
    rw [normSq_eq_norm_sq, hd, ← map_sub, LinearIsometryEquiv.norm_map, sub_sub_sub_cancel_right]
  have hw : ∀ {z}, z ≠ o → (1 ≤ ‖discCoord P ρ d (ζ z)‖ ↔ z ∈ closedBall c ρ) ∧
      (1 < ‖discCoord P ρ d (ζ z)‖ ↔ z ∈ ball c ρ) := fun {z} hz => by
    have hk : 0 < P / (ρ ^ 2 * normSq (ζ z)) :=
      div_pos hP0 (mul_pos (pow_pos hρ 2) (normSq_pos.2 (hζ0 hz)))
    have h := normSq_discCoord hP hρ' (hζ0 hz)
    rw [normSq_eq_norm_sq, hζd, mul_div_right_comm] at h
    rw [mem_closedBall, mem_ball, dist_eq_norm, ← one_le_sq_iff₀ (norm_nonneg _),
      ← one_lt_sq_iff₀ (norm_nonneg (discCoord P ρ d (ζ z))), h, le_add_iff_nonneg_right,
      lt_add_iff_pos_right, mul_nonneg_iff_of_pos_left hk, mul_pos_iff_of_pos_left hk, sub_nonneg,
      sub_pos, pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero,
      pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero]
    exact ⟨Iff.rfl, Iff.rfl⟩
  let U : Fin k → ℝ → ℂ := fun i t => discCoord P ρ d (ζ (D i t))
  let V : Fin k → ℝ → ℂ := fun i t => discCoord P ρ d (ζ (D' i t))
  have hderiv : ∀ {E : PlaneDiagram k} i t,
      HasDerivAt (fun x => ζ (E i x)) (complexPlane.symm (deriv (E i) t)) t := fun {E} i t =>
    complexPlane.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (((E.contDiff i).differentiable (by simp) t).hasDerivAt.sub_const o)
  have hside : ∀ (E : PlaneDiagram k), (∀ i t, E i t ≠ o) → (∀ p ∈ E.crossings, p ∈ ball c ρ) →
      (∀ i, ContDiff ℝ ∞ fun t => discCoord P ρ d (ζ (E i t))) ∧
      (∀ i t, deriv (fun x => discCoord P ρ d (ζ (E i x))) t ≠ 0) ∧
      ∀ i j s t, discCoord P ρ d (ζ (E i s)) = discCoord P ρ d (ζ (E j t)) →
        SameParam i j s t ∨ 1 < ‖discCoord P ρ d (ζ (E i s))‖ := by
    intro E hE hEc
    refine ⟨fun i => ?_, fun i t => ?_, fun i j s t h => ?_⟩
    · exact ((contDiff_const.mul ((complexPlane.symm.contDiff.comp
        ((E.contDiff i).sub contDiff_const)).inv fun t => hζ0 (hE i t))).add
          contDiff_const).div_const _
    · have h := (((hderiv i t).fun_inv (hζ0 (hE i t))).const_mul (P : ℂ)).add_const (conj d)
        |>.div_const (ρ : ℂ)
      simp only [← div_eq_mul_inv] at h
      rw [show (fun x => discCoord P ρ d (ζ (E i x))) =
        fun x => ((P : ℂ) / ζ (E i x) + conj d) / ρ from rfl, h.deriv]
      exact div_ne_zero (mul_ne_zero hPC (div_ne_zero (neg_ne_zero.2
        ((LinearIsometryEquiv.map_eq_zero_iff _).not.2 (E.deriv_ne_zero i t)))
          (pow_ne_zero 2 (hζ0 (hE i t))))) hρC
    · refine or_iff_not_imp_left.2 fun hst => (hw (hE i s)).2.2 (hEc _ ⟨i, j, s, t, rfl, ?_, hst⟩)
      have := complexPlane.symm.injective (discCoord_injective hP0.ne' hρ' h)
      exact (sub_left_inj.1 this).symm
  obtain ⟨hU, hU', hUd⟩ := hside D (fun i t => (ho i t).1) hcr
  obtain ⟨hV, hV', hVd⟩ := hside D' (fun i t => (ho i t).2) hcr'
  have hdata : ChordData U V :=
    { contDiff_left := hU
      contDiff_right := hV
      periodic_left := fun i => (D.periodic i).comp fun z => discCoord P ρ d (ζ z)
      periodic_right := fun i => (D'.periodic i).comp fun z => discCoord P ρ d (ζ z)
      immersed_left := hU'
      immersed_right := hV'
      double_left := hUd
      double_right := hVd
      agree := fun i t h => by
        rw [(hw (ho i t).1).1, (hw (ho i t).2).1, ← hmem, or_self] at h
        exact (hagree i t h).1.fun_comp fun z => discCoord P ρ d (ζ z)
      leaves := fun i => (hmeet i).imp fun t ht => (hw (ho i t).1).2.2 ht
      transverse := fun i t ht => by
        have hne := fun x => hζ0 (ho i x).1
        have hns : (fun x => normSq (U i x)) = fun x =>
            1 + P * (ρ ^ 2 - ‖D i x - c‖ ^ 2) / (ρ ^ 2 * ‖ζ (D i x)‖ ^ 2) := funext fun x => by
          rw [normSq_discCoord hP hρ' (hne x), hζd, normSq_eq_norm_sq (ζ (D i x))]
        have hcircle : ρ ^ 2 - ‖D i t - c‖ ^ 2 = 0 := by
          have h1 := congrFun hns t
          rw [normSq_eq_norm_sq, ht, one_pow, left_eq_add, div_eq_zero_iff, mul_eq_zero] at h1
          rcases h1 with (h1 | h1) | h1
          · exact absurd h1 hP0.ne'
          · exact h1
          · exact absurd h1 (by simp [hρ', hne t])
        have hD := ((D.contDiff i).differentiable (by simp) t).hasDerivAt.sub_const c
        have hden := ((hderiv (E := D) i t).norm_sq.const_mul (ρ ^ 2))
        have h := ((((hasDerivAt_const t (ρ ^ 2)).sub hD.norm_sq).const_mul P).div hden
          (by simp [hρ', hne t])).const_add 1
        rw [hns]
        refine ne_of_eq_of_ne h.deriv ?_
        simp only [Pi.sub_apply, hcircle, mul_zero, zero_mul, sub_zero, zero_sub]
        refine div_ne_zero (mul_ne_zero (mul_ne_zero hP0.ne' (neg_ne_zero.2 (mul_ne_zero two_ne_zero
          (htr i t ?_)))) (by simp [hρ', hne t])) (pow_ne_zero 2 (by simp [hρ', hne t]))
        exact (pow_left_inj₀ (norm_nonneg _) hρ.le two_ne_zero).1 (sub_eq_zero.1 hcircle).symm }
  obtain ⟨T, K, χ, hK, hKball, hfix, hχ, hT, hχid⟩ := hdata.exists_motion
  -- the motion in the coordinate `P / ζ`
  let A : ℂ → ℂ := fun u => (u + conj d) / ρ
  let B : ℂ → ℂ := fun v => ρ * v - conj d
  have hAB : ∀ v, A (B v) = v := fun v => by simp [A, B, hρC]
  have hBA : ∀ u, B (A u) = u := fun u => by simp [A, B, mul_div_cancel₀ _ hρC]
  have hsm : ∀ {f : ℝ → ℂ → ℂ}, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun x : ℝ × ℂ => f x.1 x.2) → ContDiff ℝ ∞ fun x : ℝ × ℂ => B (f x.1 (A x.2)) := by
    intro f hf
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hf
    exact (contDiff_const.mul (hf.contDiff.comp (contDiff_fst.prodMk
      ((contDiff_snd.add contDiff_const).div_const _)))).sub contDiff_const
  obtain ⟨Ψ, hΨ, hΨ0, hnear, hΨ1⟩ := exists_sphereFamily hP0.ne' o
    (φ := fun s u => B (T.toFun s (A u))) (φ' := fun s u => B (T.invFun s (A u)))
    (hsm T.contMDiff_toFun) (hsm T.contMDiff_invFun)
    (fun s u => by simp only [hAB, T.left_inv, hBA])
    (fun s u => by simp only [hAB, T.right_inv, hBA]) (fun u => by simp only [T.zero, hBA])
    (hK.image ((continuous_const.mul continuous_id).sub continuous_const : Continuous B))
    (fun s u hu => by rw [hfix s _ fun h => hu ⟨_, h, hBA u⟩, hBA])
  have hmove : ∀ i t, Ψ 1 (toTwoSphere (D i t)) = toTwoSphere (D' i (χ i t)) := fun i t => by
    have h1 : T.toFun 1 (A ((P : ℂ) / ζ (D i t))) = A ((P : ℂ) / ζ (D' i (χ i t))) := hT i t
    rw [hΨ1 _ (ho i t).1]
    simp only [ζ] at h1
    simp only [h1, hBA]
    rw [inftyChart_eq_toTwoSphere hP0.ne' o (div_ne_zero hPC (hζ0 (ho i (χ i t)).2)),
      div_div_cancel₀ hPC, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]
  refine ⟨Ψ, χ, hΨ, hΨ0, fun z hz => (hnear z ?_).self_of_nhds, hχ, hmove, fun i t => ?_⟩
  · rcases eq_or_ne z o with rfl | hzo
    · exact Or.inl rfl
    · refine Or.inr fun ⟨v, hv, hBv⟩ => ?_
      have h1 := (hw hzo).1.2 hz
      rw [show discCoord P ρ d (ζ z) = A (B v) from congrArg A hBv.symm, hAB] at h1
      exact not_lt.2 h1 (mem_ball_zero_iff.1 (hKball hv))
  · by_cases hin : D i t ∈ closedBall c ρ
    · rw [hχid i t ((hw (ho i t).1).1.2 hin)]
      exact (hagree i t hin).2.symm
    · have hout : D' i (χ i t) ∉ closedBall c ρ := fun h => by
        have h' := (hmem i _).2 h
        have he : χ i (χ i t) = χ i t := hχid i _ ((hw (ho i _).1).1.2 h')
        exact hin ((hχ i).strictMono.injective he ▸ h')
      refine iff_of_false (fun h => hout ?_) fun h => hin ?_
      · obtain ⟨j, u, hju, hne⟩ := D'.isOver_crossing h
        exact ball_subset_closedBall (hcr' _ ⟨i, j, χ i t, u, rfl, hju.symm, hne⟩)
      · obtain ⟨j, u, hju, hne⟩ := D.isOver_crossing h
        exact ball_subset_closedBall (hcr _ ⟨i, j, t, u, rfl, hju.symm, hne⟩)

end LowDimensionalTopology
