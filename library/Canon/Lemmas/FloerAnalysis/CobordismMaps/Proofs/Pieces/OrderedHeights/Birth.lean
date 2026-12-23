/-
Births of ordered functions of the interior give births of ordered heights.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.OrderedHeights.Model
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.SmallBirth

/-!
# Births of models

A birth between ordered functions of the interior is shrunk to a short range of values and the
value is changed so that the logistic function of the levels is affine there; then the models of
the two functions differ by a birth of ordered heights.

## Main results

* `FloerAnalysis.Piece.isBirth_extend`: a birth seen on the bordism;
* `FloerAnalysis.Piece.eqvGen_of_birth`: models across a birth are joined by steps.
-/

noncomputable section

open Set Filter Function Topology HandleCalculus
open scoped Manifold ContDiff

namespace HandleCalculus.Ends

variable {U : Type} [TopologicalSpace U] [T2Space U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {E : Ends 4 U}

/-- A change of the value which fixes `0` and `1` and is the identity far out keeps the order and
gives a tame path to the changed function. -/
theorem IsOrdered.exists_path_postcomp {f : U → ℝ} (hf : E.IsOrdered f) {L : ℝ → ℝ} {θ η : ℝ}
    (hL : ContDiff ℝ ∞ L) (hd : ∀ z, 0 < deriv L z) (h0 : L 0 = 0) (h1 : L 1 = 1)
    (hid : ∀ z, η ≤ |z - θ| → L z = z) :
    ∃ H, E.IsTameFamily H ∧ (∀ t ∈ Icc (0 : ℝ) 1, E.IsOrdered (H t)) ∧ H 0 = f ∧
      H 1 = L ∘ f := by
  obtain ⟨hm, hl⟩ := Ends.isOrdered_iff.1 hf
  have hs := hm.isMorse.1
  set H : ℝ → U → ℝ := fun t u => (1 - t) * f u + t * L (f u) with hH
  have hfam : E.IsTameFamily fun _ : ℝ => f :=
    ⟨hs.comp contMDiff_snd, fun _ => hm.isTame, fun _ => tendsto_snd.eventually hm.isTame.pos⟩
  have hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry H) :=
    ((contMDiff_const.sub contMDiff_fst).mul (hs.comp contMDiff_snd)).add
      (contMDiff_fst.mul (hL.contMDiff.comp (hs.comp contMDiff_snd)))
  have hT : E.IsTameFamily H := hfam.congr hHs
    (hm.isTame.isCompact_preimage_Icc hs.continuous (θ - η) (θ + η)) fun t u hu => by
      have : η ≤ |f u - θ| := by
        by_contra! h
        rw [abs_lt] at h
        exact hu ⟨by linarith, by linarith⟩
      rw [hH]
      simp only [hid _ this]
      ring
  refine ⟨H, hT, fun t ht => ?_, by simp [hH], by ext u; simp [hH]⟩
  set φ : ℝ → ℝ := fun z => (1 - t) * z + t * L z
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.mul contDiff_id).add (contDiff_const.mul hL)
  have hφd : ∀ z, 0 < deriv φ z := fun z => by
    have h : HasDerivAt φ ((1 - t) * 1 + t * deriv L z) z :=
      ((hasDerivAt_id' z).const_mul (1 - t)).fun_add
        ((hL.differentiable (by simp) z).hasDerivAt.const_mul t)
    rw [h.deriv]
    rcases ht.2.eq_or_lt with rfl | hlt
    · simpa using hd z
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg ht.1 (hd z).le)
  obtain ⟨hm', hl'⟩ := FloerAnalysis.Piece.morse_levelled_postcomp hm.isMorse hl (φ := φ)
    (fun u => mem_univ _) (mem_univ _) (mem_univ _) (fun u => hφ.contDiffAt) (fun u => hφd _)
    ((strictMono_of_deriv_pos hφd).strictMonoOn _)
  rw [show φ 0 = 0 by simp [φ, h0], show φ 1 = 1 by simp [φ, h1]] at hl'
  exact Ends.isOrdered_iff.2 ⟨⟨hm', hT.isTame t⟩, hl'⟩

end HandleCalculus.Ends

namespace FloerAnalysis

namespace Piece

variable {X X' : BasedThreeManifold} {W : BasedCobordism X X'}
  {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U]
  [Nonempty X.toClosedOrientedManifold.carrier] [Nonempty X'.toClosedOrientedManifold.carrier]
  {ι : U → W.bordism.carrier} {E : Ends 4 U} {f₀ : W.bordism.carrier → ℝ}
  (hM : BordismB.IsInteriorModel W.bordism ι E f₀)
include hM

/-- Where the logistic function of two functions of the interior is affine in the two sides of a
birth, their extensions differ by a birth. -/
theorem isBirth_extend {f f' k k' : U → ℝ} {j : ℕ} {a c α β : ℝ}
    {ψ : OpenPartialHomeomorph U (BirthModel.Space 3)}
    (hb : HandleCalculus.IsBirth f f' j a c ψ) (hα : 0 < α)
    (hk : ∀ u ∈ ψ.source, Real.sigmoid (k u) = α * f u + β)
    (hk' : ∀ u ∈ ψ.source, Real.sigmoid (k' u) = α * f' u + β)
    (hout : ∀ u ∉ ψ.source, k' u = k u) :
    IsBirth W (BordismB.interiorExtend ι f₀ k) (BordismB.interiorExtend ι f₀ k') j := by
  have : Nonempty U := ⟨ψ.symm 0⟩
  set e := hM.isOpenEmbedding.toOpenPartialHomeomorph ι
  have hes : ∀ u, e.symm (ι u) = u := fun u => e.left_inv (by simp [e])
  set Ψ := e.symm.trans ψ
  have hmem : ∀ x ∈ Ψ.source, ∃ u ∈ ψ.source, ι u = x ∧ Ψ x = ψ u := fun x hx => by
    obtain ⟨hx1, hx2⟩ := hx
    exact ⟨e.symm x, hx2, e.right_inv hx1, rfl⟩
  refine ⟨α * a, α * c + β, Ψ, hb.le, mul_pos hα hb.scale_pos, fun x hx => ?_,
    ?_, ?_, fun z hz => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨u, -, rfl, -⟩ := hmem x hx
    exact hM.isInteriorPoint_apply u
  · intro x hx
    obtain ⟨u, hu, rfl, -⟩ := hmem x hx
    have hl := hM.isLocalDiffeomorph u
    have hev : e.symm =ᶠ[𝓝 (ι u)] hl.localInverse :=
      (hl.localInverse_eventuallyEq_right).mono fun y hy => by
        have hy' : ι (hl.localInverse y) = y := hy
        conv_lhs => rw [← hy']
        exact hes _
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine ContMDiffAt.comp (g := ψ) (f := e.symm) (ι u) ?_
      (hl.localInverse_contMDiffAt.congr_of_eventuallyEq hev)
    rw [hes]
    exact contMDiffAt_of_mem_maximalAtlas hb.mem_atlas hu
  · refine ContMDiffOn.congr (f := ι ∘ ψ.symm) ?_ fun z hz => rfl
    exact hM.isLocalDiffeomorph.contMDiff.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hb.mem_atlas).mono fun z hz => hz.1)
  · refine ⟨hb.closedBall_subset hz, ?_⟩
    show ψ.symm z ∈ e.source
    simp [e]
  · obtain ⟨u, hu, rfl, hΨ⟩ := hmem x hx
    rw [hΨ, hM.extend_apply, hk u hu, hb.eq_flat u hu]
    ring
  · obtain ⟨u, hu, rfl, hΨ⟩ := hmem x hx
    rw [hΨ, hM.extend_apply, hk' u hu, hb.eq_height u hu]
    ring
  · by_cases hi : (𝓡∂ 4).IsInteriorPoint x
    · obtain ⟨u, rfl⟩ := hM.exists_eq hi
      have hu : u ∉ ψ.source := fun hu => hx ⟨by simp [e], by
        show e.symm (ι u) ∈ ψ.source
        rwa [hes]⟩
      rw [hM.extend_apply, hM.extend_apply, hout u hu]
    · rw [hM.extend_apply_boundary _ hi, hM.extend_apply_boundary _ hi]

/-- A birth between ordered functions joins any models of them. -/
theorem eqvGen_of_birth [T2Space U] {f f' : U → ℝ} (hf : E.IsOrdered f) (hf' : E.IsOrdered f')
    {j : ℕ} {a c : ℝ} {ψ : OpenPartialHomeomorph U (BirthModel.Space 3)}
    (h : HandleCalculus.IsBirth f f' j a c ψ) {g g' : W.bordism.carrier → ℝ}
    (hg : IsModelOf W ι E f₀ f g) (hg' : IsModelOf W ι E f₀ f' g') :
    Relation.EqvGen (IsOrderedStep W) g g' := by
  obtain ⟨θ, hθ⟩ := hf.exists_small_birth hf' h
  -- the change of the value which makes the logistic function of the levels affine near `θ`
  set Φ : ℝ → ℝ := fun z => Real.sigmoid (level z) with hΦ
  set α := deriv Φ θ with hα
  set G : ℝ → ℝ := fun z => levelInv (endCoord (Φ θ + α * (z - θ))) with hG
  have hΦd : HasDerivAt Φ (deriv Real.sigmoid (level θ) * (endCoord (2 / 3) - endCoord (1 / 3)))
      θ :=
    ((contDiff_sigmoid.differentiable (by simp)) _).hasDerivAt.comp θ (hasDerivAt_level θ)
  have hαpos : 0 < α := by
    rw [hα, hΦd.deriv]
    exact mul_pos (deriv_sigmoid_pos _) (sub_pos.2 endCoord_third_lt)
  obtain ⟨ρ, hρ, hI⟩ : ∃ ρ > 0, ∀ z, |z - θ| < ρ → Φ θ + α * (z - θ) ∈ Ioo (0 : ℝ) 1 := by
    have hc : ContinuousAt (fun z => Φ θ + α * (z - θ)) θ := by fun_prop
    exact Metric.eventually_nhds_iff.1 (hc.eventually_mem (isOpen_Ioo.mem_nhds
      (by simp [hΦ, Real.sigmoid_pos, Real.sigmoid_lt_one])))
  have hI' : ∀ᶠ z in 𝓝 θ, Φ θ + α * (z - θ) ∈ Ioo (0 : ℝ) 1 :=
    Metric.eventually_nhds_iff.2 ⟨ρ, hρ, hI⟩
  have hGs : ∀ᶠ z in 𝓝 θ, ContDiffAt ℝ ∞ G z := hI'.mono fun z hz => by
    have h1 : ContDiffAt ℝ ∞ (fun z => Φ θ + α * (z - θ)) z :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
    exact (((contDiffOn_endCoord.contDiffAt (isOpen_Ioo.mem_nhds hz)).comp z h1).sub
      contDiffAt_const).div_const _
  have hΦG : ∀ {z}, Φ θ + α * (z - θ) ∈ Ioo (0 : ℝ) 1 → Φ (G z) = Φ θ + α * (z - θ) :=
    fun {z} hz => by
      simp only [hΦ, hG, level_levelInv]
      exact BordismB.sigmoid_endCoord hz
  have hGθ : G θ = θ := by
    simp only [hG, hΦ, sub_self, mul_zero, add_zero, BordismB.endCoord_sigmoid, levelInv_level]
  have hGd : deriv G θ = 1 := by
    have hev : Φ ∘ G =ᶠ[𝓝 θ] fun z => Φ θ + α * (z - θ) := hI'.mono fun z hz => hΦG hz
    have hlin : HasDerivAt (fun z => Φ θ + α * (z - θ)) α θ :=
      ((((hasDerivAt_id' θ).sub_const θ).const_mul α).const_add (Φ θ)).congr_deriv (mul_one α)
    have hΦθ : HasDerivAt Φ α (G θ) := by
      rw [hGθ, hα]; exact hΦd.differentiableAt.hasDerivAt
    have hc := hΦθ.comp θ ((hGs.self_of_nhds.differentiableAt (by simp)).hasDerivAt)
    have := hc.unique (hlin.congr_of_eventuallyEq hev)
    exact mul_left_cancel₀ hαpos.ne' (this.trans (mul_one α).symm)
  obtain ⟨η, hη, hη0, hη1⟩ : ∃ η > 0, (θ ≠ 0 → η ≤ |0 - θ|) ∧ (θ ≠ 1 → η ≤ |1 - θ|) := by
    refine ⟨min (if θ = 0 then 1 else |0 - θ|) (if θ = 1 then 1 else |1 - θ|), lt_min ?_ ?_,
      fun e => (min_le_left _ _).trans (by rw [if_neg e]),
      fun e => (min_le_right _ _).trans (by rw [if_neg e])⟩
    · split_ifs with e
      · exact one_pos
      · simpa using e
    · split_ifs with e
      · exact one_pos
      · exact abs_pos.2 (sub_ne_zero.2 (Ne.symm e))
  obtain ⟨L, r, hr0, hLs, hLd, hLid, hLG⟩ := exists_deriv_pos_eq_germ hη hGs hGθ hGd
  have hLθ : L θ = θ := (hLG θ (by simpa using hr0)).trans hGθ
  have hL0 : L 0 = 0 := by
    by_cases e : θ = 0
    · exact e ▸ hLθ
    · exact hLid _ (hη0 e)
  have hL1 : L 1 = 1 := by
    by_cases e : θ = 1
    · exact e ▸ hLθ
    · exact hLid _ (hη1 e)
  obtain ⟨f'', a', c', ψ', S, ⟨H, hH, hHo, hH0, hH1⟩, hf'', hb, hS, hψS, hclose⟩ :=
    hθ (min r ρ) (lt_min hr0 hρ)
  obtain ⟨P, hP, hPo, hP0, hP1⟩ := hf.exists_path_postcomp hLs hLd hL0 hL1 hLid
  obtain ⟨P', hP', hP'o, hP'0, hP'1⟩ := hf''.exists_path_postcomp hLs hLd hL0 hL1 hLid
  have hf₁ : E.IsOrdered (L ∘ f) := hP1 ▸ hPo 1 (right_mem_Icc.2 zero_le_one)
  have hf₁' : E.IsOrdered (L ∘ f'') := hP'1 ▸ hP'o 1 (right_mem_Icc.2 zero_le_one)
  have hs₁ := hf₁.isMorse.isMorse.1
  have hs₁' := hf₁'.isMorse.isMorse.1
  -- one level for both
  set γ := Real.smoothTransition
  obtain ⟨A, C, hroom, hSA⟩ := Ends.exists_hasRoom (E := E)
    (K := fun t u => level ((1 - γ t) * L (f u) + γ t * L (f'' u)))
    (by
      have hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × U => γ q.1 :=
        Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
      exact contDiff_level.contMDiff.comp (((contMDiff_const.sub hγ).mul
        (hs₁.comp contMDiff_snd)).add (hγ.mul (hs₁'.comp contMDiff_snd))))
    (fun t => (tendsto_snd.eventually
      (hf₁.isMorse.isTame.pos.and hf₁'.isMorse.isTame.pos)).mono fun q hq =>
        Manifold.differential_postcomp_pos (φ := level)
          (f := fun u => (1 - γ q.1) * L (f u) + γ q.1 * L (f'' u))
          (((contMDiff_const.mul hs₁).add (contMDiff_const.mul hs₁') q.2).mdifferentiableAt
            (by simp)) (deriv_level_pos _)
          (Manifold.differential_convexComb_pos ((hs₁ q.2).mdifferentiableAt (by simp))
            ((hs₁' q.2).mdifferentiableAt (by simp))
            ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ hq.1 hq.2))
    (((finite_singleton (1 : ℝ)).insert 0).isCompact) hS
  have hr₀ : E.HasRoom A C (level ∘ (L ∘ f)) := by
    simpa [γ, Real.smoothTransition.zero, comp_def] using hroom 0 (mem_insert _ _)
  have hr₁ : E.HasRoom A C (level ∘ (L ∘ f'')) := by
    simpa [γ, Real.smoothTransition.one, comp_def] using hroom 1 (mem_insert_of_mem _ rfl)
  -- on the chart the models are affine in the two functions
  have hval : ∀ (q : U → ℝ), ∀ u ∈ ψ'.source, |q u - θ| < min r ρ →
      Real.sigmoid (E.blend A C (level ∘ (L ∘ q)) u) = α * q u + (Φ θ - α * θ) :=
    fun q u hu hq => by
      rw [Ends.blend_eq (hSA u (hψS hu)).le, comp_apply, comp_apply,
        hLG _ (hq.trans_le (min_le_left _ _))]
      exact (hΦG (hI _ (hq.trans_le (min_le_right _ _)))).trans (by ring)
  have hbirth := isBirth_extend hM (k := E.blend A C (level ∘ (L ∘ f)))
    (k' := E.blend A C (level ∘ (L ∘ f''))) hb hαpos
    (fun u hu => hval f u hu (hclose u hu).1) (fun u hu => hval f'' u hu (hclose u hu).2)
    fun u hu => by simp only [Ends.blend, comp_apply, hb.eq_outside u hu]
  have hm₀ : IsModelOf W ι E f₀ (L ∘ f)
      (BordismB.interiorExtend ι f₀ (E.blend A C (level ∘ (L ∘ f)))) := ⟨hf₁, A, C, hr₀, rfl⟩
  have hm₁ : IsModelOf W ι E f₀ (L ∘ f'')
      (BordismB.interiorExtend ι f₀ (E.blend A C (level ∘ (L ∘ f'')))) := ⟨hf₁', A, C, hr₁, rfl⟩
  obtain ⟨g₂, hg₂⟩ := exists_isModelOf (W := W) (ι := ι) (f₀ := f₀) hf''
  subst hH0 hH1
  rw [← hP0] at hg
  rw [← hP'0] at hg₂
  rw [← hP1] at hm₀ hbirth
  rw [← hP'1] at hm₁ hbirth
  refine .trans _ _ _ (eqvGen_of_path hM hP hPo hg hm₀) ?_
  refine .trans _ _ _ (.rel _ _ (.inr ⟨hm₀.isOrdered hM, hm₁.isOrdered hM, j, hbirth⟩)) ?_
  refine .trans _ _ _ (.symm _ _ (eqvGen_of_path hM hP' hP'o hg₂ hm₁)) ?_
  rw [hP'0] at hg₂
  exact .symm _ _ (eqvGen_of_path hM hH (fun t _ => hHo t) hg' hg₂)

end Piece

end FloerAnalysis

end
