/-
Lemmas only: a surface and a four-chain near the boundary of the surface.
-/
import Canon.Lemmas.BareCurves.CrossFields
import Canon.Lemmas.BareCurves.HitFan
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLoop

/-!
# Near the rim

A surface leaves a threefold along its boundary in the direction of the boundary, turned by the
normal directions of the threefold. So near the boundary it has a direction across that of the
four-chain.

## Main results

* `BareCurves.IsTube.hasDerivAt_rim`: the direction of the boundary.
* `BareCurves.eventually_near_rim`: the surface and the moving chain near the boundary.
* `BareCurves.exists_continuousOn_normalCoord`: the field of the chain across the surface.
-/

open Filter Function Knot Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Independent vectors have different directions. -/
theorem direction_ne {a v : R3} (h : LinearIndependent ℝ ![a, v]) {ε : ℝ} (hε : ε ≠ 0) :
    direction a ≠ direction (ε • v) := fun h1 => by
  have h2 := (LinearIndependent.pair_iff.1 h) (-‖a‖⁻¹) (‖ε • v‖⁻¹ * ε) (by
    rw [neg_smul, neg_add_eq_zero, mul_smul]
    exact h1)
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (smul_ne_zero hε (h.ne_zero 1)))) hε h2.2

/-- The axis of a number may be replaced by its direction. -/
theorem normalCoord_direction (a v x : R3) : normalCoord (direction a) v x = normalCoord a v x := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [direction, smul_zero]
  · exact normalCoord_smul (inv_pos.2 (norm_pos_iff.2 ha)) a v x

/-- The number of a field across an axis extends to the points at which the axis has a limit. -/
theorem exists_continuousOn_normalCoord {X : Type*} [TopologicalSpace X] {I Ω : Set X}
    (hI : Dense I) {a v d : X → R3} (hv : Continuous v) (hd : Continuous d)
    (h : ∀ p ∈ Ω, ∃ T, cross T (v p) ≠ 0 ∧
      Tendsto (fun q => direction (a q)) (𝓝[I] p) (𝓝 (direction T))) :
    ∃ z : X → ℂ, ContinuousOn z Ω ∧ ∀ p T, cross T (v p) ≠ 0 →
      Tendsto (fun q => direction (a q)) (𝓝[I] p) (𝓝 (direction T)) →
        z p = normalCoord T (v p) (d p) / normalCoord T (v p) (v p) := by
  let F : X → ℂ := fun q => normalCoord (a q) (v q) (d q) / normalCoord (a q) (v q) (v q)
  have h1 : ∀ p T, cross T (v p) ≠ 0 →
      Tendsto (fun q => direction (a q)) (𝓝[I] p) (𝓝 (direction T)) → Tendsto F (𝓝[I] p)
        (𝓝 (normalCoord T (v p) (d p) / normalCoord T (v p) (v p))) := by
    intro p T hT hp
    obtain ⟨h2, h3⟩ := cross_ne_zero_iff.1 hT
    have h4 : direction T ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h2)) h2
    have h5 := hv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := p) (s := I))
    have h6 := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := p) (s := I))
    have h7 := ((continuousAt_normalCoord (q := (direction T, v p, d p)) h4).tendsto.comp
      (hp.prodMk_nhds (h5.prodMk_nhds h6))).div ((continuousAt_normalCoord
        (q := (direction T, v p, v p)) h4).tendsto.comp (hp.prodMk_nhds (h5.prodMk_nhds h5))) (by
          rw [normalCoord_direction, normalCoord_self h2]
          exact Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 h3)))
    simp only [normalCoord_direction] at h7
    exact h7.congr fun q => by simp only [Pi.div_apply, comp_apply, normalCoord_direction, F]
  refine ⟨extendFrom I F, continuousOn_extendFrom (hI.closure_eq ▸ subset_univ Ω) fun p hp => ?_,
    fun p T hT hp => extendFrom_eq (hI.closure_eq ▸ mem_univ p) (h1 p T hT hp)⟩
  obtain ⟨T, hT, hp⟩ := h p hp
  exact ⟨_, h1 p T hT hp⟩

section Tangent

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {U : Opens R3} {j : U → Room} {N : U → R3 →L[ℝ] Room} {P : Set U}
  {Θ : Room → R3 × R3} {O : Set Room} {f : S → Room}

/-- **The rim** runs in the direction in which the surface leaves the threefold. -/
theorem IsTube.hasDerivAt_rim (hT : IsTube j N P Θ O) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Room) ∞ f)
    {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) {c : ℝ → U} (hc : ∀ t, j (c t) = f (γ t))
    {t : ℝ} (hb : γ t ∈ (𝓡∂ 2).boundary S) (hO : j (c t) ∈ O) {τ : R3}
    (hτ : (show Room from mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) f (γ t) (EuclideanSpace.single 1 (1 : ℝ))) =
      (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j (c t)) τ) :
    HasDerivAt (fun t => (c t : R3)) (BorderedRiemannSurface.boundarySpeed γ univ t • τ) t := by
  have h1 := (hf.mdifferentiable (by simp) (γ t)).hasMFDerivAt.comp t
    (hγ.mdifferentiable (by simp) t).hasMFDerivAt
  have h2 : HasFDerivAt (f ∘ γ) (show ℝ →L[ℝ] Room from (mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) f (γ t)).comp
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) t := h1.hasFDerivAt
  have h3 := (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t
    ((hT.contDiff.differentiable (by simp) (f (γ t))).hasFDerivAt.comp_hasDerivAt t h2.hasDerivAt)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have h4 : (show ℝ →L[ℝ] Room from (mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) f (γ t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) 1 = BorderedRiemannSurface.boundarySpeed γ univ t •
          (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j (c t)) τ := by
      rw [← hτ]
      exact (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) f (γ t)) (mfderiv_eq_boundarySpeed_smul
        (hγ.mdifferentiable (by simp) t) hb)).trans (map_smul _ _ _)
    have h5 := hT.fderiv_core (c t) hO τ 0
    rw [map_zero, add_zero, hc] at h5
    rw [h4, map_smul, h5]
    rfl
  · filter_upwards [(hf.continuous.comp hγ.continuous).continuousAt.eventually
      (hT.isOpen.mem_nhds (hc t ▸ hO : f (γ t) ∈ O))] with s hs
    have h4 := hT.apply_core (c s) (by rwa [hc])
    rw [hc] at h4
    exact (congrArg Prod.fst h4).symm

end Tangent

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {U : Opens R3} {j : U → Room} {N : U → R3 →L[ℝ] Room}
  {P : Set U} {D : Bool → ℝ → R3 → R3} {e : Bool → U → W} {g : ℝ → W → Room} {Θ : Room → R3 × R3}
  {O : Set Room} {C : Set U} {B : Bool → Set W} {K : Set S} {f : S → Room}

/-- **Near the rim** the surface has a direction across that of the chain, and meets the chain only
in the blocks. -/
theorem eventually_near_rim (hB : ∀ b, IsBlock o (D b) (e b) g Θ O C (B b))
    (h : ∀ b, IsFan j N P Θ O (D b) o (e b) g) (hD : ∀ s m, D false s m = -D true s m)
    (hCP : C ⊆ P) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Room) ∞ f) (hK : IsOpen K)
    (hint : ∀ p ∈ K ∩ (𝓡∂ 2).interior S, f p ∉ range j) {p₀ : S}
    (hp₀ : p₀ ∈ K ∩ (𝓡∂ 2).boundary S) {m : U} (hmC : m ∈ C) (hm : j m = f p₀)
    (hb : ∀ᶠ p in 𝓝 p₀, p ∈ (𝓡∂ 2).boundary S → f p ∈ range j) {τ : R3}
    (hτ : (show Room from mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) f p₀ (EuclideanSpace.single 0 (1 : ℝ))) =
      N m τ) (h0 : LinearIndependent ℝ ![τ, D true 0 m])
    (h1 : LinearIndependent ℝ ![τ, D true 1 m]) :
    ∀ᶠ p in 𝓝 p₀, f p ∈ O ∧ (p ∈ (𝓡∂ 2).interior S →
      cross (Θ (f p)).2 (D true 0 (Θ (f p)).1) ≠ 0 ∧
        ∀ b, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ B b,
          Θ (f p) = blend Θ (D b) g x.1.1 x.1.2 x.2 →
            x.2 ∈ interior (B b) ∩ (𝓡∂ 4).interior W ∧ x.1.1 ≠ 0 ∧ x.1.1 ≠ 1) ∧
      ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, D b s (Θ (f p)).1 ≠ 0 ∧ ∀ l > 0,
        D b s (Θ (f p)).1 = l • (Θ (f p)).2 → ∃ w ∈ interior (B b) ∩ (𝓡∂ 4).interior W,
          sheetCoord Θ (D b 0) (g 0 w) = stacked (l⁻¹, (Θ (f p)).1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmO : j m ∈ O := by
    have h2 := (hB true).mem_tube _ (mem_of_mem_nhds ((hB true).mem_nhds m hmC)) 0 h01
    rwa [((h true).isSheet 0 h01).apply_edge] at h2
  have hT := (h true).isTube
  have hdir : ∀ V ∈ 𝓝 (direction τ), ∀ᶠ p in 𝓝 p₀, p ∈ (𝓡∂ 2).boundary S ∨
      direction (Θ (f p)).2 ∈ V := fun V hV =>
    hT.eventually_direction_mem hf hp₀.2 hm hmO hb (h0.ne_zero 0) hτ hV
  have hfO : ∀ᶠ p in 𝓝 p₀, f p ∈ O :=
    hf.continuous.continuousAt.eventually (hT.isOpen.mem_nhds (hm ▸ hmO : f p₀ ∈ O))
  have hf0 : ∀ᶠ p in 𝓝 p₀, p ∈ (𝓡∂ 2).interior S → (Θ (f p)).2 ≠ 0 := by
    filter_upwards [hfO, hK.mem_nhds hp₀.1] with p hp hpK hpi h2
    obtain ⟨m', -, h3⟩ := hT.mem_core _ hp h2
    exact hint p ⟨hpK, hpi⟩ ⟨m', h3⟩
  have hDb : ∀ b, ∃ ε : ℝ, ε ≠ 0 ∧ ∀ s m, D b s m = ε • D true s m := by
    rintro (_ | _)
    · exact ⟨-1, by norm_num, fun s m => by rw [hD, neg_one_smul]⟩
    · exact ⟨1, one_ne_zero, fun s m => (one_smul _ _).symm⟩
  have h2 : ∀ᶠ p in 𝓝 p₀, p ∈ (𝓡∂ 2).interior S →
      cross (Θ (f p)).2 (D true 0 (Θ (f p)).1) ≠ 0 := by
    have h3 : IsOpen {q : R3 × R3 | cross q.1 q.2 ≠ 0} := isOpen_ne_fun
      (contDiff_cross (m := 0) contDiff_fst contDiff_snd).continuous continuous_const
    obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := mem_nhds_prod_iff.1 (h3.mem_nhds
      (x := (direction τ, D true 0 m)) (by
        rw [mem_ofPred_eq, direction, smul_cross]
        exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (h0.ne_zero 0)))
          (cross_ne_zero_iff.2 (normalPart_ne_zero_of_indep h0))))
    have h4 : Continuous fun p => D true 0 (Θ (f p)).1 := (h true).contDiff.continuous.comp
      (continuous_const.prodMk (hT.contDiff.continuous.comp hf.continuous).fst)
    have h5 : D true 0 (Θ (f p₀)).1 = D true 0 m := by rw [← hm, hT.apply_core m hmO]
    filter_upwards [hdir V₁ hV₁, h4.continuousAt.eventually (h5 ▸ hV₂)] with p h6 h7 hpi h8
    refine hV (mk_mem_prod (h6.resolve_left fun h =>
      (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hpi, h⟩) h7) ?_
    rw [direction, smul_cross, h8, smul_zero]
  choose ε hε hDε using hDb
  have h3 := fun b => (hB b).eventually_mem (h b) hCP hf.continuous hmC hm hdir
    (hDε b 0 m ▸ direction_ne h0 (hε b)) (hDε b 1 m ▸ direction_ne h1 (hε b)) hf0
  have h4 := fun b => (hB b).eventually_exists_hit (h b) hCP hf.continuous hmC hm
  filter_upwards [hfO, h2, eventually_all.2 h3, eventually_all.2 h4] with p h5 h6 h7 h8
  exact ⟨h5, fun hpi => ⟨h6 hpi, fun b => h7 b hpi⟩, h8⟩

end BareCurves
