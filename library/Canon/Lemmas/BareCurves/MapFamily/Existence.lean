/-
The holomorphic maps near a given one form a smooth family.
-/
import Canon.Lemmas.BareCurves.CurveFamily.Kernel
import Canon.Lemmas.BareCurves.MapFamily.Addition
import Canon.Lemmas.BareCurves.MapFamily.Families
import Canon.Lemmas.BareCurves.MapFamily.NearMaps
import Canon.Lemmas.BareCurves.MapFamily.Summand
import Canon.Lemmas.BareCurves.MapFamily.Supplement

/-!
# The holomorphic maps near a given one

The maps near a holomorphic map of a surface with boundary are given by small functions with values
in a trivial bundle.  They are holomorphic when the functions solve a Cauchy-Riemann equation.  If
the linearised equation of the maps is onto, then finitely many further parameters make that of the
functions onto, and the solutions without these parameters are a smooth family.

## Main result

* `BareCurves.exists_isSolutionFamily`: the smooth family of all holomorphic maps near a given one.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {P Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {L : Set X} {T : X → Set E} {u : S → X}
  {J' : P × Y → S → EndoField E X}
  {j : P × Y → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- **The holomorphic maps near a given one** form a smooth family, if the linearised equation is
onto. -/
theorem exists_isSolutionFamily (hL : IsFlatSet L T) (hJ : IsSheetFamily J' 0 u)
    (hj : IsSurfaceFamily j) (hu : IsMapSolution L (J' 0) (j 0) u)
    (hT : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ e, ∃! t : E × E, t.1 ∈ T (u p) ∧ t.2 ∈ T (u p) ∧
      t.1 + structureAt (J' 0 p) (u p) t.2 = e) (hs : IsOntoAt T J' j 0 u) :
    ∃ (d : ℕ) (r : ℝ) (y : P × (Fin d → ℝ) → Y) (w : P × (Fin d → ℝ) → S → X),
      IsSolutionFamily L T J' j u r y w := by
  have hJ0 (p : S) : IsAlmostComplexStructure (J' 0 p) :=
    let ⟨_, hO, h, _⟩ := hJ.1 p
    h 0 (mem_of_mem_nhds hO)
  obtain ⟨n, a, b, h⟩ := exists_isTangentSummand (I := fun p => structureAt (J' 0 p) (u p))
    (fun w hw p => contMDiffAt_sheet_apply (e := fun _ => 0) (s := id) (g := u) (hJ.1 p) (hJ.2 p)
      contMDiffAt_const continuousAt_id (hw p))
    (fun p e => congrArg (fun L : E →L[ℝ] E => L e) ((hJ0 p).comp_self (u p))) hL hu.contMDiff
    hu.mapsTo hT
  obtain ⟨F, ρ, hF⟩ := h.exists_isAddition hL hu.contMDiff hu.mapsTo
  obtain ⟨r₁, hr₁, hr₁ρ, hinj, hreal, hnear⟩ := hF.exists_function h hL hu.mapsTo hT
  obtain ⟨m, l, l', J₁, j₁, τ, r₂, he, hC, hs'⟩ := hF.exists_isExtension h hJ hj hu hs
  obtain ⟨π, hπ⟩ := h.exists_projection l l'
  have hππ (x) : π (π x) = π x := by
    refine Prod.ext ?_ (ContinuousMap.ext fun p => ?_)
    · rw [(hπ _).1, (hπ x).1, he.apply_apply]
    · rw [(hπ _).2, (hπ x).2, h.apply_apply]
  obtain ⟨D, y₀, z₀, hker⟩ := hC.exists_kernelBasis
  obtain ⟨d, r₃, φ, hr₃, hφ, hφS, hφ0, hφi, hφx⟩ := exists_invariant_solutions hC hs' y₀ z₀ hker π
    hππ (fun x hx => h.proj_mem_realFunctions hπ hx) (hF.isFamilySolution_proj hπ he hC h)
      (hF.linearTerm_proj hπ he hC h hJ)
  obtain ⟨ε, hε, hv⟩ := hF.exists_hasVariation (J' := J₁)
    (by simpa only [he.structure_zero] using h) (he.isSheetFamily hJ) hC
  have hφc : ContinuousAt φ 0 := hφ.continuousOn.continuousAt (ball_mem_nhds 0 hr₃)
  have h2 : ∀ᶠ x in 𝓝 0, x ∈ ball 0 r₃ ∧ ‖(x.1, (φ x).1)‖ < min ε r₂ ∧
      ‖(φ x).2‖ < min ε (min r₁ r₂) :=
    (isOpen_ball.eventually_mem (mem_ball_self hr₃)).and
      (((continuousAt_fst.prodMk hφc.fst).norm.eventually_lt continuousAt_const
        (by simp [hφ0, hε, hC.pos])).and (hφc.snd.norm.eventually_lt continuousAt_const
          (by simp [hφ0, hε, hr₁, hC.pos])))
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have hx₁ {x} (hx : x ∈ ball 0 r) := lt_min_iff.1 ((h3 x hx).2.2.trans_le (min_le_right _ _))
  have hz₁ {x} (hx : x ∈ ball 0 r) (p) : (φ x).2 p ∈ ball 0 r₁ :=
    mem_ball_zero_iff.2 (((φ x).2.norm_coe_le_norm p).trans_lt (hx₁ hx).1)
  have hzρ {x} (hx : x ∈ ball 0 r) (p) : (φ x).2 p ∈ ball 0 ρ := ball_subset_ball hr₁ρ (hz₁ hx p)
  have hq {x} (hx : x ∈ ball 0 r) : (x.1, (φ x).1) ∈ ball 0 r₂ :=
    mem_ball_zero_iff.2 ((h3 x hx).2.1.trans_le (min_le_right _ _))
  have hvx {x} (hx : x ∈ ball 0 r) := hv _ _ ((h3 x hx).2.1.trans_le (min_le_left _ _))
    (fun p => ((φ x).2.norm_coe_le_norm p).trans_lt ((h3 x hx).2.2.trans_le (min_le_left _ _)))
      (hφx x (h3 x hx).1).2.1.1.1 (hφx x (h3 x hx).1).2.1.2
  have hl' {x} (hx : x ∈ ball 0 r) : l' (l (φ x).1) = (φ x).1 :=
    (hπ (φ x)).1.symm.trans (congrArg Prod.fst (hφx x (h3 x hx).1).1)
  have hab {x} (hx : x ∈ ball 0 r) (p) : a p (b p ((φ x).2 p)) = (φ x).2 p := by
    rw [← (hπ (φ x)).2, (hφx x (h3 x hx).1).1]
  have hT' {x} (hx : x ∈ ball 0 r) (p) (hp : p ∈ (𝓡∂ 2).boundary S) (ζ : Fin n → ℂ)
      (hζ : ∀ k, (ζ k).im = 0) : fibreDeriv F p ((φ x).2 p) ζ ∈ T (F p ((φ x).2 p)) := by
    rw [← hF.fibreDeriv_proj h.apply_apply (hzρ hx p) ζ]
    exact (hreal p hp _ (hz₁ hx p) ((hφx x (h3 x hx).1).2.1.1.2 p hp) _ (by rw [h.apply_apply])).2
      (h.im_eq_zero p hp _ (h.mem p hp ζ hζ))
  refine ⟨d, r, fun x => l (φ x).1, fun x p => F p ((φ x).2 p), hr, ?_, ?_, ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx c => ?_, fun x hx e c ξ hξ h0 => ?_, fun x hx O hO => ?_,
      fun x hx x' hx' h4 => ?_⟩
  · exact ⟨by simp [hφ0], funext fun p => by simp [hφ0, hF.apply_zero]⟩
  · exact l.contDiff.comp_contDiffOn
      (contDiff_fst.comp_contDiffOn (hφ.mono fun x hx => (h3 x hx).1))
  · exact hF.contMDiffOn.comp (contMDiffOn_snd.prodMk (hφS.mono fun x hx => ⟨(h3 _ hx.1).1, hx.2⟩))
      fun x hx => ⟨mem_univ _, hzρ hx.1 x.2⟩
  · obtain ⟨-, ⟨h5, h6⟩, -⟩ := hφx x (h3 x hx).1
    have h7 := hF.curveDeriv_of_familyTerm h (h5.1.mdifferentiable (by simp)) (hzρ hx)
      (hC.surface_surface _ (hq hx)) h6
    rw [he.structure_eq, he.surface_eq] at h7
    exact ⟨fun p => (hF.contMDiffAt (hzρ hx p)).comp p (contMDiffAt_id.prodMk (h5.1 p)),
      fun p hp => hF.mem p hp _ (hzρ hx p) (h5.2 p hp), h7⟩
  · obtain ⟨-, ⟨h5, h6⟩, h7, -⟩ := hφx x (h3 x hx).1
    exact hF.isOntoAt h he h5.1 (hzρ hx) (hT' hx) (fun c ζ hζ =>
      let ⟨f, hf, hf', _⟩ := hvx hx c ζ hζ
      ⟨f, hf, hf'⟩) h7
  · have h4 := (hφ.contDiffAt (isOpen_ball.mem_nhds (h3 x hx).1)).differentiableAt (by simp)
    obtain ⟨h5, h6⟩ := hasVariation_fderiv_solution hC hφ hφS (fun x hx => (hφx x hx).2.1)
      (h3 x hx).1 ((norm_fst_le (x.1, (φ x).1)).trans_lt (mem_ball_zero_iff.1 (hq hx)))
        (max_lt ((norm_snd_le (x.1, (φ x).1)).trans_lt (mem_ball_zero_iff.1 (hq hx)))
          (hx₁ hx).2) c
    obtain ⟨f, hf, hf', -⟩ := hvx hx (c.1, (fderiv ℝ φ x c).1) _ h5.1
    intro ξ
    have h7 : ξ = fun p => (fibreDeriv F p ((φ x).2 p) ((fderiv ℝ φ x c).2 p) : E) :=
      funext fun p => hF.mfderiv_function h4 (hzρ hx p) c
    rw [h7]
    refine ⟨hF.mem_borderedFields (hφx x (h3 x hx).1).2.1.1.1 (hzρ hx) (hT' hx) h5, fun p v => ?_⟩
    rw [fderiv_clm_fst h4 l]
    exact (he.mapVariation_eq _ _ (c.1, (fderiv ℝ φ x c).1) _ p v).symm.trans ((hf' p v).symm.trans
      ((congrArg _ ((hf p v).unique (h6 p v))).trans (map_zero _)))
  · obtain ⟨-, ⟨h5, h6⟩, -, h7, -⟩ := hφx x (h3 x hx).1
    have h8 := isOpen_ball.mem_nhds (h3 x hx).1
    refine hF.existsUnique_tangent h he hπ ((hφ.contDiffAt h8).differentiableAt (by simp))
      (by filter_upwards [h8] with x hx using (hφx x hx).1) h5.1 (hzρ hx) hξ.1
        fun ζ hζ hζζ hζξ => ?_
    refine h7 e (l' c, ζ) ⟨hζ, fun p hp => ?_⟩ ?_ ?_
    · exact (hreal p hp _ (hz₁ hx p) (h5.2 p hp) _ (hζζ p)).1 (by rw [hζξ]; exact hξ.2 p hp)
    · exact Prod.ext ((hπ _).1.trans (congrArg l' (he.apply_apply c)))
        (ContinuousMap.ext fun p => ((hπ _).2 p).trans (hζζ p))
    · obtain ⟨f, hf, hf', hf''⟩ := hvx hx (e, l' c) ζ hζ
      refine fun p v => (hf p v).congr_deriv (eq_zero_of_apply (b := b p)
        (hF.eq_zero p _ (hzρ hx p)) ?_ (hf'' (hab hx) hζζ (fun s => ?_) p v))
      · rw [hf', he.mapVariation_eq, he.apply_apply, ← h0 p v]
        exact congrArg (fun ξ : S → E => mapVariation J' j _ _ _ ξ p v) (funext hζξ)
      · rw [← hl' hx, Prod.smul_mk, Prod.mk_add_mk, ← map_smul, ← map_add]
        exact he.eq_zero _ _
  · obtain ⟨h4, -, -, -, h5⟩ := hφx x (h3 x hx).1
    exact hF.exists_mem_family h he hπ hC h4 (hq hx)
      ((hx₁ hx).1.trans_le hr₁ρ)
      (hnear _ (hx₁ hx).1 (hab hx)) (h5 O hO)
  · obtain ⟨h5, h6, h7⟩ : x.1 = x'.1 ∧ l (φ x).1 = l (φ x').1 ∧
        (fun p => F p ((φ x).2 p)) = fun p => F p ((φ x').2 p) := by simpa using h4
    refine hφi (h3 x hx).1 (h3 x' hx').1 (Prod.ext h5 (Prod.ext ?_ (ContinuousMap.ext fun p => ?_)))
    · exact (hl' hx).symm.trans ((congrArg l' h6).trans (hl' hx'))
    · exact hinj p _ (hz₁ hx p) _ (hz₁ hx' p) (hab hx p) (hab hx' p) (congrFun h7 p)

end BareCurves
