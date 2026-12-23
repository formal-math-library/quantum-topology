import Canon.CobordismLow.DimensionTwo.Proofs.Framed.BoxData
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.PatchNear
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Zoom
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical
import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep

/-!
# Extremum forms around minima and maxima

A function of the plane with definite second derivative keeps it under small changes of compact
support.  So a critical point of the last time with definite Hessian has arbitrarily small open
neighbourhoods with an extremum form, by the rescaled function at a small scale, and a compact
part of a window with an extremum form has an open neighbourhood with one in the family.

## Main results

* `CobordismLow.Sites.exists_definite_extension`: small changes keep definiteness.
* `CobordismLow.Sites.exists_definite_rescale`: the function at a small scale.
* `CobordismLow.Sites.exists_isExtremumForm_of_extension`: a form in one member extends.
* `CobordismLow.Sites.exists_isExtremumForm_nhds`: small neighbourhoods of extrema have the form.
* `CobordismLow.Sites.exists_isExtremumForm_of_isMinimum`, `exists_isExtremumForm_of_isMaximum`.
* `CobordismLow.Sites.IsExtremumForm.window`: the window property.
-/

open Set Filter Function Metric CategoryTheory Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ε : ℝ}

/-- Definiteness of the second derivative along the fibres at a parameter persists near it, when
it holds outside a compact set at all parameters near it. -/
theorem eventually_forall_definite {Q : Type*} [TopologicalSpace Q] {G : V × Q → ℝ} {O : Set Q}
    (hO : IsOpen O) (hG : IsSmoothAlongFibres G (univ ×ˢ O)) {C : Set V} (hC : IsCompact C)
    (hout : ∀ u ∉ C, ∀ s ∈ O, ∀ v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv G) (u, s) v v)
    {x : Q} (hx : x ∈ O)
    (hat : ∀ u v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv G) (u, x) v v) :
    ∀ᶠ s in 𝓝 x, ∀ u v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv G) (u, s) v v := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hU : IsOpen ((univ : Set V) ×ˢ O) := isOpen_univ.prod hO
  have hH := ((hG.fibreDeriv hU).fibreDeriv hU).continuousOn
  have hev : ∀ᶠ s in 𝓝 x, ∀ uv ∈ C ×ˢ sphere (0 : V) 1,
      0 < ε * fibreDeriv (fibreDeriv G) (uv.1, s) uv.2 uv.2 := by
    refine (hC.prod (isCompact_sphere _ _)).eventually_forall_of_forall_eventually fun uv huv ↦ ?_
    have h₁ : ContinuousAt (fun z : Q × V × V ↦ fibreDeriv (fibreDeriv G) (z.2.1, z.1))
        (x, uv) :=
      ContinuousAt.comp (f := fun z : Q × V × V ↦ (z.2.1, z.1))
        (hH.continuousAt (hU.mem_nhds ⟨trivial, hx⟩)) (by fun_prop)
    exact (continuousAt_const.mul ((h₁.clm_apply (continuousAt_snd.snd)).clm_apply
      (continuousAt_snd.snd))).eventually_const_lt (hat uv.1 uv.2 fun e ↦ by simp [e] at huv)
  filter_upwards [hev, hO.eventually_mem hx] with s hs hsO u v hv
  by_cases hu : u ∈ C
  · have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv
    have h := hs (u, ‖v‖⁻¹ • v) ⟨hu, by simp [norm_smul, hn.ne']⟩
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    have h' := mul_pos (mul_pos hn hn) h
    field_simp at h'
    linarith
  · exact hout u hu s hsO v hv

/-- A change of compact support, zero at a parameter, of a function with definite second
derivative extends from the parameters near it to all parameters with definite second
derivatives. -/
theorem exists_definite_extension {P : Type} [MetricSpace P] {F₀ : V → ℝ}
    (hF₀ : ContDiff ℝ ∞ F₀) (hdef : ∀ u v, v ≠ 0 → 0 < ε * fderiv ℝ (fderiv ℝ F₀) u v v)
    {O : Set P} (hO : IsOpen O) {x : P} (hx : x ∈ O) {D : V × P → ℝ}
    (hD : IsSmoothAlongFibres D (univ ×ˢ O)) {C : Set V} (hC : IsCompact C)
    (hDout : ∀ u ∉ C, ∀ s, D (u, s) = 0) (hDx : ∀ u, D (u, x) = 0) :
    ∃ (F : V × P → ℝ) (δ : ℝ), 0 < δ ∧ IsSmoothAlongFibres F univ ∧
      (∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v) ∧
      ∀ u, ∀ s ∈ ball x δ, F (u, s) = F₀ u + D (u, s) := by
  set G : V × P × ℝ → ℝ := fun q ↦ F₀ q.1 + q.2.2 * D (q.1, q.2.1)
  have hGU : IsOpen ((univ : Set V) ×ˢ (O ×ˢ (univ : Set ℝ))) :=
    isOpen_univ.prod (hO.prod isOpen_univ)
  have hG : IsSmoothAlongFibres G (univ ×ˢ (O ×ˢ univ)) :=
    (IsSmoothAlongFibres.of_contDiff (g := F₀) hF₀).add
      (IsSmoothAlongFibres.comp_contDiff (g := fun z : ℝ × ℝ ↦ z.1 * z.2)
        (contDiff_fst.mul contDiff_snd)
        ((IsSmoothAlongFibres.of_contDiff_param (g := fun z : V × ℝ ↦ z.2) contDiff_snd
          continuous_snd _).prodMk ((hD.pullback continuous_fst).mono
            fun q hq ↦ ⟨trivial, hq.2.1⟩)) hGU)
  have hconst : ∀ {p : P × ℝ} {u : V}, (fun e ↦ G (e, p)) =ᶠ[𝓝 u] F₀ →
      fibreDeriv (fibreDeriv G) (u, p) = fderiv ℝ (fderiv ℝ F₀) u := fun h ↦ h.fderiv.fderiv_eq
  have hev : ∀ᶠ s in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v, v ≠ 0 →
      0 < ε * fibreDeriv (fibreDeriv G) (u, s, t) v v := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ ↦ ?_
    refine eventually_forall_definite (hO.prod isOpen_univ) hG hC (fun u hu p _ v hv ↦ ?_)
      (show (x, t) ∈ O ×ˢ univ from ⟨hx, trivial⟩) fun u v hv ↦ ?_
    · rw [hconst (p := p) (eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hu)
        fun e he ↦ by simp [G, hDout e he])]
      exact hdef u v hv
    · rw [hconst (p := (x, t)) (Eventually.of_forall fun e ↦ by simp [G, hDx e])]
      exact hdef u v hv
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hev (hO.mem_nhds hx))
  set δ := δ₀ / 3
  have hδ : 0 < δ := by positivity
  set θ : P → ℝ := fun s ↦ max 0 (min 1 (2 - dist s x / δ))
  have hθ : Continuous θ := by fun_prop
  have hθ₀ : ∀ s, 2 * δ ≤ dist s x → θ s = 0 := fun s hs ↦ by
    have : 2 ≤ dist s x / δ := by rwa [le_div_iff₀ hδ]
    exact max_eq_left (min_le_of_right_le (by linarith))
  have hθI : ∀ s, θ s ∈ Icc (0 : ℝ) 1 := fun s ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun q ↦ G (q.1, q.2, θ q.2), δ, hδ, ?_, fun q v hv ↦ ?_, fun u s hs ↦ ?_⟩
  · refine IsSmoothAlongFibres.of_local fun q _ ↦ ?_
    by_cases hq : dist q.2 x < δ₀
    · exact ⟨univ ×ˢ ball x δ₀, isOpen_univ.prod isOpen_ball, ⟨trivial, hq⟩,
        (hG.pullback (continuous_id.prodMk hθ)).mono
          fun z hz ↦ ⟨trivial, (hball hz.2).2, trivial⟩⟩
    · refine ⟨univ ×ˢ (closedBall x (2 * δ))ᶜ, isOpen_univ.prod isClosed_closedBall.isOpen_compl,
        ⟨trivial, fun h ↦ hq (lt_of_le_of_lt (mem_closedBall.1 h) (by simp only [δ]; linarith))⟩,
        (IsSmoothAlongFibres.of_contDiff (g := F₀) hF₀).congr
          (isOpen_univ.prod isClosed_closedBall.isOpen_compl) fun z hz ↦ ?_⟩
      have h : 2 * δ ≤ dist z.2 x := (not_le.1 fun h ↦ hz.2 (mem_closedBall.2 h)).le
      simp [G, hθ₀ z.2 h]
  · show 0 < ε * fibreDeriv (fibreDeriv G) (q.1, q.2, θ q.2) v v
    by_cases hq : dist q.2 x < δ₀
    · exact (hball hq).1 _ (hθI q.2) q.1 v hv
    · rw [hconst (p := (q.2, θ q.2)) (Eventually.of_forall fun e ↦ by
        simp [G, hθ₀ q.2 (by simp only [δ]; linarith [not_lt.1 hq])])]
      exact hdef q.1 v hv
  · have : dist s x / δ ≤ 1 := by rw [div_le_one hδ]; exact (mem_ball.1 hs).le
    have hs1 : θ s = 1 := by
      simp only [θ]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simp [G, hs1]

/-- Around a critical point with definite second derivative a function has, in the coordinates
rescaled by a small factor, an extension from the unit ball with definite second derivative. -/
theorem exists_definite_rescale {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (hg₀ : fderiv ℝ g 0 = 0)
    (hH : ∀ v, v ≠ 0 → 0 < ε * fderiv ℝ (fderiv ℝ g) 0 v v) {η : ℝ} (hη : 0 < η) :
    ∃ (t : ℝ) (F : V → ℝ), 0 < t ∧ t < η ∧ ContDiff ℝ ∞ F ∧
      (∀ u v, v ≠ 0 → 0 < ε * fderiv ℝ (fderiv ℝ F) u v v) ∧
      ∀ y ∈ ball (0 : V) 1, g (t • y) = F y := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  set g' : V × Unit → ℝ := fun q ↦ g q.1
  have hg' : IsSmoothAlongFibres g' univ := IsSmoothAlongFibres.of_contDiff hg
  let Z : V × ℝ → ℝ := fun q ↦ zoom g' (q.1, (), q.2)
  have hZ : IsSmoothAlongFibres Z univ :=
    ((isSmoothAlongFibres_zoom hg').pullback
      (continuous_const.prodMk continuous_id : Continuous fun r : ℝ ↦ ((), r))).mono
      (subset_univ _)
  let F₀ : V → ℝ := fun y ↦ Z (y, 0)
  have hF₀ : ContDiff ℝ ∞ F₀ := contDiff_iff_contDiffAt.2 fun y ↦ hZ.1 (y, 0) trivial
  have hF₀'' : ∀ y, fderiv ℝ (fderiv ℝ F₀) y = fderiv ℝ (fderiv ℝ g) 0 := fun y ↦ by
    rw [show fderiv ℝ F₀ = fun y ↦ fibreDeriv (fibreDeriv g') (0, ()) y from
      funext fun y ↦ fibreDeriv_zoom_zero hg' y]
    exact (fibreDeriv (fibreDeriv g') (0, ())).fderiv
  obtain ⟨χ, hχ, hχ1, hχc, -⟩ := exists_contDiff_bump (E := V)
    (isCompact_closedBall 0 1) isOpen_univ (subset_univ _)
  let D : V × ℝ → ℝ := fun q ↦ χ q.1 * (Z q - F₀ q.1)
  have hD : IsSmoothAlongFibres D (univ ×ˢ univ) :=
    IsSmoothAlongFibres.comp_contDiff (g := fun z : ℝ × ℝ × ℝ ↦ z.1 * (z.2.1 - z.2.2))
      (contDiff_fst.mul ((contDiff_fst.comp contDiff_snd).sub (contDiff_snd.comp contDiff_snd)))
      ((IsSmoothAlongFibres.of_contDiff (g := χ) hχ).prodMk ((hZ.mono (subset_univ _)).prodMk
        (IsSmoothAlongFibres.of_contDiff (g := F₀) hF₀))) (isOpen_univ.prod isOpen_univ)
  obtain ⟨F, δ, hδ, hF, hFdef, hFeq⟩ := exists_definite_extension (ε := ε) hF₀
    (fun y v hv ↦ by rw [hF₀'']; exact hH v hv) isOpen_univ (mem_univ (0 : ℝ)) hD hχc
    (fun y hy t ↦ by simp [D, image_eq_zero_of_notMem_tsupport hy]) fun y ↦ by simp [D, F₀]
  obtain ⟨t, ht0, htδ, htη⟩ : ∃ t : ℝ, 0 < t ∧ t < δ ∧ t < η :=
    ⟨min δ η / 2, by positivity, by linarith [min_le_left δ η, lt_min hδ hη],
      by linarith [min_le_right δ η, lt_min hδ hη]⟩
  have hFt : ContDiff ℝ ∞ fun y ↦ F (y, t) :=
    contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, t) trivial
  refine ⟨t, fun y ↦ g 0 + t ^ 2 * F (y, t), ht0, htη, contDiff_const.add
    (contDiff_const.mul hFt), fun u v hv ↦ ?_, fun y hy ↦ ?_⟩
  · have h₁ : fderiv ℝ (fun y ↦ g 0 + t ^ 2 * F (y, t)) =
        fun y ↦ t ^ 2 • fderiv ℝ (fun y ↦ F (y, t)) y := funext fun y ↦
      (((hFt.differentiable (by simp) y).hasFDerivAt.const_mul (t ^ 2)).const_add _).fderiv
    have h₂ : HasFDerivAt (fun y ↦ t ^ 2 • fderiv ℝ (fun y ↦ F (y, t)) y)
        (t ^ 2 • fibreDeriv (fibreDeriv F) (u, t)) u :=
      ((hF.fibreDeriv isOpen_univ).hasFDerivAt (q := (u, t)) trivial).const_smul (t ^ 2)
    rw [h₁, h₂.fderiv, smul_apply, smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_pos (by positivity) (hFdef _ v hv)
  · show g (t • y) = g 0 + t ^ 2 * F (y, t)
    rw [hFeq y t (by rwa [mem_ball, dist_zero_right, Real.norm_of_nonneg ht0.le])]
    simp only [D, hχ1.self_of_nhdsSet y (ball_subset_closedBall hy), one_mul, add_sub_cancel, Z]
    rw [sq_mul_zoom hg' hg₀]
    simp [g']

variable {l N : ℕ} {M : Set (Point 2 l)}

/-- An extremum form in one member of a parametrised part extends to an open neighbourhood of
each compact set of its points, when every open part of the parametrisation is a patch. -/
theorem exists_isExtremumForm_of_extension {U : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l)}
    {ψ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ)}
    {x : Canon.TopologicalSimplex l} (hU : IsOpen U) (hψ : IsSmoothAlongFibres ψ U)
    (hpatch : ∀ D ⊆ U, IsOpen D → ∃ W, IsOpen W ∧ IsPatchOf M W D ψ)
    {C : Set (Fin 2 → ℝ)} (hC : IsCompact C) (hCU : ∀ e ∈ C, (e, x) ∈ U)
    {F₀ : (Fin 2 → ℝ) → ℝ} (hF₀ : ContDiff ℝ ∞ F₀)
    (hdef : ∀ u v, v ≠ 0 → 0 < ε * fderiv ℝ (fderiv ℝ F₀) u v v)
    (ht : ∀ e, (e, x) ∈ U → (ψ (e, x)).2 1 = F₀ e) :
    ∃ W, IsOpen W ∧ (∀ e ∈ C, inclPoint N (ψ (e, x), x) ∈ W) ∧ IsExtremumForm ε M W := by
  obtain ⟨χ, hχ, hχ1, hχc, hχU⟩ := exists_contDiff_bump hC
    (hU.preimage (Continuous.prodMk_left x)) hCU
  obtain ⟨A, B, -, hB, hCA, hxB, hAB⟩ := generalized_tube_lemma hχc (isCompact_singleton (x := x))
    hU (fun q hq ↦ by rw [show q = (q.1, x) from Prod.ext rfl hq.2]; exact hχU hq.1)
  set D : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → ℝ :=
    fun q ↦ χ q.1 * ((ψ q).2 1 - F₀ q.1)
  have hD : IsSmoothAlongFibres D (univ ×ˢ B) := IsSmoothAlongFibres.of_local fun q hq ↦ by
    by_cases hu : q.1 ∈ tsupport χ
    · exact ⟨U, hU, hAB ⟨hCA hu, hq.2⟩, IsSmoothAlongFibres.comp_contDiff
        (g := fun z : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin 2 → ℝ)) ↦ z.1.1 * (z.2.2 1 - z.1.2))
        ((contDiff_fst.comp contDiff_fst).mul (((contDiff_apply ℝ ℝ 1).comp
          (contDiff_snd.comp contDiff_snd)).sub (contDiff_snd.comp contDiff_fst)))
        (((IsSmoothAlongFibres.of_contDiff (g := χ) hχ).prodMk
          (IsSmoothAlongFibres.of_contDiff (g := F₀) hF₀)).prodMk hψ) hU⟩
    · refine ⟨(tsupport χ)ᶜ ×ˢ univ, (isClosed_tsupport χ).isOpen_compl.prod isOpen_univ,
        ⟨hu, trivial⟩, (IsSmoothAlongFibres.of_contDiff (g := fun _ ↦ (0 : ℝ))
          contDiff_const).congr ((isClosed_tsupport χ).isOpen_compl.prod isOpen_univ)
          fun z hz ↦ ?_⟩
      simp [D, image_eq_zero_of_notMem_tsupport hz.1]
  obtain ⟨F, δ, hδ, hF, hFdef, hFeq⟩ := exists_definite_extension hF₀ hdef hB
    (hxB (mem_singleton x)) hD hχc
    (fun u hu s ↦ by simp [D, image_eq_zero_of_notMem_tsupport hu]) fun u ↦ by
      by_cases hu : u ∈ tsupport χ
      · simp [D, ht u (hχU hu)]
      · simp [D, image_eq_zero_of_notMem_tsupport hu]
  obtain ⟨C', hC'o, hCC', hχC'⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  obtain ⟨W, hW, hWpatch⟩ :=
    hpatch (U ∩ C' ×ˢ ball x δ) inter_subset_left (hU.inter (hC'o.prod isOpen_ball))
  refine ⟨W, hW, fun e he ↦ ?_, N, _, ψ, F, hWpatch, hF, hFdef, fun q hq ↦ ?_⟩
  · have h : inclPoint N (ψ (e, x), x) ∈ W ∩ M := by
      rw [← hWpatch.image_eq]
      exact ⟨(e, x), ⟨hCU e he, hCC' he, mem_ball_self hδ⟩, rfl⟩
    exact h.1
  · rw [hFeq q.1 q.2 hq.2.2]
    simp [D, hχC' q.1 hq.2.1]

variable {m m' : ℕ} {k k' : Fin 2 → ℕ} {a : SimplexCategory}

/-- **The window property.** A compact set of points of a window in an open part with an extremum
form has an open neighbourhood with an extremum form in the family. -/
theorem IsExtremumForm.window {D : FieldType 2} {σ : StructuredFamily (fieldStructure D) m k a}
    {x : Canon.TopologicalSimplex a.len} {c : Tower.Scale 0} {j : ℕ}
    {ρ : StructuredFamily (fieldStructure D) m' k' (SimplexCategory.mk 0)}
    (hw : Tower.IsWindowAt σ x c j ρ) {W : Set (Point 2 0)}
    (h : IsExtremumForm ε ρ.family.total W) {K : Set (Point 2 a.len)} (hK : IsCompact K)
    (hKW : ∀ z ∈ K, z.2 = x ∧ ((z.1, (stdSimplex.vertex 0 : Canon.TopologicalSimplex 0)) :
      Point 2 0) ∈ W ∩ ρ.family.total) :
    ∃ W', IsOpen W' ∧ K ⊆ W' ∧ IsExtremumForm ε σ.family.total W' := by
  obtain ⟨N₀, dom, φ, F, hφ, hF, hsign, ht⟩ := h
  set pt : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  obtain ⟨N, U, ψ, C, hU, hC, hCU, hψ, -, -, htimes, hKC, hpatch⟩ :=
    hφ.exists_near hw pt hK hKW
  obtain ⟨W', hW', hCW', hform⟩ := exists_isExtremumForm_of_extension hU hψ hpatch hC hCU
    (F₀ := fun e ↦ F (e, pt)) (contDiff_iff_contDiffAt.2 fun e ↦ hF.1 (e, pt) trivial)
    (fun e v hv ↦ hsign (e, pt) v hv)
    fun e he ↦ (congrFun (congrArg Prod.snd (htimes e he).2) 1).trans (ht (e, pt) (htimes e he).1)
  refine ⟨W', hW', fun z hz ↦ ?_, hform⟩
  obtain ⟨e, he, rfl⟩ := hKC z hz
  exact hCW' e he

/-- A critical point of the last time in a frame chart with definite Hessian has arbitrarily
small open neighbourhoods with an extremum form. -/
theorem exists_isExtremumForm_nhds (σ : StructuredFamily (fieldStructure labelType) m k a)
    (p : σ.family.total) {c : ℝ × ℝ → Ambient 2}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0)
    (hdef : ∀ w, w ≠ 0 → 0 < ε * (criticalData c (value σ p).2).hessian w w)
    {W₀ : Set (Point 2 a.len)} (hW₀ : IsOpen W₀) (hp : p.1 ∈ W₀) :
    ∃ W, IsOpen W ∧ p.1 ∈ W ∧ W ⊆ W₀ ∧ IsExtremumForm ε σ.family.total W := by
  obtain ⟨N, hN, hS⟩ := σ.family.isBordismFamily_total.exists_chart
  obtain ⟨D, ψ, hD, h0D, hψ, hψinj, hψimm, hψM, hc'⟩ :=
    Slices.exists_smooth_isFrameChart σ hN hS p
  -- the Hessian in this chart
  have hdef' := (criticalData_congr
    (Q := fun J ↦ ∀ w, w ≠ 0 → 0 < ε * J.hessian w w)
    (isKernelDetermined_of_forall fun J J' h₁ _ _ h w hw ↦ h₁ ▸ h w hw) p hc hc' hcrit).1 hdef
  rw [criticalData_eq_ofJet hc'.contDiffAt_snd] at hdef'
  set T : ℝ × ℝ → ℝ := fun ξ ↦ (ψ ξ).2 1
  have hT₀ : fderiv ℝ T 0 = 0 := ContinuousLinearMap.ext fun v ↦
    (Slices.fderiv_lastTime hc' v).trans
      ((Slices.fderiv_lastTime hc v).symm.trans (DFunLike.congr_fun hcrit v))
  have hT : ContDiffOn ℝ ∞ T D := (contDiff_apply ℝ ℝ 1).comp_contDiffOn hψ.snd
  -- the last time in coordinates of pairs, on all of the plane
  let u := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  obtain ⟨χ, hχ, hχ1, hχc, hχD⟩ := exists_contDiff_bump (E := Fin 2 → ℝ) isCompact_singleton
    (hD.preimage u.continuous) (singleton_subset_iff.2 (show u 0 ∈ D by rwa [map_zero]))
  rw [nhdsSet_singleton] at hχ1
  let g : (Fin 2 → ℝ) → ℝ := fun y ↦ χ y * T (u y)
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y ∈ tsupport χ
    · exact hχ.contDiffAt.mul ((hT.contDiffAt (hD.mem_nhds (hχD hy))).comp y u.contDiff.contDiffAt)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (eventually_of_mem
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hy)
        fun z hz ↦ by simp [g, image_eq_zero_of_notMem_tsupport hz])
  have hgT : g =ᶠ[𝓝 0] T ∘ u := hχ1.mono fun y hy ↦ by simp [g, hy]
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hT3 : ContDiffAt ℝ 3 T (u 0) := by
    rw [map_zero]; exact (hT.contDiffAt (hD.mem_nhds h0D)).of_le h3
  have hgc : fderiv ℝ g 0 = 0 := by
    rw [hgT.fderiv_eq, fderiv_comp 0 (hT3.differentiableAt (by simp)) u.differentiableAt,
      map_zero, hT₀, ContinuousLinearMap.zero_comp]
  have hH : ∀ y : Fin 2 → ℝ, y ≠ 0 → 0 < ε * fderiv ℝ (fderiv ℝ g) 0 y y := fun y hy ↦ by
    rw [hgT.fderiv.fderiv_eq, fderiv_fderiv_comp_of_fderiv_eq_zero hT3 u.contDiff.contDiffAt
      (by rw [map_zero]; exact hT₀), map_zero, u.fderiv]
    exact hdef' (u y) fun e ↦ hy (u.injective (by simpa using e))
  -- the member's part at a small scale, and the extension
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem hχ1 ((hD.preimage u.continuous).mem_nhds (show u 0 ∈ D by rwa [map_zero])))
  obtain ⟨t, F₀, ht0, htη, hF₀, hF₀def, hgF⟩ := exists_definite_rescale hg hgc hH hη
  have htball : ∀ y ∈ ball (0 : Fin 2 → ℝ) 1, χ (t • y) = 1 ∧ u (t • y) ∈ D := fun y hy ↦ by
    refine hηsub ?_
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    exact (mul_le_of_le_one_right ht0.le hy.le).trans_lt htη
  have hscale : ∀ y ∈ ball (0 : Fin 2 → ℝ) 1, HasFDerivAt (fun y ↦ ψ (u (t • y)))
      ((fderiv ℝ ψ (u (t • y))).comp
        ((u : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ).comp (t • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)))) y :=
    fun y hy ↦ ((hψ.contDiffAt (hD.mem_nhds (htball y hy).2)).differentiableAt
      (by simp)).hasFDerivAt.comp y (u.hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul t))
  obtain ⟨O, Φ, hO, hKO, hΦ, hΦinj, hΦimm, hΦS, hΦx⟩ := exists_immersion_extension hS (x := p.1.2)
    (dom₀ := ball 0 1) isOpen_ball (φ₀ := fun y ↦ ψ (u (t • y)))
    (hψ.comp (u.contDiff.comp (contDiff_id.const_smul t)).contDiffOn fun y hy ↦ (htball y hy).2)
    (fun y hy ↦ hψM _ (htball y hy).2)
    (fun y hy z hz e ↦ smul_right_injective _ ht0.ne'
      (u.injective (hψinj (htball y hy).2 (htball z hz).2 e)))
    (fun y hy ↦ by
      rw [(hscale y hy).fderiv]
      exact (hψimm _ (htball y hy).2).comp
        (u.injective.comp (smul_right_injective _ ht0.ne')))
    (K := {0}) isCompact_singleton (singleton_subset_iff.2 (mem_ball_self one_pos))
  obtain ⟨W, hW, hCW, hform⟩ := exists_isExtremumForm_of_extension (M := σ.family.total)
    hO hΦ (fun E hE hEo ↦ exists_isPatchOf_of_immersion hN hS hEo (hΦ.mono hE) (hΦinj.mono hE)
      (fun q hq ↦ hΦimm q (hE hq)) fun q hq ↦ hΦS q (hE hq))
    (C := {0}) isCompact_singleton (fun e he ↦ hKO ⟨he, rfl⟩) hF₀ hF₀def fun y hy ↦ by
      obtain ⟨hy₁, hΦy⟩ := hΦx y hy
      show _ = F₀ y
      rw [hΦy, ← hgF y hy₁]
      simp [g, T, (htball y hy₁).1]
  have h0 := hCW 0 rfl
  have hp₀ : inclPoint N (ψ (u (t • (0 : Fin 2 → ℝ))), p.1.2) = p.1 := by
    rw [smul_zero, map_zero, inclPoint_eq]
    exact Prod.ext hc'.apply_zero rfl
  rw [(hΦx 0 (hKO ⟨rfl, rfl⟩)).2, hp₀] at h0
  exact ⟨W ∩ W₀, hW.inter hW₀, ⟨h0, hp⟩, inter_subset_right,
    hform.restrict (hW.inter hW₀) fun z hz ↦ hz.1.1⟩

/-- The Hessian in a chart is definite when its value on the second vector of the frame has the
sign and its determinant is positive. -/
theorem criticalData_hessian_pos {c : ℝ × ℝ → Ambient 2}
    (hc : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0) {b : ℝ × ℝ}
    (hvv : 0 < ε * (criticalData c b).hessVV) (hdet : 0 < (criticalData c b).det) {w : ℝ × ℝ}
    (hw : w ≠ 0) : 0 < ε * (criticalData c b).hessian w w := by
  rw [criticalData_eq_ofJet hc] at hvv hdet ⊢
  simp only [CriticalData.det, CriticalData.hessVV, CriticalData.hessXX, CriticalData.hessXV,
    ofJet, chartJet] at hvv hdet ⊢
  set B := fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1) 0
  have hsym : B (0, 1) (1, 0) = B (1, 0) (0, 1) :=
    ((contDiffAt_lastTime hc).of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) _ _
  have hB : B w w = w.1 ^ 2 * B (1, 0) (1, 0) + 2 * w.1 * w.2 * B (1, 0) (0, 1) +
      w.2 ^ 2 * B (0, 1) (0, 1) := by
    conv_lhs => rw [show w = w.1 • (1, 0) + w.2 • (0, 1) by ext <;> simp]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]
    ring
  have hε : 0 < ε ^ 2 := by
    have : ε ≠ 0 := fun e ↦ by simp [e] at hvv
    positivity
  have hpos : 0 < ε ^ 2 * ((w.2 * B (0, 1) (0, 1) + w.1 * B (1, 0) (0, 1)) ^ 2 +
      w.1 ^ 2 * (B (0, 1) (0, 1) * B (1, 0) (1, 0) - B (1, 0) (0, 1) ^ 2)) := by
    refine mul_pos hε ?_
    rcases eq_or_ne w.1 0 with h₁ | h₁
    · have h₂ : w.2 ≠ 0 := fun h₂ ↦ hw (Prod.ext h₁ h₂)
      have : B (0, 1) (0, 1) ≠ 0 := fun e ↦ by simp [e] at hvv
      simp only [h₁, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) hdet)
  refine (mul_pos_iff_of_pos_left hvv).1 (hpos.trans_eq ?_)
  rw [hB]
  ring

/-- A nondegenerate minimum has arbitrarily small open neighbourhoods with an extremum form of
sign one. -/
theorem exists_isExtremumForm_of_isMinimum (σ : StructuredFamily (fieldStructure labelType) m k a)
    (p : σ.family.total) {c : ℝ × ℝ → Ambient 2}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0)
    (h : (criticalData c (value σ p).2).IsMinimum)
    {W₀ : Set (Point 2 a.len)} (hW₀ : IsOpen W₀) (hp : p.1 ∈ W₀) :
    ∃ W, IsOpen W ∧ p.1 ∈ W ∧ W ⊆ W₀ ∧ IsExtremumForm 1 σ.family.total W :=
  exists_isExtremumForm_nhds σ p hc hcrit
    (fun _ hw ↦ criticalData_hessian_pos hc.contDiffAt_snd (by linarith [h.1]) h.2 hw) hW₀ hp

/-- A nondegenerate maximum has arbitrarily small open neighbourhoods with an extremum form of
sign minus one. -/
theorem exists_isExtremumForm_of_isMaximum (σ : StructuredFamily (fieldStructure labelType) m k a)
    (p : σ.family.total) {c : ℝ × ℝ → Ambient 2}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0)
    (h : (criticalData c (value σ p).2).IsMaximum)
    {W₀ : Set (Point 2 a.len)} (hW₀ : IsOpen W₀) (hp : p.1 ∈ W₀) :
    ∃ W, IsOpen W ∧ p.1 ∈ W ∧ W ⊆ W₀ ∧ IsExtremumForm (-1) σ.family.total W :=
  exists_isExtremumForm_nhds σ p hc hcrit
    (fun _ hw ↦ criticalData_hessian_pos hc.contDiffAt_snd (by linarith [h.1]) h.2.1 hw) hW₀ hp

end CobordismLow.Sites
