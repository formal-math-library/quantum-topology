/-
A square whose last time has one critical point, a minimum, is joined to the standard disc.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.ExtremumPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Disc

/-!
# Squares with one critical point

Let the member of an oriented square have no point over the intervals of the first time and none
over the first interval of the last time or below it. If it has one critical point of the last
time, a minimum with positive Hessian in a chart, then this point is the lowest one. So the
interval at the top can be lowered to just above it, through squares, until the member lies in a
neighbourhood where it has the form of an extremum. The square is so joined to the standard disc.

## Main results

* `FusionFieldTheory.not_surjectsOntoTimesFrom_of_forall_le`: a lowest point is critical.
* `FusionFieldTheory.exists_isExtremumForm_of_chart`: a minimum in a chart has the form nearby.
* `FusionFieldTheory.π₀_mk_eq_orientedDisc_of_minimum`: **the square is joined to the disc.**
-/

open CategoryTheory Simplicial Opposite Set Filter Function Metric Canon Canon.Bordism HigherCat
open CobordismLow.Sites (IsPatchOf IsExtremumForm IsRegridding regrid)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (Signs)
open FusionFieldTheory.RotationSphere (discIndex)
open scoped Topology ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The lowest point of a member of a family does not submerse onto the last time. -/
theorem not_surjectsOntoTimesFrom_of_forall_le {l : ℕ} {k : Fin 2 → ℕ} {I : IntervalGrid k l}
    {M : Set (Point 2 l)} (hM : IsBordismFamily I M) {e : Ambient 2}
    {s : Canon.TopologicalSimplex l} (he : (e, s) ∈ M)
    (hmin : ∀ e', (e', s) ∈ M → e.2 1 ≤ e'.2 1) :
    ¬ SurjectsOntoTimesFrom (verticalTangent M (e, s)) 1 := by
  obtain ⟨N, hN, hS⟩ := hM.exists_chart
  let v := projLinear 2 N e
  have hv : inclPoint N (v, s) = (e, s) := inclPoint_projLinear (p := (e, s)) (hN _ he)
  set T := Submodule.span ℝ (tangentConeAt ℝ {x | (x, s) ∈ inclPoint N ⁻¹' M} v)
  obtain ⟨π₀, hπ₀⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  let π : ((Fin N → ℝ) × (Fin 2 → ℝ)) →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ x : T, π x = x := fun x ↦ DFunLike.congr_fun hπ₀ x
  have hvS : (v, s) ∈ inclPoint N ⁻¹' M := show inclPoint N (v, s) ∈ M from hv ▸ he
  obtain ⟨O, W, σ, hO, -, hvW, hσ, hval, huniq⟩ := hS.exists_graph (p := (v, s)) hvS rfl π hπ
  obtain ⟨h₀, hσ₀⟩ := huniq _ hvW hvS
  have hnhds : ∀ᶠ x in 𝓝 (π v), (x, s) ∈ O :=
    (hO.preimage (Continuous.prodMk_left s)).mem_nhds h₀
  set D := fibreDeriv σ (π v, s)
  have hD : HasFDerivAt (fun x ↦ σ (x, s)) D (π v) := hσ.hasFDerivAt (q := (π v, s)) h₀
  have hDT : ∀ u, D u ∈ T := fun u ↦ Submodule.subset_span <| by
    let U : Set T := {x | (x, s) ∈ O}
    have hcone : tangentConeAt ℝ U (π v) = univ := tangentConeAt_of_mem_nhds hnhds
    have hmaps := (hD.hasFDerivWithinAt (s := U)).mapsTo_tangent_cone
      (show u ∈ tangentConeAt ℝ U (π v) from hcone.symm ▸ mem_univ u)
    rw [show σ (π v, s) = v from hσ₀] at hmaps
    have hsub : (fun x : T ↦ σ (x, s)) '' U ⊆ {x | (x, s) ∈ inclPoint N ⁻¹' M} :=
      image_subset_iff.2 fun x hx ↦ (hval (x, s) hx).1
    exact tangentConeAt_mono hsub hmaps
  have hπD : ∀ u, π (D u) = u := fun u ↦ DFunLike.congr_fun
    (((π.hasFDerivAt.comp (π v) hD).congr_of_eventuallyEq
      (hnhds.mono fun x hx ↦ ((hval (x, s) hx).2).symm)).unique (hasFDerivAt_id (π v))) u
  -- the last time along the graph has a minimum at the point
  let τ : ((Fin N → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 2 → ℝ))
  have hloc : IsLocalMin (fun x ↦ τ (σ (x, s))) (π v) := hnhds.mono fun x hx ↦ by
    change (σ (π v, s)).2 1 ≤ (σ (x, s)).2 1
    rw [show σ (π v, s) = v from hσ₀]
    have hx' : inclPoint N (σ (x, s), s) ∈ M := (hval (x, s) hx).1
    rw [inclPoint_eq] at hx'
    exact hmin _ hx'
  have hz := hloc.hasFDerivAt_eq_zero (τ.hasFDerivAt.comp (π v) hD)
  intro hsurj
  obtain ⟨_, hw, hw₁⟩ := hsurj fun _ ↦ 1
  rw [← hv, verticalTangent_inclPoint hN] at hw
  obtain ⟨w, hw, rfl⟩ := hw
  have hwD : D ⟨w, hw⟩ = w :=
    (congrArg Subtype.val (hπ ⟨_, hDT ⟨w, hw⟩⟩)).symm.trans (congrArg Subtype.val (hπD ⟨w, hw⟩))
  refine one_ne_zero ((hw₁ 1 le_rfl).symm.trans ?_)
  change τ w = 0
  rw [← hwD]
  exact DFunLike.congr_fun hz ⟨w, hw⟩

variable {m : ℕ} {k : Fin 2 → ℕ}

/-- **A minimum in a chart has the form of an extremum nearby**, and is critical. -/
theorem exists_isExtremumForm_of_chart (σ : BordismFamily 2 m k (⦋0⦌ : SimplexCategory).len)
    {N : ℕ} {D : Set (Fin 2 → ℝ)} (hD : IsOpen D)
    {ψ₀ : (Fin 2 → ℝ) → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (hψ₀ : ContDiffOn ℝ ∞ ψ₀ D) (hinj₀ : InjOn ψ₀ D)
    (himm₀ : ∀ y ∈ D, Injective (fderiv ℝ ψ₀ y))
    (hmem₀ : ∀ y ∈ D, ∀ s, inclPoint N (ψ₀ y, s) ∈ σ.total) {y₀ : Fin 2 → ℝ} (hy₀ : y₀ ∈ D)
    (hcrit : fderiv ℝ (fun y ↦ (ψ₀ y).2 1) y₀ = 0)
    (hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ fun y ↦ (ψ₀ y).2 1) y₀ v v) :
    ∃ W, IsOpen W ∧ IsExtremumForm 1 σ.total W ∧ ∀ s, inclPoint N (ψ₀ y₀, s) ∈ W ∧
      ¬ SurjectsOntoTimesFrom (verticalTangent σ.total (inclPoint N (ψ₀ y₀, s))) 1 := by
  obtain ⟨N₀, hN₀⟩ := σ.isBordismFamily_total.exists_chart_le
  obtain ⟨hN, hS⟩ := hN₀ (max N₀ N) (le_max_left _ _)
  let ι : (Fin N → ℝ) × (Fin 2 → ℝ) →L[ℝ] (Fin (max N₀ N) → ℝ) × (Fin 2 → ℝ) :=
    (projLinear 2 (max N₀ N)).comp (inclLinear 2 N)
  have hincl : ∀ v s, inclPoint (max N₀ N) (ι v, s) =
      (inclPoint N (v, s) : Point 2 (⦋0⦌ : SimplexCategory).len) := fun v s ↦ by
    have : ∀ j, max N₀ N ≤ j →
        (inclPoint N (v, s) : Point 2 (⦋0⦌ : SimplexCategory).len).1.1 j = 0 :=
      fun j hj ↦ by simp [inclPoint, not_lt.2 ((le_max_right N₀ N).trans hj)]
    have e := inclPoint_projLinear this
    rw [inclPoint_eq (q := (v, s))] at e ⊢
    exact e
  have hι : Injective ι := fun v w h ↦ by
    have := congrArg (fun x ↦ inclPoint (max N₀ N) (x, (stdSimplex.vertex 0 :
      Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len))) h
    simp only [hincl] at this
    exact congrArg Prod.fst (inclPoint_injective this)
  let ψ := fun y ↦ ι (ψ₀ y)
  have hψ : ContDiffOn ℝ ∞ ψ D := ι.contDiff.comp_contDiffOn hψ₀
  have hinj : InjOn ψ D := hι.comp_injOn hinj₀
  have himm : ∀ y ∈ D, Injective (fderiv ℝ ψ y) := fun y hy ↦ by
    rw [show fderiv ℝ ψ y = _ from (ι.hasFDerivAt.comp y
      ((hψ₀.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact hι.comp (himm₀ y hy)
  have hmem : ∀ y ∈ D, ∀ s, inclPoint (max N₀ N) (ψ y, s) ∈ σ.total := fun y hy s ↦
    (hincl (ψ₀ y) s).symm ▸ hmem₀ y hy s
  have hlast : (fun y ↦ (ψ y).2 1) = fun y ↦ (ψ₀ y).2 1 := rfl
  rw [← hlast] at hcrit hpos
  have hDy : IsOpen ((y₀ + ·) ⁻¹' D) := hD.preimage (by fun_prop)
  obtain ⟨χ, hχ, hχ1, -, hχD⟩ := exists_contDiff_bump (E := Fin 2 → ℝ) isCompact_singleton hDy
    (singleton_subset_iff.2 (show y₀ + 0 ∈ D by rwa [add_zero]))
  rw [nhdsSet_singleton] at hχ1
  let Ψ : (Fin 2 → ℝ) → (Fin (max N₀ N) → ℝ) × (Fin 2 → ℝ) := fun y ↦ χ y • ψ (y₀ + y)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y ∈ tsupport χ
    · exact hχ.contDiffAt.smul ((hψ.contDiffAt (hD.mem_nhds (hχD hy))).comp y (by fun_prop))
    · exact (contDiffAt_const (c := (0 : (Fin (max N₀ N) → ℝ) × (Fin 2 → ℝ)))).congr_of_eventuallyEq
        (eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hy)
          fun z hz ↦ by simp [Ψ, image_eq_zero_of_notMem_tsupport hz])
  have hΨψ : Ψ =ᶠ[𝓝 0] fun y ↦ ψ (y₀ + y) := hχ1.mono fun y hy ↦ by simp [Ψ, hy]
  let g : (Fin 2 → ℝ) → ℝ := fun y ↦ (Ψ y).2 1
  have hg : ContDiff ℝ ∞ g := (contDiff_apply ℝ ℝ 1).comp (contDiff_snd.comp hΨ)
  have hg₁ : fderiv ℝ g =ᶠ[𝓝 0] fun y ↦ fderiv ℝ (fun y ↦ (ψ y).2 1) (y₀ + y) := by
    have h : g =ᶠ[𝓝 0] fun y ↦ (fun y ↦ (ψ y).2 1) (y₀ + y) :=
      hΨψ.mono fun y hy ↦ by simp [g, hy]
    exact h.fderiv.mono fun y hy ↦ hy.trans (fderiv_comp_add_left (f := fun y ↦ (ψ y).2 1) y₀)
  have hg₀ : fderiv ℝ g 0 = 0 := by simpa [hcrit] using hg₁.self_of_nhds
  have hg₂ : ∀ v, v ≠ 0 → 0 < (1 : ℝ) * fderiv ℝ (fderiv ℝ g) 0 v v := fun v hv ↦ by
    rw [hg₁.fderiv_eq, fderiv_comp_add_left (f := fderiv ℝ fun y ↦ (ψ y).2 1), add_zero, one_mul]
    exact hpos v hv
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem hχ1 (hDy.mem_nhds (show y₀ + 0 ∈ D by rwa [add_zero])))
  obtain ⟨t, F, ht0, htη, hF, hFdef, hgF⟩ :=
    CobordismLow.Sites.exists_definite_rescale hg hg₀ hg₂ hη
  have htball : ∀ y ∈ ball (0 : Fin 2 → ℝ) 1, t • y ∈ ball (0 : Fin 2 → ℝ) η := fun y hy ↦ by
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    exact (mul_le_of_le_one_right ht0.le hy.le).trans_lt htη
  have hΨt : ∀ y ∈ ball (0 : Fin 2 → ℝ) 1,
      Ψ (t • y) = ψ (y₀ + t • y) ∧ y₀ + t • y ∈ D := fun y hy ↦ by
    obtain ⟨h₁, h₂⟩ := hηsub (htball y hy)
    exact ⟨by simp [Ψ, show χ (t • y) = 1 from h₁], h₂⟩
  let dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex 0) := ball 0 1 ×ˢ univ
  let φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex 0 → (Fin (max N₀ N) → ℝ) × (Fin 2 → ℝ) :=
    fun q ↦ Ψ (t • q.1)
  have hφd : ∀ q ∈ dom, fibreDeriv φ q =
      (fderiv ℝ ψ (y₀ + t • q.1)).comp (t • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) := fun q hq ↦ by
    have h : (fun y ↦ φ (y, q.2)) =ᶠ[𝓝 q.1] fun y ↦ ψ (y₀ + t • y) :=
      eventually_of_mem (isOpen_ball.mem_nhds hq.1) fun y hy ↦ (hΨt y hy).1
    exact h.fderiv_eq.trans ((((hψ.contDiffAt (hD.mem_nhds (hΨt q.1 hq.1).2)).differentiableAt
      (by simp)).hasFDerivAt.comp q.1 (((hasFDerivAt_id q.1).const_smul t).const_add y₀)).fderiv)
  have hφ : IsSmoothAlongFibres φ univ :=
    IsSmoothAlongFibres.of_contDiff (g := fun y ↦ Ψ (t • y)) (hΨ.comp (by fun_prop))
  obtain ⟨W, hW, hpatch⟩ := CobordismLow.Sites.exists_isPatchOf_of_immersion (M := σ.total) hN hS
    (dom := dom) (φ := φ) (isOpen_ball.prod isOpen_univ) (hφ.mono fun _ _ ↦ trivial)
    (fun p hp q hq hpq ↦ by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hpq
      change Ψ (t • p.1) = Ψ (t • q.1) at h₁
      rw [(hΨt _ hp.1).1, (hΨt _ hq.1).1] at h₁
      exact Prod.ext (smul_right_injective _ ht0.ne'
        (add_left_cancel (hinj (hΨt _ hp.1).2 (hΨt _ hq.1).2 h₁))) h₂)
    (fun q hq ↦ by
      rw [hφd q hq]
      exact (himm _ (hΨt _ hq.1).2).comp (smul_right_injective _ ht0.ne'))
    (fun q hq ↦ by
      change inclPoint (max N₀ N) (Ψ (t • q.1), q.2) ∈ σ.total
      rw [(hΨt _ hq.1).1]
      exact hmem _ (hΨt _ hq.1).2 _)
  have hh₁ : ∀ q ∈ dom, (φ q).2 1 = F q.1 := fun q hq ↦ hgF q.1 hq.1
  refine ⟨W, hW, ⟨_, dom, φ, fun q ↦ F q.1, hpatch, IsSmoothAlongFibres.of_contDiff (g := F) hF,
    fun q v hv ↦ hFdef q.1 v hv, hh₁⟩, fun s ↦ ?_⟩
  have h0 : ((0 : Fin 2 → ℝ), s) ∈ dom := ⟨mem_ball_self one_pos, trivial⟩
  have h : inclPoint (max N₀ N) (φ (0, s), s) ∈ W ∩ σ.total := hpatch.image_eq ▸ ⟨_, h0, rfl⟩
  have he : φ (0, s) = ι (ψ₀ y₀) := by
    simpa [φ, ψ] using (hΨt 0 (mem_ball_self one_pos)).1
  rw [he, hincl] at h
  refine ⟨h.1, ?_⟩
  have hz : HasFDerivAt (fun y ↦ g (t • y)) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
    have hd := (hg.differentiable (by simp) (t • (0 : Fin 2 → ℝ))).hasFDerivAt.comp
      (0 : Fin 2 → ℝ) ((hasFDerivAt_id (0 : Fin 2 → ℝ)).const_smul t)
    rw [smul_zero, hg₀, ContinuousLinearMap.zero_comp] at hd
    exact hd
  have hn := (hpatch.not_surjects_iff (σ := σ) (q := ((0 : Fin 2 → ℝ), s)) h0
    (f := fun y ↦ g (t • y)) (fun _ _ ↦ rfl) hz).2 rfl
  rwa [he, hincl] at hn

/-- With one lowest critical point, a level above it has all points below it near that point. -/
theorem exists_level {σ : BordismFamily 2 m k (⦋0⦌ : SimplexCategory).len}
    {e₀ : Ambient 2} {pt : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len}
    (he₀ : (e₀, pt) ∈ σ.total)
    (hc : ¬ SurjectsOntoTimesFrom (verticalTangent σ.total (e₀, pt)) 1)
    (huniq : ∀ p ∈ σ.total, ¬ SurjectsOntoTimesFrom (verticalTangent σ.total p) 1 → p.1 = e₀)
    (hfirst : ∀ p ∈ σ.total, CobordismLow.Sites.IsBetween (σ.intervals 0) (p.1.2 0) p.2)
    (hlow : ∀ p ∈ σ.total, (σ.intervals 1).hi 0 p.2 < p.1.2 1) {W : Set (Point 2 0)}
    (hW : IsOpen W) (heW : (e₀, pt) ∈ W) :
    ∃ b, e₀.2 1 < b ∧ b < (σ.intervals 1).lo (Fin.last _) pt ∧
      ∀ p ∈ σ.total, p.1.2 1 ≤ b → p ∈ W := by
  have hM := σ.isBordismFamily_total
  have hs : ∀ s : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len, s = pt := fun s ↦
    Subsingleton.elim (α := Canon.TopologicalSimplex 0) s pt
  set c := e₀.2 1
  have hcbox := hM.mem_box _ he₀ 1
  have hcb := CobordismLow.Sites.isBetween_of_not_surjects (σ := σ) he₀ (le_refl (1 : Fin 2)) hc
  have hc₁ : c < (σ.intervals 1).lo (Fin.last _) pt :=
    not_le.1 fun h ↦ hcb _ ⟨h, hcbox.2.le⟩
  let K : ℝ → Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) := fun b ↦
    (Set.pi univ ![Icc ((σ.intervals 0).hi 0 pt) ((σ.intervals 0).lo (Fin.last _) pt),
      Icc ((σ.intervals 1).hi 0 pt) b]) ×ˢ univ
  have hcpt : ∀ b < (σ.intervals 1).hi (Fin.last _) pt,
      IsCompact (σ.total ∩ timeParam ⁻¹' K b) := fun b hb ↦ by
    have : CompactSpace (Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 1))
    refine hM.proper (K b) ((isCompact_univ_pi (Fin.forall_fin_two.2
      ⟨isCompact_Icc, isCompact_Icc⟩)).prod isCompact_univ) ?_
    rintro ⟨u, s⟩ ⟨hu, -⟩
    obtain rfl := hs s
    refine Fin.forall_fin_two.2
      ⟨⟨((σ.intervals 0).lo_lt_hi 0 s).trans_le (hu 0 trivial).1, ?_⟩,
      ⟨((σ.intervals 1).lo_lt_hi 0 s).trans_le (hu 1 trivial).1, (hu 1 trivial).2.trans_lt hb⟩⟩
    exact (hu 0 trivial).2.trans_lt ((σ.intervals 0).lo_lt_hi _ s)
  have hK : ∀ p ∈ σ.total, ∀ b, p.1.2 1 ≤ b → p ∈ σ.total ∩ timeParam ⁻¹' K b := by
    rintro ⟨e, s⟩ hp b hb
    obtain rfl := hs s
    have hbox := hM.mem_box _ hp 0
    refine ⟨hp, fun i _ ↦ ?_, trivial⟩
    fin_cases i
    · exact ⟨le_of_not_ge fun h ↦ hfirst _ hp 0 ⟨hbox.1.le, h⟩,
        le_of_not_ge fun h ↦ hfirst _ hp _ ⟨h, hbox.2.le⟩⟩
    · exact ⟨(hlow _ hp).le, hb⟩
  have htime : Continuous fun p : Point 2 (⦋0⦌ : SimplexCategory).len ↦ p.1.2 1 :=
    (continuous_apply 1).comp (continuous_snd.comp continuous_fst)
  have hchi : c < (σ.intervals 1).hi (Fin.last _) pt := hc₁.trans ((σ.intervals 1).lo_lt_hi _ pt)
  have hglobal : ∀ p ∈ σ.total, (∀ p' ∈ σ.total, p.1.2 1 ≤ p'.1.2 1) → p.1 = e₀ :=
    fun p hp h ↦ huniq p hp (not_surjectsOntoTimesFrom_of_forall_le hM hp fun e' he' ↦ h _ he')
  have hle : ∀ p ∈ σ.total, c ≤ p.1.2 1 := fun p hp ↦ by
    by_contra hlt
    have hpK := hK p hp c (not_le.1 hlt).le
    obtain ⟨q, hq, hqmin⟩ := (hcpt c hchi).exists_isMinOn ⟨p, hpK⟩ htime.continuousOn
    have hglob : ∀ p' ∈ σ.total, q.1.2 1 ≤ p'.1.2 1 := fun p' hp' ↦ by
      by_cases h : p'.1.2 1 ≤ c
      · exact hqmin (hK p' hp' c h)
      · exact (hqmin hpK).trans ((not_le.1 hlt).le.trans (not_le.1 h).le)
    exact hlt ((congrArg (fun e : Ambient 2 ↦ e.2 1) (hglobal q hq.1 hglob)).ge.trans (hqmin hpK))
  have hstrict : ∀ p ∈ σ.total, p.1.2 1 ≤ c → p = (e₀, pt) := fun p hp hpc ↦
    Prod.ext (hglobal p hp fun p' hp' ↦ hpc.trans (hle p' hp')) (hs p.2)
  set b₀ := (c + (σ.intervals 1).lo (Fin.last _) pt) / 2 with hb
  have hb₀ : c < b₀ ∧ b₀ < (σ.intervals 1).lo (Fin.last _) pt :=
    ⟨by linarith, by linarith⟩
  have hA := (hcpt b₀ (hb₀.2.trans ((σ.intervals 1).lo_lt_hi _ pt))).diff hW
  rcases Set.eq_empty_or_nonempty ((σ.total ∩ timeParam ⁻¹' K b₀) \ W) with hA₀ | hA₀
  · exact ⟨b₀, hb₀.1, hb₀.2, fun p hp hpb ↦ by_contra fun hpW ↦
      hA₀.subset ⟨hK p hp _ hpb, hpW⟩⟩
  · obtain ⟨q, hq, hqmin⟩ := hA.exists_isMinOn hA₀ htime.continuousOn
    have hcq : c < q.1.2 1 := lt_of_le_of_ne (hle q hq.1.1) fun h ↦
      hq.2 (hstrict q hq.1.1 h.ge ▸ heW)
    refine ⟨min b₀ ((c + q.1.2 1) / 2), lt_min hb₀.1 (by linarith),
      (min_le_left _ _).trans_lt hb₀.2, fun p hp hpb ↦ by_contra fun hpW ↦ ?_⟩
    have h₁ : q.1.2 1 ≤ p.1.2 1 := hqmin ⟨hK p hp _ (hpb.trans (min_le_left _ _)), hpW⟩
    have h₂ := hpb.trans (min_le_right _ _)
    linarith

variable {D' : FieldType 2}

/-- A family cut to intervals which are its own, over parameters which are its own, is itself. -/
theorem regrid_eq_self {a : SimplexCategory} {σ : StructuredFamily (fieldStructure D') m k a}
    {c : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex a.len)}
    {J : IntervalGrid k a.len} (h : IsRegridding σ c J) (hc : c = ContinuousMap.id _)
    (hJ : J = σ.family.intervals) : regrid h = σ := by
  subst hc hJ
  exact CobordismLow.Sites.regrid_self h

/-- The grid of a square with the upper interval of the last time moving to given ends. -/
def loweredGrid (I : IntervalGrid (fun _ : Fin 2 ↦ 1) (⦋0⦌ : SimplexCategory).len) (b' b : ℝ)
    (hb : b' < b) (h₀ : ∀ s, (I 1).lo 0 s ≤ b') (h₁ : ∀ s, (I 1).hi 0 s ≤ b) :
    IntervalGrid (fun _ : Fin 2 ↦ 1) (⦋1⦌ : SimplexCategory).len :=
  let pt : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  fun i ↦
    { lo := fun j s ↦
        (1 - if i = 1 ∧ j = 1 then s.1 1 else 0) * (I i).lo j pt +
          (if i = 1 ∧ j = 1 then s.1 1 else 0) * b'
      hi := fun j s ↦
        (1 - if i = 1 ∧ j = 1 then s.1 1 else 0) * (I i).hi j pt +
          (if i = 1 ∧ j = 1 then s.1 1 else 0) * b
      continuous_lo := fun j ↦ ((continuous_const.sub (by
        split_ifs
        exacts [(continuous_apply 1).comp continuous_subtype_val, continuous_const])).mul
        continuous_const).add ((by
        split_ifs
        exacts [(continuous_apply 1).comp continuous_subtype_val, continuous_const] :
          Continuous fun s : Canon.TopologicalSimplex 1 ↦
            if i = 1 ∧ j = 1 then s.1 1 else 0).mul continuous_const)
      continuous_hi := fun j ↦ ((continuous_const.sub (by
        split_ifs
        exacts [(continuous_apply 1).comp continuous_subtype_val, continuous_const])).mul
        continuous_const).add ((by
        split_ifs
        exacts [(continuous_apply 1).comp continuous_subtype_val, continuous_const] :
          Continuous fun s : Canon.TopologicalSimplex 1 ↦
            if i = 1 ∧ j = 1 then s.1 1 else 0).mul continuous_const)
      lo_lt_hi := fun j s ↦ by
        have := (I i).lo_lt_hi j pt
        have hle : s.1 1 ≤ 1 :=
          (Finset.single_le_sum (fun r _ ↦ s.2.1 r) (Finset.mem_univ 1)).trans_eq s.2.2
        have h0 := s.2.1 1
        split_ifs
        · rcases h0.eq_or_lt with h | h
          · rw [← h]
            linarith
          · nlinarith [mul_pos h (sub_pos.2 hb)]
        · linarith
      monotone_lo := fun s ↦ Fin.monotone_iff_le_succ.2 fun r ↦ by
        obtain rfl : r = 0 := Subsingleton.elim _ _
        have := (I i).monotone_lo pt (show (0 : Fin 2) ≤ 1 by decide)
        have hle : s.1 1 ≤ 1 :=
          (Finset.single_le_sum (fun r _ ↦ s.2.1 r) (Finset.mem_univ 1)).trans_eq s.2.2
        have h0 := s.2.1 1
        fin_cases i
        · simpa using this
        · simp only [Fin.mk_one, true_and]
          simp at this ⊢
          nlinarith [h₀ pt]
      monotone_hi := fun s ↦ Fin.monotone_iff_le_succ.2 fun r ↦ by
        obtain rfl : r = 0 := Subsingleton.elim _ _
        have := (I i).monotone_hi pt (show (0 : Fin 2) ≤ 1 by decide)
        have hle : s.1 1 ≤ 1 :=
          (Finset.single_le_sum (fun r _ ↦ s.2.1 r) (Finset.mem_univ 1)).trans_eq s.2.2
        have h0 := s.2.1 1
        fin_cases i
        · simpa using this
        · simp only [Fin.mk_one, true_and]
          simp at this ⊢
          nlinarith [h₁ pt] }

variable (z : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌)

/-- The upper interval of the last time of a square is lowered along a path to just above its
one critical point. -/
theorem exists_lowered {e₀ : Ambient 2}
    (huniq : ∀ p ∈ z.1.total, ¬ SurjectsOntoTimesFrom (verticalTangent z.1.total p) 1 → p.1 = e₀)
    (hlow : ∀ s, (z.1.intervals 1).hi 0 s < e₀.2 1) {b : ℝ} (hb : e₀.2 1 < b)
    (hbhi : ∀ s, b < (z.1.intervals 1).lo 1 s) :
    ∃ z' : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌,
      SSet.π₀.mk z = SSet.π₀.mk z' ∧
        ∀ p, p ∈ z'.1.total ↔ p ∈ z.1.total ∧ p.1.2 1 < b := by
  have hs : ∀ s t : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len, s = t := fun s t ↦
    Subsingleton.elim (α := Canon.TopologicalSimplex 0) s t
  let σ : StructuredFamily (fieldStructure (structureClassType 2 (Signs 2))) 1
      (fun _ : Fin 2 ↦ 1) ⦋0⦌ := z
  set c := e₀.2 1
  set b' := (c + b) / 2 with hb'
  let L := loweredGrid σ.family.intervals b' b (by linarith)
    (fun s ↦ by linarith [(σ.family.intervals 1).lo_lt_hi 0 s, hlow s])
    (fun s ↦ by linarith [hlow s])
  let u : C(Canon.TopologicalSimplex (⦋1⦌ : SimplexCategory).len,
      Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
    ContinuousMap.const _ (stdSimplex.vertex 0)
  have hsimp : ∀ s : Canon.TopologicalSimplex 1, 0 ≤ s.1 1 ∧ s.1 1 ≤ 1 := fun s ↦
    ⟨s.2.1 1, (Finset.single_le_sum (fun r _ ↦ s.2.1 r) (Finset.mem_univ 1)).trans_eq s.2.2⟩
  have hlh : b < (σ.family.intervals 1).hi 1 (stdSimplex.vertex 0) :=
    (hbhi _).trans ((σ.family.intervals 1).lo_lt_hi 1 _)
  have hL : IsRegridding (a := ⦋1⦌) σ u L := by
    refine ⟨fun i s ↦ ?_, fun p _ hp i j hj ↦ ?_⟩
    · obtain ⟨h₀, h₁⟩ := hsimp s
      fin_cases i
      · refine ⟨le_of_eq ?_, le_of_eq ?_⟩ <;> simp [L, loweredGrid, u]
      · refine ⟨le_of_eq (by simp [L, loweredGrid, u]), ?_⟩
        change (1 - s.1 1) * (σ.family.intervals 1).hi 1 (stdSimplex.vertex 0) + s.1 1 * b ≤
          (σ.family.intervals 1).hi 1 (stdSimplex.vertex 0)
        nlinarith
    · by_cases hij : i = 1 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := hij
        by_contra hns
        have he : p.1 = e₀ := huniq (p.1, u p.2) hp hns
        obtain ⟨h₀, h₁⟩ := hsimp p.2
        have hlo : (1 - p.2.1 1) * (σ.family.intervals 1).lo 1 (stdSimplex.vertex 0) +
            p.2.1 1 * b' ≤ p.1.2 1 := hj.1
        rw [he] at hlo
        change _ ≤ c at hlo
        nlinarith [hbhi (stdSimplex.vertex 0)]
      · refine σ.family.isBordismFamily_total.submersive (p.1, u p.2) hp i j ?_
        simpa [L, loweredGrid, hij, u] using hj
  let E : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋1⦌ := regrid hL
  have hface : ∀ i j : Fin 2, i ≠ j → ∀ s,
      (Canon.TopologicalSimplex.map (SimplexCategory.δ (n := 0) i) s).1 1 =
        if j = 1 then 1 else 0 := fun i j hij s ↦ by
    rw [show SimplexCategory.δ (n := 0) i = SimplexCategory.const ⦋0⦌ ⦋1⦌ j from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
        fin_cases x; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hij))]
    exact (RotationSphere.map_const_coe j 1 s).trans (if_congr eq_comm rfl rfl)
  have h' : ∀ i : Fin 2, IsRegridding σ
      (u.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ (n := 0) i)))
      (L.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ (n := 0) i)) := fun i ↦
    ⟨fun r s ↦ hL.span r _, fun p hbox hp r j hj ↦
      hL.regular (p.1, Canon.TopologicalSimplex.map (SimplexCategory.δ (n := 0) i) p.2)
        hbox hp r j hj⟩
  have hE : ∀ i : Fin 2, ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex).map
      (SimplexCategory.δ (n := 0) i).op E = regrid (h' i) := fun i ↦
    CobordismLow.Sites.regrid_reindex hL _ (h' i)
  have h1 : regrid (h' 1) = σ := regrid_eq_self (h' 1) (ContinuousMap.ext fun s ↦ hs _ _) <| by
    refine funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_)
      (funext fun j ↦ funext fun s ↦ ?_)
    all_goals
      rw [hs s (stdSimplex.vertex 0)]
      simp [L, loweredGrid, IntervalGrid.reindex, IntervalFamily.reindex, hface 1 0 (by decide)]
  refine ⟨regrid (h' 0), ?_, fun p ↦ ?_⟩
  · exact SSet.π₀.sound (SSet.Edge.mk E ((hE 1).trans h1) (hE 0))
  refine (CobordismLow.Sites.mem_total_regridFamily_iff (h' 0)).trans ?_
  have hp₂ : ((p.1, (u.comp (Canon.TopologicalSimplex.map
      (SimplexCategory.δ (n := 0) 0))) p.2) : Point 2 0) = p := Prod.ext rfl (hs _ _)
  rw [hp₂]
  have hhi : ∀ s, ((L.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ (n := 0) 0)) 1).hi 1 s =
      b := fun s ↦ by
    simp [L, loweredGrid, IntervalGrid.reindex, IntervalFamily.reindex, hface 0 1 (by decide)]
  refine ⟨fun ⟨hbox, hp⟩ ↦ ⟨hp, (hbox 1).2.trans_eq (hhi _)⟩, fun ⟨hp, hpb⟩ ↦ ⟨fun r ↦ ?_, hp⟩⟩
  obtain ⟨h₀, h₁⟩ := σ.family.isBordismFamily_total.mem_box _ hp r
  rw [show (timeParam p).2 = stdSimplex.vertex 0 from hs _ _] at h₀ h₁
  fin_cases r
  · constructor
    · simpa [L, loweredGrid, IntervalGrid.reindex, IntervalFamily.reindex] using h₀
    · simpa [L, loweredGrid, IntervalGrid.reindex, IntervalFamily.reindex] using h₁
  · exact ⟨by simpa [L, loweredGrid, IntervalGrid.reindex, IntervalFamily.reindex] using h₀,
      hpb.trans_eq (hhi _).symm⟩

/-- **A square with one minimum is joined to the standard disc.** The member has no point over
the intervals of the first time and none over the first interval of the last or below it, and one
critical point of the last time, where that time has a positive Hessian in a chart. -/
theorem π₀_mk_eq_orientedDisc_of_minimum {N : ℕ} {D : Set (Fin 2 → ℝ)} (hD : IsOpen D)
    {ψ : (Fin 2 → ℝ) → (Fin N → ℝ) × (Fin 2 → ℝ)} (hψ : ContDiffOn ℝ ∞ ψ D) (hinj : InjOn ψ D)
    (himm : ∀ y ∈ D, Injective (fderiv ℝ ψ y))
    (hmem : ∀ y ∈ D, ∀ s, inclPoint N (ψ y, s) ∈ z.1.total) {y₀ : Fin 2 → ℝ} (hy₀ : y₀ ∈ D)
    (hcrit : fderiv ℝ (fun y ↦ (ψ y).2 1) y₀ = 0)
    (hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ fun y ↦ (ψ y).2 1) y₀ v v)
    (huniq : ∀ p ∈ z.1.total, ¬ SurjectsOntoTimesFrom (verticalTangent z.1.total p) 1 →
      p.1 = inclLinear 2 N (ψ y₀))
    (hfirst : ∀ p ∈ z.1.total, CobordismLow.Sites.IsBetween (z.1.intervals 0) (p.1.2 0) p.2)
    (hlow : ∀ p ∈ z.1.total, (z.1.intervals 1).hi 0 p.2 < p.1.2 1) :
    SSet.π₀.mk z = SSet.π₀.mk orientedDisc := by
  set e₀ := inclLinear 2 N (ψ y₀)
  let pt : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  have hs : ∀ s : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len, s = pt := fun s ↦
    Subsingleton.elim (α := Canon.TopologicalSimplex 0) s pt
  obtain ⟨W, hW, hform, hcentre⟩ :=
    exists_isExtremumForm_of_chart z.1 hD hψ hinj himm hmem hy₀ hcrit hpos
  have hpe : inclPoint N (ψ y₀, pt) = (e₀, pt) := inclPoint_eq _
  have he₀ : (e₀, pt) ∈ z.1.total := hpe ▸ hmem y₀ hy₀ pt
  obtain ⟨heW, hc⟩ := hcentre pt
  rw [hpe] at heW hc
  obtain ⟨b, hcb, hbhi, hbW⟩ :=
    exists_level he₀ hc huniq hfirst hlow hW heW
  obtain ⟨z', hzz', htotal⟩ := exists_lowered z huniq
    (fun s ↦ hs s ▸ hlow _ he₀) hcb (fun s ↦ hs s ▸ hbhi)
  rw [hzz']
  have htime : Continuous fun p : Point 2 (⦋0⦌ : SimplexCategory).len ↦ p.1.2 1 :=
    (continuous_apply 1).comp (continuous_snd.comp continuous_fst)
  have hce : (e₀, pt) ∈ z'.1.total := (htotal _).2 ⟨he₀, hcb⟩
  have htan : verticalTangent z'.1.total (e₀, pt) = verticalTangent z.1.total (e₀, pt) :=
    verticalTangent_eq_of_eventually (c := ContinuousMap.id _) <| by
      filter_upwards [(isOpen_lt htime (continuous_const (y := b))).eventually_mem
        (show (e₀, pt) ∈ {p | p.1.2 1 < b} from hcb)] with q hq
      exact (htotal q).trans (and_iff_left hq)
  refine π₀_mk_eq_orientedDisc z' ?_ hce (by rw [htan]; exact hc)
  obtain ⟨N', dom, φ, F, hP, hF, hsign, ht⟩ := hform
  have hP' := hP.restrict (hW.inter (isOpen_lt htime (continuous_const (y := b)))) fun p hp ↦ hp.1.1
  refine ⟨N', _, φ, F, ⟨hP'.isOpen, hP'.smooth, hP'.injOn, hP'.injective_fibreDeriv, ?_⟩, hF,
    hsign, fun q hq ↦ ht q hq.1⟩
  rw [hP'.image_eq]
  ext p
  exact ⟨fun h ↦ ⟨trivial, (htotal p).2 ⟨h.2, h.1.2⟩⟩,
    fun h ↦ ⟨⟨hbW p ((htotal p).1 h.2).1 ((htotal p).1 h.2).2.le, ((htotal p).1 h.2).2⟩,
      ((htotal p).1 h.2).1⟩⟩

end FusionFieldTheory
