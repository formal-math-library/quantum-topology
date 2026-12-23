/-
Null-homotopies of circles, passed to circles with the same image and along isotopies.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.Topology.RadialExtension

/-!
# Discs of isotopic circles

A circle which bounds a continuous disc in a set passes the disc to every circle with the same
image and to every circle to which it is isotopic inside the set: the track of the isotopy is
glued round the disc.

## Main results

* `FloerAnalysis.MOV.exists_disc_of_range_eq`: other parametrisations.
* `FloerAnalysis.MOV.exists_disc_of_homotopy`: homotopic circles.
* `FloerAnalysis.MOV.exists_disc_of_isSmoothCircleIsotopy`: isotopic families of circles.
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

section Topology

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- A point of the circle as a point of the closed unit disc. -/
theorem circle_mem_closedBall (u : Circle) : (u : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (Circle.norm_coe u).le

/-- A circle inside the image of an embedded circle which bounds a disc bounds a disc. -/
theorem exists_disc_of_range_eq {f g : Circle → X} (hf : IsEmbedding f) (hg : Continuous g)
    (hfg : range g ⊆ range f)
    (h : ∃ F : C(Metric.closedBall (0 : ℂ) 1, X), range F ⊆ A ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = f u) :
    ∃ F : C(Metric.closedBall (0 : ℂ) 1, X), range F ⊆ A ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = g u := by
  obtain ⟨F, hFA, hF⟩ := h
  choose p hp using fun u => hfg (mem_range_self u)
  have hpc : Continuous p := hf.continuous_iff.2 ((funext hp : f ∘ p = g).symm ▸ hg)
  let q : Metric.sphere (0 : ℂ) 1 → Metric.sphere (0 : ℂ) 1 := fun x =>
    ⟨(p ⟨x, x.2⟩ : ℂ), (p ⟨x, x.2⟩).2⟩
  have hqc : Continuous q := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (hpc.comp ?_)) _
    exact continuous_subtype_val.subtype_mk _
  have hmem : ∀ ζ : Metric.closedBall (0 : ℂ) 1,
      Homeomorph.radialFun q ζ ∈ Metric.closedBall (0 : ℂ) 1 := fun ζ => by
    rw [mem_closedBall_zero_iff, Homeomorph.norm_radialFun]
    exact mem_closedBall_zero_iff.1 ζ.2
  refine ⟨F.comp ⟨fun ζ => ⟨Homeomorph.radialFun q ζ, hmem ζ⟩,
    ((Homeomorph.continuous_radialFun hqc).comp continuous_subtype_val).subtype_mk _⟩,
    fun y hy => hFA (range_comp_subset_range _ _ hy), fun ζ u hu => ?_⟩
  show F _ = g u
  rw [hF _ (p u) ?_, hp]
  show Homeomorph.radialFun q (ζ : ℂ) = _
  rw [hu]
  exact Homeomorph.radialFun_of_mem_sphere q ⟨(u : ℂ), u.2⟩

/-- A circle homotopic inside a set to one which bounds a disc in it bounds a disc in it. -/
theorem exists_disc_of_homotopy {G : ℝ × Circle → X} (hG : Continuous G)
    (hGA : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, G (t, u) ∈ A)
    (h : ∃ F : C(Metric.closedBall (0 : ℂ) 1, X), range F ⊆ A ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = G (0, u)) :
    ∃ F : C(Metric.closedBall (0 : ℂ) 1, X), range F ⊆ A ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = G (1, u) := by
  classical
  obtain ⟨F, hFA, hF⟩ := h
  let dir : ℂ → Circle := fun ζ =>
    if hζ : ζ = 0 then 1 else ⟨(Homeomorph.unitDir ζ hζ : ℂ), (Homeomorph.unitDir ζ hζ).2⟩
  have hdirne : ∀ ζ : ℂ, ζ ≠ 0 → (dir ζ : ℂ) = ‖ζ‖⁻¹ • ζ := fun ζ hζ => by
    have : dir ζ = ⟨(Homeomorph.unitDir ζ hζ : ℂ), (Homeomorph.unitDir ζ hζ).2⟩ := dif_neg hζ
    rw [this]
    rfl
  have hdir : ContinuousOn dir {0}ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Topology.IsInducing.subtypeVal.continuous_iff (f := (({0} : Set ℂ)ᶜ).domRestrict dir)).2 ?_
    refine Continuous.congr ?_ fun ζ : ↥({0} : Set ℂ)ᶜ => (hdirne ζ ζ.2).symm
    exact ((continuous_subtype_val.norm.inv₀ fun ζ : ↥({0} : Set ℂ)ᶜ =>
      norm_ne_zero_iff.2 ζ.2).smul continuous_subtype_val)
  let half : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 := fun ζ =>
    ⟨(min (2 : ℝ) ‖(ζ : ℂ)‖⁻¹) • (ζ : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (le_min (by norm_num)
        (inv_nonneg.2 (norm_nonneg _)))]
      rcases eq_or_ne ‖(ζ : ℂ)‖ 0 with h0 | h0
      · simp [h0]
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
          (inv_mul_cancel₀ h0).le⟩
  have hin : ∀ ζ : Metric.closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ ≤ 1 / 2 →
      (half ζ : ℂ) = (2 : ℝ) • (ζ : ℂ) := fun ζ hζ => by
    rcases eq_or_ne (ζ : ℂ) 0 with h0 | h0
    · simp [half, h0]
    · refine congrArg (fun c : ℝ => c • (ζ : ℂ)) (min_eq_left ?_)
      rw [le_inv_comm₀ two_pos (norm_pos_iff.2 h0)]
      linarith
  let f₂ : Metric.closedBall (0 : ℂ) 1 → X := fun ζ => G (2 * ‖(ζ : ℂ)‖ - 1, dir ζ)
  let F' : Metric.closedBall (0 : ℂ) 1 → X := fun ζ =>
    if ‖(ζ : ℂ)‖ ≤ 1 / 2 then F (half ζ) else f₂ ζ
  have hc : Continuous F' := by
    refine continuous_if_le (continuous_subtype_val.norm) continuous_const ?_ ?_ fun ζ hζ => ?_
    · refine F.continuous.comp_continuousOn ?_
      refine continuousOn_iff_continuous_domRestrict.2 (Continuous.subtype_mk ?_ _)
      exact Continuous.congr (f := fun ζ : {ζ : Metric.closedBall (0 : ℂ) 1 //
        ‖(ζ : ℂ)‖ ≤ 1 / 2} => (2 : ℝ) • ((ζ : Metric.closedBall (0 : ℂ) 1) : ℂ))
        ((continuous_subtype_val.comp continuous_subtype_val).const_smul (2 : ℝ))
        fun ζ => (hin ζ.1 ζ.2).symm
    · refine hG.comp_continuousOn (ContinuousOn.prodMk (by fun_prop) ?_)
      refine hdir.comp continuous_subtype_val.continuousOn fun ζ hζ h0 => ?_
      rw [mem_singleton_iff] at h0
      simp only [mem_ofPred_eq, h0, norm_zero] at hζ
      linarith
    · rw [hF _ (dir (ζ : ℂ))]
      · show G (0, _) = G (2 * ‖(ζ : ℂ)‖ - 1, _)
        rw [hζ]
        norm_num
      · have h0 : ¬((ζ : ℂ) = 0) := fun e => by simp [e] at hζ
        rw [hin ζ hζ.le]
        rw [hdirne _ h0, hζ]
        norm_num
  refine ⟨⟨F', hc⟩, ?_, fun ζ u hu => ?_⟩
  · rintro _ ⟨ζ, rfl⟩
    show F' ζ ∈ A
    by_cases hζ : ‖(ζ : ℂ)‖ ≤ 1 / 2
    · simp only [F', if_pos hζ]
      exact hFA (mem_range_self _)
    · simp only [F', if_neg hζ]
      have := mem_closedBall_zero_iff.1 ζ.2
      exact hGA _ ⟨by linarith [not_le.1 hζ], by linarith⟩ _
  · have hn : ‖(ζ : ℂ)‖ = 1 := by rw [hu]; exact Circle.norm_coe u
    have h0 : ¬((ζ : ℂ) = 0) := fun e => by simp [e] at hn
    show F' ζ = G (1, u)
    simp only [F', hn, if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num)]
    show G (2 * ‖(ζ : ℂ)‖ - 1, dir ζ) = G (1, u)
    rw [hn]
    refine congrArg G (Prod.ext (by norm_num) (Circle.ext ?_))
    rw [hdirne _ h0, hn, inv_one, one_smul, hu]

end Topology

/-- An isotopy of circles through a map into a space passes discs of the first family to the
second, inside a set which the image of every circle on the way stays in. -/
theorem exists_disc_of_isSmoothCircleIsotopy {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {Y : Type*} [TopologicalSpace Y] {e : S → Y} (he : IsEmbedding e) {A : Set Y}
    {avoid : Set S} (hA : ∀ x, x ∉ avoid → e x ∈ A) {n m : ℕ} {γ : Fin n → Circle → S}
    {γ' : Fin m → Circle → S} (hγ : ∀ i, IsEmbedding (γ i)) (hγ' : ∀ j, Continuous (γ' j))
    (h : IsSmoothCircleIsotopy avoid γ γ')
    (hd : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, Y), range F ⊆ A ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ i u)) (j : Fin m) :
    ∃ F : C(Metric.closedBall (0 : ℂ) 1, Y), range F ⊆ A ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ' j u) := by
  obtain ⟨H, hH, h0, h1, ht⟩ := h
  obtain ⟨i, hi : range (fun u => H i (1, u)) = range (γ' j)⟩ :=
    h1.ge (mem_range_self (f := range ∘ γ') j)
  obtain ⟨l, hl : range (γ l) = range fun u => H i (0, u)⟩ := h0.le (mem_range_self i)
  have hc0 : Continuous fun u => H i (0, u) :=
    (hH i).continuous.comp (continuous_const.prodMk continuous_id)
  have hd0 := exists_disc_of_range_eq (g := fun u => e (H i (0, u))) (he.comp (hγ l))
    (he.continuous.comp hc0) ?_ (hd l)
  · have hd1 := exists_disc_of_homotopy (G := fun p => e (H i p))
      (he.continuous.comp (hH i).continuous)
      (fun t htI u => hA _ fun hav => disjoint_left.1 ((ht t htI).1 i).2 (mem_range_self u) hav)
      hd0
    refine exists_disc_of_range_eq (he.comp ((ht 1 (right_mem_Icc.2 zero_le_one)).1 i).1.isEmbedding)
      (he.continuous.comp (hγ' j)) ?_ hd1
    show range (e ∘ γ' j) ⊆ range (e ∘ fun u => H i (1, u))
    rw [range_comp, range_comp, hi]
  · rw [show (fun u => e (H i (0, u))) = e ∘ fun u => H i (0, u) from rfl, range_comp, range_comp,
      hl]

end FloerAnalysis.MOV
