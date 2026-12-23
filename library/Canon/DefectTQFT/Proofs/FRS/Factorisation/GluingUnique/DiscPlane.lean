/-
Coupons in the plane of the chart.
-/
import Canon.RibbonGraph.Boundary
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lines across a coupon

A homeomorphism of the square keeps its open square.  So a path of the plane that joins the two
sides of a coupon between its bases stays in it, as soon as its pullbacks move strictly forward.

## Main results

* `DefectTQFT.FRS.mem_openSquare_iff`.
* `DefectTQFT.FRS.mapsTo_coordinate`: the pullbacks stay on the width of the coupon.
-/

open RibbonGraphB Set Topology

noncomputable section

namespace DefectTQFT.FRS

theorem interior_unitSquare_eq : interior unitSquare = openSquare := by
  rw [unitSquare, interior_prod_eq, interior_Icc]
  rfl

/-- A homeomorphism of the square keeps the open square. -/
theorem mem_openSquare_iff (ρ : unitSquare ≃ₜ unitSquare) (a : unitSquare) :
    (ρ a : ℝ × ℝ) ∈ openSquare ↔ (a : ℝ × ℝ) ∈ openSquare := by
  classical
  have key : ∀ (ρ : unitSquare ≃ₜ unitSquare) (a : unitSquare),
      (a : ℝ × ℝ) ∈ openSquare → (ρ a : ℝ × ℝ) ∈ openSquare := by
    intro ρ a ha
    rw [← interior_unitSquare_eq] at ha ⊢
    set f : ℝ × ℝ → ℝ × ℝ := fun x => if h : x ∈ unitSquare then (ρ ⟨x, h⟩ : ℝ × ℝ) else 0
    have hf : ∀ x (h : x ∈ unitSquare), f x = (ρ ⟨x, h⟩ : ℝ × ℝ) := fun x h => dif_pos h
    have hc : ContinuousOn f unitSquare := continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp ρ.continuous).congr fun x => (hf x.1 x.2).symm)
    have hi : InjOn f unitSquare := fun x hx y hy e => by
      rw [hf x hx, hf y hy] at e
      exact congrArg Subtype.val (ρ.injective (Subtype.ext e))
    have ho := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_interior
      (hc.mono interior_subset) (hi.mono interior_subset)
    refine interior_maximal ?_ ho ⟨a, ha, hf a a.2⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hf x (interior_subset hx)]
    exact (ρ _).2
  exact ⟨fun h => by simpa using key ρ.symm _ h, key ρ a⟩

/-- **The coordinates of a path across a coupon.**  Where the path `u` is in the square its
pullback by `ρ` has the coordinate `K`; then `K` stays on the width and keeps its ends. -/
theorem mapsTo_coordinate (ρ : unitSquare ≃ₜ unitSquare)
    (hbase : ∀ a, ((ρ a : ℝ × ℝ).2 = 0 ↔ (a : ℝ × ℝ).2 = 0) ∧
      ((ρ a : ℝ × ℝ).2 = 1 ↔ (a : ℝ × ℝ).2 = 1))
    {δ : ℝ} (hδ : 0 < δ) {u : ℝ → ℝ × ℝ} {K : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (-(δ / 2)) (δ / 2))) (hK : StrictMonoOn K (Icc (-(δ / 2)) (δ / 2)))
    (hstrip : ∀ x ∈ Icc (-(δ / 2)) (δ / 2), (u x).2 ∈ Ioo (0 : ℝ) 1)
    (hpull : ∀ x ∈ Icc (-(δ / 2)) (δ / 2), ∀ a : unitSquare, (ρ a : ℝ × ℝ) = u x →
      K x = δ * ((a : ℝ × ℝ).1 - 1 / 2))
    (hzero : u 0 ∈ openSquare)
    (hlo : (u (-(δ / 2))).1 = 0 ∨ (u (-(δ / 2))).1 = 1) (hlo' : K (-(δ / 2)) < 0)
    (hhi : (u (δ / 2)).1 = 0 ∨ (u (δ / 2)).1 = 1) (hhi' : 0 < K (δ / 2)) :
    K (-(δ / 2)) = -(δ / 2) ∧ K (δ / 2) = δ / 2 ∧
      ∀ x ∈ Icc (-(δ / 2)) (δ / 2), u x ∈ unitSquare := by
  have hmid : ∀ x ∈ Icc (-(δ / 2)) (δ / 2), ∀ a : unitSquare, (ρ a : ℝ × ℝ) = u x →
      (a : ℝ × ℝ).2 ∈ Ioo (0 : ℝ) 1 := by
    intro x hx a ha
    have h2 := hstrip x hx
    rw [← ha] at h2
    exact ⟨lt_of_le_of_ne a.2.2.1 fun e => h2.1.ne' ((hbase a).1.2 e.symm),
      lt_of_le_of_ne a.2.2.2 fun e => h2.2.ne ((hbase a).2.2 e)⟩
  have hend : ∀ x ∈ Icc (-(δ / 2)) (δ / 2), (u x).1 = 0 ∨ (u x).1 = 1 →
      K x = -(δ / 2) ∨ K x = δ / 2 := by
    intro x hx h01
    have hsq : u x ∈ unitSquare := ⟨by rcases h01 with h | h <;> simp [h],
      Ioo_subset_Icc_self (hstrip x hx)⟩
    set a := ρ.symm ⟨u x, hsq⟩
    have ha : (ρ a : ℝ × ℝ) = u x := by simp [a]
    have hno : (a : ℝ × ℝ) ∉ openSquare := fun h => by
      have h' := (mem_openSquare_iff ρ a).2 h
      rw [ha] at h'
      rcases h01 with e | e
      · exact h'.1.1.ne' e
      · exact h'.1.2.ne e
    have h1 : (a : ℝ × ℝ).1 = 0 ∨ (a : ℝ × ℝ).1 = 1 := by
      by_contra h
      rw [not_or] at h
      exact hno ⟨⟨lt_of_le_of_ne a.2.1.1 (Ne.symm h.1), lt_of_le_of_ne a.2.1.2 h.2⟩, hmid x hx a ha⟩
    rw [hpull x hx a ha]
    rcases h1 with e | e <;> rw [e]
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)
  have hmem : (-(δ / 2)) ∈ Icc (-(δ / 2)) (δ / 2) ∧ δ / 2 ∈ Icc (-(δ / 2)) (δ / 2) :=
    ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
  have elo : K (-(δ / 2)) = -(δ / 2) :=
    (hend _ hmem.1 hlo).resolve_right fun e => by linarith
  have ehi : K (δ / 2) = δ / 2 := (hend _ hmem.2 hhi).resolve_left fun e => by linarith
  refine ⟨elo, ehi, fun x hx => ?_⟩
  set J := Ioo (-(δ / 2)) (δ / 2)
  have hJ : J ⊆ Icc (-(δ / 2)) (δ / 2) := Ioo_subset_Icc_self
  have hstep : ∀ y ∈ J, u y ∈ unitSquare → u y ∈ openSquare := by
    intro y hy hsq
    set a := ρ.symm ⟨u y, hsq⟩
    have ha : (ρ a : ℝ × ℝ) = u y := by simp [a]
    have e := hpull y (hJ hy) a ha
    have l1 := hK hmem.1 (hJ hy) hy.1
    have l2 := hK (hJ hy) hmem.2 hy.2
    rw [elo, e] at l1
    rw [ehi, e] at l2
    rw [← ha]
    exact (mem_openSquare_iff ρ a).2 ⟨⟨by nlinarith, by nlinarith⟩, hmid y (hJ hy) a ha⟩
  have hA : IsOpen (J ∩ u ⁻¹' openSquare) :=
    (hu.mono hJ).isOpen_inter_preimage isOpen_Ioo (isOpen_Ioo.prod isOpen_Ioo)
  have hB : IsOpen (J ∩ u ⁻¹' unitSquareᶜ) :=
    (hu.mono hJ).isOpen_inter_preimage isOpen_Ioo (isClosed_Icc.prod isClosed_Icc).isOpen_compl
  have hall : J ⊆ u ⁻¹' unitSquare := by
    have := isPreconnected_Ioo.subset_left_of_subset_union hA hB
      (Set.disjoint_left.2 fun y h h' => h'.2 (interior_subset
        (show u y ∈ interior unitSquare by rw [interior_unitSquare_eq]; exact h.2)))
      (fun y hy => (em (u y ∈ unitSquare)).elim (fun h => Or.inl ⟨hy, hstep y hy h⟩)
        fun h => Or.inr ⟨hy, h⟩)
      ⟨0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hzero⟩
    intro y hy
    show u y ∈ unitSquare
    exact interior_subset
      (show u y ∈ interior unitSquare by rw [interior_unitSquare_eq]; exact (this hy).2)
  rcases hx.1.eq_or_lt with rfl | h1
  · exact ⟨by rcases hlo with h | h <;> simp [h], Ioo_subset_Icc_self (hstrip _ hx)⟩
  rcases hx.2.eq_or_lt with rfl | h2
  · exact ⟨by rcases hhi with h | h <;> simp [h], Ioo_subset_Icc_self (hstrip _ hx)⟩
  · exact hall ⟨h1, h2⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivative of a coordinate of a map along a curve. -/
theorem hasDerivAt_apply_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : ℝ × E → F} {c : ℝ → ℝ × E} {c' : ℝ × E} {t : ℝ} (hf : DifferentiableAt ℝ f (c t))
    (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => L (f (c s))) (L (fderiv ℝ f (c t) c')) t :=
  L.hasFDerivAt.comp_hasDerivAt t (hf.hasFDerivAt.comp_hasDerivAt t hc)

/-- Maps that agree on the hyperplane near a point agree in their derivatives along it. -/
theorem fderiv_apply_inr_eq {f f' : ℝ × E → F} {w : E} (hf : DifferentiableAt ℝ f (0, w))
    (hf' : DifferentiableAt ℝ f' (0, w)) (he : ∀ᶠ u in 𝓝 w, f (0, u) = f' (0, u)) (v : E) :
    fderiv ℝ f (0, w) (0, v) = fderiv ℝ f' (0, w) (0, v) := by
  have hι : HasFDerivAt (fun u : E => ((0 : ℝ), u)) (ContinuousLinearMap.inr ℝ ℝ E) w :=
    (hasFDerivAt_const (0 : ℝ) w).prodMk (hasFDerivAt_id w)
  have h1 := hf.hasFDerivAt.comp w hι
  have h2 := (hf'.hasFDerivAt.comp w hι).congr_of_eventuallyEq he
  exact congrArg (fun L : E →L[ℝ] F => L v) (h1.unique h2)

/-- The derivative into a half space along a line that is constant at first. -/
theorem fderiv_apply_one_zero_eq_zero {f : ℝ × E → F} {w : E} (hf : DifferentiableAt ℝ f (0, w))
    (L : F →L[ℝ] ℝ) {c : ℝ} (he : ∀ᶠ s in 𝓝[≥] (0 : ℝ), L (f (s, w)) = c) :
    L (fderiv ℝ f (0, w) (1, 0)) = 0 := by
  have h1 := hasDerivAt_apply_comp L (c := fun s => (s, w)) hf
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 w))
  refine (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1.hasDerivWithinAt
    ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) c).congr_of_eventuallyEq he ?_)
  exact he.self_of_nhdsWithin self_mem_Ici

end DefectTQFT.FRS
