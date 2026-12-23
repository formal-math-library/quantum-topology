/-
Changing a surface in several windows.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeTheory

/-!
# Changes in several windows

Sets put in by windows with disjoint images may be put in in any order.  If a surface consists of
parallel planes in a window and is changed there only near the axis, then its points outside the
window that lie on one component stay on one component.

## Main results

* `RefinedNotions.EmbeddedLocal.implant_comm`: the changes commute.
* `RefinedNotions.EmbeddedLocal.mem_connectedComponentIn_implant`: components are not cut.
-/

open Set Function Metric Topology FurtherNotions.AnnularCobordism

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U M N : Set (ℂ × ℝ)} {f g κ : ℂ × ℝ → ℂ × ℝ}

/-- Implants by windows with disjoint images commute. -/
theorem implant_comm (hf : Injective f) (hg : Injective g) (h : Disjoint (range f) (range g)) :
    implant g (implant f U M) N = implant f (implant g U N) M := by
  have hfg : ∀ q, f q ∉ range g := fun q => disjoint_left.1 h ⟨q, rfl⟩
  have hgf : ∀ q, g q ∉ range f := fun q => disjoint_right.1 h ⟨q, rfl⟩
  ext p
  by_cases hp : p ∈ range f
  · obtain ⟨q, rfl⟩ := hp
    rw [mem_implant_of_notMem (hfg q), mem_implant hf, mem_implant hf]
  by_cases hp' : p ∈ range g
  · obtain ⟨q, rfl⟩ := hp'
    rw [mem_implant_of_notMem (hgf q), mem_implant hg, mem_implant hg]
  · rw [mem_implant_of_notMem hp, mem_implant_of_notMem hp', mem_implant_of_notMem hp,
      mem_implant_of_notMem hp']

/-- A window does not see an implant by another window whose image is disjoint from its own. -/
theorem preimage_implant_of_disjoint (h : Disjoint (range f) (range g)) :
    f ⁻¹' implant g U N = f ⁻¹' U :=
  Set.ext fun q => mem_implant_of_notMem (disjoint_left.1 h ⟨q, rfl⟩)

/-- An implant in new coordinates of a window. -/
theorem implant_comp (hf : Injective f) (hκ : Injective κ) :
    implant (f ∘ κ) U M = implant f U (implant κ (f ⁻¹' U) M) := by
  ext p
  by_cases hp : p ∈ range f
  · obtain ⟨q, rfl⟩ := hp
    rw [mem_implant hf]
    by_cases hq : q ∈ range κ
    · obtain ⟨x, rfl⟩ := hq
      rw [mem_implant hκ]
      exact mem_implant (hf.comp hκ) (q := x)
    · rw [mem_implant_of_notMem hq, mem_implant_of_notMem]
      · rfl
      · rintro ⟨x, hx⟩
        exact hq ⟨x, hf hx⟩
  · rw [mem_implant_of_notMem hp, mem_implant_of_notMem fun h => hp ?_]
    obtain ⟨x, rfl⟩ := h
    exact ⟨κ x, rfl⟩

/-- The image of an implant. -/
theorem image_implant {T : ℂ × ℝ → ℂ × ℝ} (hT : Injective T) :
    T '' implant f U M = implant (T ∘ f) (T '' U) M := by
  rw [implant, implant, image_union, image_sdiff hT, range_comp, image_image]
  rfl

/-- A plane without an open disc is connected. -/
theorem isPreconnected_plane_diff_disc (c : ℝ) :
    IsPreconnected {q : ℂ × ℝ | q.1.re = c ∧ 1 ≤ q.1.im ^ 2 + q.2 ^ 2} := by
  have h : {q : ℂ × ℝ | q.1.re = c ∧ 1 ≤ q.1.im ^ 2 + q.2 ^ 2} =
      (fun x : ℝ × ℝ => ((⟨c, x.1 * Real.cos x.2⟩ : ℂ), x.1 * Real.sin x.2)) '' Ici 1 ×ˢ univ := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      set w : ℂ := ⟨q.1.im, q.2⟩
      have hw : ‖w‖ ^ 2 = q.1.im ^ 2 + q.2 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      refine ⟨(‖w‖, w.arg), ⟨?_, mem_univ _⟩, Prod.ext (Complex.ext h1.symm ?_) ?_⟩
      · exact one_le_sq_iff₀ (norm_nonneg w) |>.1 (hw ▸ h2)
      · exact Complex.norm_mul_cos_arg w
      · exact Complex.norm_mul_sin_arg w
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      refine ⟨rfl, ?_⟩
      have h1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      show 1 ≤ (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
      rw [h1]
      exact one_le_pow₀ hr
  rw [h]
  refine (isPreconnected_Ici.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  have h1 : Continuous fun x : ℝ × ℝ => (⟨c, x.1 * Real.cos x.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun x : ℝ × ℝ => (c, x.1 * Real.cos x.2))
  exact h1.prodMk (by fun_prop)

/-- Changes of parallel planes inside the round cylinder about the axis do not disconnect. -/
theorem mem_connectedComponentIn_implant {m : ℕ} (hg : IsWindow Ω g) (hU : g ⁻¹' U = planes m)
    (hM : ∀ q : ℂ × ℝ, 1 ≤ q.1.im ^ 2 + q.2 ^ 2 → (q ∈ M ↔ q ∈ planes m)) {b x : ℂ × ℝ}
    (hb : b ∉ range g) (hx : x ∉ range g) (h : x ∈ connectedComponentIn U b) :
    x ∈ connectedComponentIn (implant g U M) b := by
  have hbU : b ∈ U := by
    by_contra hb
    rw [connectedComponentIn_eq_empty hb] at h
    exact h
  set X := connectedComponentIn U b with hXdef
  have hX : IsPreconnected X := isPreconnected_connectedComponentIn
  have hXU : X ⊆ U := connectedComponentIn_subset U b
  have hbX : b ∈ X := mem_connectedComponentIn hbU
  set Y := X \ g '' {q | q.1.im ^ 2 + q.2 ^ 2 < 1}
  have hmem : ∀ {q}, g q ∈ Y ↔ g q ∈ X ∧ 1 ≤ q.1.im ^ 2 + q.2 ^ 2 := fun {q} => by
    simp [Y, hg.injective.mem_set_image]
  have hYM : Y ⊆ implant g U M := fun p hp => by
    by_cases hpg : p ∈ range g
    · obtain ⟨q, rfl⟩ := hpg
      rw [mem_implant hg.injective, hM q (hmem.1 hp).2, ← hU]
      exact hXU hp.1
    · rw [mem_implant_of_notMem hpg]
      exact hXU hp.1
  have hout : ∀ {p}, p ∈ X → p ∉ range g → p ∈ Y := fun hp hpg =>
    ⟨hp, fun h => hpg (image_subset_range _ _ h)⟩
  -- a component contains whole planes
  have hgc := hg.contDiff.continuous
  have hplane : ∀ {q q' : ℂ × ℝ}, g q ∈ X → q'.1.re = q.1.re → g q' ∈ X := by
    intro q q' hq hqq
    have h1 : q ∈ planes m := hU ▸ hXU hq
    have h2 : IsPreconnected {x : ℂ × ℝ | x.1.re = q.1.re} :=
      (convex_hyperplane (Complex.reLm ∘ₗ LinearMap.fst ℝ ℂ ℝ).isLinear q.1.re).isPreconnected
    have h3 := (h2.image g hgc.continuousOn).subset_connectedComponentIn (mem_image_of_mem g rfl)
      (F := U) (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨i, hi⟩ := h1
        exact hU.symm.subset ⟨i, (show x.1.re = q.1.re from hx).trans hi⟩)
    rw [hXdef, connectedComponentIn_eq hq]
    exact h3 (mem_image_of_mem g hqq)
  suffices hY : IsPreconnected Y from hY.subset_connectedComponentIn (hout hbX hb) hYM (hout h hx)
  refine isPreconnected_of_forall_constant fun F hF => ?_
  -- the function on the component
  obtain ⟨hro, k, hk, hkg, -⟩ := hg.exists_inverse
  let ρ : ℂ × ℝ → ℂ × ℝ := fun q => ((q.1.re : ℂ) + Complex.I, 0)
  have hρ : ∀ q, (ρ q).1.re = q.1.re ∧ 1 ≤ (ρ q).1.im ^ 2 + (ρ q).2 ^ 2 := fun q => by simp [ρ]
  have hρc : Continuous ρ := by fun_prop
  have hFρ : ∀ {q}, g q ∈ Y → F (g (ρ q)) = F (g q) := fun {q} hq => by
    have h1 := isPreconnected_plane_diff_disc q.1.re
    refine ((h1.image g hgc.continuousOn).constant (hF.mono ?_) (mem_image_of_mem g (hρ q))
      (mem_image_of_mem g ⟨rfl, (hmem.1 hq).2⟩))
    rintro _ ⟨x, hx, rfl⟩
    exact hmem.2 ⟨hplane (hmem.1 hq).1 hx.1, hx.2⟩
  classical
  let F' : ℂ × ℝ → Bool := fun p => if p ∈ range g then F (g (ρ (k p))) else F p
  have hF'Y : ∀ p ∈ Y, F' p = F p := fun p hp => by
    by_cases hpg : p ∈ range g
    · obtain ⟨q, rfl⟩ := hpg
      simp only [F', mem_range_self, if_true, hkg]
      exact hFρ hp
    · simp only [F', hpg, if_false]
  have hF' : ContinuousOn F' X := fun p hp => by
    by_cases hpg : p ∈ range g
    · rw [← continuousWithinAt_inter (hro.mem_nhds hpg)]
      have h1 : ContinuousWithinAt (fun p => g (ρ (k p))) (X ∩ range g) p :=
        (hgc.comp hρc).continuousAt.comp_continuousWithinAt
          ((hk.continuousOn p hpg).mono inter_subset_right)
      have h2 : MapsTo (fun p => g (ρ (k p))) (X ∩ range g) Y := by
        rintro _ ⟨hx, q, rfl⟩
        simp only [hkg]
        exact hmem.2 ⟨hplane hx (hρ q).1, (hρ q).2⟩
      exact (ContinuousWithinAt.comp (g := F) (f := fun p => g (ρ (k p))) (hF _ (h2 ⟨hp, hpg⟩)) h1
        h2).congr (fun x hx => if_pos hx.2) (if_pos hpg)
    · have hC : IsClosed (g '' closedBall 0 (m + 2)) :=
        ((isCompact_closedBall _ _).image hgc).isClosed
      have hpC : p ∉ g '' closedBall 0 (m + 2) := fun h => hpg (image_subset_range _ _ h)
      have h1 : X ∩ (g '' closedBall 0 (m + 2))ᶜ ⊆ Y := fun x hx => by
        by_cases hxg : x ∈ range g
        · obtain ⟨q, rfl⟩ := hxg
          refine hmem.2 ⟨hx.1, le_of_not_gt fun h => hx.2 (mem_image_of_mem g ?_)⟩
          obtain ⟨i, hi⟩ := hU.subset (hXU hx.1)
          have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.2
          have h3 : |q.1.im| < 1 := by nlinarith [sq_abs q.1.im, sq_nonneg q.2, abs_nonneg q.1.im]
          have h4 : |q.2| < 1 := by nlinarith [sq_abs q.2, sq_nonneg q.1.im, abs_nonneg q.2]
          have h5 : |q.1.re| ≤ m := by
            rw [hi, abs_of_nonneg (by positivity)]
            exact hi'
          rw [mem_closedBall_zero_iff, Prod.norm_def]
          exact max_le ((Complex.norm_le_abs_re_add_abs_im q.1).trans (by linarith)) (by
            rw [Real.norm_eq_abs]
            linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
        · exact hout hx.1 hxg
      rw [← continuousWithinAt_inter (hC.isOpen_compl.mem_nhds hpC)]
      exact ((hF p (h1 ⟨hp, hpC⟩)).mono h1).congr (fun x hx => hF'Y x (h1 hx))
        (hF'Y p (h1 ⟨hp, hpC⟩))
  intro x hx y hy
  rw [← hF'Y x hx, ← hF'Y y hy]
  exact hX.constant hF' hx.1 hy.1

end RefinedNotions.EmbeddedLocal
