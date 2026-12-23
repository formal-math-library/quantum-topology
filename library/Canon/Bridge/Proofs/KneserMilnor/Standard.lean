/-
The standard position of two balls in the three-sphere and the periodic shell.
-/
import Canon.Bridge.Proofs.KneserMilnor.Sides

/-!
# Two balls in the three-sphere, and the periodic shell

A three-manifold glued from the three-sphere less two balls along their boundaries is, after the
balls have been moved to standard position, the quotient of a round shell which identifies its two
boundary spheres radially: the product of a circle and a sphere.

* `KneserMilnor.exists_isMove_two_balls`: two disjoint balls with coordinates in the sphere are
  carried to the standard ones about the two poles, up to the antipodal maps.
* `KneserMilnor.nonempty_homeomorph_circle_prod_sphere`: a space which is the periodic quotient of
  a shell is homeomorphic to the product of a circle and a sphere.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := sphere (0 : E3) 1

open Canon Canon.SphereThree in
/-- Two disjoint closed balls with coordinates in the three-sphere are moved to the balls about the
two poles bounded by the spheres of radius one and four, coordinates kept up to antipodal maps. -/
theorem exists_isMove_two_balls {i₁ i₂ : E3 → SphereThree} (h₁ : IsOpenEmbedding i₁)
    (h₂ : IsOpenEmbedding i₂) (hd : Disjoint (i₁ '' closedBall 0 1) (i₂ '' closedBall 0 1)) :
    ∃ g : SphereThree ≃ₜ SphereThree, IsMove univ g ∧ ∃ σ₁ σ₂ : ℝ, (σ₁ = 1 ∨ σ₁ = -1) ∧
      (σ₂ = 1 ∨ σ₂ = -1) ∧
      (∀ z ∈ closedBall (0 : E3) 1, g (i₁ z) = toSphereThree (σ₁ • z)) ∧
      ∀ z ∈ closedBall (0 : E3) 1, g (i₂ z) = inversionDisc 4 (σ₂ • z) := by
  have hS : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have hk := isOpenEmbedding_inversionDisc (c := 4) (by norm_num)
  have hchart : ∀ U : Set SphereThree, ∀ x ∈ U,
      ∃ k : E3 → SphereThree, IsOpenEmbedding k ∧ x ∈ range k := fun U x _ => by
    rcases em (x = northPole) with rfl | hx
    · exact ⟨_, hk, 0, inversionDisc_zero 4⟩
    · exact ⟨_, isOpenEmbedding_toSphereThree, range_toSphereThree.ge hx⟩
  obtain ⟨g₁, hg₁, σ₁, hσ₁, hg₁i⟩ := exists_isMove_ball isOpen_univ isPreconnected_univ
    (hchart univ) h₁ (subset_univ _) isOpenEmbedding_toSphereThree (subset_univ _)
  set U := (toSphereThree '' closedBall 0 1)ᶜ
  have hU : IsOpen U :=
    ((isCompact_closedBall 0 1).image isOpenEmbedding_toSphereThree.continuous).isClosed.isOpen_compl
  have hUc : IsPreconnected U := by
    rw [show U = inversionDisc 1 '' ball 0 1 from (image_inversionDisc_ball one_pos).symm]
    exact (convex_ball 0 1).isPreconnected.image _
      (isOpenEmbedding_inversionDisc one_ne_zero).continuous.continuousOn
  have hσn : ∀ v : E3, ‖σ₁ • v‖ = ‖v‖ := fun v => by rcases hσ₁ with rfl | rfl <;> simp
  have hi₂U : (g₁ ∘ i₂) '' closedBall 0 1 ⊆ U := by
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    have hw' : σ₁ • w ∈ closedBall (0 : E3) 1 := by simpa [hσn] using hw
    refine disjoint_left.1 hd ⟨σ₁ • w, hw', ?_⟩ ⟨v, hv, rfl⟩
    apply g₁.injective
    rw [hg₁i _ hw', smul_smul, show σ₁ * σ₁ = 1 by rcases hσ₁ with rfl | rfl <;> norm_num,
      one_smul, hwv]
    rfl
  obtain ⟨τ, hτ, hτ1, hτlt, -⟩ := Canon.exists_isOpenEmbedding_squeeze (n := 3) one_pos
  have hkU : range (inversionDisc 4 ∘ τ) ⊆ U := by
    rintro _ ⟨v, rfl⟩ ⟨w, hw, hwv⟩
    rw [mem_closedBall_zero_iff] at hw
    rcases eq_or_ne (τ v) 0 with h0 | h0
    · rw [comp_apply, h0, inversionDisc_zero] at hwv
      exact range_toSphereThree.le ⟨w, hwv⟩ rfl
    rw [comp_apply, inversionDisc_apply (by norm_num) h0] at hwv
    have hn := norm_pos_iff.2 h0
    rw [toSphereThree_injective hwv, norm_smul, Real.norm_of_nonneg (by positivity)] at hw
    field_simp at hw
    nlinarith [hτlt v]
  obtain ⟨g₂, hg₂, σ₂, hσ₂, hg₂i⟩ := exists_isMove_ball hU hUc (hchart U)
    (g₁.isOpenEmbedding.comp h₂) hi₂U (hk.comp hτ) hkU
  refine ⟨g₁.trans g₂, hg₁.trans (hg₂.mono (subset_univ U)), σ₁, σ₂, hσ₁, hσ₂,
    fun z hz => ?_, fun z hz => ?_⟩
  · rw [Homeomorph.trans_apply, hg₁i z hz]
    exact hg₂.apply_of_notMem fun h => h ⟨σ₁ • z, by simpa [hσn] using hz, rfl⟩
  · refine (hg₂i z hz).trans (congrArg (inversionDisc 4) (hτ1 _ ?_))
    rw [mem_closedBall_zero_iff] at hz
    rcases hσ₂ with rfl | rfl <;> simpa using hz

/-- A Hausdorff space which is the image of a shell, injectively but for the radial identification
of its two boundary spheres, is homeomorphic to the product of a circle and a sphere. -/
theorem nonempty_homeomorph_circle_prod_sphere {N : Type*} [TopologicalSpace N] [T2Space N]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {π : E3 → N}
    (hπ : ContinuousOn π {x | ‖x‖ ∈ Icc a b}) (hsurj : π '' {x | ‖x‖ ∈ Icc a b} = univ)
    (hinj : InjOn π {x | ‖x‖ ∈ Ico a b}) (hper : ∀ v : S2, π (a • v.1) = π (b • v.1)) :
    Nonempty (N ≃ₜ Circle × S2) := by
  have hb : 0 < b := ha.trans hab
  let r : ℝ → ℝ := fun s => a + (b - a) * s
  have hr : ∀ s : unitInterval, r s ∈ Icc a b := fun s => by
    constructor <;> simp only [r] <;> nlinarith [s.2.1, s.2.2]
  have hnorm : ∀ (v : S2) (s : unitInterval), ‖r s • v.1‖ = r s := fun v s => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one,
      Real.norm_of_nonneg (ha.le.trans (hr s).1)]
  let P : S2 × unitInterval → N := fun q => π (r q.2 • q.1.1)
  let Q : S2 × unitInterval → Circle × S2 := fun q => (Circle.exp (2 * Real.pi * q.2), q.1)
  have hP : Continuous P := hπ.comp_continuous (by fun_prop) fun q => by
    show ‖_‖ ∈ Icc a b
    rw [hnorm]
    exact hr q.2
  have hQ : Continuous Q := by fun_prop
  have hQs : Surjective Q := fun ⟨z, v⟩ => by
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨(v, ⟨Int.fract (θ / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩),
      Prod.ext (Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩) rfl⟩
    simp only [← Int.self_sub_floor]
    push_cast
    field_simp
    ring
  have hPs : Surjective P := fun y => by
    obtain ⟨x, hx, rfl⟩ := hsurj.ge (mem_univ y)
    have hx0 : ‖x‖ ≠ 0 := (ha.trans_le hx.1).ne'
    refine ⟨(⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hx0])⟩, ⟨(‖x‖ - a) / (b - a), div_nonneg (by linarith [hx.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hx.2])⟩), congrArg π ?_⟩
    show r ((‖x‖ - a) / (b - a)) • ‖x‖⁻¹ • x = x
    simp only [r]
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 hab.ne'), add_sub_cancel, smul_smul,
      mul_inv_cancel₀ hx0, one_smul]
  -- both maps identify the two ends and nothing else
  have hone : ∀ v : S2, P (v, 1) = P (v, 0) := fun v => by
    simp only [P, r, Icc.coe_one, Icc.coe_zero]
    rw [mul_one, mul_zero, add_zero, add_sub_cancel, hper v]
  have hred : ∀ q : S2 × unitInterval, ∃ q' : S2 × unitInterval,
      (q'.2 : ℝ) < 1 ∧ P q' = P q ∧ Q q' = Q q := fun ⟨v, s⟩ => by
    rcases s.2.2.lt_or_eq with h | h
    · exact ⟨(v, s), h, rfl, rfl⟩
    · obtain rfl : s = 1 := Subtype.ext h
      refine ⟨(v, 0), by simp, (hone v).symm, Prod.ext ?_ rfl⟩
      simp [Q]
  have hkey : ∀ q q', P q = P q' ↔ Q q = Q q' := by
    intro q q'
    obtain ⟨⟨v, s⟩, hs, hPq, hQq⟩ := hred q
    obtain ⟨⟨w, t⟩, ht, hPq', hQq'⟩ := hred q'
    rw [← hPq, ← hPq', ← hQq, ← hQq']
    suffices h : ∀ (v w : S2) (s t : unitInterval), (s : ℝ) < 1 → (t : ℝ) < 1 →
        (P (v, s) = P (w, t) → v = w ∧ s = t) ∧ (Q (v, s) = Q (w, t) → v = w ∧ s = t) by
      constructor <;> intro e
      · obtain ⟨rfl, rfl⟩ := (h v w s t hs ht).1 e; rfl
      · obtain ⟨rfl, rfl⟩ := (h v w s t hs ht).2 e; rfl
    clear * - hinj hr hnorm hab ha
    intro v w s t hs ht
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have hmem : ∀ (v : S2) (s : unitInterval), (s : ℝ) < 1 → r s • v.1 ∈ {x | ‖x‖ ∈ Ico a b} :=
        fun v s hs => by
          show ‖_‖ ∈ Ico a b
          rw [hnorm]
          exact ⟨(hr s).1, by simp only [r]; nlinarith⟩
      have e' : r s • v.1 = r t • w.1 := hinj (hmem v s hs) (hmem w t ht) e
      have hst : r s = r t := by rw [← hnorm v s, e', hnorm]
      refine ⟨Subtype.ext (smul_right_injective E3 (ha.trans_le (hr t).1).ne'
        (by rwa [hst] at e')), Subtype.ext ?_⟩
      simp only [r] at hst
      nlinarith
    · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 e
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
      have hm' : (s : ℝ) = t + m := by
        have := Real.pi_pos
        have : 2 * Real.pi * (s : ℝ) = 2 * Real.pi * (t + m) := by rw [hm]; ring
        exact mul_left_cancel₀ (by positivity) this
      have h5 : -1 < (m : ℝ) := by linarith [s.2.1, ht]
      have h6 : (m : ℝ) < 1 := by linarith [t.2.1, hs]
      have h5' : (-1 : ℤ) < m := by exact_mod_cast h5
      have h6' : m < (1 : ℤ) := by exact_mod_cast h6
      obtain rfl : m = 0 := by omega
      exact ⟨rfl, Subtype.ext (by simpa using hm')⟩
  let f : Circle × S2 → N := fun p => P (surjInv hQs p)
  have hfQ : f ∘ Q = P := funext fun q => (hkey _ q).2 (surjInv_eq hQs (Q q))
  have hf : Continuous f :=
    ((hQ.isClosedMap).isQuotientMap hQ hQs).continuous_iff.2 (by rw [hfQ]; exact hP)
  have hfb : Bijective f := ⟨fun p p' e => by
      rw [← surjInv_eq hQs p, ← surjInv_eq hQs p']
      exact (hkey _ _).1 e,
    fun y => by
      obtain ⟨q, rfl⟩ := hPs y
      exact ⟨Q q, congrFun hfQ q⟩⟩
  exact ⟨(hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)).symm⟩

end KneserMilnor
