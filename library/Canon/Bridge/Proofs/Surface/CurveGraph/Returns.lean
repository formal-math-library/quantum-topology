/-
Returns of one curve on another and minimal position.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.SurgeryClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange
import Canon.Lemmas.Surface.LoopHomotopic
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy

/-!
# Returns and minimal position

Two transverse curves are in minimal position when no loop freely homotopic to the second has
fewer parameters in one period on the first.  If they are not so in both orders then an arc of
the second between consecutive crossings lifts to a path with both ends on one lift of the first
curve; when the first is not null-homotopic these ends are less than one period apart along it.
An arc of a curve in minimal position with a third curve is crossed by that curve no more often
than a path homotopic to it relative to its ends.

## Main results

* `Canon.SimpleClosedCurve.isMinimalWith_or_exists_return`: minimal position or a return.
* `Canon.SimpleClosedCurve.exists_segment_of_return`: a return spans less than a period.
* `Canon.SimpleClosedCurve.IsMinimalWith.ncard_inter_arc_le`: the comparison of arcs.
-/

noncomputable section

open Set Function Filter Surface Topology
open scoped Manifold ContDiff Topology unitInterval

namespace Canon

namespace SimpleClosedCurve

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- No loop freely homotopic to `b` has in one period fewer parameters on `a` than there are
common points of `a` and `b`. -/
def IsMinimalWith (a b : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∀ ψ : ℝ → F, LoopHomotopic b.toFun ψ →
    ((a.range ∩ b.range).ncard : ℕ∞) ≤ (Ico (0 : ℝ) 1 ∩ ψ ⁻¹' a.range).encard

omit [T2Space F] in
/-- The points of a curve on an open arc shorter than a period, counted by their parameters. -/
theorem ncard_inter_image_Ioo (γ : SimpleClosedCurve (𝓡 2) F) (S : Set F) {x y : ℝ}
    (h : y ≤ x + 1) : (S ∩ γ.toFun '' Ioo x y).ncard = (Ioo x y ∩ γ.toFun ⁻¹' S).ncard := by
  rw [inter_comm S, ← image_inter_preimage,
    ((γ.injOn_Ico x).mono (inter_subset_left.trans fun t (ht : t ∈ Ioo x y) =>
      (⟨ht.1.le, ht.2.trans_le h⟩ : t ∈ Ico x (x + 1)))).ncard_image]

variable [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] {E : Type} [TopologicalSpace E]
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → F}

omit [ConnectedSpace F] in
/-- Transverse curves are in minimal position in both orders, or an arc of the second free of the
first inside lifts to a path with both ends on one lift of the first. -/
theorem isMinimalWith_or_exists_return (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) (hp : IsCoveringMap p)
    (hs : Surjective p) :
    (a.IsMinimalWith b ∧ b.IsMinimalWith a) ∨
      ∃ (β A : C(ℝ, E)) (φ₀ φ₁ u v : ℝ), (∀ t, p (β t) = b t) ∧ (∀ t, p (A t) = a t) ∧
        φ₀ < φ₁ ∧ φ₁ < φ₀ + 1 ∧ (∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range) ∧ A u = β φ₀ ∧ A v = β φ₁ := by
  obtain ⟨e, he⟩ := hs (b 0)
  obtain ⟨β, g, -, hβ, hg⟩ :=
    exists_periodic_lift hp b.contMDiff_toFun.continuous b.periodic he
  by_cases hret : ∃ t₀ t₁, t₀ < t₁ ∧ t₁ < t₀ + 1 ∧ b t₀ ∈ a.range ∧ b t₁ ∈ a.range ∧
      (∀ t ∈ Ioo t₀ t₁, b t ∉ a.range) ∧ β t₁ ∈ connectedComponentIn (p ⁻¹' a.range) (β t₀)
  · obtain ⟨φ₀, φ₁, hφ, hφ', ⟨u, hu⟩, -, hfree, hC⟩ := hret
    obtain ⟨A, ⟨hAu, hA⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      ⟨a.toFun, a.contMDiff_toFun.continuous⟩ u (β φ₀) (by rw [hβ]; exact hu.symm)
    have hAa : ∀ t, p (A t) = a t := congrFun hA
    rw [← hAu, a.component_eq_range hp A.continuous hAa] at hC
    obtain ⟨v, hv⟩ := hC
    exact .inr ⟨β, A, φ₀, φ₁, u, v, hβ, hAa, hφ, hφ', hfree, hAu, hv⟩
  left
  have key : ∀ ψ : ℝ → F, LoopHomotopic b.toFun ψ → _ := fun ψ hψ =>
    (ncard_le_encard_preimage_or_exists_return o ht hp hβ hg hψ).resolve_right hret
  refine ⟨fun ψ hψ => (key ψ hψ).2, fun ψ hψ => ?_⟩
  obtain ⟨honce, -⟩ := key b.toFun (.refl b.contMDiff_toFun.continuous b.periodic)
  obtain ⟨e', he'⟩ := hs (a 0)
  obtain ⟨α, g', -, hα, hg'⟩ :=
    exists_periodic_lift hp a.contMDiff_toFun.continuous a.periodic he'
  refine ((ncard_le_encard_preimage_or_exists_return o ht.symm hp hα hg' hψ).resolve_right
    ?_).2.trans' (by rw [inter_comm])
  rintro ⟨t₀, t₁, h₀₁, h₁₀, ⟨s₀, hs₀⟩, -, -, hC⟩
  -- a lift of the second curve through both ends
  obtain ⟨k, hk⟩ := exists_deckTransformation_apply_eq hp
    (show p (α t₀) = p (β s₀) by rw [hα, hβ]; exact hs₀.symm)
  let B : C(ℝ, E) := ⟨fun t => k • β t, k.1.continuous.comp β.continuous⟩
  have hB : ∀ t, p (B t) = b t := fun t => (k.2 _).trans (hβ t)
  rw [← hk, show k • β s₀ = B s₀ from rfl, b.component_eq_range hp B.continuous hB] at hC
  obtain ⟨s₁, hs₁⟩ := hC
  -- back on the lift, the arc of the first curve stays in one component
  have hmem : β s₁ ∈ connectedComponentIn (p ⁻¹' a.range) (β s₀) := by
    have hsub : (fun t => k⁻¹ • α t) '' Icc t₀ t₁ ⊆ p ⁻¹' a.range := by
      rintro _ ⟨t, -, rfl⟩
      exact ⟨t, (((k⁻¹).2 _).trans (hα t)).symm⟩
    refine (isPreconnected_Icc.image _ ((k⁻¹).1.continuous.comp α.continuous).continuousOn
      ).subset_connectedComponentIn ⟨t₀, left_mem_Icc.2 h₀₁.le, ?_⟩ hsub
      ⟨t₁, right_mem_Icc.2 h₀₁.le, ?_⟩
    · show k⁻¹ • α t₀ = β s₀
      rw [← hk, inv_smul_smul]
    · show k⁻¹ • α t₁ = β s₁
      rw [← hs₁, show B s₁ = k • β s₁ from rfl, inv_smul_smul]
  obtain rfl := honce s₀ s₁ ⟨t₀, hs₀.symm⟩ hmem
  have hpe : a t₀ = a t₁ := by rw [← hα, ← hα, ← hk, ← hs₁]; rfl
  linarith [a.injOn_Ico t₀ ⟨le_rfl, by linarith⟩ ⟨h₀₁.le, h₁₀⟩ hpe]

/-- When the first curve is not null-homotopic, the ends of a return are less than a period apart
along it: read in the direction in which the second end lies behind the first, they are `A x₀`
and `A (x₁ - 1)` with `x₁` between `x₀` and `x₀ + 1`. -/
theorem exists_segment_of_return (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) (hp : IsCoveringMap p)
    (hs : Surjective p) (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) {β A : C(ℝ, E)}
    (hβ : ∀ t, p (β t) = b t) (hAa : ∀ t, p (A t) = a t) {φ₀ φ₁ u v : ℝ} (hφ : φ₀ < φ₁)
    (hφ' : φ₁ < φ₀ + 1) (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range) (hu : A u = β φ₀)
    (hv : A v = β φ₁) :
    ∃ (a' : SimpleClosedCurve (𝓡 2) F) (A' : C(ℝ, E)) (x₀ x₁ ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      a'.range = a.range ∧ a'.toFun = (fun t => a (ε * t)) ∧ (∀ t, p (A' t) = a' t) ∧ x₀ < x₁ ∧
      x₁ < x₀ + 1 ∧ β φ₀ = A' x₀ ∧ β φ₁ = A' (x₁ - 1) := by
  -- two choices of the kept arc bound the number of periods
  have hint : ∀ n : ℤ, v - u ≠ n := by
    intro n hn
    have h : b φ₀ = b φ₁ := by
      rw [← hβ, ← hβ, ← hu, ← hv, hAa, hAa, show v = u + n * 1 by linarith,
        show a.toFun (u + n * 1) = a u from a.periodic.int_mul n u]
    linarith [b.injOn_Ico φ₀ ⟨le_rfl, by linarith⟩ ⟨hφ.le, hφ'⟩ h]
  have key : ∀ {a' : SimpleClosedCurve (𝓡 2) F} {A' : C(ℝ, E)} {u' v' : ℝ}, a'.range = a.range →
      (∀ t, p (A' t) = a' t) → (∀ z, ¬ LoopHomotopic a'.toFun fun _ => z) → A' u' = β φ₀ →
      A' v' = β φ₁ → (∀ n : ℤ, v' - u' ≠ n) → ⌊v' - u'⌋.natAbs ≤ 1 := by
    intro a' A' u' v' hr hA' ha' hu' hv' hne
    set r := Int.fract (v' - u') with hrdef
    have hr0 : 0 < r := (Int.fract_nonneg _).lt_of_ne fun h => hne ⌊v' - u'⌋ (by
      have := Int.fract_add_floor (v' - u')
      rw [← h, zero_add] at this
      exact this.symm)
    obtain ⟨γ, -, -, -, j, hj, -, hle⟩ := exists_surgery_loopHomotopic_pow o isOpen_univ
      (subset_univ _) (subset_univ _) (ht.of_range_eq hr rfl) hp hs hβ hA'
      (x₁ := u' + r) (m := -⌊v' - u'⌋) (by linarith) (by linarith [Int.fract_lt_one (v' - u')])
      hφ hφ' hu'.symm (by
        rw [← hv', hrdef, ← Int.self_sub_floor]
        push_cast
        ring_nf) (hr.symm ▸ hfree) isClosed_empty (notMem_empty _) (notMem_empty _)
    have := hle (.inr ha')
    rwa [hj, Int.natAbs_neg] at this
  have hneg := SimpleClosedCurve.isParameterChange_neg
  have h1 := key rfl hAa ha hu hv hint
  have h2 : ⌊(-v) - -u⌋.natAbs ≤ 1 := key (a' := a.reparam _ hneg)
    (A' := ⟨fun t => A (-t), by fun_prop⟩) (a.range_reparam _) (fun t => hAa (-t))
    (fun z hz => ha z (by
      simpa [SimpleClosedCurve.reparam] using hz.comp_mul (ε := -1) (.inr rfl)))
    (by simpa using hu) (by simpa using hv)
    fun n hn => hint (-n) (by push_cast; linarith)
  obtain ⟨hlo, hhi⟩ : -1 < v - u ∧ v - u < 1 := by
    have l1 := Int.floor_le (v - u)
    have l2 := Int.lt_floor_add_one (v - u)
    have l3 := Int.floor_le (-v - -u)
    have l4 := Int.lt_floor_add_one (-v - -u)
    have b1 : ((-1 : ℤ) : ℝ) ≤ ⌊v - u⌋ := Int.cast_le.2 (by omega)
    have b2 : ((-1 : ℤ) : ℝ) ≤ ⌊-v - -u⌋ := Int.cast_le.2 (by omega)
    have e1 := hint (-1)
    have e2 := hint 1
    push_cast at b1 b2 e1 e2
    exact ⟨lt_of_le_of_ne (by linarith) (Ne.symm e1), lt_of_le_of_ne (by linarith) e2⟩
  rcases lt_or_gt_of_ne (show v - u ≠ 0 by simpa using hint 0) with h | h
  · exact ⟨a, A, u, v + 1, 1, .inl rfl, rfl, funext fun t => by rw [one_mul], hAa, by linarith,
      by linarith, hu.symm, by rw [add_sub_cancel_right, hv]⟩
  · exact ⟨a.reparam _ hneg, ⟨fun t => A (-t), by fun_prop⟩, -u, -v + 1, -1, .inr rfl,
      a.range_reparam _, funext fun t => congrArg a.toFun (neg_one_mul t).symm, fun t => hAa (-t),
      by linarith, by linarith, by simp [hu], by simp [hv]⟩

omit [ConnectedSpace F] [LocallyPathConnectedSpace E] in
/-- A curve in minimal position with `b` crosses an arc of `b` no more often than it crosses an
arc of a curve `a` with the same lifted ends. -/
theorem IsMinimalWith.ncard_inter_arc_le (o : ManifoldOrientation (𝓡 2) F)
    {a b c : SimpleClosedCurve (𝓡 2) F} (hmin : c.IsMinimalWith b) (hcb : c.IsTransverse b)
    (hca : c.IsTransverse a) (hp : IsCoveringMap p) {β A : C(ℝ, E)} (hβ : ∀ t, p (β t) = b t)
    (hAa : ∀ t, p (A t) = a t) {φ₀ φ₁ y₀ y₁ : ℝ} (hφ : φ₀ < φ₁) (hφ' : φ₁ < φ₀ + 1)
    (hy : y₁ < y₀) (hy' : y₀ ≤ y₁ + 1) (h₀ : β φ₀ = A y₀) (h₁ : β φ₁ = A y₁)
    (hoff₀ : b φ₀ ∉ c.range) (hoff₁ : b φ₁ ∉ c.range) :
    (c.range ∩ b.toFun '' Ioo φ₀ φ₁).ncard ≤ (c.range ∩ a.toFun '' Ioo y₁ y₀).ncard := by
  set l := φ₁ - φ₀ with hldef
  have hl : 0 < l := sub_pos.2 hφ
  let P : Path (β φ₀) (β φ₁) := ⟨⟨fun s => β (φ₀ + (s : ℝ) * l), by fun_prop⟩, by simp,
    by simp [hldef]⟩
  let Q : Path (β φ₀) (β φ₁) := ⟨⟨fun s => A (y₀ + (s : ℝ) * (y₁ - y₀)), by fun_prop⟩,
    by simp [h₀], by simp [h₁]⟩
  obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic P Q
  let K : ℝ × ℝ → F := fun q => if q.2 ≤ l
    then p (G (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one (q.2 / l)))
    else b (φ₀ + q.2)
  have hK : Continuous K := by
    refine Continuous.if_le (hp.continuous.comp (G.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp (by fun_prop)))))
      (b.contMDiff_toFun.continuous.comp (by fun_prop)) continuous_snd continuous_const
      fun q hq => ?_
    show p (G (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one (q.2 / l))) = _
    rw [hq, div_self hl.ne', projIcc_right]
    erw [Path.Homotopy.target]
    rw [hβ, show φ₀ + l = φ₁ by rw [hldef]; ring]
  have hend : ∀ u, K (u, 0) = K (u, 1) := fun u => by
    simp only [K, if_pos hl.le, if_neg (not_le.2 (show l < 1 by rw [hldef]; linarith)), zero_div,
      projIcc_left]
    erw [Path.Homotopy.source]
    rw [hβ]
    exact (b.periodic φ₀).symm
  set ψ : ℝ → F := fun t => K (1, Int.fract t) with hψdef
  have hψ : LoopHomotopic b.toFun ψ := by
    have hshift : LoopHomotopic b.toFun fun t => b (φ₀ + t) :=
      ⟨fun q => b (q.1 * φ₀ + q.2), b.contMDiff_toFun.continuous.comp (by fun_prop),
        fun t => by simp, fun t => by simp, fun u t => by
          show b.toFun _ = b.toFun _
          rw [← add_assoc]
          exact b.periodic _⟩
    refine hshift.trans ⟨fun q => K (q.1, Int.fract q.2), ?_, fun t => ?_, fun t => rfl,
      fun u t => by simp⟩
    · exact ContinuousOn.comp_fract (f := fun (q : ℝ × ℝ) s => K (q.1, s))
        (hK.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousOn
        continuous_snd fun q => hend q.1
    · have hb : b (φ₀ + Int.fract t) = b (φ₀ + t) := by
        rw [← Int.self_sub_floor, show φ₀ + (t - ⌊t⌋) = φ₀ + t - ⌊t⌋ * 1 by ring]
        exact b.periodic.sub_int_mul_eq _
      show K (0, Int.fract t) = _
      simp only [K, projIcc_left]
      split_ifs with h
      · erw [G.apply_zero]
        show p (β (φ₀ + (projIcc (0 : ℝ) 1 zero_le_one (Int.fract t / l) : ℝ) * l)) = _
        rw [projIcc_of_mem _ ⟨div_nonneg (Int.fract_nonneg t) hl.le, (div_le_one hl).2 h⟩, hβ,
          div_mul_cancel₀ _ hl.ne', hb]
      · exact hb
  -- the parameters on the third curve, arc by arc
  have hbfin : ∀ x y, (Icc x y ∩ b.toFun ⁻¹' c.range).Finite := finite_crossings o hcb
  have hafin : (Ioo y₁ y₀ ∩ a.toFun ⁻¹' c.range).Finite := (finite_crossings o hca y₁ y₀).subset
    (inter_subset_inter_left _ Ioo_subset_Icc_self)
  have hsub : Ico (0 : ℝ) 1 ∩ ψ ⁻¹' c.range ⊆
      (fun y => (y - y₀) / (y₁ - y₀) * l) '' (Ioo y₁ y₀ ∩ a.toFun ⁻¹' c.range) ∪
        (fun t => t - φ₀) '' (Ioo φ₁ (φ₀ + 1) ∩ b.toFun ⁻¹' c.range) := by
    rintro s ⟨hs, hsψ⟩
    simp only [mem_preimage, hψdef, Int.fract_eq_self.2 ⟨hs.1, hs.2⟩, K] at hsψ
    split_ifs at hsψ with h
    · rw [projIcc_right] at hsψ
      erw [G.apply_one] at hsψ
      change p (A (y₀ + (projIcc (0 : ℝ) 1 zero_le_one (s / l) : ℝ) * (y₁ - y₀))) ∈ _ at hsψ
      rw [projIcc_of_mem _ ⟨div_nonneg hs.1 hl.le, (div_le_one hl).2 h⟩] at hsψ
      change p (A (y₀ + s / l * (y₁ - y₀))) ∈ c.range at hsψ
      rw [hAa] at hsψ
      refine .inl ⟨y₀ + s / l * (y₁ - y₀), ⟨⟨?_, ?_⟩, hsψ⟩, ?_⟩
      · rcases h.eq_or_lt with rfl | h'
        · rw [div_self hl.ne', one_mul, add_sub_cancel, ← hAa, ← h₁, hβ] at hsψ
          exact absurd hsψ hoff₁
        · nlinarith [(div_lt_one hl).2 h']
      · rcases hs.1.eq_or_lt with rfl | h'
        · rw [zero_div, zero_mul, add_zero, ← hAa, ← h₀, hβ] at hsψ
          exact absurd hsψ hoff₀
        · nlinarith [div_pos h' hl]
      · field_simp [hl.ne', (sub_ne_zero.2 hy.ne : y₁ - y₀ ≠ 0)]
        ring
    · exact .inr ⟨φ₀ + s, ⟨⟨by linarith [not_le.1 h], by linarith [hs.2]⟩, hsψ⟩,
        add_sub_cancel_left _ _⟩
  have hsplit : (c.range ∩ b.range).ncard = (Ioo φ₀ φ₁ ∩ b.toFun ⁻¹' c.range).ncard +
      (Ioo φ₁ (φ₀ + 1) ∩ b.toFun ⁻¹' c.range).ncard := by
    rw [b.ncard_inter_range c.range φ₀, ← ncard_union_eq
      (disjoint_left.2 fun t h h' => by linarith [h.1.2, h'.1.1])
      ((hbfin φ₀ φ₁).subset (inter_subset_inter_left _ Ioo_subset_Icc_self))
      ((hbfin φ₁ (φ₀ + 1)).subset (inter_subset_inter_left _ Ioo_subset_Icc_self))]
    congr 1
    ext t
    constructor
    · rintro ⟨ht, htc⟩
      rcases ht.1.eq_or_lt with rfl | h
      · exact absurd htc hoff₀
      rcases lt_trichotomy t φ₁ with h' | rfl | h'
      exacts [.inl ⟨⟨h, h'⟩, htc⟩, absurd htc hoff₁, .inr ⟨⟨h', ht.2⟩, htc⟩]
    · rintro (⟨ht, htc⟩ | ⟨ht, htc⟩)
      · exact ⟨⟨ht.1.le, by linarith [ht.2]⟩, htc⟩
      · exact ⟨⟨by linarith [ht.1], ht.2⟩, htc⟩
  have hfin₂ : (Ioo φ₁ (φ₀ + 1) ∩ b.toFun ⁻¹' c.range).Finite :=
    (hbfin φ₁ (φ₀ + 1)).subset (inter_subset_inter_left _ Ioo_subset_Icc_self)
  have hle := (hmin ψ hψ).trans (encard_le_encard hsub)
  rw [← ((hafin.image _).union (hfin₂.image _)).cast_ncard_eq, Nat.cast_le, hsplit] at hle
  have h3 := hle.trans ((ncard_union_le _ _).trans
    (add_le_add (ncard_image_le hafin) (ncard_image_le hfin₂)))
  rw [b.ncard_inter_image_Ioo _ hφ'.le, a.ncard_inter_image_Ioo _ hy']
  omega

end SimpleClosedCurve

end Canon
