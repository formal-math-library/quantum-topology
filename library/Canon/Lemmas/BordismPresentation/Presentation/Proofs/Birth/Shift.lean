/-
A birth given a critical value of its own.
-/
import Canon.Lemmas.Bordism.MorseSlicing
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Local
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# A birth with a value of its own

At the time of a birth other critical points may have the same value.  Raising the family by a
small multiple of a cut-off which is one near the birth keeps the birth, moves its value alone,
and is a path of Morse functions at every nearby time but that of the birth.

## Main results

* `BordismPresentation.IsBirthPointOn.exists_shift`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Canon.BirthModel

noncomputable section

namespace BordismPresentation

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Space H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {F : ℝ → M → ℝ} {t₀ : ℝ} {z : M} {U : Set M}

omit [T2Space M] in
/-- Besides the birth the member at its time has finitely many critical points. -/
theorem IsBirthPointOn.finite_setOf_isCriticalPoint
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2)
    (hb : IsBirthPointOn I F t₀ z)
    (hnd : ∀ x, x ≠ z → Manifold.IsCriticalPoint I (F t₀) x →
      Manifold.IsNondegenerateCriticalPointB I (F t₀) x) :
    {x | Manifold.IsCriticalPoint I (F t₀) x ∧ x ≠ z}.Finite := by
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hb.eventually_not_isCriticalPoint hF))
  have e : {x | Manifold.IsCriticalPoint I (F t₀) x ∧ x ≠ z} =
      {x | Manifold.IsCriticalPoint I (F t₀) x} ∩ Vᶜ := by
    ext x
    exact ⟨fun h => ⟨h.1, fun hx => hV x hx h.2 h.1⟩,
      fun h => ⟨h.1, fun hx => h.2 (hx ▸ hzV)⟩⟩
  have hcomp : IsCompact {x | Manifold.IsCriticalPoint I (F t₀) x ∧ x ≠ z} := by
    rw [e]
    exact ((Manifold.isClosed_setOf_isCriticalPoint
      ((contMDiff_member hF t₀).of_le (by simp))).inter hVo.isClosed_compl).isCompact
  refine hcomp.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_)
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (Manifold.eventually_not_isCriticalPoint
      (Eventually.of_forall fun y => contMDiff_member hF t₀ y) (hnd x hx.2 hx.1).1
      (hnd x hx.2 hx.1)))
  exact ⟨O, hOo, Subset.antisymm (fun y hy => by_contra fun hne => hO y hy.1 hne hy.2.1)
    (singleton_subset_iff.2 ⟨hxO, hx⟩)⟩

omit [T2Space M] [CompactSpace M] in
/-- On a compact set of interior points where the member at the time of a birth has no other
critical point, the nearby members have no other degenerate critical point. -/
theorem IsBirthPointOn.eventually_forall_degenerate_eq
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2)
    (hb : IsBirthPointOn I F t₀ z) {C : Set M} (hC : IsCompact C)
    (hint : ∀ x ∈ C, I.IsInteriorPoint x)
    (hone : ∀ x ∈ C, x ≠ z → ¬Manifold.IsCriticalPoint I (F t₀) x) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ C, Manifold.IsCriticalPoint I (F t) x →
      ¬Manifold.IsNondegenerateCriticalPointB I (F t) x → (t, x) = (t₀, z) :=
  hC.eventually_forall_of_forall_eventually fun x hx => by
    by_cases hxz : x = z
    · subst hxz
      exact hb.eventually_eq hF
    · exact mem_of_superset ((isOpen_setOf_interior_not_critical hF).mem_nhds (x := (t₀, x))
        ⟨hint x hx, hone x hx hxz⟩) fun q hq hc _ => absurd hc hq.2

/-- **A value of its own.**  Let `z` be the only degenerate critical point of the member at the
time `t₀` of a birth, outside the closure of an open set `U` without critical points.  A small
multiple of a cut-off vanishing on `U` raises the birth to a value which no other critical point
has, and adding smaller multiples keeps the members at the nearby other times Morse. -/
theorem IsBirthPointOn.exists_shift
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) (hU : IsOpen U)
    (hint : ∀ x ∉ U, I.IsInteriorPoint x)
    (hreg : ∀ t, ∀ x ∈ U, ¬Manifold.IsCriticalPoint I (F t) x) (hzU : z ∉ closure U)
    (hb : IsBirthPointOn I F t₀ z)
    (hnd : ∀ x, x ≠ z → Manifold.IsCriticalPoint I (F t₀) x →
      Manifold.IsNondegenerateCriticalPointB I (F t₀) x)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ β : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ β ∧ (∀ x ∈ U, β x = 0) ∧ (∀ x, |β x| < ξ) ∧
      IsBirthPointOn I (fun t x => F t x + β x) t₀ z ∧
      (∀ x, x ≠ z → Manifold.IsCriticalPoint I (fun y => F t₀ y + β y) x →
        Manifold.IsNondegenerateCriticalPointB I (fun y => F t₀ y + β y) x ∧
          F t₀ x + β x ≠ F t₀ z + β z) ∧
      ∀ᶠ t in 𝓝[≠] t₀, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x,
        Manifold.IsCriticalPoint I (fun y => F t y + σ * β y) x →
          Manifold.IsNondegenerateCriticalPointB I (fun y => F t y + σ * β y) x := by
  obtain ⟨hzc, -⟩ := hb.isDegenerate hF
  obtain ⟨V, hV, hVo, hzV⟩ := _root_.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hb.eventually_not_isCriticalPoint hF))
  obtain ⟨b, -, hbV⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (c := z)).mem_iff.1
    ((hVo.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hzV, hzU⟩)
  have hbU : ∀ x ∈ U, (b : M → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun x hx =>
    (hU.eventually_mem hx).mono fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => (hbV h).2 (subset_closure hy)
  set W₁ := interior {x | b x = 1}
  have hzW : z ∈ W₁ := mem_interior_iff_mem_nhds.2 b.eventuallyEq_one
  have hbW : ∀ x ∈ W₁, b x = 1 := fun x hx => (interior_subset hx : x ∈ {x | b x = 1})
  have hW₁ : closure W₁ ⊆ V := fun x hx => by
    have hc : IsClosed {x | b x = 1} := isClosed_eq b.continuous continuous_const
    have h1 : b x = 1 := hc.closure_subset_iff.2 interior_subset hx
    exact (hbV (subset_tsupport _ (by simp [h1]))).1
  set C := Uᶜ \ W₁
  have hC : IsCompact C := hU.isClosed_compl.isCompact.diff isOpen_interior
  -- the raised families
  set K : ℝ × ℝ → M → ℝ := fun a x => F a.1 x + a.2 * b x
  have hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : (ℝ × ℝ) × M => K q.1 q.2 :=
    (hF.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).add
      ((contDiff_snd.contMDiff.comp contMDiff_fst).mul (b.contMDiff.comp contMDiff_snd))
  have h1 : ∀ᶠ a in 𝓝 ((t₀, 0) : ℝ × ℝ), ∀ x ∈ C, Manifold.IsCriticalPoint I (K a) x →
      Manifold.IsNondegenerateCriticalPointB I (K a) x :=
    hC.eventually_forall_of_forall_eventually fun x hx => by
      have e : K (t₀, 0) = F t₀ := funext fun y => by simp [K]
      refine ((isOpen_setOf_interior_imp_nondegenerate hK).mem_nhds (x := ((t₀, 0), x))
        ⟨hint x hx.1, ?_⟩ |> fun h => mem_of_superset h fun q hq => hq.2)
      show Manifold.IsCriticalPoint I (K (t₀, 0)) x → _
      rw [e]
      exact hnd x fun h => hx.2 (h ▸ hzW)
  have h2 : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ x ∈ tsupport b \ W₁,
      ¬Manifold.IsCriticalPoint I (K (t₀, μ)) x :=
    ((isClosed_tsupport _).isCompact.diff isOpen_interior).eventually_forall_of_forall_eventually
      fun x hx => by
        have hxU : x ∉ U := fun h => (hbV hx.1).2 (subset_closure h)
        have := (isOpen_setOf_interior_not_critical hK).mem_nhds (x := ((t₀, 0), x))
          ⟨hint x hxU, by
            show ¬Manifold.IsCriticalPoint I (K (t₀, 0)) x
            rw [show K (t₀, 0) = F t₀ from funext fun y => by simp [K]]
            exact hV x (hbV hx.1).1 fun h : x = z => hx.2 (h.symm ▸ hzW)⟩
        exact (((continuous_const.prodMk continuous_fst).prodMk continuous_snd).tendsto'
          ((0 : ℝ), x) ((t₀, 0), x) rfl |>.eventually this).mono fun q hq => hq.2
  have h3 := hb.eventually_forall_degenerate_eq hF isClosed_closure.isCompact
    (fun x hx => hint x fun h => by
      have h1 : b x = 1 := (isClosed_eq b.continuous continuous_const).closure_subset_iff.2
        interior_subset hx
      exact (hbV (subset_tsupport _ (by simp [h1]))).2 (subset_closure h))
    (fun x hx => hV x (hW₁ hx))
  have hfin := hb.finite_setOf_isCriticalPoint hF hnd
  -- the choice of the multiple
  obtain ⟨e, he, he1⟩ := Metric.eventually_nhds_iff.1 h1
  have hμ : ∀ᶠ μ in 𝓝[>] (0 : ℝ), (μ < ξ ∧ μ < e ∧
      ∀ x ∈ tsupport b \ W₁, ¬Manifold.IsCriticalPoint I (K (t₀, μ)) x) ∧
      ∀ v ∈ F t₀ '' {x | Manifold.IsCriticalPoint I (F t₀) x ∧ x ≠ z}, v ≠ F t₀ z + μ := by
    refine ((((eventually_lt_nhds hξ).and ((eventually_lt_nhds he).and h2))).filter_mono
      nhdsWithin_le_nhds).and ((hfin.image _).eventually_all.2 fun v _ => ?_)
    by_cases hv : v = F t₀ z
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ) h
      linarith [hv ▸ h]
    · exact (((continuous_const.add continuous_id).tendsto' (0 : ℝ) (F t₀ z)
        (add_zero _)).eventually_ne (Ne.symm hv)).filter_mono nhdsWithin_le_nhds |>.mono
          fun μ h => Ne.symm h
  obtain ⟨μ, ⟨⟨hμξ, hμe, hμ2⟩, hμv⟩, hμ0⟩ := (hμ.and self_mem_nhdsWithin).exists
  replace hμ0 : 0 < μ := hμ0
  have hone : ∀ x ∈ W₁, ∀ a : ℝ × ℝ, K a =ᶠ[𝓝 x] fun y => F a.1 y + a.2 := fun x hx a =>
    (isOpen_interior.eventually_mem hx).mono fun y hy => by
      simp [K, hbW y hy]
  have hUK : ∀ x ∈ U, ∀ a : ℝ × ℝ, ¬Manifold.IsCriticalPoint I (K a) x := fun x hx a hc =>
    hreg a.1 x hx ((Manifold.isCriticalPoint_congr_of_eventuallyEq
      ((hbU x hx).mono fun y hy => by simp [K, hy])).1 hc)
  refine ⟨fun x => μ * b x, contMDiff_const.mul b.contMDiff,
    fun x hx => by simp [(hbU x hx).self_of_nhds], fun x => ?_, ?_, fun x hxz hc => ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hμ0, abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_right hμ0.le b.le_one).trans_lt hμξ
  · refine (hb.add_const μ).congr ?_
    filter_upwards [continuousAt_snd.eventually (isOpen_interior.mem_nhds hzW)] with q hq
    simp [hbW q.2 hq]
  · have hxU : x ∉ U := fun h => hUK x h (t₀, μ) hc
    have hxW : x ∉ W₁ := fun h => hV x (hW₁ (subset_closure h)) hxz
      ((Manifold.isCriticalPoint_add_const_iff (I := I) (f := F t₀) μ).1
        ((Manifold.isCriticalPoint_congr_of_eventuallyEq (hone x h (t₀, μ))).1 hc))
    have hxb : x ∉ tsupport b := fun h => hμ2 x ⟨h, hxW⟩ hc
    refine ⟨he1 (y := (t₀, μ)) ?_ x ⟨hxU, hxW⟩ hc, ?_⟩
    · rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using he, by simpa [Real.dist_eq, abs_of_pos hμ0] using hμe⟩
    · have hc' : Manifold.IsCriticalPoint I (F t₀) x :=
        (Manifold.isCriticalPoint_congr_of_eventuallyEq
          (((isClosed_tsupport _).isOpen_compl.eventually_mem hxb).mono fun y hy => by
            simp [image_eq_zero_of_notMem_tsupport hy])).1 hc
      have := hμv _ ⟨x, ⟨hc', hxz⟩, rfl⟩
      simpa [image_eq_zero_of_notMem_tsupport hxb, hbW z hzW] using this
  · filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ he)] with t ht htne hte σ hσ x hc
    replace hc : Manifold.IsCriticalPoint I (K (t, σ * μ)) x := by
      simpa only [K, ← mul_assoc] using hc
    suffices Manifold.IsNondegenerateCriticalPointB I (K (t, σ * μ)) x by
      simpa only [K, ← mul_assoc] using this
    by_cases hxW : x ∈ W₁
    · have hcg := hone x hxW (t, σ * μ)
      refine (Manifold.isNondegenerateCriticalPoint_congr_of_eventuallyEq hcg).2
        ((Manifold.isNondegenerateCriticalPoint_add_const_iff (I := I) (f := F t) _).2 ?_)
      by_contra hn
      exact htne (congrArg Prod.fst (ht x (subset_closure hxW)
        ((Manifold.isCriticalPoint_add_const_iff (I := I) (f := F t) _).1
          ((Manifold.isCriticalPoint_congr_of_eventuallyEq hcg).1 hc)) hn))
    · refine he1 (y := (t, σ * μ)) ?_ x ⟨fun h => hUK x h (t, σ * μ) hc, hxW⟩ hc
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨hte, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hσ.1, abs_of_pos hμ0]
      exact (mul_le_of_le_one_left hμ0.le hσ.2).trans_lt hμe

end BordismPresentation
