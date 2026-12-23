/-
Births of a family made to happen at different times.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.GenericPath.Chart
import Canon.Lemmas.Manifold.FiberwiseCritical
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Births at different times

A family whose degenerate critical points outside an open set are births has finitely many of
them.  Moving the time by a small amount, constant near each of them, gives a family with at most
one birth at every time.

## Main results

* `BordismPresentation.finite_setOf_degenerate`: there are finitely many births.
* `BordismPresentation.exists_family_separated_births`: they are made to happen at different
  times.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace BordismPresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {F : ℝ → M → ℝ} {U : Set M}

omit [T2Space M] in
/-- A family whose degenerate critical points outside an open set are births has finitely many of
them over the unit interval. -/
theorem finite_setOf_degenerate
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) (hU : IsOpen U)
    (hint : ∀ x ∉ U, I.IsInteriorPoint x)
    (hdeg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ U, Manifold.IsCriticalPoint I (F t) x →
      ¬Manifold.IsNondegenerateCriticalPointB I (F t) x →
        t ∈ Ioo (0 : ℝ) 1 ∧ IsBirthPointOn I F t x) :
    {q : ℝ × M | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∉ U ∧ Manifold.IsCriticalPoint I (F q.1) q.2 ∧
      ¬Manifold.IsNondegenerateCriticalPointB I (F q.1) q.2}.Finite := by
  have h := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hU.isClosed_compl.isCompact
  have e : {q : ℝ × M | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∉ U ∧ Manifold.IsCriticalPoint I (F q.1) q.2 ∧
      ¬Manifold.IsNondegenerateCriticalPointB I (F q.1) q.2} = Icc (0 : ℝ) 1 ×ˢ Uᶜ ∩
      {q : ℝ × M | I.IsInteriorPoint q.2 ∧ (Manifold.IsCriticalPoint I (F q.1) q.2 →
        Manifold.IsNondegenerateCriticalPointB I (F q.1) q.2)}ᶜ := by
    ext q
    refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, fun h => h4 (h.2 h3)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
    obtain ⟨h4, h5⟩ := Classical.not_imp.1 fun h => h3 ⟨hint _ h2, h⟩
    exact ⟨h1, h2, h4, h5⟩
  have hc := h.inter_right (isOpen_setOf_interior_imp_nondegenerate hF).isClosed_compl
  rw [← e] at hc
  refine hc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2
    fun q ⟨hq1, hq2, hq3, hq4⟩ => ?_)
  obtain ⟨O, hO, hOo, hqO⟩ :=
    eventually_nhds_iff.1 ((hdeg q.1 hq1 q.2 hq2 hq3 hq4).2.eventually_eq hF)
  exact ⟨O, hOo, Subset.antisymm (fun r hr => hO r hr.1 hr.2.2.2.1 hr.2.2.2.2)
    (singleton_subset_iff.2 ⟨hqO, hq1, hq2, hq3, hq4⟩)⟩

/-- **Births at different times.**  Let all degenerate critical points of `F` outside the open set
`U` be births.  Then there is a family with the same two ends whose value at `(t, x)` is that of
`F` at a time `δ`-close to `t` and the point `x`, and which outside `U` has no degenerate critical
point except at finitely many times, at each of which it has one birth. -/
theorem exists_family_separated_births
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) (hU : IsOpen U)
    (hint : ∀ x ∉ U, I.IsInteriorPoint x)
    (hdeg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ U, Manifold.IsCriticalPoint I (F t) x →
      ¬Manifold.IsNondegenerateCriticalPointB I (F t) x →
        t ∈ Ioo (0 : ℝ) 1 ∧ IsBirthPointOn I F t x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => G q.1 q.2) ∧
      G 0 = F 0 ∧ G 1 = F 1 ∧ (∀ t x, ∃ t', |t' - t| < δ ∧ G t x = F t' x) ∧
      ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Ioo 0 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → ∀ x ∉ U, Manifold.IsCriticalPoint I (G t) x →
          Manifold.IsNondegenerateCriticalPointB I (G t) x) ∧
        ∀ t ∈ T, ∃ z ∉ U, IsBirthPointOn I G t z ∧ ∀ x ∉ U, x ≠ z →
          Manifold.IsCriticalPoint I (G t) x →
            Manifold.IsNondegenerateCriticalPointB I (G t) x := by
  classical
  have hfin := finite_setOf_degenerate hF hU hint hdeg
  set D := {q : ℝ × M | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∉ U ∧ Manifold.IsCriticalPoint I (F q.1) q.2 ∧
    ¬Manifold.IsNondegenerateCriticalPointB I (F q.1) q.2}
  have hD : ∀ q ∈ D, q.1 ∈ Ioo (0 : ℝ) 1 ∧ IsBirthPointOn I F q.1 q.2 := fun q hq =>
    hdeg q.1 hq.1 q.2 hq.2.1 hq.2.2.1 hq.2.2.2
  -- a function which is a different constant near each birth point
  set Z : Finset M := (hfin.image Prod.snd).toFinset
  have hZ : ∀ q ∈ D, q.2 ∈ Z := fun q hq => (Set.Finite.mem_toFinset _).2 (mem_image_of_mem _ hq)
  obtain ⟨V, hV, hVd⟩ := Z.finite_toSet.t2_separation
  choose b hb using fun z : M =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) (c := z)).mem_iff.1
      ((hV z).2.mem_nhds (hV z).1)
  set c : Z → ℝ := fun z => ((Fintype.equivFin Z z : ℕ) : ℝ)
  set ψ : M → ℝ := fun x => ∑ z : Z, c z * b z.1 x
  have hψs : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ :=
    ContMDiff.sum fun z _ => contMDiff_const.mul (b z.1).contMDiff
  have hψc : ∀ x, |ψ x| ≤ ∑ z : Z, |c z| := fun x =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => by
      rw [abs_mul, abs_of_nonneg (b z.1).nonneg]
      exact mul_le_of_le_one_right (abs_nonneg _) (b z.1).le_one)
  have hψ : ∀ z : Z, ψ =ᶠ[𝓝 (z : M)] fun _ => c z := fun z => by
    filter_upwards [(hV z.1).2.mem_nhds (hV z.1).1, (b z.1).eventuallyEq_one] with x hx hx1
    show ∑ w : Z, c w * b w.1 x = c z
    rw [Finset.sum_eq_single z (fun w _ hw => ?_) (by simp), hx1, Pi.one_apply, mul_one]
    rw [image_eq_zero_of_notMem_tsupport (fun h => disjoint_left.1
      (hVd w.2 z.2 fun e => hw (Subtype.ext e)) ((hb w.1).2 h) hx), mul_zero]
  have hψz : ∀ z : Z, ψ z = c z := fun z => (hψ z).self_of_nhds
  -- a cut-off in time which is one near all births
  obtain ⟨r, hr, hrD⟩ : ∃ r > (0 : ℝ), ∀ q ∈ D, 2 * r < q.1 ∧ q.1 + 2 * r < 1 := by
    have : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ D, 2 * r < q.1 ∧ q.1 + 2 * r < 1 :=
      hfin.eventually_all.2 fun q hq =>
        ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _) |>.eventually
          (eventually_lt_nhds (hD q hq).1.1)).and
        ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 q.1 (by simp)
          |>.eventually (eventually_lt_nhds (hD q hq).1.2))
    obtain ⟨r, hr, hr0⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, hr0, hr⟩
  set γ : ℝ → ℝ := fun t => Real.smoothTransition (t / r) * Real.smoothTransition ((1 - t) / r)
  have hγ : ContDiff ℝ ∞ γ := by
    have := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop
  have hγc : ∀ t, |γ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _))]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hγ1 : ∀ t ∈ Icc r (1 - r), γ t = 1 := fun t ht => by
    simp only [γ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hr).2 ht.1),
      Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith [ht.2])), one_mul]
  set K : ℝ × ℝ → M → ℝ := fun q x => F (q.2 + q.1 * γ q.2 * ψ x) x
  have hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      fun q : (ℝ × ℝ) × M => K q.1 q.2 := by
    refine hF.comp (ContMDiff.prodMk ?_ contMDiff_snd)
    have h1 := (contDiff_fst (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := ∞)).mul (hγ.comp contDiff_snd)
    exact ((contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ)).contMDiff.comp contMDiff_fst).add
      ((h1.contMDiff.comp contMDiff_fst).mul (hψs.comp contMDiff_snd))
  set O : Set (ℝ × M) := Ioo r (1 - r) ×ˢ ⋃ z : Z, interior (V z.1 ∩ {x | ψ x = c z})
  have hO : IsOpen O := isOpen_Ioo.prod (isOpen_iUnion fun _ => isOpen_interior)
  have hDO : D ⊆ O := fun q hq => ⟨⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩,
    mem_iUnion.2 ⟨⟨q.2, hZ q hq⟩, mem_interior_iff_mem_nhds.2 (Filter.inter_mem
      ((hV q.2).2.mem_nhds (hV q.2).1) (hψ ⟨q.2, hZ q hq⟩))⟩⟩
  -- small shifts keep the other points non-degenerate and separate the times
  have hout : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ Uᶜ) \ O,
      Manifold.IsCriticalPoint I (K (ε, q.1)) q.2 →
        Manifold.IsNondegenerateCriticalPointB I (K (ε, q.1)) q.2 := by
    refine ((isCompact_Icc.prod hU.isClosed_compl.isCompact).diff
      hO).eventually_forall_of_forall_eventually fun q hq => ?_
    have h0 : K (0, q.1) = F q.1 := funext fun x => by simp [K]
    have := (isOpen_setOf_interior_imp_nondegenerate hK).mem_nhds (x := ((0, q.1), q.2))
      ⟨hint _ hq.1.2, by
        show Manifold.IsCriticalPoint I (K (0, q.1)) q.2 → _
        rw [h0]
        exact fun hc => by_contra fun hn => hq.2 (hDO ⟨hq.1.1, hq.1.2, hc, hn⟩)⟩
    exact ((((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)).tendsto ((0 : ℝ), q)).eventually this).mono
        fun w hw => hw.2
  have hshift : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| * ∑ z : Z, |c z| < min r δ :=
    ((continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)).eventually
      (eventually_lt_nhds (lt_min hr hδ))
  have hdistinct : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ D, ∀ q' ∈ D, q ≠ q' → ∀ z z' : Z,
      (z : M) = q.2 → (z' : M) = q'.2 → q.1 - ε * c z ≠ q'.1 - ε * c z' := by
    refine hfin.eventually_all.2 fun q hq => hfin.eventually_all.2 fun q' hq' => ?_
    by_cases hqq : q = q'
    · exact Eventually.of_forall fun _ h => absurd hqq h
    by_cases ht : q.1 = q'.1
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) _ z z' hz hz' heq
      have : c z = c z' := by
        rw [ht] at heq
        exact mul_left_cancel₀ hε.ne' (by linarith)
      simp only [c, Nat.cast_inj, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] at this
      exact hqq (Prod.ext ht (by rw [← hz, ← hz', this]))
    · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      refine (eventually_all.2 fun z => eventually_all.2 fun z' => ?_).mono
        fun ε hε _ z z' _ _ => hε z z'
      have hcont : Continuous fun ε : ℝ => (q.1 - ε * c z) - (q'.1 - ε * c z') := by fun_prop
      exact (hcont.continuousAt.eventually_ne (x := 0) (y := 0)
        (by simpa [sub_eq_zero] using ht)).mono fun ε h e => h (sub_eq_zero.2 e)
  obtain ⟨ε, hε2, hε1, hε3⟩ :=
    (hdistinct.and ((hshift.and hout).filter_mono nhdsWithin_le_nhds)).exists
  have hεc : ∀ z : Z, |ε * c z| < r := fun z => by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun w => |c w|)
      (fun w _ => abs_nonneg _) (Finset.mem_univ z)) (abs_nonneg ε))
      (hε1.trans_le (min_le_left _ _))
  set G : ℝ → M → ℝ := fun t => K (ε, t)
  set T : Finset ℝ := (hfin.image fun q : ℝ × M => q.1 - ε * ψ q.2).toFinset
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => G q.1 q.2 :=
    hK.comp (((contDiff_const (c := ε)).prodMk contDiff_id).contMDiff.comp contMDiff_fst
      |>.prodMk contMDiff_snd)
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ U, Manifold.IsCriticalPoint I (G t) x →
      ¬Manifold.IsNondegenerateCriticalPointB I (G t) x →
        ∃ z : Z, x = z ∧ (t + ε * c z, x) ∈ D ∧ t ∈ T := by
    intro t ht x hxU hc hn
    have hxO : (t, x) ∈ O := by_contra fun h => hn (hε3 (t, x) ⟨⟨ht, hxU⟩, h⟩ hc)
    obtain ⟨htr, hxV⟩ := hxO
    obtain ⟨z, hxz⟩ := mem_iUnion.1 hxV
    have hex : G t =ᶠ[𝓝 x] F (t + ε * c z) := by
      filter_upwards [isOpen_interior.mem_nhds hxz] with y hy
      simp only [G, K, hγ1 t ⟨htr.1.le, htr.2.le⟩, show ψ y = c z from (interior_subset hy).2,
        mul_one]
    have hiff := Manifold.isNondegenerateCriticalPoint_congr_of_eventuallyEq (I := I) hex
    have hmem : (t + ε * c z, x) ∈ D := by
      have := abs_lt.1 (hεc z)
      exact ⟨⟨by linarith [htr.1], by linarith [htr.2]⟩, hxU,
        (Manifold.isCriticalPoint_congr_of_eventuallyEq hex).1 hc, fun h => hn (hiff.2 h)⟩
    have hxz' : x = z := by_contra fun hne => disjoint_left.1 (hVd (hZ _ hmem) z.2 hne) (hV x).1
      (interior_subset hxz).1
    refine ⟨z, hxz', hmem, (Set.Finite.mem_toFinset _).2 ⟨_, hmem, ?_⟩⟩
    show t + ε * c z - ε * ψ x = t
    rw [hxz', hψz, add_sub_cancel_right]
  refine ⟨G, hGs, funext fun x => by simp [G, K, γ], funext fun x => by simp [G, K, γ],
    fun t x => ⟨t + ε * γ t * ψ x, ?_, rfl⟩, T, fun t ht => ?_,
    fun t ht hT x hx hc => by_contra fun hn => hT (key t ht x hx hc hn).choose_spec.2.2,
    fun t ht => ?_⟩
  · rw [add_sub_cancel_left, mul_assoc, abs_mul, abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε))
      (hε1.trans_le (min_le_right _ _))
    exact (mul_le_mul (hγc t) (hψc x) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  · obtain ⟨q, hq, rfl⟩ := (Set.Finite.mem_toFinset _).1 (Finset.mem_coe.1 ht)
    have := abs_lt.1 (hεc ⟨q.2, hZ q hq⟩)
    simp only [show ψ q.2 = _ from hψz ⟨q.2, hZ q hq⟩]
    exact ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
  obtain ⟨q, hq, rfl⟩ := (Set.Finite.mem_toFinset _).1 ht
  set z : Z := ⟨q.2, hZ q hq⟩
  have hb' := abs_lt.1 (hεc z)
  have hI : q.1 - ε * c z ∈ Ioo r (1 - r) :=
    ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
  simp only [show ψ q.2 = c z from hψz z]
  refine ⟨q.2, hq.2.1, ?_, fun x hxU hx hc => by_contra fun hn => ?_⟩
  · have hb0 := IsBirthPointOn.comp_add (t := q.1 - ε * c z) (ε * c z)
      (show IsBirthPointOn I F (q.1 - ε * c z + ε * c z) q.2 by
        rw [sub_add_cancel]; exact (hD q hq).2)
    refine hb0.congr ?_
    filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds hI) (hψ z)] with w hw
    simp only [G, K, hγ1 w.1 ⟨hw.1.1.le, hw.1.2.le⟩, show ψ w.2 = c z from hw.2, mul_one]
  · have hI' : q.1 - ε * c z ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
    obtain ⟨z', hz', hmem, -⟩ := key _ hI' x hxU hc hn
    refine hε2 q hq _ hmem (fun h => hx (congrArg Prod.snd h).symm) z z' rfl hz'.symm ?_
    show q.1 - ε * c z = q.1 - ε * c z + ε * c z' - ε * c z'
    ring

end BordismPresentation
