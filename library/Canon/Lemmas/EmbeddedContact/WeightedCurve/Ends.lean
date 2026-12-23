/-
Curves with multiplicities that tend to orbit sets have finitely many ends.
-/
import Canon.Lemmas.EmbeddedContact.Index.Push
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartExistence
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartOrbit
import Canon.Lemmas.EmbeddedContact.SheetedEnd.CurveEnds
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LimitPoints
import Canon.Lemmas.Analysis.SlowSequences

/-!
# Ends of curves with multiplicities

A curve with multiplicities that is the limit of curves, which tend to an orbit set in a longer and
longer part above it, has finitely many ends, and they add up to this orbit set.

## Main result

* `EmbeddedContact.IsWeightedCurve.hasCurveEnds`
-/

open Filter Topology Function Metric Set Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

open Ends

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {o : Manifold.Orientation (𝓡 3) M} {m : ℝ × M → ℕ} {σ : ℤˣ} {Z : ℕ → Set (ℝ × M)}
  {c : ℕ → (ℂ → ℝ × M) → ℤ} {a B : ℕ → ℝ} {q : Set M →₀ ℕ}

/-- Finitely many disjoint compact sets have disjoint neighbourhoods. -/
theorem exists_disjoint_nhds {Y : Type*} [TopologicalSpace Y] [T2Space Y] (S : Finset (Set Y))
    (hS : ∀ C ∈ S, IsCompact C) (hd : ∀ C ∈ S, ∀ C' ∈ S, C ≠ C' → Disjoint C C') :
    ∃ U : Set Y → Set Y, (∀ C ∈ S, IsOpen (U C) ∧ C ⊆ U C) ∧
      ∀ C ∈ S, ∀ C' ∈ S, C ≠ C' → Disjoint (U C) (U C') := by
  classical
  have h1 (C : Set Y) : ∃ V V' : Set Y, C ∈ S → IsOpen V ∧ IsOpen V' ∧ C ⊆ V ∧
      (∀ C' ∈ S, C' ≠ C → C' ⊆ V') ∧ Disjoint V V' := by
    by_cases hC : C ∈ S
    · obtain ⟨V, V', h2, h3, h4, h5, h6⟩ := (SeparatedNhds.of_isCompact_isCompact (hS C hC)
        ((S.erase C).isCompact_biUnion (f := id) fun C' h => hS C' (Finset.mem_of_mem_erase h))
        (disjoint_iUnion₂_right.2 fun C' h => hd C hC C' (Finset.mem_of_mem_erase h)
          (Finset.ne_of_mem_erase h).symm))
      exact ⟨V, V', fun _ => ⟨h2, h3, h4, fun C' h h' => (subset_biUnion_of_mem
        (u := id) (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h', h⟩))).trans h5, h6⟩⟩
    · exact ⟨∅, ∅, fun h => absurd h hC⟩
  choose V V' hV using h1
  refine ⟨fun C => V C ∩ ⋂ C' ∈ S.erase C, V' C', fun C hC => ⟨(hV C hC).1.inter
    (isOpen_biInter_finset fun C' h => (hV C' (Finset.mem_of_mem_erase h)).2.1),
    subset_inter (hV C hC).2.2.1 (subset_iInter₂ fun C' h =>
      (hV C' (Finset.mem_of_mem_erase h)).2.2.2.1 C hC (Finset.ne_of_mem_erase h).symm)⟩,
    fun C hC C' hC' h => ?_⟩
  refine (hV C hC).2.2.2.2.mono inter_subset_left (inter_subset_right.trans ?_)
  exact biInter_subset_of_mem (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, hC⟩))

/-- **Far out the curve is near the orbits.** -/
theorem IsWeightedCurve.eventually_mem (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) (hm : IsWeightedCurve X univ m)
    (hZ : TendstoCurve α X univ Z c a m) (hq : IsOrbitSet α q) (hB : Tendsto B atTop atTop)
    (h : ∀ b : ℕ → ℝ, Tendsto b atTop atTop → (∀ n, b n ≤ B n) →
      TendstoCurve α X univ Z c (fun n => a n + (σ : ℤ) * b n) (cylinderWeight q))
    {U : Set M} (hU : IsOpen U) (hqU : ∀ C ∈ q.support, C ⊆ U) :
    ∀ᶠ s : ℝ in atTop, ∀ x, m ((σ : ℤ) * s, x) ≠ 0 → x ∈ U := by
  have h1 : IsClosed (⋃ C ∈ q.support, C) := isClosed_biUnion_finset fun C hC =>
    (isCompact_of_mem_reebOrbits hα (hq C hC)).isClosed
  obtain ⟨V, hV, hqV, hVU⟩ := normal_exists_closure_subset h1 hU (iUnion₂_subset hqU)
  have h2 : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Vᶜ) := isCompact_Icc.prod hV.isClosed_compl.isCompact
  have h3 : ∀ᶠ s : ℝ in atTop, ∀ᶠ n in atTop, ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Vᶜ,
      raise (a n + (σ : ℤ) * s) p ∉ Z n := by
    refine eventually_eventually_of_slow hB fun b hb hbB => ?_
    refine (h b hb hbB).eventually_notMem _ h2 (subset_univ _) fun p hp => ?_
    refine Finset.sum_eq_zero fun C hC => ?_
    have h4 : C ∈ q.support ∧ p.2 ∈ C := by simpa using hC
    exact absurd (hqV (mem_biUnion h4.1 h4.2)) hp.2
  filter_upwards [h3] with s h3 x hx
  by_contra hxU
  have h4 : {p : ℝ × M | |p.1 - (σ : ℤ) * s| < 1 ∧ p.2 ∉ closure V} ∈ 𝓝 ((σ : ℤ) * s, x) := by
    refine IsOpen.mem_nhds ?_ ⟨by simp, fun h => hxU (hVU h)⟩
    exact (isOpen_lt (by fun_prop : Continuous fun p : ℝ × M => |p.1 - (σ : ℤ) * s|)
      continuous_const).inter (isClosed_closure.isOpen_compl.preimage continuous_snd)
  obtain ⟨n, h5, p, h6, h7⟩ := (h3.and (hZ.eventually_exists_mem hX hc hm hx h4)).exists
  refine h5 (p.1 - (σ : ℤ) * s, p.2) ⟨abs_le.1 h6.1.le, fun h => h6.2 (subset_closure h)⟩ ?_
  convert h7 using 1
  simp only [raise]
  congr 1
  ring


/-- **Ends.** A curve that tends to an orbit set has finitely many ends. -/
theorem IsWeightedCurve.hasCurveEnds (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) {L : ℝ} (hn : IsNondegenerateBelow α L)
    (hm : IsWeightedCurve X univ m) (hZ : TendstoCurve α X univ Z c a m) (hq : IsOrbitSet α q)
    (hL : action α q < L) (hB : Tendsto B atTop atTop)
    (h : ∀ b : ℕ → ℝ, Tendsto b atTop atTop → (∀ n, b n ≤ B n) →
      TendstoCurve α X univ Z c (fun n => a n + (σ : ℤ) * b n) (cylinderWeight q)) :
    HasCurveEnds α X m σ q := by
  have hfar {U : Set M} (hU : IsOpen U) (hqU : ∀ C ∈ q.support, C ⊆ U) :=
    hm.eventually_mem hα hX hc hZ hq hB h hU hqU
  obtain ⟨U, hU, hd⟩ := exists_disjoint_nhds q.support
    (fun C hC => isCompact_of_mem_reebOrbits hα (hq C hC)) fun C hC C' hC' hne =>
      disjoint_left.2 fun x hx hx' => hne (eq_of_mem_reebOrbits hα (hq C hC) (hq C' hC') hx hx')
  choose K Φ hΦ hΦU hN using fun C : q.support =>
    exists_isFibredChart hX hα hn (hq C C.2) σ (hU C C.2).1 (hU C C.2).2
  have hN (C : q.support) : IsNondegenerateTube (q C) (K C) := by
    refine hN C _ (lt_of_le_of_lt (b := action α q) ?_ hL)
    have h1 := congrArg (action α) (Finsupp.single_add_erase (C : Set M) q)
    rw [action_add] at h1
    exact h1 ▸ le_add_of_nonneg_right action_nonneg
  have hne {C C' : q.support} {p p' : ℝ × ℝ × ℂ} (hp : ‖p.2.2‖ < 1) (hp' : ‖p'.2.2‖ < 1)
      (e : (Φ C p).2 = (Φ C' p').2) : C = C' := by
    by_contra hCC
    exact disjoint_left.1 (hd C C.2 C' C'.2 fun h => hCC (Subtype.ext h)) (hΦU C p hp)
      (e ▸ hΦU C' p' hp')
  choose T hT R hR using fun C => (hΦ C).exists_abs_sub_le
  have hσ (s : ℝ) : ((σ : ℤ) : ℝ) * ((σ : ℤ) * s) = s := by
    have h5 : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
    rw [← mul_assoc, h5, one_mul]
  have h0 (C : q.support) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s : ℝ in atTop, ∀ (t : ℝ) (z : ℂ), ‖z‖ < 1 →
      m (Φ C (s, t, z)) ≠ 0 → ‖z‖ < ε := by
    have hε' : 0 < min ε 1 := lt_min hε one_pos
    obtain ⟨S, hS⟩ := eventually_atTop.1 (hfar
      (isOpen_iUnion fun C => ((hΦ C).isOpen_and_subset hε' (min_le_right _ _)).1) fun C hC =>
        (((hΦ ⟨C, hC⟩).isOpen_and_subset hε' (min_le_right _ _)).2.trans
          (subset_iUnion_of_subset ⟨C, hC⟩ subset_rfl)))
    filter_upwards [eventually_ge_atTop ((S + R C) / T C)] with s hs t z hz h1
    have h2 := (abs_le.1 (hR C s t z hz)).1
    rw [div_le_iff₀ (hT C)] at hs
    obtain ⟨C', p', hp', e⟩ := mem_iUnion.1 (hS ((σ : ℤ) * (Φ C (s, t, z)).1) (by linarith)
      (Φ C (s, t, z)).2 (by rwa [hσ]))
    have h3 : ‖p'.2.2‖ < min ε 1 := hp'
    obtain rfl := hne (p' := (s, t, z)) (h3.trans_le (min_le_right _ _)) hz e
    have h4 : p'.2.2 = z :=
      (hΦ C').eq_of_snd_eq (p' := (s, t, z)) (h3.trans_le (min_le_right _ _)) hz e
    exact h4 ▸ h3.trans_le (min_le_left _ _)
  have hcount (C : q.support) : ∀ᶠ s in atTop, ∀ᶠ n in atTop,
      c n (fun v => raise (a n) (Φ C (s, 0, ((1 / 2 : ℝ) : ℂ) * v))) = q C := by
    obtain ⟨γ, T, hγ, -, -, h2⟩ := (hΦ C).exists_isReebOrbit
    have h3 : intersectionSign α (fun z : ℂ => Φ C (z.re, z.im, 0))
        (fun z : ℂ => Φ C (0, 0, (1 / 2 : ℝ) * z)) 0 0 = 1 := by
      let E : ℂ →L[ℝ] ℝ × ℝ × ℂ := Complex.reCLM.prod (Complex.imCLM.prod 0)
      refine (hΦ C).intersectionSign_eq_one hX one_half_pos.ne' (f := E) (ζ := 0) (w := 0)
        E.differentiableAt (by simp [E]) (by simp [E]) ?_ (by simp [E])
      rw [E.fderiv]
      exact ((hΦ C).apply_height _).symm
    have h4 := eventually_eventually_of_slow (P := fun n s => c n (fun v =>
      raise (a n + (σ : ℤ) * s) (Φ C (0, 0, ((1 / 2 : ℝ) : ℂ) * v))) = q C) hB fun b hb hbB => by
        have h1 := (hΦ C).eventually_eq hα hq (fun C' hC' h p hp hp' => by
          obtain ⟨p', hp'', e⟩ := ((hΦ ⟨C', hC'⟩).isOpen_and_subset one_pos le_rfl).2 hp'
          exact h (congrArg Subtype.val (hne hp'' hp e))) hc (h b hb hbB)
        simpa only [h3, one_mul] using h1
    filter_upwards [(tendsto_id.const_mul_atTop hγ.1).eventually h4] with s h5
    filter_upwards [h5] with n h5
    refine Eq.trans ?_ h5
    congr 1
    funext v
    have h8 := h2 s (0, 0, ((1 / 2 : ℝ) : ℂ) * v)
    simp only [Prod.mk_add_mk, zero_add, add_zero] at h8
    rw [h8]
    simp only [raise, id]
    congr 1
    ring
  choose l ψ k d hψ hinj hcov hsum using fun C =>
    hZ.exists_ends hc hX hm (hΦ C) (h0 C) (hN C) (hcount C)
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hfar
    (isOpen_iUnion fun C => ((hΦ C).isOpen_and_subset one_pos le_rfl).1) fun C hC =>
      (((hΦ ⟨C, hC⟩).isOpen_and_subset one_pos le_rfl).2.trans
        (subset_iUnion_of_subset ⟨C, hC⟩ subset_rfl)))
  choose S' hS' using fun C => eventually_atTop.1 (hcov C)
  obtain ⟨R', hR'⟩ := (Set.finite_range fun C => T C * S' C + R C).bddAbove
  let e := Fintype.equivFin ((C : q.support) × Fin (l C))
  refine ⟨_, fun j => ψ (e.symm j).1 (e.symm j).2, fun j => k (e.symm j).1 (e.symm j).2,
    fun j => d (e.symm j).1 (e.symm j).2, fun j => (e.symm j).1, max S R',
    fun j => ⟨(hψ _ _).1, (hψ _ _).2.1, (hψ _ _).2.2.1, fun z hz => ((hψ _ _).2.2.2 z hz).1⟩,
    ?_, fun p hp h1 => ?_, ?_⟩
  · have h1 : ∀ (x x' : (C : q.support) × Fin (l C)), ∀ z ∈ ball (0 : ℂ) 1 \ {0},
        ∀ z' ∈ ball (0 : ℂ) 1 \ {0}, ψ x.1 x.2 z = ψ x'.1 x'.2 z' → x = x' ∧ z = z' := by
      rintro ⟨C, j⟩ ⟨C', j'⟩ z hz z' hz' h1
      obtain ⟨p, hp, h2⟩ := ((hψ C j).2.2.2 z hz).2
      obtain ⟨p', hp', h3⟩ := ((hψ C' j').2.2.2 z' hz').2
      obtain rfl := hne hp hp' (by rw [h2, h3, h1])
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj C (x₁ := (j, z)) hz (x₂ := (j', z')) hz' h1)
      exact ⟨rfl, rfl⟩
    rintro ⟨i, z⟩ hz ⟨i', z'⟩ hz' h2
    obtain ⟨h3, rfl⟩ := h1 _ _ z hz z' hz' h2
    exact Prod.ext (e.symm.injective h3) rfl
  · obtain ⟨C, p', hp', h2⟩ := mem_iUnion.1 (hS ((σ : ℤ) * p.1) ((le_max_left _ _).trans hp.le) p.2
      (by rwa [hσ]))
    have h3 : ‖p'.2.2‖ < 1 := hp'
    obtain ⟨s, hs⟩ := (hΦ C).exists_translate p' p.1
    have h4 : Φ C (s, p'.2) = p := hs.trans (Prod.ext rfl h2)
    have h5 := hR C s p'.2.1 p'.2.2 h3
    have h6 := hR' (mem_range_self C)
    have h7 := (le_max_right _ _).trans_lt hp
    obtain ⟨j, z, hz, h8⟩ := hS' C s (by
      have h9 := (abs_le.1 h5).2
      rw [h4] at h9
      exact (lt_of_mul_lt_mul_left (by linarith) (hT C).le).le) p'.2.1 p'.2.2 h3 (by rwa [h4])
    exact ⟨e ⟨C, j⟩, z, hz, (congrArg (fun x : (C : q.support) × Fin (l C) => ψ x.1 x.2 z)
      (e.symm_apply_apply ⟨C, j⟩)).trans (h8.trans h4)⟩
  · rw [e.symm.sum_comp fun x => Finsupp.single (x.1 : Set M) (k x.1 x.2 * d x.1 x.2),
      Fintype.sum_sigma]
    simp only [← Finsupp.single_finsetSum, hsum]
    exact q.sum_single.symm.trans
      (Finset.sum_coe_sort q.support fun C => Finsupp.single C (q C)).symm

end EmbeddedContact
