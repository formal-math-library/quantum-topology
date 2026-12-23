/-
Collars of surfaces with two chosen sides.
-/
import Canon.Bridge.Proofs.Manifold3.TubularExists
import Canon.Lemmas.Manifold3.TubularBoundaryCover

/-!
# Collars of surfaces with two chosen sides

A closed surface with side charts in a compact 3-manifold, near which its complement is divided
into two open sides each adjacent to every point of the surface, has an open collar leaving the
surface into the chosen sides.

## Main results

* `SkeinStructure.exists_collar_of_sides`
-/

noncomputable section

open Set Filter Topology unitInterval Manifold3

namespace SkeinStructure

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] {S Up Um : Set M}

/-- A closed surface with side charts, with two open sides near it, has an open collar. The
collar enters the two sides. -/
theorem exists_collar_of_sides (hM : TopManifold.IsTopologicalManifold 3 M) (hS : IsClosed S)
    (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source)
    (hp : IsOpen Up) (hm : IsOpen Um) (hdis : Disjoint Up Um)
    (hN : ∀ x ∈ S, ∃ N ∈ 𝓝 x, N \ S ⊆ Up ∪ Um)
    (hboth : ∀ x ∈ S, x ∈ closure Up ∧ x ∈ closure Um) :
    ∃ c : S × ℝ → M, IsOpenEmbedding c ∧ (∀ x : S, c (x, 0) = x) ∧
      (∀ (x : S) (t : ℝ), t ≠ 0 → c (x, t) ∉ S) ∧
      (∀ (x : S) (t : ℝ), 0 < t → c (x, t) ∈ Up) ∧ ∀ (x : S) (t : ℝ), t < 0 → c (x, t) ∈ Um := by
  obtain ⟨D, τ, h, hτ, hfix, hh, hcl, h1, hinj, hS0, hnhd, htub, -, -, -⟩ :=
    exists_tubularBoundary hM hS hflat
  have hS0' : ∀ x : D, h (x, 0) ∈ S := fun x => hS0 ▸ mem_range_self x
  have hoff : ∀ (x : D) (t : I), t ≠ 0 → h (x, t) ∉ S := fun x t ht hmem => by
    obtain ⟨y, hy⟩ := hS0.symm ▸ hmem
    exact ht ((hinj y x 0 t).1 hy).1.symm
  set p : D → S := TubularBoundary.proj h hS0
  have hp0 : ∀ x, (p x : M) = h (x, 0) := fun x => rfl
  have hpt : ∀ x, p (τ x) = p x := TubularBoundary.proj_tau hinj hS0
  have htt : ∀ x, τ (τ x) = x := TubularBoundary.tau_tau hfix hinj
  have hSm : ∀ z ∈ S, z ∉ Um ∧ z ∉ Up := fun z hz => by
    refine ⟨fun hzm => ?_, fun hzp => ?_⟩
    · obtain ⟨w, hwm, hwp⟩ := mem_closure_iff.1 (hboth z hz).1 _ hm hzm
      exact disjoint_left.1 hdis hwp hwm
    · obtain ⟨w, hwp, hwm⟩ := mem_closure_iff.1 (hboth z hz).2 _ hp hzp
      exact disjoint_left.1 hdis hwp hwm
  -- the segments near one segment start into one side
  let Side : Set M → D → Prop := fun U x =>
    ∀ᶠ q : D × I in 𝓝 (x, 0), q.2 ≠ 0 → h q ∈ U
  have hSideOpen : ∀ U, IsOpen {x | Side U x} := fun U => by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hx
    obtain ⟨A', hA'A, hA'o, hxA'⟩ := mem_nhds_iff.1 hA
    exact mem_nhds_iff.2 ⟨A', fun y hy => mem_of_superset
      (prod_mem_nhds (hA'o.mem_nhds hy) hB) ((prod_mono hA'A subset_rfl).trans hAB), hA'o, hxA'⟩
  have hone : ∀ x, Side Up x ∨ Side Um x := fun x => by
    obtain ⟨N, hN, hNS⟩ := hN _ (hS0' x)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1
      (hh.continuousAt.preimage_mem_nhds hN : h ⁻¹' N ∈ 𝓝 (x, (0 : I)))
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
    obtain ⟨s, hs0, hsr, hs1⟩ : ∃ s : ℝ, 0 < s ∧ s < r ∧ s ≤ 1 :=
      ⟨min (r / 2) 1, by positivity, (min_le_left _ _).trans_lt (half_lt_self hr),
        min_le_right _ _⟩
    let g : D → ℝ → M := fun y u => h (y, projIcc (0 : ℝ) 1 zero_le_one u)
    have hg : ∀ y, Continuous (g y) := fun y =>
      hh.comp (continuous_const.prodMk continuous_projIcc)
    have hv : ∀ {u}, u ∈ Ioc (0 : ℝ) s → (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = u := fun hu => by
      rw [projIcc_of_mem _ ⟨hu.1.le, hu.2.trans hs1⟩]
    have hsub : ∀ y ∈ A, g y '' Ioc 0 s ⊆ Up ∪ Um := by
      rintro y hy _ ⟨u, hu, rfl⟩
      refine hNS ⟨hAB ⟨hy, hrB ?_⟩, hoff _ _ fun he => hu.1.ne' ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, hv hu]
        simpa [abs_of_pos hu.1] using hu.2.trans_lt hsr
      · rw [← hv hu, he]; rfl
    have key : ∀ U, IsOpen U → U = Up ∨ U = Um → g x s ∈ U → Side U x := by
      intro U hU hUor hxU
      have hnear : ∀ᶠ y in 𝓝 x, g y s ∈ U :=
        (hh.comp (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
          (hU.mem_nhds hxU)
      refine mem_of_superset (prod_mem_nhds (inter_mem hA hnear)
        (Metric.ball_mem_nhds (0 : I) hs0)) ?_
      rintro ⟨y, t⟩ ⟨⟨hyA, hyU⟩, ht⟩ ht0
      have hts : (t : ℝ) ∈ Ioc (0 : ℝ) s := by
        rw [Metric.mem_ball, Subtype.dist_eq] at ht
        refine ⟨lt_of_le_of_ne t.2.1 fun he => ht0 (Subtype.ext he.symm), ?_⟩
        simpa [abs_of_nonneg t.2.1] using ht.le
      have hmem : ∀ V, g y '' Ioc 0 s ⊆ V → h (y, t) ∈ V := fun V hV => by
        simpa [g] using hV ⟨t, hts, rfl⟩
      rcases (isPreconnected_Ioc.image (g y) (hg y).continuousOn).subset_or_subset hp hm hdis
        (hsub y hyA) with hV | hV <;> rcases hUor with rfl | rfl
      · exact hmem _ hV
      · exact absurd hyU (disjoint_left.1 hdis (hV ⟨s, ⟨hs0, le_rfl⟩, rfl⟩))
      · exact absurd (hV ⟨s, ⟨hs0, le_rfl⟩, rfl⟩) (disjoint_left.1 hdis hyU)
      · exact hmem _ hV
    rcases hsub x (mem_of_mem_nhds hA) ⟨s, ⟨hs0, le_rfl⟩, rfl⟩ with hx | hx
    exacts [.inl (key _ hp (.inl rfl) hx), .inr (key _ hm (.inr rfl) hx)]
  have htend : ∀ x : D, Tendsto (fun t : I => (x, t)) (𝓝[≠] 0) (𝓝 (x, 0)) := fun x =>
    ((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  have hne : (𝓝[≠] (0 : I)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩, fun he => ?_, ?_⟩
    · exact (show (0 : ℝ) < min (ε / 2) 1 by positivity).ne' (congrArg Subtype.val he)
    · rw [Subtype.dist_eq]
      simpa [abs_of_pos (show (0 : ℝ) < min (ε / 2) 1 by positivity)] using
        (min_le_left (ε / 2) 1).trans_lt (half_lt_self hε)
  have hnot : ∀ x, Side Up x → ¬ Side Um x := fun x hx hx' => by
    obtain ⟨t, ⟨hu, hd⟩, ht⟩ := (((htend x).eventually hx).and ((htend x).eventually hx')).and
      self_mem_nhdsWithin |>.exists
    exact disjoint_left.1 hdis (hu ht) (hd ht)
  -- the two ends of a fibre go to the two sides
  have hopp : ∀ U V, IsOpen V → V = Up ∨ V = Um → Disjoint U V → ∀ x,
      Side U x → ¬ Side U (τ x) := by
    intro U V hV hVor hUV x hx hτx
    obtain ⟨O₁, hO₁, hO₁o, hx₁⟩ := mem_nhds_iff.1 hx
    obtain ⟨O₂, hO₂, hO₂o, hx₂⟩ := mem_nhds_iff.1 hτx
    have hbad : IsClosed (h '' (O₁ ∪ O₂)ᶜ) := hcl _ (hO₁o.union hO₂o).isClosed_compl
    have hx0 : h (x, 0) ∈ interior (range h) ∩ (h '' (O₁ ∪ O₂)ᶜ)ᶜ := by
      refine ⟨hnhd (hS0' x), ?_⟩
      rintro ⟨⟨y, t⟩, hy, he⟩
      obtain ⟨rfl, hyx⟩ := (hinj y x t 0).1 he
      rcases hyx with rfl | ⟨-, rfl⟩
      · exact hy (.inl hx₁)
      · exact hy (.inr (by rwa [htt] at hx₂))
    have hcV : h (x, 0) ∈ closure V := by
      rcases hVor with rfl | rfl
      exacts [(hboth _ (hS0' x)).1, (hboth _ (hS0' x)).2]
    obtain ⟨z, ⟨hzr, hzgood⟩, hzV⟩ := mem_closure_iff.1 hcV _
      (isOpen_interior.inter hbad.isOpen_compl) hx0
    obtain ⟨⟨y, t⟩, rfl⟩ := interior_subset hzr
    have hnS : h (y, t) ∉ S := fun hS' => by
      rcases hVor with rfl | rfl
      exacts [(hSm _ hS').2 hzV, (hSm _ hS').1 hzV]
    have ht : t ≠ 0 := fun ht => hnS (ht ▸ hS0' y)
    rcases (by_contra fun hy => hzgood ⟨(y, t), hy, rfl⟩ : (y, t) ∈ O₁ ∪ O₂) with hy | hy
    · exact disjoint_left.1 hUV (hO₁ hy ht) hzV
    · exact disjoint_left.1 hUV (hO₂ hy ht) hzV
  have hswap : ∀ x, Side Up x → Side Um (τ x) := fun x hx =>
    (hone (τ x)).resolve_left (hopp Up Um hm (.inr rfl) hdis x hx)
  have hswap' : ∀ x, Side Um x → Side Up (τ x) := fun x hx =>
    (hone (τ x)).resolve_right (hopp Um Up hp (.inl rfl) hdis.symm x hx)
  -- the section of the fibres that enters the upper side
  let P : Set D := {x | Side Up x}
  have hPc : IsClosed P := by
    rw [← isOpen_compl_iff, show Pᶜ = {x | Side Um x} from ext fun x =>
      ⟨fun hx => (hone x).resolve_left hx, fun hx hx' => hnot x hx' hx⟩]
    exact hSideOpen Um
  let pP : P → S := P.domRestrict p
  have hpinj : Function.Injective pP := fun a b hab => by
    rcases (TubularBoundary.proj_eq_proj_iff hinj hS0).1 hab with hb | hb
    · exact Subtype.ext hb.symm
    · exact absurd (hb ▸ hswap a a.2 : Side Um b.1) (hnot _ b.2)
  have hpsurj : Function.Surjective pP := fun z => by
    obtain ⟨x, rfl⟩ := TubularBoundary.surjective_proj hS0 z
    rcases hone x with hx | hx
    · exact ⟨⟨x, hx⟩, rfl⟩
    · exact ⟨⟨τ x, hswap' x hx⟩, hpt x⟩
  have hpc : Continuous pP := (TubularBoundary.continuous_proj hh hS0).comp continuous_subtype_val
  have hpcl : IsClosedMap pP :=
    (TubularBoundary.isClosedMap_proj hcl hS0).comp hPc.isClosedMap_subtype_val
  let e : P ≃ₜ S := (Equiv.ofBijective pP ⟨hpinj, hpsurj⟩).toHomeomorphOfContinuousClosed hpc hpcl
  have he : ∀ z, p (e.symm z).1 = z := fun z => e.apply_symm_apply z
  -- the closed collar
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  let C : S × Icc (-1 : ℝ) 1 → M := fun q => if 0 ≤ (q.2 : ℝ)
    then h ((e.symm q.1).1, projIcc 0 1 zero_le_one q.2)
    else h (τ (e.symm q.1).1, projIcc 0 1 zero_le_one (-(q.2 : ℝ)))
  have hC : Continuous C := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const (by fun_prop)
      fun q hq => ?_
    rw [← hq, neg_zero, projIcc_left]
    exact (hinj _ _ _ _).2 ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  have habs : ∀ q : S × Icc (-1 : ℝ) 1, ∃ (w : D) (u : I), C q = h (w, u) ∧
      (u : ℝ) = |(q.2 : ℝ)| ∧ p w = q.1 ∧
      ((0 : ℝ) ≤ q.2 → Side Up w) ∧ ((q.2 : ℝ) < 0 → Side Um w) := fun q => by
    by_cases hq : 0 ≤ (q.2 : ℝ)
    · refine ⟨_, ⟨_, hq, q.2.2.2⟩, if_pos hq |>.trans ?_, (abs_of_nonneg hq).symm, he _,
        fun _ => (e.symm q.1).2, fun h => absurd hq h.not_ge⟩
      rw [projIcc_of_mem _ ⟨hq, q.2.2.2⟩]
    · have hq' : 0 ≤ -(q.2 : ℝ) := by linarith
      refine ⟨_, ⟨_, hq', by linarith [q.2.2.1]⟩, if_neg hq |>.trans ?_,
        (abs_of_nonpos (by linarith)).symm, (hpt _).trans (he _),
        fun h => absurd h hq, fun _ => hswap _ (e.symm q.1).2⟩
      rw [projIcc_of_mem _ ⟨hq', by linarith [q.2.2.1]⟩]
  have hCS : ∀ q, C q ∈ S ↔ (q.2 : ℝ) = 0 := fun q => by
    obtain ⟨w, u, hw, hu, -⟩ := habs q
    rw [hw, ← abs_eq_zero, ← hu]
    exact ⟨fun hS' => congrArg Subtype.val (by_contra fun h' => hoff w u h' hS' : u = 0),
      fun h' => (show u = 0 from Subtype.ext h') ▸ hS0' w⟩
  have hCinj : Function.Injective C := by
    intro q q' hqq
    obtain ⟨w, u, hw, hu, hwp, hwU, hwD⟩ := habs q
    obtain ⟨w', u', hw', hu', hwp', hwU', hwD'⟩ := habs q'
    obtain ⟨rfl, hww⟩ := (hinj w w' u u').1 (hw ▸ hw' ▸ hqq)
    have hfst : q.1 = q'.1 := by
      rcases hww with rfl | ⟨-, rfl⟩
      exacts [hwp.symm.trans hwp', hwp.symm.trans ((hpt w).symm.trans hwp')]
    refine Prod.ext hfst (Subtype.ext ?_)
    rcases abs_eq_abs.1 (hu.symm.trans hu') with h' | h'
    · exact h'
    by_contra hne'
    have hz : (u : ℝ) ≠ 0 := fun h0 => hne' (by
      rw [abs_eq_zero.1 (hu.symm.trans h0), abs_eq_zero.1 (hu'.symm.trans h0)])
    obtain rfl := hww.resolve_right fun h0 => hz (congrArg Subtype.val h0.1)
    rcases lt_or_ge (q.2 : ℝ) 0 with hn | hn
    · exact hnot w (hwU' (by linarith)) (hwD hn)
    · refine hnot w (hwU hn) (hwD' ?_)
      rcases hn.lt_or_eq with h0 | h0
      · linarith
      · exact absurd (by rw [hu, ← h0, abs_zero]) hz
  have hC0 : ∀ q : S × Icc (-1 : ℝ) 1, (q.2 : ℝ) = 0 → C q = q.1 := fun q hq => by
    obtain ⟨w, u, hw, hu, hwp, -⟩ := habs q
    rw [hw, ← hwp, hp0, show u = 0 from Subtype.ext (hu.trans (by rw [hq, abs_zero]; rfl))]
  -- an open part of it
  have hside : ∀ q : S × Icc (-1 : ℝ) 1, (q.2 : ℝ) = 0 → ∀ᶠ q' in 𝓝 q,
      (0 < (q'.2 : ℝ) → C q' ∈ Up) ∧ ((q'.2 : ℝ) < 0 → C q' ∈ Um) := fun q hq => by
    have hfU : Continuous fun q' : S × Icc (-1 : ℝ) 1 =>
        ((e.symm q'.1).1, projIcc (0 : ℝ) 1 zero_le_one q'.2) := by fun_prop
    have hfD : Continuous fun q' : S × Icc (-1 : ℝ) 1 =>
        (τ (e.symm q'.1).1, projIcc (0 : ℝ) 1 zero_le_one (-(q'.2 : ℝ))) := by fun_prop
    filter_upwards [(hfU.tendsto' q ((e.symm q.1).1, 0) (by simp [hq, projIcc_left])).eventually
        (e.symm q.1).2, (hfD.tendsto' q (τ (e.symm q.1).1, 0)
        (by simp [hq, projIcc_left])).eventually (hswap _ (e.symm q.1).2)] with q' hU hD
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · simp only [C, if_pos h'.le]
      exact hU fun h0 => h'.ne' (by
        simpa [projIcc_of_mem _ ⟨h'.le, q'.2.2.2⟩] using congrArg Subtype.val h0)
    · simp only [C, if_neg h'.not_ge]
      exact hD fun h0 => h'.ne (by
        simpa [projIcc_of_mem _ (show -(q'.2 : ℝ) ∈ Icc 0 1 from
          ⟨by linarith, by linarith [q'.2.2.1]⟩)] using congrArg Subtype.val h0)
  obtain ⟨A, B, -, hB, hA, hzB, hAB⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)))
    (n := C ⁻¹' interior (range h) ∩ interior {q : S × Icc (-1 : ℝ) 1 |
      (0 < (q.2 : ℝ) → C q ∈ Up) ∧ ((q.2 : ℝ) < 0 → C q ∈ Um)})
    ((isOpen_interior.preimage hC).inter isOpen_interior) (fun q hq => by
      have hq0 : (q.2 : ℝ) = 0 := congrArg Subtype.val hq.2
      refine ⟨?_, mem_interior_iff_mem_nhds.2 (hside q hq0)⟩
      show C q ∈ interior (range h)
      rw [hC0 q hq0]
      exact hnhd q.1.2)
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hB _ (singleton_subset_iff.1 hzB)
  obtain ⟨δ, hδ, hδr, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ δ < 1 :=
    ⟨min r 1 / 2, by positivity, by linarith [min_le_left r 1, lt_min hr one_pos],
      by linarith [min_le_right r 1, lt_min hr one_pos]⟩
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, c = 2 * δ / Real.pi ∧ 0 < c := ⟨_, rfl, by positivity⟩
  let ψ : ℝ → ℝ := fun t => c * Real.arctan t
  have hψrange : range ψ = Ioo (-δ) δ := by
    rw [show ψ = (c * ·) ∘ Real.arctan from rfl, range_comp, Real.range_arctan,
      image_mul_left_Ioo hc0]
    congr 1 <;> rw [hc] <;> field_simp
  have hψmono : StrictMono ψ := fun a b hab =>
    mul_lt_mul_of_pos_left (Real.arctan_strictMono hab) hc0
  have hψe : IsEmbedding ψ :=
    hψmono.isEmbedding_of_ordConnected (hψrange ▸ ordConnected_Ioo)
  have hmem : ∀ t, ψ t ∈ Icc (-1 : ℝ) 1 := fun t => by
    have h' : ψ t ∈ Ioo (-δ) δ := hψrange ▸ mem_range_self t
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  let j : S × ℝ → S × Icc (-1 : ℝ) 1 := Prod.map id (Set.codRestrict ψ _ hmem)
  have hje : IsEmbedding j := IsEmbedding.id.prodMap (hψe.codRestrict _ hmem)
  have hrange : range j = {q | |(q.2 : ℝ)| < δ} := by
    ext q
    constructor
    · rintro ⟨⟨z, t⟩, rfl⟩
      exact abs_lt.2 (show ψ t ∈ Ioo (-δ) δ from hψrange ▸ mem_range_self t)
    · intro hq
      obtain ⟨t, ht⟩ : (q.2 : ℝ) ∈ range ψ := hψrange ▸ abs_lt.1 hq
      exact ⟨(q.1, t), Prod.ext rfl (Subtype.ext ht)⟩
  have hCe : IsEmbedding C := (hC.isClosedEmbedding hCinj).isEmbedding
  have hjB : ∀ (x : S) (t : ℝ), j (x, t) ∈ interior {q : S × Icc (-1 : ℝ) 1 |
      (0 < (q.2 : ℝ) → C q ∈ Up) ∧ ((q.2 : ℝ) < 0 → C q ∈ Um)} := fun x t => by
    refine (hAB ⟨hA (mem_univ _), hrB ?_⟩).2
    rw [Metric.mem_ball, Subtype.dist_eq]
    have h' : ψ t ∈ Ioo (-δ) δ := hψrange ▸ mem_range_self t
    simpa [j] using (abs_lt.2 h').trans hδr
  refine ⟨C ∘ j, ⟨hCe.comp hje, ?_⟩, fun x => hC0 (j (x, 0)) (by simp [j, ψ]),
    fun x t ht hS' => ht (hψmono.injective (((hCS _).1 hS').trans (by simp [ψ]))),
    fun x t ht => (interior_subset (hjB x t)).1 (mul_pos hc0 (Real.arctan_pos.2 ht)),
    fun x t ht => (interior_subset (hjB x t)).2
      (mul_neg_of_pos_of_neg hc0 (Real.arctan_lt_zero.2 ht))⟩
  · rw [range_comp, hrange]
    have hsub : C '' {q | |(q.2 : ℝ)| < δ} =
        interior (range h) ∩ (C '' {q | |(q.2 : ℝ)| < δ}ᶜ)ᶜ ∩ range C := by
      rw [image_compl_eq_range_sdiff_image hCinj]
      refine Subset.antisymm ?_ fun z hz => by_contra fun h' => hz.1.2 ⟨hz.2, h'⟩
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨⟨(hAB ⟨hA (mem_univ _), hrB ?_⟩).1, fun h' => h'.2 ⟨q, hq, rfl⟩⟩, mem_range_self q⟩
      rw [Metric.mem_ball, Subtype.dist_eq]
      simpa using hq.trans hδr
    have hint : interior (range h) ∩ (C '' {q | |(q.2 : ℝ)| < δ}ᶜ)ᶜ ⊆ range C := by
      rintro z ⟨hz, -⟩
      obtain ⟨⟨w, u⟩, rfl⟩ := interior_subset hz
      rcases hone w with hw | hw
      · refine ⟨(p w, ⟨u, by linarith [u.2.1], u.2.2⟩), ?_⟩
        have : e.symm (p w) = ⟨w, hw⟩ := e.symm_apply_eq.2 rfl
        simp [C, this, u.2.1]
      · refine ⟨(p w, ⟨-(u : ℝ), by linarith [u.2.2], by linarith [u.2.1]⟩), ?_⟩
        have : e.symm (p w) = ⟨τ w, hswap' w hw⟩ := e.symm_apply_eq.2 (hpt w).symm
        by_cases hu : (u : ℝ) = 0
        · obtain rfl : u = 0 := Subtype.ext hu
          rw [hC0 _ (by simp)]
          rfl
        · have hu' : ¬ (0 : ℝ) ≤ -(u : ℝ) := fun h' => hu (le_antisymm (by linarith) u.2.1)
          simp only [C]
          rw [if_neg hu', this, htt, neg_neg, projIcc_val]
    rw [inter_eq_left.2 hint] at hsub
    rw [hsub]
    exact isOpen_interior.inter (hC.isClosedMap _
      (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs continuous_const).isClosed_compl
        ).isOpen_compl

end SkeinStructure
