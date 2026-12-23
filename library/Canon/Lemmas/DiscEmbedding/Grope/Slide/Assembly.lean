/-
Dual tori of all pairs slid into place: plumbed discs become tubed discs.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Slide.Crossing

/-!
# Tubed discs from dual tori

Plumbed discs with, for each pair of preimages of a double point, a framed torus dual to the
second sheet, the tori pairwise disjoint, become tubed discs after one compactly supported
diffeomorphism which keeps every disc: the tori slide along the second sheets, one after another,
to parallels of the first sheets at a common height.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_slideAll`: the diffeomorphism.
* `DiscEmbedding.PlumbedDiscs.exists_tubedDiscs`: the tubed discs, for every small tube radius.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]

omit [CompleteSpace EM] [IsManifold J ∞ M] in
/-- A bijection which fixes the points off a part of the interior keeps the interior. -/
theorem apply_mem_interior {f : M → M} (hf : Injective f) {C : Set M} (hC : C ⊆ J.interior M)
    (hfix : ∀ x ∉ C, f x = x) {x : M} (hx : x ∈ J.interior M) : f x ∈ J.interior M := by
  by_cases h : f x ∈ C
  · exact hC h
  · rwa [hf (hfix _ h)]

omit [CompleteSpace EM] [IsManifold J ∞ M] in
/-- A tube followed by a diffeomorphism with support in the interior is a tube. -/
theorem IsTube.diffeomorph_comp {Λ : AddSubgroup ℂ} {R : ℂ × ℂ → M} (h : IsTube J Λ R)
    (Φ : M ≃ₘ⟮J, J⟯ M) {C : Set M} (hC : C ⊆ J.interior M) (hfix : ∀ x ∉ C, Φ x = x) :
    IsTube J Λ fun p => Φ (R p) where
  contMDiff := Φ.contMDiff.comp h.contMDiff
  bijective_mfderiv p := by
    rw [show (fun p => Φ (R p)) = Φ ∘ R from rfl, mfderiv_comp p
      (Φ.contMDiff.mdifferentiableAt (by simp)) (h.contMDiff.mdifferentiableAt (by simp))]
    exact ((Φ.mfderivToContinuousLinearEquiv (by simp) (R p)).bijective).comp
      (h.bijective_mfderiv p)
  mem_interior p := apply_mem_interior Φ.injective hC hfix (h.mem_interior p)
  eq_iff p q := Φ.injective.eq_iff.trans (h.eq_iff p q)

omit [CompleteSpace EM] [IsManifold J ∞ M] in
/-- A torus with conjugated coordinates is a torus. -/
theorem IsTube.comp_sheetFlip {R : ℂ × ℂ → M} (h : IsTube J gaussLattice R) (sa sb : Bool) :
    IsTube J gaussLattice fun p => R (sheetFlip sa p.1, sheetFlip sb p.2) := by
  set A : ℂ × ℂ →L[ℝ] ℂ × ℂ := (flipCLM sa).prodMap (flipCLM sb)
  have hA : (fun p : ℂ × ℂ => (sheetFlip sa p.1, sheetFlip sb p.2)) = A :=
    funext fun p => Prod.ext (flipCLM_apply sa p.1).symm (flipCLM_apply sb p.2).symm
  refine isTube_comp (φ := fun p : ℂ × ℂ => (sheetFlip sa p.1, sheetFlip sb p.2)) isOpen_univ
    h.contMDiff.contMDiffOn (fun p _ => h.bijective_mfderiv p) (fun p _ => h.mem_interior p)
    (hA ▸ A.contDiff) (fun p => ⟨A, hA ▸ A.hasFDerivAt, ?_⟩) (fun _ => mem_univ _) fun p q => ?_
  · intro x y hxy
    have h1 : flipCLM sa x.1 = flipCLM sa y.1 := congrArg Prod.fst hxy
    have h2 : flipCLM sb x.2 = flipCLM sb y.2 := congrArg Prod.snd hxy
    rw [flipCLM_apply, flipCLM_apply] at h1 h2
    exact Prod.ext (Function.LeftInverse.injective (sheetFlip_sheetFlip sa) h1)
      (Function.LeftInverse.injective (sheetFlip_sheetFlip sb) h2)
  · rw [h.eq_iff]
    refine and_congr (Function.LeftInverse.injective (sheetFlip_sheetFlip sb)).eq_iff ?_
    rw [← sheetFlip_mem_gaussLattice_iff sa (q.1 - p.1)]
    simp [← flipCLM_apply]

namespace PlumbedDiscs

variable [T2Space M] {ι : Type*} {D : PlumbedDiscs J M ι}
  {R : (ι × ℂ) × (ι × ℂ) → ℂ × ℂ → M}

/-- **All tori slide into place.**  One diffeomorphism, supported compactly in `U` and keeping
every disc and every point of the finite set `P₀`, carries the torus of every pair of `A`, with
coordinates possibly conjugated, to the parallel at height `h` of the first sheet of the pair, near
the point `0`. -/
theorem exists_slideAll {A : Finset ((ι × ℂ) × (ι × ℂ))} (hA : A ⊆ D.pairs)
    (hR : ∀ pq ∈ A, IsTube J gaussLattice (R pq))
    (hfib : ∀ pq ∈ A, ∀ᶠ w in 𝓝 (0 : ℂ), R pq (0, w) ∈ D.disc pq.2.1)
    (hmem : ∀ pq ∈ A, ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z, R pq (z, w) ∈ D.support → z ∈ gaussLattice)
    (hrim : ∀ pq ∈ A, R pq 0 ∉ D.rim pq.2.1)
    (hdisj : ∀ pq ∈ A, ∀ pq' ∈ A, pq ≠ pq' → R pq 0 ≠ R pq' 0)
    {U : Set M} (hU : IsOpen U) {P₀ : Set M}
    (hDU : ∀ i, ∀ y ∈ ball (0 : ℂ) 1, D.toFun i (y, 0) ∈ U ∪ P₀)
    (hP₀ : P₀.Finite) (hP₀R : ∀ pq ∈ A, R pq 0 ∉ P₀) {η : ℝ} (hη : 0 < η) :
    ∃ (h : ℝ) (Φ : M ≃ₘ⟮J, J⟯ M) (σ : (ι × ℂ) × (ι × ℂ) → Bool × Bool),
      0 < h ∧ h < η ∧ h < D.radius ∧
      (∃ C, IsCompact C ∧ C ⊆ U ∩ J.interior M ∧ ∀ x ∉ C, Φ x = x) ∧
      (∀ i x, Φ x ∈ D.disc i ↔ x ∈ D.disc i) ∧ (∀ x ∈ P₀, Φ x = x) ∧
      ∀ pq ∈ A, ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
        Φ (R pq (sheetFlip (σ pq).1 p.1, sheetFlip (σ pq).2 p.2)) =
          D.toFun pq.1.1 (pq.1.2 + p.1, h + p.2) := by
  classical
  have hr := D.radius_pos
  -- a height at which no parallel starts at a torus
  obtain ⟨h, ⟨hh, hhm⟩, hgen⟩ : ∃ h ∈ Ioo (0 : ℝ) (min D.radius η),
      ∀ pq ∈ A, D.toFun pq.1.1 (pq.1.2, (h : ℂ)) ∉ P₀ ∧
        ∀ pq' ∈ A, D.toFun pq.1.1 (pq.1.2, (h : ℂ)) ≠ R pq' 0 := by
    set Q : Set M := P₀ ∪ (fun pq' => R pq' 0) '' ↑A
    have hfin : (⋃ pq ∈ (A : Set ((ι × ℂ) × (ι × ℂ))), ⋃ x ∈ Q,
          {t ∈ Ioo (0 : ℝ) (min D.radius η) | D.toFun pq.1.1 (pq.1.2, (t : ℂ)) = x}).Finite :=
      A.finite_toSet.biUnion fun pq hpq =>
        (hP₀.union (A.finite_toSet.image _)).biUnion fun x _ => by
        refine Set.Subsingleton.finite fun t ht t' ht' => ?_
        have hb : ∀ s ∈ Ioo (0 : ℝ) (min D.radius η),
            (pq.1.2, (s : ℂ)) ∈ ball pq.1.2 D.radius ×ˢ ball (0 : ℂ) D.radius := fun s hs =>
          ⟨mem_ball_self hr, by simpa [abs_of_pos hs.1] using hs.2.trans_le (min_le_left _ _)⟩
        simpa using (Prod.ext_iff.1 (injOn_box (hA hpq) (hb t ht.1) (hb t' ht'.1)
          (ht.2.trans ht'.2.symm))).2
    obtain ⟨h, hh, hne⟩ := ((Ioo_infinite (lt_min hr hη)).sdiff hfin).nonempty
    exact ⟨h, hh, fun pq hpq => ⟨fun hx =>
      hne (mem_biUnion hpq (mem_biUnion (Or.inl hx) ⟨hh, rfl⟩)), fun pq' hpq' he =>
      hne (mem_biUnion hpq (mem_biUnion (Or.inr ⟨pq', hpq', rfl⟩) ⟨hh, he⟩))⟩⟩
  have hhr : h < D.radius := hhm.trans_le (min_le_left _ _)
  have hhn : ‖(h : ℂ)‖ < D.radius := by simpa [abs_of_pos hh] using hhr
  suffices key : ∀ s ⊆ A, ∃ (Φ : M ≃ₘ⟮J, J⟯ M) (σ : (ι × ℂ) × (ι × ℂ) → Bool × Bool),
      (∃ C, IsCompact C ∧ C ⊆ U ∩ J.interior M ∧ ∀ x ∉ C, Φ x = x) ∧
      (∀ i x, Φ x ∈ D.disc i ↔ x ∈ D.disc i) ∧ (∀ x ∈ P₀, Φ x = x) ∧
      (∀ pq ∈ A, pq ∉ s → Φ (R pq 0) = R pq 0) ∧
      ∀ pq ∈ s, ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
        Φ (R pq (sheetFlip (σ pq).1 p.1, sheetFlip (σ pq).2 p.2)) =
          D.toFun pq.1.1 (pq.1.2 + p.1, h + p.2) by
    obtain ⟨Φ, σ, hC, hd, hP₀Φ, -, he⟩ := key A subset_rfl
    exact ⟨h, Φ, σ, hh, hhm.trans_le (min_le_right _ _), hhr, hC, hd, hP₀Φ, he⟩
  intro s
  induction s using Finset.induction with
  | empty => exact fun _ => ⟨Diffeomorph.refl J M ∞, fun _ => (true, true),
      ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl, fun _ _ => rfl,
      fun _ _ _ => rfl,
      fun pq hpq => absurd hpq (Finset.notMem_empty pq)⟩
  | @insert k s hk ih =>
    intro hsub
    obtain ⟨Φ, σ, ⟨C, hC, hCU, hCid⟩, hd, hP₀Φ, hfree, hdone⟩ :=
      ih ((Finset.subset_insert k s).trans hsub)
    have hkD : k ∈ A := hsub (Finset.mem_insert_self k s)
    have hplace : ∀ pq ∈ s, Φ (R pq 0) = D.toFun pq.1.1 (pq.1.2, (h : ℂ)) := fun pq hpq => by
      simpa [sheetFlip_zero, Prod.mk_zero_zero] using (hdone pq hpq).self_of_nhds
    set P : Set M := P₀ ∪ (fun pq => Φ (R pq 0)) '' {pq | pq ∈ A ∧ pq ≠ k}
    have hPfin : P.Finite := hP₀.union ((A.finite_toSet.subset fun pq hpq => hpq.1).image _)
    have hk0 : Φ (R k 0) = R k 0 := hfree k hkD hk
    obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ = k.2.2 + sheetFlip (D.sign k) (h : ℂ) := ⟨_, rfl⟩
    have htarget : D.toFun k.2.1 (y₁, 0) = D.toFun k.1.1 (k.1.2, (h : ℂ)) := by
      have hp := D.plumbed k (hA hkD) 0 h (by simpa) hhn
      rw [add_zero, sheetFlip_zero, ← hy₁] at hp
      exact hp.symm
    have hy₁d : ‖y₁ - k.2.2‖ = h := by
      rw [hy₁, add_sub_cancel_left, norm_sheetFlip, Complex.norm_real, Real.norm_of_nonneg hh.le]
    have hy₁1 : ‖y₁‖ < 1 := by
      linarith [norm_le_norm_add_norm_sub' y₁ k.2.2, (D.norm_pairs k (hA hkD)).2]
    have hy₁c : y₁ ∉ D.centres k.2.1 := by
      rintro ⟨pq, hpq, he | he⟩
      · exact false_of_norm_sub_lt hpq (hA hkD) (by rw [he]) (x := y₁)
          (by simp [he, hr]) (by rw [hy₁d]; exact hhr)
      · by_cases hpk : pq = k
        · subst hpk
          rw [he, sub_self, norm_zero] at hy₁d
          linarith
        · have := (D.separated pq hpq k (hA hkD)).2.1 (by rw [he]) hpk
          rw [he, hy₁d] at this
          linarith
    have hy₁P : D.toFun k.2.1 (y₁, 0) ∉ P := by
      rintro (hx | ⟨pq, ⟨hpq, hne⟩, he⟩)
      · exact (hgen k hkD).1 (htarget ▸ hx)
      dsimp only at he
      rw [htarget] at he
      by_cases hps : pq ∈ s
      · rw [hplace pq hps] at he
        exact box_ne_box (hA hpq) (hA hkD) hne (a := 0) (a' := 0) (by simpa) hhn (by simpa) hhn
          (by simpa using he)
      · rw [hfree pq hpq hps] at he
        exact (hgen k hkD).2 pq hpq he.symm
    have hkP : Φ (R k 0) ∉ P := by
      rintro (hx | ⟨pq, ⟨hpq, hne⟩, he⟩)
      · exact hP₀R k hkD (hk0 ▸ hx)
      exact hdisj pq hpq k hkD hne (Φ.injective he)
    have hR' := (hR k hkD).diffeomorph_comp Φ (hCU.trans inter_subset_right) hCid
    obtain ⟨Φ', ⟨C', hC', hC'U, hC'id⟩, hd', sa, sb, hslide⟩ :=
      exists_slide (D := D) hR' (j := k.2.1) ((hfib k hkD).mono fun w hw => (hd _ _).2 hw)
        ((hmem k hkD).mono fun w hw z hz => hw z (by
          simp only [support, mem_iUnion] at hz ⊢
          exact hz.imp fun i hi => (hd i _).1 hi))
        (by show Φ (R k 0) ∉ _; rw [hk0]; exact hrim k hkD) hU
        (fun y hy => (hDU _ y hy).imp_right Or.inl) hPfin hkP hy₁1 hy₁c hy₁P (D.sign k)
    have hCC : IsClosed C' := hC'.isClosed
    refine ⟨Φ.trans Φ', Function.update σ k (sa, sb), ⟨C ∪ C', hC.union hC', union_subset hCU
      (hC'U.trans (inter_subset_inter_left _ sdiff_subset)), fun x hx => ?_⟩,
      fun i x => (hd' i _).trans (hd i x), fun x hx => ?_, fun pq hpq hps => ?_, fun pq hpq => ?_⟩
    · simp only [mem_union, not_or] at hx
      show Φ' (Φ x) = x
      rw [hCid x hx.1, hC'id x hx.2]
    · show Φ' (Φ x) = x
      rw [hP₀Φ x hx, hC'id x fun hc => (hC'U hc).1.2 (Or.inl hx)]
    · rw [Finset.mem_insert, not_or] at hps
      show Φ' (Φ (R pq 0)) = R pq 0
      rw [hC'id (Φ (R pq 0)) fun hc => (hC'U hc).1.2 (Or.inr ⟨pq, ⟨hpq, hps.1⟩, rfl⟩), hfree pq hpq hps.2]
    · by_cases hpk : pq = k
      · subst hpk
        have hsm : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ‖p.1‖ < D.radius ∧ ‖(h : ℂ) + p.2‖ < D.radius :=
          ((continuous_fst.norm.tendsto' (0 : ℂ × ℂ) 0 (by simp)).eventually_lt_const hr).and
            (((continuous_const.add continuous_snd).norm.tendsto' (0 : ℂ × ℂ) ‖(h : ℂ)‖
              (by simp)).eventually_lt_const hhn)
        filter_upwards [hslide, hsm] with p hp hps
        simp only [Function.update_self]
        show Φ' (Φ (R pq _)) = _
        rw [hp, D.plumbed pq (hA hkD) _ _ hps.1 hps.2, hy₁, add_assoc]
        simp [← flipCLM_apply]
      · have hps : pq ∈ s := (Finset.mem_insert.1 hpq).resolve_left hpk
        simp only [Function.update_of_ne hpk]
        have hout : D.toFun pq.1.1 (pq.1.2, (h : ℂ)) ∉ C' := fun hc =>
          (hC'U hc).1.2 (Or.inr ⟨pq, ⟨hsub hpq, hpk⟩, hplace pq hps⟩)
        have hev : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
            Φ (R pq (sheetFlip (σ pq).1 p.1, sheetFlip (σ pq).2 p.2)) ∉ C' := by
          have hc : Continuous fun p : ℂ × ℂ =>
              Φ (R pq (sheetFlip (σ pq).1 p.1, sheetFlip (σ pq).2 p.2)) :=
            Φ.continuous.comp (((hR pq (hsub hpq)).comp_sheetFlip _ _).contMDiff.continuous)
          exact (hc.tendsto' 0 _ (by simpa [sheetFlip_zero, Prod.mk_zero_zero] using hplace pq hps)).eventually
            (hCC.isOpen_compl.eventually_mem hout)
        filter_upwards [hdone pq hps, hev] with p hp hp'
        show Φ' (Φ (R pq _)) = _
        rw [hC'id _ hp', hp]

omit [CompleteSpace EM] [IsManifold J ∞ M] in
/-- A torus which near its point `0` is the parallel at height `h` of a first sheet and meets the
discs nowhere else meets no thin tube otherwise. -/
theorem eventually_torus_mem_tube {h : ℝ} (hh : 0 < h) (hhr : h < D.radius)
    {T : ℂ × ℂ → M} (hT : IsTube J gaussLattice T)
    (hmem : ∀ z, T (z, 0) ∈ D.support → z ∈ gaussLattice)
    {pq pq' : (ι × ℂ) × (ι × ℂ)} (hpq : pq ∈ D.pairs) (hpq' : pq' ∈ D.pairs)
    (hpar : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), T p = D.toFun pq.1.1 (pq.1.2 + p.1, h + p.2)) :
    ∀ᶠ a in 𝓝 (0 : ℂ), ∀ z : ℂ, ∀ t ∈ Icc 0 h,
      T (z, 0) = D.toFun pq'.1.1 (pq'.1.2 + a, (t : ℂ)) →
        pq = pq' ∧ t = h ∧ ∃ l ∈ gaussLattice, z - l = a := by
  have hr := D.radius_pos
  have hnorm : ∀ t ∈ Icc (0 : ℝ) h, ‖(t : ℂ)‖ < D.radius := fun t ht => by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hhr
  have hf : Continuous fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I := by fun_prop
  have hK : IsCompact (((fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I) '' (Icc 0 1 ×ˢ Icc 0 1)) ×ˢ
      Icc (0 : ℝ) h) := ((isCompact_Icc.prod isCompact_Icc).image hf).prod isCompact_Icc
  have hball : ∀ {t : ℝ}, t ∈ Icc 0 h → ∀ {a : ℂ}, ‖a‖ < D.radius →
      (pq'.1.2 + a, (t : ℂ)) ∈ ball pq'.1.2 D.radius ×ˢ ball (0 : ℂ) D.radius := fun ht _ ha =>
    ⟨by simpa [dist_eq_norm] using ha, mem_ball_zero_iff.2 (hnorm _ ht)⟩
  have key := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
    (P := fun a zt => zt.2 ∈ Icc (0 : ℝ) h →
      T (zt.1, 0) = D.toFun pq'.1.1 (pq'.1.2 + a, (zt.2 : ℂ)) →
        pq = pq' ∧ zt.2 = h ∧ ∃ l ∈ gaussLattice, zt.1 - l = a) (fun zt hzt => ?_)
  · filter_upwards [key] with a ha z t ht he
    have hl : ((⌊z.re⌋ : ℂ) + (⌊z.im⌋ : ℂ) * I) ∈ gaussLattice :=
      mem_gaussLattice.2 ⟨⟨⌊z.re⌋, by simp⟩, ⌊z.im⌋, by simp⟩
    have hz : ((Int.fract z.re : ℝ) : ℂ) + ((Int.fract z.im : ℝ) : ℂ) * I +
        ((⌊z.re⌋ : ℂ) + (⌊z.im⌋ : ℂ) * I) = z := Complex.ext (by simp) (by simp)
    rw [← hz, hT.apply_add hl] at he
    obtain ⟨h1, h2, l, hl', hla⟩ := ha (_, t)
      ⟨mem_image_of_mem _ (show (Int.fract z.re, Int.fract z.im) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
        from ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract_nonneg _,
          (Int.fract_lt_one _).le⟩), ht⟩ ht he
    refine ⟨h1, h2, _, add_mem hl' hl, ?_⟩
    rw [← hla]
    linear_combination -hz
  obtain ⟨⟨z₀, t₀⟩, hz₀, ht₀⟩ := zt, hzt.1, hzt.2
  dsimp only at ht₀ ⊢
  set f : ℂ × ℂ × ℝ → M := fun w => T (w.2.1, 0)
  set g : ℂ × ℂ × ℝ → M := fun w => D.toFun pq'.1.1 (pq'.1.2 + w.1, (w.2.2 : ℂ))
  have hfc : Continuous f := hT.contMDiff.continuous.comp (by fun_prop)
  have hgc : ContinuousAt g (0, z₀, t₀) := by
    refine ContinuousAt.comp (g := D.toFun pq'.1.1) ?_ (by fun_prop)
    refine (D.contMDiffOn _).continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ?_)
    exact ⟨mem_ball_zero_iff.2 (by simp only [add_zero]; linarith [(D.norm_pairs pq' hpq').1]),
      mem_ball_zero_iff.2 (hnorm t₀ ht₀)⟩
  by_cases heq : f (0, z₀, t₀) = g (0, z₀, t₀)
  swap
  · filter_upwards [(hfc.continuousAt.prodMk hgc).eventually
      (isClosed_diagonal.isOpen_compl.eventually_mem heq)] with w hw _ he
    exact absurd he hw
  -- the torus reaches the axis only at its point `0`, at the top
  have hl : z₀ ∈ gaussLattice := hmem z₀ (by
    have hp := D.plumbed pq' hpq' 0 t₀ (by simpa) (hnorm t₀ ht₀)
    rw [sheetFlip_zero] at hp
    simp only [f, g] at heq
    rw [heq, hp]
    exact mem_iUnion.2 ⟨pq'.2.1, _, add_mem_closedBall_snd hpq'
      (by rw [norm_sheetFlip]; exact hnorm t₀ ht₀), rfl⟩)
  have hT0 : T (z₀, 0) = D.toFun pq.1.1 (pq.1.2 + 0, (h : ℂ) + 0) := by
    have h1 := hT.apply_add hl 0 0
    rw [zero_add] at h1
    rw [h1]
    exact hpar.self_of_nhds
  simp only [f, g, hT0, add_zero] at heq
  have heqpq : pq = pq' := by
    by_contra hne
    exact box_ne_box hpq hpq' hne (a := 0) (a' := 0) (by simpa) (hnorm h ⟨hh.le, le_rfl⟩) (by simpa)
      (hnorm t₀ ht₀) (by simpa using heq)
  subst heqpq
  have htlocal : ∀ᶠ w in 𝓝 ((0 : ℂ), z₀, t₀), ‖w.1‖ < D.radius ∧ ‖w.2.1 - z₀‖ < D.radius ∧
      T (w.2.1 - z₀, 0) = D.toFun pq.1.1 (pq.1.2 + (w.2.1 - z₀), h + 0) := by
    refine ((continuous_fst.norm.tendsto' _ 0 (by simp)).eventually_lt_const hr).and
      ((((continuous_fst.comp continuous_snd).sub continuous_const).norm.tendsto' _ 0
        (by simp)).eventually_lt_const hr |>.and ?_)
    exact ((show Continuous fun w : ℂ × ℂ × ℝ => (w.2.1 - z₀, (0 : ℂ)) by fun_prop).tendsto' _ 0
      (by simp)).eventually hpar
  filter_upwards [htlocal] with w ⟨hw1, hw2, hw3⟩ hwt he
  have h1 := hT.apply_add hl (w.2.1 - z₀) 0
  rw [sub_add_cancel, hw3, he] at h1
  have h2 := Prod.ext_iff.1 (injOn_box hpq (hball hwt hw1)
    (hball (a := w.2.1 - z₀) (right_mem_Icc.2 hh.le) hw2) (by simpa using h1))
  simp only [add_right_inj, Complex.ofReal_inj] at h2
  exact ⟨rfl, h2.2, z₀, hl, h2.1.symm⟩

/-- **Tubed discs from dual tori.**  The diffeomorphism is supported compactly in `U` and keeps
every disc and every point of the finite set `P₀`; the tori of the tubed discs are its images of
the given ones, with coordinates possibly conjugated. -/
theorem exists_tubedDiscs (hR : ∀ pq ∈ D.pairs, IsTube J gaussLattice (R pq))
    (hfib : ∀ pq ∈ D.pairs, ∀ w, R pq (0, w) ∈ D.disc pq.2.1)
    (hmem : ∀ pq ∈ D.pairs, ∀ z w, R pq (z, w) ∈ D.support → z ∈ gaussLattice)
    (hrim : ∀ pq ∈ D.pairs, R pq 0 ∉ D.rim pq.2.1)
    (hdisj : ∀ pq ∈ D.pairs, ∀ pq' ∈ D.pairs, pq ≠ pq' → ∀ z z', R pq (z, 0) ≠ R pq' (z', 0))
    {U : Set M} (hU : IsOpen U) (hDU : ∀ i, ∀ y ∈ ball (0 : ℂ) 1, D.toFun i (y, 0) ∈ U)
    {P₀ : Set M} (hP₀ : P₀.Finite) (hP₀R : ∀ pq ∈ D.pairs, R pq 0 ∉ P₀) {η : ℝ} (hη : 0 < η) :
    ∃ (h : ℝ) (Φ : M ≃ₘ⟮J, J⟯ M) (σ : (ι × ℂ) × (ι × ℂ) → Bool × Bool),
      0 < h ∧ h < η ∧
      (∃ C, IsCompact C ∧ C ⊆ U ∩ J.interior M ∧ ∀ x ∉ C, Φ x = x) ∧
      (∀ i x, Φ x ∈ D.disc i ↔ x ∈ D.disc i) ∧ (∀ x ∈ P₀, Φ x = x) ∧
      ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ → ∃ T : TubedDiscs J M ι, T.toPlumbedDiscs = D ∧
        T.height = h ∧ T.tubeRadius = ρ ∧
        ∀ pq p, T.torus pq p = Φ (R pq (sheetFlip (σ pq).1 p.1, sheetFlip (σ pq).2 p.2)) := by
  obtain ⟨h, Φ, σ, hh, hhη, hhr, hC, hd, hP₀Φ, hpar⟩ :=
    exists_slideAll subset_rfl hR (fun pq h => Eventually.of_forall (hfib pq h))
      (fun pq h => Eventually.of_forall fun w z => hmem pq h z w) hrim
      (fun pq hpq pq' hpq' hne => hdisj pq hpq pq' hpq' hne 0 0) hU
      (fun i y hy => Or.inl (hDU i y hy)) hP₀ hP₀R hη
  obtain ⟨C, hC₁, hCU, hCid⟩ := id hC
  set T : (ι × ℂ) × (ι × ℂ) → ℂ × ℂ → M := fun pq p =>
    Φ (R pq (sheetFlip (σ pq).1 p.1, sheetFlip (σ pq).2 p.2))
  have hT : ∀ pq ∈ D.pairs, IsTube J gaussLattice (T pq) := fun pq hpq =>
    ((hR pq hpq).comp_sheetFlip _ _).diffeomorph_comp Φ (hCU.trans inter_subset_right) hCid
  have hTmem : ∀ pq ∈ D.pairs, ∀ z, T pq (z, 0) ∈ D.support → z ∈ gaussLattice := by
    intro pq hpq z hz
    simp only [T, support, mem_iUnion] at hz
    exact (sheetFlip_mem_gaussLattice_iff _ z).1
      (hmem pq hpq _ _ (mem_iUnion.2 (hz.imp fun i hi => (hd i _).1 hi)))
  have hall : ∀ᶠ a in 𝓝 (0 : ℂ), ∀ pq ∈ (D.pairs : Set _), ∀ pq' ∈ (D.pairs : Set _),
      ∀ z : ℂ, ∀ t ∈ Icc 0 h, T pq (z, 0) = D.toFun pq'.1.1 (pq'.1.2 + a, (t : ℂ)) →
        pq = pq' ∧ t = h ∧ ∃ l ∈ gaussLattice, z - l = a :=
    (D.pairs.finite_toSet.eventually_all).2 fun pq hpq => (D.pairs.finite_toSet.eventually_all).2
      fun pq' hpq' =>
        eventually_torus_mem_tube hh hhr (hT pq hpq) (hTmem pq hpq) hpq hpq' (hpar pq hpq)
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 hall
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.1
    ((D.pairs.finite_toSet.eventually_all).2 hpar)
  refine ⟨h, Φ, σ, hh, hhη, hC, hd, hP₀Φ,
    min (min ε₁ ε₂) (min (D.radius - h) (1 / 4)), by simp [hε₁, hε₂, hhr], fun ρ hρ hρ' => ?_⟩
  simp only [lt_min_iff] at hρ'
  refine ⟨{ D with
    torus := T
    height := h
    tubeRadius := ρ
    height_pos := ⟨hh, hhr⟩
    tubeRadius_pos := ⟨hρ, hρ'.2.1, hρ'.2.2⟩
    isTube_torus := hT
    torus_eq := fun pq hpq a b ha hb => h2 (y := (a, b)) (by
      rw [dist_zero_right, Prod.norm_def]
      exact (max_le ha hb).trans_lt hρ'.1.2) pq hpq
    torus_mem := hTmem
    torus_mem_tube := fun pq hpq pq' hpq' z a t ht ha he => h1 (y := a) (by
      rw [dist_zero_right]
      exact ha.trans_lt hρ'.1.1) pq hpq pq' hpq' z t ht he
    torus_disjoint := fun pq hpq pq' hpq' hne z z' he => ?_ }, rfl, rfl, rfl, fun pq p => rfl⟩
  simp only [T, sheetFlip_zero] at he
  exact hdisj pq hpq pq' hpq' hne _ _ (Φ.injective he)

end PlumbedDiscs

end DiscEmbedding
