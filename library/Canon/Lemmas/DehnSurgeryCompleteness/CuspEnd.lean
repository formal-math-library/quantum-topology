/-
A cusp of a hyperbolic structure is a complete end.
-/
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Lemmas.DehnSurgeryCompleteness.DevelopingSection
import Canon.Lemmas.DehnSurgeryCompleteness.HoroballAction
import Canon.Lemmas.Hyperbolic.CuspSlope

/-!
# A cusp of a hyperbolic structure is a complete end

Let `P` be a hyperbolic structure on a space with a complete hyperbolic structure.  If the
developing map of `P` sends a neighbourhood of an end bijectively onto a horoball, it has a section
over this horoball, and the height of the developed points tends to infinity along the end.  So a
short path that starts deep in this neighbourhood develops into the horoball, and the section gives
a lift of the path: the points near its start lie in a compact set.  Hence the Cauchy sequences for
the distance of `P` in a smaller neighbourhood of the end converge.

## Main definition

* `ComparisonTheorems.CompleteEnd.IsCuspSection P g k T ψ`: the map `ψ` is such a section.

## Main results

* `ComparisonTheorems.CompleteEnd.exists_isCuspSection`: the section exists.
* `ComparisonTheorems.CompleteEnd.IsCuspSection.exists_shift`: the holonomies are independent
  translations along the horoball.
* `ComparisonTheorems.CompleteEnd.IsCuspSection.exists_forall_lt_inv_smul_dev_t`: the developed points
  tend to the centre of the horoball along the end.
* `ComparisonTheorems.CompleteEnd.exists_tendsto_of_isCuspEnd`: a cusp is a complete end.
-/

open Filter Set Topology
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

namespace ComparisonTheorems.CompleteEnd

/-- Let two isometries be independent translations in the coordinate `g`.  Then some compact set
meets the orbit of every point between two heights. -/
theorem exists_isCompact_forall_exists_zpow_mem
    {m l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {g : SL(2, ℂ)} {a b : ℂ}
    (hab : LinearIndependent ℝ ![a, b]) (hm : ∀ p, m (g • p) = g • shift a p)
    (hl : ∀ p, l (g • p) = g • shift b p) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    ∃ K : Set Hyperbolic.UpperHalfSpace, IsCompact K ∧ (∀ p ∈ K, (g⁻¹ • p).t ∈ Icc c d) ∧
      ∀ p, (g⁻¹ • p).t ∈ Icc c d → ∃ x y : ℤ, (m ^ x * l ^ y) p ∈ K := by
  refine ⟨_, (isCompact_setOf_norm_z_le_and_t_mem_Icc (‖a‖ + ‖b‖) hc d).image
    (moebius g).continuous, ?_, fun p hp => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [moebius_apply, inv_smul_smul]
    exact hp.2
  · obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨_, smul_inv_smul g p⟩
    rw [inv_smul_smul] at hp
    obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le hab q.z
    refine ⟨-x, -y, shift ((-x : ℤ) * a + (-y : ℤ) * b) q, ⟨?_, hp⟩,
      (zpow_mul_zpow_apply_smul hm hl (-x) (-y) q).symm⟩
    refine le_trans (le_of_eq (congrArg norm ?_)) hxy
    show q.z + ((-x : ℤ) * a + (-y : ℤ) * b) = _
    push_cast
    ring

/-- A continuous function that is invariant under two independent translations is bounded between
two heights. -/
theorem exists_forall_le_of_invariant {f : Hyperbolic.UpperHalfSpace → ℝ} (hf : Continuous f)
    {m l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {g : SL(2, ℂ)} {a b : ℂ}
    (hab : LinearIndependent ℝ ![a, b]) (hm : ∀ p, m (g • p) = g • shift a p)
    (hl : ∀ p, l (g • p) = g • shift b p) (hfm : ∀ p, f (m p) = f p) (hfl : ∀ p, f (l p) = f p)
    {c : ℝ} (hc : 0 < c) (d : ℝ) : ∃ M, ∀ p, (g⁻¹ • p).t ∈ Icc c d → f p ≤ M := by
  obtain ⟨K, hK, -, hcov⟩ := exists_isCompact_forall_exists_zpow_mem hab hm hl hc d
  obtain ⟨M, hM⟩ := (hK.image hf).bddAbove
  let H : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :=
    { carrier := {γ | ∀ p, f (γ p) = f p}
      mul_mem' := fun hx hy p => (hx _).trans (hy p)
      one_mem' := fun _ => rfl
      inv_mem' := fun {x} hx p => (hx _).symm.trans (congrArg f (x.apply_symm_apply p)) }
  refine ⟨M, fun p hp => ?_⟩
  obtain ⟨x, y, hxy⟩ := hcov p hp
  exact (H.mul_mem (H.zpow_mem hfm x) (H.zpow_mem hfl y) p).symm.trans_le (hM ⟨_, hxy, rfl⟩)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {m l : S.Γ} {g : SL(2, ℂ)}
  {a b : ℂ} {P : DevelopingPair S.homeomorph}

/-- The map `ψ` inverts the developing map of `P` over the horoball with coordinate `k`, and its
values there are the points above the height `T`, in the coordinate `g`, that develop into this
horoball. -/
structure IsCuspSection (P : DevelopingPair S.homeomorph) (g k : SL(2, ℂ)) (T : ℝ)
    (ψ : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace) : Prop where
  continuousOn : ContinuousOn ψ (horoball k)
  dev_apply : ∀ q ∈ horoball k, P.dev (ψ q) = q
  lt_t : ∀ q ∈ horoball k, T < (g⁻¹ • ψ q).t
  apply_dev : ∀ p, T < (g⁻¹ • p).t → P.dev p ∈ horoball k → ψ (P.dev p) = p

/-- If the developing map sends a neighbourhood of an end bijectively onto a horoball, it has a
section over a smaller horoball, which the holonomies keep. The values of the section lie above any
given height. -/
theorem exists_isCuspSection (hab : LinearIndependent ℝ ![a, b])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (g • p) =
      g • shift a p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (g • p) =
      g • shift b p)
    (h : P.IsCuspEnd m l) (T₀ : ℝ) :
    ∃ (k : SL(2, ℂ)) (ψ : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace) (T : ℝ), 0 < T ∧
      T₀ ≤ T ∧ P.hol m '' horoball k = horoball k ∧ P.hol l '' horoball k = horoball k ∧
      IsCuspSection P g k T ψ := by
  obtain ⟨g₁, g₂, k, N, h2, h1, hNm, hNl, hinj, himg⟩ := h
  have ha : a ≠ 0 := hab.ne_zero 0
  -- the set `N` lies above some height and contains all points above another height
  obtain ⟨T₂, hT₂0, hT₀, hT₂⟩ : ∃ T₂ ≥ 0, T₀ ≤ T₂ ∧
      ∀ p : Hyperbolic.UpperHalfSpace, T₂ < p.t → g • p ∈ horoball g₂ := by
    obtain ⟨T₂, hT₂0, hT₂⟩ := exists_forall_lt_t_smul_mem_horoball ha hm h2 h1 hNm
    exact ⟨max T₂ T₀, hT₂0.trans (le_max_left _ _), le_max_right _ _,
      fun p hp => hT₂ p ((le_max_left _ _).trans_lt hp)⟩
  have hN : ∀ p, T₂ < (g⁻¹ • p).t → p ∈ N := fun p hp => h2 (by simpa using hT₂ _ hp)
  obtain ⟨T₁, hT₁0, hT₁⟩ : ∃ T₁ > 0, ∀ p ∈ N, T₁ ≤ (g⁻¹ • p).t := by
    have hc := lower_left_eq_zero_of_forall_shift_mem_horoball ha
      (y := Hyperbolic.UpperHalfSpace.mk 0 (T₂ + 1) (by linarith)) fun n =>
        h1 (h2 (hT₂ _ (lt_add_one T₂)))
    have hd := diag_mul_eq_one_of_lower_left_eq_zero _ hc
    have hpos : 0 < Complex.normSq ((g₁⁻¹ * g) 0 0) := Complex.normSq_pos.2 fun h0 => by
      rw [h0, zero_mul] at hd
      exact zero_ne_one hd
    refine ⟨(Complex.normSq ((g₁⁻¹ * g) 0 0))⁻¹, inv_pos.2 hpos, fun p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := h1 hp
    have e : q = (g₁⁻¹ * g) • g⁻¹ • g₁ • q := by rw [mul_smul, smul_inv_smul, inv_smul_smul]
    have hq' : 1 < q.t := hq
    rw [e, smul_t_of_lower_left_eq_zero _ hc] at hq'
    exact (inv_le_iff_one_le_mul₀' hpos).2 hq'.le
  -- the holonomies keep the heights over the centre of the horoball
  have hhol : ∀ γ : S.Γ, (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) '' N = N →
      P.hol γ '' horoball k = horoball k := fun γ hγ => by
    rw [← himg, image_image, ← image_congr fun q _ => P.dev_apply γ q,
      ← image_image P.dev fun q => γ • q]
    exact congrArg _ hγ
  have hum := inv_smul_apply_t_of_image_horoball (hhol m hNm)
  have hul := inv_smul_apply_t_of_image_horoball (hhol l hNl)
  have ht : Continuous fun q : Hyperbolic.UpperHalfSpace => (k⁻¹ • q).t :=
    (continuous_snd.comp continuous_coords).comp (moebius k⁻¹).continuous
  obtain ⟨M, hM⟩ := exists_forall_le_of_invariant (ht.comp P.continuous_dev) hab hm hl
    (fun p => (congrArg (fun q => (k⁻¹ • q).t) (P.dev_apply m p)).trans (hum _))
    (fun p => (congrArg (fun q => (k⁻¹ • q).t) (P.dev_apply l p)).trans (hul _)) hT₁0 (T₂ + 1)
  -- so the points of `N` that develop above the height `c` lie above the height `T₂ + 1`
  have hc : 0 < max M 1 := one_pos.trans_le (le_max_right M 1)
  have hmem : ∀ q, q ∈ horoball (k * dilationMatrix (max M 1) hc) ↔ max M 1 < (k⁻¹ • q).t :=
    fun q => by
      rw [horoball_mul_dilationMatrix]
      exact mem_smul_set_iff_inv_smul_mem
  have hψ : ∀ q ∈ horoball (k * dilationMatrix (max M 1) hc),
      Function.invFunOn P.dev N q ∈ N ∧ P.dev (Function.invFunOn P.dev N q) = q := fun q hq => by
    have h : ∃ p ∈ N, P.dev p = q := by
      have : q ∈ horoball k := ⟨k⁻¹ • q, (le_max_right M 1).trans_lt ((hmem q).1 hq),
        smul_inv_smul k q⟩
      rwa [← himg] at this
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hhigh : ∀ q ∈ horoball (k * dilationMatrix (max M 1) hc),
      T₂ + 1 < (g⁻¹ • Function.invFunOn P.dev N q).t := fun q hq => by
    by_contra hle
    have h := hM _ ⟨hT₁ _ (hψ q hq).1, not_lt.1 hle⟩
    rw [Function.comp_apply, (hψ q hq).2] at h
    exact (((le_max_left M 1).trans_lt ((hmem q).1 hq))).not_ge h
  have himage : ∀ {γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace},
      (∀ q, (k⁻¹ • γ q).t = (k⁻¹ • q).t) → γ '' horoball (k * dilationMatrix (max M 1) hc) =
        horoball (k * dilationMatrix (max M 1) hc) := fun {γ} hγ => by
    refine Subset.antisymm (image_subset_iff.2 fun q hq => ?_) fun q hq =>
      ⟨γ.symm q, ?_, γ.apply_symm_apply q⟩
    · rw [mem_preimage, hmem, hγ]
      exact (hmem q).1 hq
    · rw [hmem, ← hγ, γ.apply_symm_apply]
      exact (hmem q).1 hq
  refine ⟨_, Function.invFunOn P.dev N, T₂ + 1, by linarith, by linarith, himage hum, himage hul,
    fun q hq => ?_, fun q hq => (hψ q hq).2, hhigh, fun p hp hq => ?_⟩
  · have hg : Continuous fun q : Hyperbolic.UpperHalfSpace => (g⁻¹ • q).t :=
      (continuous_snd.comp continuous_coords).comp (moebius g⁻¹).continuous
    refine tendsto_def.2 fun V hV => ?_
    have h := (Checks.MetricCompleteness.isLocalHomeomorph_dev P).isOpenMap.image_mem_nhds
      (inter_mem hV ((isOpen_lt continuous_const hg).mem_nhds (hhigh q hq)))
    rw [(hψ q hq).2] at h
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with q' ⟨x, hx, hxq⟩ hq'
    have e : Function.invFunOn P.dev N q' = x :=
      hinj (hψ q' hq').1 (hN x ((lt_add_one T₂).trans hx.2)) ((hψ q' hq').2.trans hxq.symm)
    exact mem_preimage.2 (e ▸ hx.1)
  · exact hinj (hψ _ hq).1 (hN p ((lt_add_one T₂).trans hp)) (hψ _ hq).2

namespace IsCuspSection

variable {k : SL(2, ℂ)} {ψ : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace} {T : ℝ}

/-- The elements of the group of the cusp keep the heights. -/
theorem zpow_mul_zpow_smul_t
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (g • p) =
      g • shift a p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (g • p) =
      g • shift b p) (i j : ℤ) (p : Hyperbolic.UpperHalfSpace) :
    (g⁻¹ • (m ^ i * l ^ j) • p).t = (g⁻¹ • p).t := by
  obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨_, smul_inv_smul g p⟩
  have e : (m ^ i * l ^ j) • g • q = g • shift (i * a + j * b) q :=
    zpow_mul_zpow_apply_smul hm hl i j q
  rw [e, inv_smul_smul, inv_smul_smul]
  rfl

/-- A covering transformation that keeps the heights acts on the section as its holonomy does on the
horoball. -/
theorem apply_hol (h : IsCuspSection P g k T ψ) {γ : S.Γ}
    (hγ : ∀ p : Hyperbolic.UpperHalfSpace, (g⁻¹ • γ • p).t = (g⁻¹ • p).t)
    {q : Hyperbolic.UpperHalfSpace} (hq : q ∈ horoball k) (hγq : P.hol γ q ∈ horoball k) :
    ψ (P.hol γ q) = γ • ψ q := by
  have e : P.dev (γ • ψ q) = P.hol γ q := by rw [P.dev_apply, h.dev_apply q hq]
  rw [← e] at hγq ⊢
  exact h.apply_dev _ (by rw [hγ]; exact h.lt_t q hq) hγq

/-- The holonomies are independent translations along the horoball. -/
theorem exists_shift (h : IsCuspSection P g k T ψ) (hab : LinearIndependent ℝ ![a, b])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (g • p) =
      g • shift a p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (g • p) =
      g • shift b p)
    (hkm : P.hol m '' horoball k = horoball k) (hkl : P.hol l '' horoball k = horoball k) :
    ∃ w₁ w₂ : ℂ, LinearIndependent ℝ ![w₁, w₂] ∧ (∀ p, P.hol m (k • p) = k • shift w₁ p) ∧
      ∀ p, P.hol l (k • p) = k • shift w₂ p := by
  have hol : ∀ (n : ℤ × ℤ) q, (P.hol m ^ n.1 * P.hol l ^ n.2) q = P.hol (m ^ n.1 * l ^ n.2) q :=
    fun n q => by rw [map_mul, map_zpow, map_zpow]
  have hequiv : ∀ (n : ℤ × ℤ), ∀ q ∈ horoball k, (P.hol m ^ n.1 * P.hol l ^ n.2) q ∈ horoball k →
      ψ ((P.hol m ^ n.1 * P.hol l ^ n.2) q) = (m ^ n.1 * l ^ n.2) • ψ q := fun n q hq hnq => by
    rw [hol] at hnq ⊢
    exact h.apply_hol (zpow_mul_zpow_smul_t hm hl n.1 n.2) hq hnq
  have hne : ∀ (n n' : ℤ × ℤ) (p : Hyperbolic.UpperHalfSpace),
      (m ^ n.1 * l ^ n.2) • p = (m ^ n'.1 * l ^ n'.2) • p → n = n' := fun n n' p h => by
    obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨_, smul_inv_smul g p⟩
    have h1 : g • shift (n.1 * a + n.2 * b) q = g • shift (n'.1 * a + n'.2 * b) q :=
      (zpow_mul_zpow_apply_smul hm hl n.1 n.2 q).symm.trans
        (h.trans (zpow_mul_zpow_apply_smul hm hl n'.1 n'.2 q))
    have h2 : q.z + (n.1 * a + n.2 * b) = q.z + (n'.1 * a + n'.2 * b) :=
      congrArg Hyperbolic.UpperHalfSpace.z (smul_left_cancel g h1)
    have h3 := LinearIndependent.pair_iff.1 hab (n.1 - n'.1) (n.2 - n'.2) (by
      simp only [Complex.real_smul]
      push_cast
      linear_combination h2)
    exact Prod.ext (by exact_mod_cast sub_eq_zero.1 h3.1) (by exact_mod_cast sub_eq_zero.1 h3.2)
  have hml : m * l = l * m := Subtype.ext (commute_of_shift hm hl).eq
  refine exists_shift_shift_of_horoball hkm hkl (by rw [← map_mul, hml, map_mul])
    (fun i j q hq hfix => ?_) fun K hKk hK => ?_
  · have h1 := hequiv (i, j) q hq (hfix.symm ▸ hq)
    rw [hfix] at h1
    have h2 := hne (i, j) 0 (ψ q) (h1.symm.trans (by simp))
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  · set o := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
    obtain ⟨r, hr⟩ :=
      (hK.image_of_continuousOn (h.continuousOn.mono hKk)).isBounded.subset_closedBall o
    let F : ℤ × ℤ → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace := fun n =>
      ((m ^ n.1 * l ^ n.2 : S.Γ) : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    have hF : Function.Injective F := fun n n' h => hne n n' o (DFunLike.congr_fun h o)
    refine ((S.properlyDiscontinuous o r).preimage hF.injOn).subset ?_
    rintro n ⟨_, ⟨q, hq, rfl⟩, hnq⟩
    have h := hr (mem_image_of_mem ψ hnq)
    rw [hequiv n q (hKk hq) (hKk hnq)] at h
    exact ⟨SetLike.coe_mem _, _, mem_image_of_mem _ (hr (mem_image_of_mem ψ hq)), h⟩

/-- **A cusp develops to a cusp.** The height of the developed point tends to infinity with the
height over the cusp. -/
theorem exists_forall_lt_inv_smul_dev_t (h : IsCuspSection P g k T ψ)
    (hab : LinearIndependent ℝ ![a, b])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (g • p) =
      g • shift a p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (g • p) =
      g • shift b p) (hT : 0 < T)
    (hkm : P.hol m '' horoball k = horoball k) (hkl : P.hol l '' horoball k = horoball k) (C : ℝ) :
    ∃ T' ≥ T, ∀ p, T' < (g⁻¹ • p).t → C < (k⁻¹ • P.dev p).t := by
  have hmem : ∀ q, q ∈ horoball k ↔ 1 < (k⁻¹ • q).t := fun q => mem_smul_set_iff_inv_smul_mem
  have hg : Continuous fun q : Hyperbolic.UpperHalfSpace => (g⁻¹ • q).t :=
    (continuous_snd.comp continuous_coords).comp (moebius g⁻¹).continuous
  have hk : Continuous fun q : Hyperbolic.UpperHalfSpace => (k⁻¹ • q).t :=
    (continuous_snd.comp continuous_coords).comp (moebius k⁻¹).continuous
  obtain ⟨w₁, w₂, hw, hw₁, hw₂⟩ := h.exists_shift hab hm hl hkm hkl
  -- the points of one height of the horoball are mapped below some height
  have hc1 : 1 < max C 1 + 1 := (le_max_right C 1).trans_lt (lt_add_one _)
  obtain ⟨K, hK, hKc, hcov⟩ := exists_isCompact_forall_exists_zpow_mem hw hw₁ hw₂
    (one_pos.trans hc1) (max C 1 + 1)
  have hKk : K ⊆ horoball k := fun q hq => (hmem q).2 (hc1.trans_le (hKc q hq).1)
  obtain ⟨T₃, hT₃⟩ :=
    ((hK.image_of_continuousOn (h.continuousOn.mono hKk)).image hg).bddAbove
  have hlevel : ∀ p, T < (g⁻¹ • p).t → (k⁻¹ • P.dev p).t = max C 1 + 1 → (g⁻¹ • p).t ≤ T₃ :=
    fun p hp hpc => by
      have hpk : P.dev p ∈ horoball k := (hmem _).2 (hc1.trans_eq hpc.symm)
      obtain ⟨x, y, hxy⟩ := hcov (P.dev p) ⟨hpc.ge, hpc.le⟩
      rw [← map_zpow, ← map_zpow, ← map_mul] at hxy
      have h1 := hT₃ ⟨_, mem_image_of_mem ψ hxy, rfl⟩
      rw [h.apply_hol (zpow_mul_zpow_smul_t hm hl x y) hpk (hKk hxy), h.apply_dev p hp hpk] at h1
      exact (zpow_mul_zpow_smul_t hm hl x y p).symm.trans_le h1
  -- above this height the developed points lie above or below the given height
  obtain ⟨M, hM⟩ := exists_forall_le_of_invariant (hk.comp P.continuous_dev) hab hm hl
    (fun p => (congrArg (fun q => (k⁻¹ • q).t) (P.dev_apply m p)).trans
      (inv_smul_apply_t_of_image_horoball hkm _))
    (fun p => (congrArg (fun q => (k⁻¹ • q).t) (P.dev_apply l p)).trans
      (inv_smul_apply_t_of_image_horoball hkl _)) hT (max T₃ T)
  refine ⟨max T₃ T, le_max_right T₃ T, fun p hp => ?_⟩
  by_contra hpC
  -- some points above each height of the horoball are developed to points above the given height
  have hs : 0 < max M (max C 1 + 1) + 1 := by
    linarith [le_max_right M (max C 1 + 1)]
  have hq : (k⁻¹ • k • Hyperbolic.UpperHalfSpace.mk 0 _ hs).t = max M (max C 1 + 1) + 1 := by
    rw [inv_smul_smul]
    rfl
  have hqk : k • Hyperbolic.UpperHalfSpace.mk 0 _ hs ∈ horoball k := (hmem _).2 (by
    rw [hq]
    linarith [le_max_right M (max C 1 + 1)])
  have hqT : max T₃ T < (g⁻¹ • ψ (k • Hyperbolic.UpperHalfSpace.mk 0 _ hs)).t := by
    by_contra hle
    have h1 := hM _ ⟨(h.lt_t _ hqk).le, not_lt.1 hle⟩
    rw [Function.comp_apply, h.dev_apply _ hqk, hq] at h1
    linarith [le_max_left M (max C 1 + 1)]
  have hpre : IsPreconnected {p : Hyperbolic.UpperHalfSpace | max T₃ T < (g⁻¹ • p).t} := by
    have h := isPreconnected_image_smul_setOf_lt_t g (hT.le.trans (le_max_right T₃ T))
    rwa [image_smul, ← preimage_smul_inv] at h
  obtain ⟨q, hqT', hqc⟩ := hpre.intermediate_value hp hqT (hk.comp P.continuous_dev).continuousOn
    (show max C 1 + 1 ∈ Icc _ _ from ⟨by
      rw [Function.comp_apply]
      linarith [le_max_left C 1], by
      rw [Function.comp_apply, h.dev_apply _ hqk, hq]
      linarith [le_max_right M (max C 1 + 1)]⟩)
  exact (hlevel q ((le_max_right T₃ T).trans_lt hqT') hqc).not_gt ((le_max_left T₃ T).trans_lt hqT')

end IsCuspSection

/-- **A cusp is a complete end.** If the developing map of a hyperbolic structure sends a
neighbourhood of an end bijectively onto a horoball, then this end has a neighbourhood, the image of
an invariant set between two horoballs, in which every Cauchy sequence for the distance of the
structure converges in the manifold. -/
theorem exists_tendsto_of_isCuspEnd (hS : S.IsCuspGenerators m l) (h : P.IsCuspEnd m l) :
    ∃ (g₁ g₂ : SL(2, ℂ)) (N : Set Hyperbolic.UpperHalfSpace), horoball g₂ ⊆ N ∧ N ⊆ horoball g₁ ∧
      (m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) '' N = N ∧
      (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) '' N = N ∧
      ∀ u : ℕ → X, (∀ n, u n ∈ S.proj '' N) →
        (∀ ε > 0, ∃ n, ∀ i ≥ n, ∀ j ≥ n, P.hyperbolicEDist (u i) (u j) < ε) →
          ∃ x, Tendsto u atTop (𝓝 x) := by
  obtain ⟨g, a, b, hab, hm, hl, -⟩ := hS
  obtain ⟨k, ψ, T, hT, -, hkm, hkl, hψ⟩ := exists_isCuspSection hab hm hl h 0
  obtain ⟨T', hT', hhigh⟩ :=
    hψ.exists_forall_lt_inv_smul_dev_t hab hm hl hT hkm hkl (Real.exp 1)
  have hN := horoball_mul_dilationMatrix g T' (hT.trans_le hT')
  refine ⟨_, _, _, hN.subset, hN.ge, image_smul_setOf_t_mem_of_shift hm (Ioi T'),
    image_smul_setOf_t_mem_of_shift hl (Ioi T'), fun u hu hcauchy => ?_⟩
  obtain ⟨n, hn⟩ := hcauchy (ENNReal.ofReal 1) (ENNReal.ofReal_pos.2 one_pos)
  obtain ⟨p, hp, hpn⟩ := hu n
  have hp : T' < (g⁻¹ • p).t := mem_smul_set_iff_inv_smul_mem.1 hp
  have hball : Metric.closedBall (P.dev p) 1 ⊆ horoball k := fun q hq => by
    refine mem_smul_set_iff_inv_smul_mem.2 (show 1 < (k⁻¹ • q).t from ?_)
    have h1 := t_le_mul_exp_dist (k⁻¹ • P.dev p) (k⁻¹ • q)
    rw [dist_smul] at h1
    have h2 : Real.exp (dist (P.dev p) q) ≤ Real.exp 1 :=
      Real.exp_le_exp.2 (Metric.mem_closedBall'.1 hq)
    exact lt_of_mul_lt_mul_right (((one_mul _).trans_lt (hhigh p hp)).trans_le
      (h1.trans (mul_le_mul_of_nonneg_left h2 (UpperHalfSpace.t_pos _).le))) (Real.exp_pos 1).le
  refine exists_tendsto_of_isCompact P (((isCompact_closedBall (P.dev p) 1).image_of_continuousOn
    (hψ.continuousOn.mono hball)).image P.isQuotientCoveringMap_proj.continuous) hcauchy
    (eventually_atTop.2 ⟨n, fun i hi => ?_⟩)
  have hi := hn n le_rfl i hi
  rw [← hpn] at hi
  obtain ⟨q, hq, hqi⟩ := exists_mem_ball_of_hyperbolicEDist_lt P (p := P.dev p)
    (hψ.continuousOn.mono (Metric.ball_subset_closedBall.trans hball))
    (fun q hq => hψ.dev_apply q (hball (Metric.ball_subset_closedBall hq))) (y := u i) (by
      rw [hψ.apply_dev p (hT'.trans_lt hp) (hball (Metric.mem_closedBall_self zero_le_one))]
      exact hi)
  exact ⟨_, mem_image_of_mem _ (Metric.ball_subset_closedBall hq), hqi⟩

end ComparisonTheorems.CompleteEnd
