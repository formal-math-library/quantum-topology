/-
Homeomorphisms of the plane which hold discs fixed, and the squeeze between different radii.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.CutOff
import Canon.Lemmas.Teichmuller.Penner.IsotopyEnds
import Canon.Topology.IsotopyClasses
import Canon.Surface.MappingClassGroup

/-!
# Holding discs

The homeomorphisms of the plane which fix the outside of the disc of radius `R` and closed discs
of radius `r` about the points `p i` form the group `Homeomorph.fixing (heldSet p R r)`.  A radial
squeeze near each point compares the groups of two radii: isotopy holding small discs implies
isotopy holding large ones.

## Main definitions

* `BordismPresentation.GenusZero.heldSet`: the set held fixed.

## Main results

* `BordismPresentation.GenusZero.exists_squeeze`: the squeeze.
* `BordismPresentation.GenusZero.isotopicThrough_heldSet_of_le`: the comparison.
-/

open Set Metric Function unitInterval Homeomorph
open scoped Topology

noncomputable section

namespace BordismPresentation.GenusZero

variable {ι : Type*} (p : ι → ℂ) (R r : ℝ)

/-- The outside of the disc of radius `R` with the closed discs of radius `r` about the `p i`. -/
def heldSet : Set ℂ :=
  (ball 0 R)ᶜ ∪ ⋃ i, closedBall (p i) r

variable {p R r}

/-- Membership in the held set. -/
theorem mem_heldSet {z : ℂ} : z ∈ heldSet p R r ↔ R ≤ ‖z‖ ∨ ∃ i, ‖z - p i‖ ≤ r := by
  simp [heldSet, dist_eq_norm]

/-- The held set grows with the radius of the discs. -/
theorem heldSet_mono {δ : ℝ} (h : δ ≤ r) : heldSet p R δ ⊆ heldSet p R r :=
  union_subset_union_right _ (iUnion_mono fun _ => closedBall_subset_closedBall h)

/-- The factor of the squeeze carrying radius `ρ` to radius `r`, trivial from radius `s` on. -/
def squeezeFactor (ρ r s x : ℝ) : ℝ :=
  (r + (s - r) / (s - ρ) * (max ρ (min s x) - ρ)) / max ρ (min s x)

variable {ρ s x : ℝ}

/-- Up to `ρ` the squeeze is the scaling by `r / ρ`. -/
theorem squeezeFactor_of_le (hρs : ρ ≤ s) (hx : x ≤ ρ) : squeezeFactor ρ r s x = r / ρ := by
  simp [squeezeFactor, min_eq_right (hx.trans hρs), max_eq_left hx]

/-- From `s` on the squeeze is trivial. -/
theorem squeezeFactor_of_ge (hρ : 0 < ρ) (hρs : ρ < s) (hx : s ≤ x) :
    squeezeFactor ρ r s x = 1 := by
  have h : s - ρ ≠ 0 := by linarith
  rw [squeezeFactor, min_eq_left hx, max_eq_right hρs.le, div_mul_cancel₀ _ h, add_sub_cancel,
    div_self (by linarith)]

/-- The squeeze factor is positive. -/
theorem squeezeFactor_pos (hρ : 0 < ρ) (hρs : ρ < s) (hr : 0 < r) (hrs : r < s) :
    0 < squeezeFactor ρ r s x := by
  have h : 0 ≤ (s - r) / (s - ρ) * (max ρ (min s x) - ρ) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (sub_nonneg.2 (le_max_left _ _))
  exact div_pos (by linarith) (hρ.trans_le (le_max_left _ _))

/-- The squeezes back and forth cancel. -/
theorem squeezeFactor_mul (hρ : 0 < ρ) (hρs : ρ < s) (hr : 0 < r) (hrs : r < s) :
    squeezeFactor r ρ s (squeezeFactor ρ r s x * x) * squeezeFactor ρ r s x = 1 := by
  rcases le_or_gt x ρ with h1 | h1
  · rw [squeezeFactor_of_le hρs.le h1, squeezeFactor_of_le hrs.le]
    · field_simp
    · rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
      exact mul_le_mul_of_nonneg_left h1 hr.le
  rcases le_or_gt s x with h2 | h2
  · rw [squeezeFactor_of_ge hρ hρs h2, one_mul, squeezeFactor_of_ge hr hrs h2, mul_one]
  have hm : max ρ (min s x) = x := by rw [min_eq_right h2.le, max_eq_right h1.le]
  have hv : squeezeFactor ρ r s x * x = r + (s - r) / (s - ρ) * (x - ρ) := by
    rw [squeezeFactor, hm, div_mul_cancel₀ _ (hρ.trans h1).ne']
  have hv1 : r ≤ r + (s - r) / (s - ρ) * (x - ρ) :=
    le_add_of_nonneg_right (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith))
  have hv2 : r + (s - r) / (s - ρ) * (x - ρ) ≤ s := by
    have : (s - r) / (s - ρ) * (x - ρ) ≤ s - r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  rw [hv, squeezeFactor, squeezeFactor, hm, min_eq_right hv2, max_eq_right hv1]
  have h3 : s - ρ ≠ 0 := by linarith
  have h4 : s - r ≠ 0 := by linarith
  have h6 : ρ + (s - ρ) / (s - r) * (r + (s - r) / (s - ρ) * (x - ρ) - r) = x := by
    rw [add_sub_cancel_left]
    field_simp
    ring
  rw [h6]
  generalize hw : r + (s - r) / (s - ρ) * (x - ρ) = w at hv1
  rw [div_mul_div_comm, mul_comm x w, div_self (mul_ne_zero (by linarith) (by linarith))]

/-- The squeeze about `a`. -/
def squeezeMap (a : ℂ) (ρ r s : ℝ) (z : ℂ) : ℂ :=
  a + squeezeFactor ρ r s ‖z - a‖ • (z - a)

/-- The squeeze followed by the reverse squeeze is the identity. -/
theorem squeezeMap_squeezeMap (hρ : 0 < ρ) (hρs : ρ < s) (hr : 0 < r) (hrs : r < s) (a z : ℂ) :
    squeezeMap a r ρ s (squeezeMap a ρ r s z) = z := by
  simp only [squeezeMap, add_sub_cancel_left]
  rw [norm_smul, Real.norm_of_nonneg (squeezeFactor_pos hρ hρs hr hrs).le, smul_smul,
    squeezeFactor_mul hρ hρs hr hrs, one_smul, add_sub_cancel]

/-- A squeeze varying continuously is a continuous family. -/
theorem continuous_squeezeMap {T : Type*} [TopologicalSpace T] {f g : T → ℝ} (a : ℂ)
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ t, 0 < f t) (hfs : ∀ t, f t < s) :
    Continuous fun q : T × ℂ => squeezeMap a (f q.1) (g q.1) s q.2 := by
  unfold squeezeMap squeezeFactor
  have hf' : Continuous fun q : T × ℂ => f q.1 := hf.comp continuous_fst
  have hg' : Continuous fun q : T × ℂ => g q.1 := hg.comp continuous_fst
  have hn : Continuous fun q : T × ℂ => max (f q.1) (min s ‖q.2 - a‖) :=
    hf'.max (continuous_const.min (continuous_snd.sub continuous_const).norm)
  refine continuous_const.add ((Continuous.div ?_ hn fun q => ?_).smul
    (continuous_snd.sub continuous_const))
  · refine hg'.add (Continuous.mul (Continuous.div (continuous_const.sub hg')
      (continuous_const.sub hf') fun q => ?_) (hn.sub hf'))
    exact (sub_pos.2 (hfs q.1)).ne'
  · exact ((hf0 q.1).trans_le (le_max_left _ _)).ne'

/-- A squeeze is a homeomorphism. -/
theorem exists_squeezeHomeo (hρ : 0 < ρ) (hρs : ρ < s) (hr : 0 < r) (hrs : r < s) (a : ℂ) :
    ∃ Φ : ℂ ≃ₜ ℂ, ∀ z, Φ z = squeezeMap a ρ r s z := by
  have hc : ∀ u v : ℝ, 0 < u → u < s → Continuous (squeezeMap a u v s) := by
    intro u v hu hus
    have hj : Continuous (fun q : ℝ × ℂ => squeezeMap a ((fun _ : ℝ => u) q.1)
        ((fun _ : ℝ => v) q.1) s q.2) :=
      continuous_squeezeMap a (f := fun _ : ℝ => u) (g := fun _ : ℝ => v) continuous_const
        continuous_const (fun _ => hu) (fun _ => hus)
    have hp : Continuous (fun z : ℂ => ((0 : ℝ), z)) := continuous_const.prodMk continuous_id
    simpa only [comp_def] using hj.comp hp
  exact ⟨{ toFun := squeezeMap a ρ r s
           invFun := squeezeMap a r ρ s
           left_inv := squeezeMap_squeezeMap hρ hρs hr hrs a
           right_inv := squeezeMap_squeezeMap hr hrs hρ hρs a
           continuous_toFun := hc ρ r hρ hρs
           continuous_invFun := hc r ρ hr hrs }, fun _ => rfl⟩

/-- **The squeeze.**  For radii `δ ≤ r < s` with the discs of radius `s` pairwise disjoint inside
the disc of radius `R` there is a continuous family of homeomorphisms, fixed outside those discs,
which translates to each other the same radial maps at all points; its stage `u` carries the disc
of radius `(1 - u) r + u δ` onto that of radius `r`, and its first stage is the identity. -/
theorem exists_squeeze [Fintype ι] {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hrs : r < s)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (p i) s) (closedBall (p j) s))
    (hin : ∀ i, closedBall (p i) s ⊆ ball 0 R) :
    ∃ q : I → ℂ ≃ₜ ℂ, Continuous (fun x : I × ℂ => q x.1 x.2) ∧
      Continuous (fun x : I × ℂ => (q x.1).symm x.2) ∧ q 0 = 1 ∧
      (∀ u, q u ∈ fixing (ball (0 : ℂ) R)ᶜ) ∧
      ∀ u i, ∀ z ∈ closedBall (p i) s, q u z = squeezeMap (p i) ((1 - u) * r + u * δ) r s z := by
  have hρ : ∀ u : I, 0 < (1 - (u : ℝ)) * r + u * δ ∧ (1 - (u : ℝ)) * r + u * δ < s := by
    intro u
    constructor
    · have h1 : δ ≤ (1 - (u : ℝ)) * r + u * δ := by nlinarith [u.2.1, u.2.2]
      linarith
    · nlinarith [u.2.1, u.2.2]
  have hr : 0 < r := hδ.trans_le hδr
  have hc : ∀ a : ℂ, Continuous fun x : I × ℂ =>
      squeezeMap a ((1 - (x.1 : ℝ)) * r + x.1 * δ) r s x.2 := fun a =>
    continuous_squeezeMap a (f := fun u : I => (1 - (u : ℝ)) * r + u * δ) (g := fun _ => r)
      (by fun_prop) continuous_const (fun u => (hρ u).1) fun u => (hρ u).2
  have hc' : ∀ a : ℂ, Continuous fun x : I × ℂ =>
      squeezeMap a r ((1 - (x.1 : ℝ)) * r + x.1 * δ) s x.2 := fun a =>
    continuous_squeezeMap a (f := fun _ : I => r) (g := fun u : I => (1 - (u : ℝ)) * r + u * δ)
      continuous_const (by fun_prop) (fun _ => hr) fun _ => hrs
  have hΦ : ∀ (i : ι) (u : I), ∃ Φ : ℂ ≃ₜ ℂ,
      ∀ z, Φ z = squeezeMap (p i) ((1 - (u : ℝ)) * r + u * δ) r s z :=
    fun i u => exists_squeezeHomeo (hρ u).1 (hρ u).2 hr hrs (p i)
  choose Φ hΦ using hΦ
  have hout : ∀ (i : ι) (u : I) (z : ℂ), s ≤ ‖z - p i‖ →
      squeezeMap (p i) ((1 - (u : ℝ)) * r + u * δ) r s z = z := fun i u z hz => by
    rw [squeezeMap, squeezeFactor_of_ge (hρ u).1 (hρ u).2 hz, one_smul, add_sub_cancel]
  obtain ⟨q, hqc, hq, hqo, hq1⟩ := exists_disjoint_family (T := I) (fun _ => p) s
    (fun _ i j hij => (hdisj hij).mono ball_subset_closedBall ball_subset_closedBall) Φ
    (fun i => by simpa only [hΦ] using hc (p i))
    fun i u z hz => (hΦ i u z).trans (hout i u z (by simpa [dist_eq_norm] using hz))
  refine ⟨q, hqc, Teichmuller.continuous_symm_family q hqc,
    hq1 0 fun i => Homeomorph.ext fun z => ?_,
    fun u z hz => hqo u z fun i h => hz (hin i (ball_subset_closedBall h)), fun u i z hz => ?_⟩
  · rw [hΦ]
    show _ = z
    rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, squeezeMap]
    have : squeezeFactor r r s ‖z - p i‖ = 1 := by
      rw [squeezeFactor, div_self (sub_pos.2 hrs).ne', one_mul, add_sub_cancel,
        div_self (hr.trans_le (le_max_left _ _)).ne']
    rw [this, one_smul, add_sub_cancel]
  · by_cases hzb : z ∈ ball (p i) s
    · exact (hq i u z hzb).trans (hΦ i u z)
    · have hzs : s ≤ ‖z - p i‖ := by simpa [dist_eq_norm] using hzb
      rw [hout i u z hzs]
      refine hqo u z fun j hj => ?_
      rcases eq_or_ne j i with rfl | hji
      · exact hzb hj
      · exact (hdisj hji).le_bot ⟨ball_subset_closedBall hj, hz⟩

/-- The conjugate by a stage of the squeeze of a map holding small discs holds the large ones. -/
theorem conj_mem_fixing_heldSet [Fintype ι] {δ κ : ℝ} {g q : ℂ ≃ₜ ℂ} (hκ : 0 < κ) (hκs : κ < s)
    (hr : 0 < r) (hrs : r < s) (hq : q ∈ fixing (ball (0 : ℂ) R)ᶜ)
    (hqs : ∀ i, ∀ z ∈ closedBall (p i) s, q z = squeezeMap (p i) κ r s z) (hκδ : κ ≤ δ)
    (hg : g ∈ fixing (heldSet p R δ)) : q * g * q⁻¹ ∈ fixing (heldSet p R r) := by
  intro z hz
  have key : q.symm z ∈ heldSet p R δ := by
    rcases hz with hz | hz
    · refine Or.inl ?_
      rwa [(inv_mem hq : q⁻¹ ∈ fixing (ball (0 : ℂ) R)ᶜ) z hz |>
        fun h => (show q.symm z = z from h)]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      rw [mem_closedBall_iff_norm] at hi
      set w := squeezeMap (p i) r κ s z with hw
      have hwn : ‖w - p i‖ ≤ κ := by
        rw [hw, squeezeMap, squeezeFactor_of_le hrs.le hi, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_pos hκ hr).le, div_mul_eq_mul_div, div_le_iff₀ hr]
        exact mul_le_mul_of_nonneg_left hi hκ.le
      have hqw : q w = z := by
        rw [hqs i w (mem_closedBall_iff_norm.2 (hwn.trans hκs.le)), hw,
          squeezeMap_squeezeMap hr hrs hκ hκs]
      refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
      rw [← hqw, q.symm_apply_apply, mem_closedBall_iff_norm]
      exact hwn.trans hκδ
  show q (g (q.symm z)) = z
  rw [hg _ key, q.apply_symm_apply]

/-- Members of the group of the large discs which are isotopic holding the small discs are
isotopic holding the large ones. -/
theorem isotopicThrough_heldSet_of_le [Fintype ι] {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hrs : r < s)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (p i) s) (closedBall (p j) s))
    (hin : ∀ i, closedBall (p i) s ⊆ ball 0 R) {g g' : ℂ ≃ₜ ℂ}
    (hg : g ∈ fixing (heldSet p R r)) (hg' : g' ∈ fixing (heldSet p R r))
    (h : IsotopicThrough (fixing (heldSet p R δ)) g g') :
    IsotopicThrough (fixing (heldSet p R r)) g g' := by
  obtain ⟨q, hqc, hqi, hq0, hqf, hqs⟩ := exists_squeeze hδ hδr hrs hdisj hin
  have hr : 0 < r := hδ.trans_le hδr
  have step : ∀ f ∈ fixing (heldSet p R r),
      IsotopicThrough (fixing (heldSet p R r)) f (q 1 * f * (q 1)⁻¹) := by
    intro f hf
    refine isotopicThrough_iff.2 ⟨⟨fun x => q x.1 (f ((q x.1).symm x.2)),
      hqc.comp (continuous_fst.prodMk (f.continuous.comp hqi))⟩, fun z => ?_, fun z => rfl,
      fun u => ⟨q u * f * (q u)⁻¹, ?_, fun z => rfl⟩⟩
    · show q 0 (f ((q 0).symm z)) = f z
      rw [hq0]
      rfl
    · exact conj_mem_fixing_heldSet (by nlinarith [u.2.1, u.2.2]) (by nlinarith [u.2.1, u.2.2])
        hr hrs (hqf u) (hqs u) (by nlinarith [u.2.1, u.2.2]) hf
  obtain ⟨G, hG0, hG1, hG⟩ := isotopicThrough_iff.1 h
  refine (step g hg).trans (IsotopicThrough.trans ?_ (step g' hg').symm)
  refine isotopicThrough_iff.2 ⟨⟨fun x => q 1 (G (x.1, (q 1).symm x.2)), by fun_prop⟩,
    fun z => by simp [hG0, Homeomorph.inv_def], fun z => by simp [hG1, Homeomorph.inv_def],
    fun u => ?_⟩
  obtain ⟨k, hk, hkG⟩ := hG u
  refine ⟨q 1 * k * (q 1)⁻¹,
    conj_mem_fixing_heldSet (κ := (1 - ((1 : I) : ℝ)) * r + ((1 : I) : ℝ) * δ)
    (by simpa using hδ) (by simp; linarith) hr hrs (hqf 1) (hqs 1) (by simp) hk, fun z => ?_⟩
  simp [hkG, Homeomorph.inv_def]

end BordismPresentation.GenusZero
