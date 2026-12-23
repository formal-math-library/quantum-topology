/-
The thick part of the two triangles cannot be stretched.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Comparison
import Canon.Lemmas.ComplementaryLemmas.Pinching.Expansion
import Canon.Lemmas.ComplementaryLemmas.Pinching.Orbits
import Mathlib.Topology.MetricSpace.Gluing

/-!
# No stretching of the thick part

The points of two ideal triangles that are close to at most one side form an infinite compact space.
So no homeomorphism of this space onto itself stretches all short distances by a factor greater than
one.

## Main results

* `Pinching.compactSpace_thickPoint`
* `Pinching.not_expanding`
-/

open Set Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- The points of two triangles that are close to at most one side. -/
abbrev ThickPoint (σ : ℝ) : Type := {x : Σ _ : Bool, triangle.chamber //
  ∀ i j, i ≠ j → σ ≤ triangle.height i x.2 ∨ σ ≤ triangle.height j x.2}

variable {σ : ℝ}

/-- The three heights of a point of the triangle. -/
theorem pairSum_height (z : ℍ) :
    pairSum (leftSide.height z) (bottomSide.height z) ((rightSide 0).height z) = 1 := by
  have := z.im_pos.ne'
  rw [height_leftSide, height_bottomSide, height_rightSide, pairSum]
  field_simp
  ring

/-- **The thick part is compact.** -/
theorem compactSpace_thickPoint (hσ : 0 < σ) : CompactSpace (ThickPoint σ) := by
  set K : Set ℍ := triangle.chamber ∩ ⋂ (i) (j) (_ : i ≠ j),
    {z | σ ≤ triangle.height i z} ∪ {z | σ ≤ triangle.height j z}
  have hK : ∀ z, z ∈ K ↔ z ∈ triangle.chamber ∧
      ∀ i j, i ≠ j → σ ≤ triangle.height i z ∨ σ ≤ triangle.height j z := fun z => by
    simp only [K, mem_inter_iff, mem_iInter]
    rfl
  have hclosed : IsClosed K := triangle.isClosed_chamber.inter <| isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (triangle.continuous_height i)).union
        (isClosed_le continuous_const (triangle.continuous_height j))
  have hbound : ∀ z ∈ K, ∀ i, 0 ≤ triangle.height i z ∧ triangle.height i z * σ ≤ 1 := by
    intro z hz
    obtain ⟨hz0, hz⟩ := (hK z).1 hz
    obtain ⟨h1, h2, h3⟩ := thick_triangle_iff.1 hz
    obtain ⟨ha, hb, hc⟩ := mem_chamber_triangle.1 hz0
    have h := pairSum_height z
    rw [pairSum] at h
    have n1 := mul_nonneg ha hb
    have n2 := mul_nonneg hb hc
    have n3 := mul_nonneg hc ha
    intro i
    fin_cases i
    · refine ⟨ha, show leftSide.height z * σ ≤ 1 from ?_⟩
      rcases h2 with h2 | h2 <;> linarith [mul_le_mul_of_nonneg_left h2 ha]
    · refine ⟨hb, show bottomSide.height z * σ ≤ 1 from ?_⟩
      rcases h3 with h2 | h2 <;> linarith [mul_le_mul_of_nonneg_left h2 hb]
    · refine ⟨hc, show (rightSide 0).height z * σ ≤ 1 from ?_⟩
      rcases h1 with h2 | h2 <;> linarith [mul_le_mul_of_nonneg_left h2 hc]
  have hbdd : ∀ z ∈ K, ∀ w ∈ K, dist z w ≤ 2 / σ := fun z hz w hw => by
    have h := dist_formula 0 z w
    have key : ∀ i, |triangle.height i z - triangle.height i w| ≤ 1 / σ := fun i => by
      obtain ⟨h1, h2⟩ := hbound z hz i
      obtain ⟨h3, h4⟩ := hbound w hw i
      rw [← le_div_iff₀ hσ] at h2 h4
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have prod : ∀ i j, -((triangle.height i z - triangle.height i w) *
        (triangle.height j z - triangle.height j w)) ≤ 1 / σ * (1 / σ) := fun i j => by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (key i) (key j) (abs_nonneg _) (by positivity)
    have h1 : -((leftSide.height z - leftSide.height w) * (bottomSide.height z -
      bottomSide.height w)) ≤ 1 / σ * (1 / σ) := prod 0 1
    have h2 : -((bottomSide.height z - bottomSide.height w) * ((rightSide 0).height z -
      (rightSide 0).height w)) ≤ 1 / σ * (1 / σ) := prod 1 2
    have h3 : -(((rightSide 0).height z - (rightSide 0).height w) * (leftSide.height z -
      leftSide.height w)) ≤ 1 / σ * (1 / σ) := prod 2 0
    rw [pairSum] at h
    have h4 : Real.sinh (dist z w / 2) ≤ 1 / σ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have : 0 < 1 / σ * (1 / σ) := by positivity
      linarith
    have h5 := Real.self_le_sinh_iff.2 (div_nonneg (dist_nonneg (x := z) (y := w)) zero_le_two)
    have h6 : 2 / σ = 2 * (1 / σ) := by ring
    linarith
  have hcomp : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hclosed (Metric.isBounded_iff.2 ⟨_, hbdd⟩)
  have hmk : ∀ z : K, (z : ℍ) ∈ triangle.chamber ∧
      ∀ i j, i ≠ j → σ ≤ triangle.height i z ∨ σ ≤ triangle.height j z := fun z => (hK z).1 z.2
  have hcK := isCompact_iff_compactSpace.1 hcomp
  let F : (Σ _ : Bool, K) → ThickPoint σ := fun x => ⟨⟨x.1, x.2, (hmk x.2).1⟩, (hmk x.2).2⟩
  have hF : Continuous F := Continuous.subtype_mk (continuous_sigma fun s =>
    (continuous_sigmaMk (σ := fun _ : Bool => triangle.chamber) (i := s)).comp
      (Continuous.subtype_mk continuous_subtype_val fun z : K => (hmk z).1)) _
  refine ⟨?_⟩
  have hsurj : range F = univ := eq_univ_of_forall fun x =>
    ⟨⟨x.1.1, x.1.2, (hK _).2 ⟨x.1.2.2, x.2⟩⟩, rfl⟩
  rw [← hsurj]
  exact isCompact_range hF

/-- A point in the middle of the triangle. -/
def middlePoint (y : ℝ) (hy : 2 ≤ y) : triangle.chamber :=
  ⟨planePoint 0 y (by linarith), mem_chamber_triangle_iff.2 (by
    rw [planePoint_re, planePoint_im]
    exact ⟨by simp, by nlinarith⟩)⟩

/-- The points in the middle of the triangle are far from all sides. -/
theorem le_height_middlePoint {y : ℝ} (hy : 2 ≤ y) (hy' : y ≤ 3) (i : Fin 3) :
    1 / 4 ≤ triangle.height i (middlePoint y hy) := by
  have h0 : 0 < y := by linarith
  fin_cases i
  · show _ ≤ leftSide.height (planePoint 0 y h0)
    rw [height_leftSide, planePoint_re, planePoint_im, le_div_iff₀ h0]
    linarith
  · show _ ≤ bottomSide.height (planePoint 0 y h0)
    rw [height_bottomSide, planePoint_re, planePoint_im, le_div_iff₀ (by linarith)]
    nlinarith
  · show _ ≤ (rightSide 0).height (planePoint 0 y h0)
    rw [height_rightSide, planePoint_re, planePoint_im, le_div_iff₀ (by linarith)]
    linarith

/-- The thick part is infinite. -/
theorem infinite_thickPoint (hσ' : σ ≤ 1 / 4) : Infinite (ThickPoint σ) := by
  have h : ∀ n : ℕ, 2 ≤ 2 + 1 / ((n : ℝ) + 1) ∧ 2 + 1 / ((n : ℝ) + 1) ≤ 3 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    constructor <;> linarith
  refine Infinite.of_injective (fun n : ℕ => (⟨⟨true, middlePoint _ (h n).1⟩, fun i _ _ =>
    Or.inl (hσ'.trans (le_height_middlePoint (h n).1 (h n).2 i))⟩ : ThickPoint σ)) fun n m hnm => ?_
  have h1 : 2 + 1 / ((n : ℝ) + 1) = 2 + 1 / ((m : ℝ) + 1) :=
    congrArg (fun x : ThickPoint σ => (x.1.2 : ℍ).im) hnm
  have h2 := add_left_cancel h1
  rw [one_div, one_div] at h2
  exact Nat.cast_injective (add_right_cancel (inv_injective h2))

/-- **The thick part cannot be stretched.** -/
theorem not_expanding (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) (f : ThickPoint σ ≃ₜ ThickPoint σ) {c : ℝ}
    (hc : 1 < c) : ¬ ∀ x, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, a.1.1 = b.1.1 →
      (f a).1.1 = (f b).1.1 → c * dist (a.1.2 : ℍ) b.1.2 ≤ dist ((f a).1.2 : ℍ) (f b).1.2 := by
  intro h
  let _ : MetricSpace (Σ _ : Bool, triangle.chamber) := Metric.Sigma.metricSpace
  have := compactSpace_thickPoint hσ
  have := infinite_thickPoint hσ'
  have hdist : ∀ a b : ThickPoint σ, a.1.1 = b.1.1 → dist a b = dist (a.1.2 : ℍ) b.1.2 := by
    rintro ⟨⟨s, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩ (rfl : s = t)
    exact Metric.Sigma.dist_same (E := fun _ : Bool => triangle.chamber) s p q
  refine (infinite_thickPoint hσ').not_finite (finite_of_expanding f hc fun x => ?_)
  obtain ⟨U, hU, hexp⟩ := h x
  have hcont : Continuous fun a : ThickPoint σ => a.1.1 :=
    Continuous.comp (g := Sigma.fst) (continuous_sigma fun _ => continuous_const)
      continuous_subtype_val
  have hfst : ∀ x : ThickPoint σ, {a : ThickPoint σ | a.1.1 = x.1.1} ∈ 𝓝 x := fun x =>
    ((isOpen_discrete {x.1.1}).preimage hcont).mem_nhds rfl
  refine ⟨U ∩ {a | a.1.1 = x.1.1} ∩ f ⁻¹' {b | b.1.1 = (f x).1.1},
    Filter.inter_mem (Filter.inter_mem hU (hfst x))
      (f.continuous.continuousAt.preimage_mem_nhds (hfst (f x))), ?_⟩
  rintro a ⟨⟨ha, ha1⟩, ha2⟩ b ⟨⟨hb, hb1⟩, hb2⟩
  have h1 : a.1.1 = b.1.1 := Eq.trans ha1 (Eq.symm hb1)
  have h2 : (f a).1.1 = (f b).1.1 := Eq.trans ha2 (Eq.symm hb2)
  rw [hdist a b h1, hdist (f a) (f b) h2]
  exact hexp a ha b hb h1 h2

/-- The orbits of the reflections in the sides of two triangles. -/
abbrev TriangleOrbits : Type := Σ _ : Bool, Quotient (MulAction.orbitRel triangle.group ℍ)

/-- The orbit of a point of the triangles. -/
def orbitOf (x : Σ _ : Bool, triangle.chamber) : TriangleOrbits := ⟨x.1, Quotient.mk _ (x.2 : ℍ)⟩

variable {X : Type*} [TopologicalSpace X] {N : Set X} {T : Set TriangleOrbits}

/-- A map that carries thick orbits to thick orbits, on the thick points. -/
theorem exists_move (e : TriangleOrbits ≃ₜ N) (ψ : X ≃ₜ X)
    (hT : ∀ x : Σ _ : Bool, triangle.chamber, orbitOf x ∈ T ↔
      ∀ i j, i ≠ j → σ ≤ triangle.height i x.2 ∨ σ ≤ triangle.height j x.2)
    (h : ∀ a ∈ T, ∃ b ∈ T, (e b : X) = ψ (e a)) : ∃ F : ThickPoint σ → ThickPoint σ,
      Continuous F ∧ ∀ x, (e (orbitOf (F x).1) : X) = ψ (e (orbitOf x.1)) := by
  let Q : TriangleOrbits ≃ₜ Σ _ : Bool, triangle.chamber := triangle.orbitHomeo (Homeomorph.refl _)
  have hQ : ∀ a, orbitOf (Q a) = a := Q.symm_apply_apply
  have hmem : ∀ x : ThickPoint σ, ψ (e (orbitOf x.1)) ∈ N := fun x => by
    obtain ⟨b, -, hb⟩ := h _ ((hT x.1).2 x.2)
    exact hb ▸ (e b).2
  have hthick : ∀ x : ThickPoint σ, e.symm ⟨_, hmem x⟩ ∈ T := fun x => by
    obtain ⟨b, hbT, hb⟩ := h _ ((hT x.1).2 x.2)
    rwa [show e.symm ⟨_, hmem x⟩ = b from (e.symm_apply_eq).2 (Subtype.ext hb.symm)]
  refine ⟨fun x => ⟨Q (e.symm ⟨_, hmem x⟩), (hT _).1 (by rw [hQ]; exact hthick x)⟩, ?_, fun x => ?_⟩
  · have h1 : Continuous fun x : ThickPoint σ => orbitOf x.1 :=
      Q.symm.continuous.comp continuous_subtype_val
    exact Continuous.subtype_mk (Q.continuous.comp (e.symm.continuous.comp (Continuous.subtype_mk
      (ψ.continuous.comp (continuous_subtype_val.comp (e.continuous.comp h1))) _))) _
  · show (e (orbitOf (Q (e.symm ⟨_, hmem x⟩))) : X) = _
    rw [hQ, e.apply_symm_apply]

/-- A homeomorphism of the surface that carries the thick orbits onto themselves, on the thick
points. -/
theorem exists_thickHomeo (e : TriangleOrbits ≃ₜ N) (ψ : X ≃ₜ X)
    (hT : ∀ x : Σ _ : Bool, triangle.chamber, orbitOf x ∈ T ↔
      ∀ i j, i ≠ j → σ ≤ triangle.height i x.2 ∨ σ ≤ triangle.height j x.2)
    (h1 : ∀ a ∈ T, ∃ b ∈ T, (e b : X) = ψ (e a)) (h2 : ∀ b ∈ T, ∃ a ∈ T, (e b : X) = ψ (e a)) :
    ∃ f : ThickPoint σ ≃ₜ ThickPoint σ,
      ∀ x, (e (orbitOf (f x).1) : X) = ψ (e (orbitOf x.1)) := by
  obtain ⟨F, hF, hFe⟩ := exists_move e ψ hT h1
  obtain ⟨G, hG, hGe⟩ := exists_move e ψ.symm hT fun b hb => by
    obtain ⟨a, ha, h⟩ := h2 b hb
    exact ⟨a, ha, (ψ.symm_apply_eq.2 h).symm⟩
  have hinj : ∀ x y : ThickPoint σ, (e (orbitOf x.1) : X) = e (orbitOf y.1) → x = y := by
    intro x y hxy
    exact Subtype.ext ((triangle.orbitHomeo (Homeomorph.refl _)).symm.injective
      (e.injective (Subtype.ext hxy)))
  exact ⟨⟨⟨F, G, fun x => hinj _ _ (by rw [hGe, hFe, ψ.symm_apply_apply]),
    fun x => hinj _ _ (by rw [hFe, hGe, ψ.apply_symm_apply])⟩, hF, hG⟩, hFe⟩

/-- **No homeomorphism of the surface stretches the thick part of the two triangles**, and none
shrinks it. -/
theorem not_forall_mul_le (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) (e : TriangleOrbits ≃ₜ N) (ψ : X ≃ₜ X)
    (hT : ∀ x : Σ _ : Bool, triangle.chamber, orbitOf x ∈ T ↔
      ∀ i j, i ≠ j → σ ≤ triangle.height i x.2 ∨ σ ≤ triangle.height j x.2)
    {d : TriangleOrbits → TriangleOrbits → ENNReal}
    (hd : ∀ s (p q : triangle.chamber), d (orbitOf ⟨s, p⟩) (orbitOf ⟨s, q⟩) = edist (p : ℍ) q)
    (h1 : ∀ a ∈ T, ∃ b ∈ T, (e b : X) = ψ (e a)) (h2 : ∀ b ∈ T, ∃ a ∈ T, (e b : X) = ψ (e a))
    {c : ℝ} (hc : 1 < c) :
    (¬ ∀ a₀ ∈ T, ∃ U ∈ 𝓝 a₀, ∀ a ∈ U ∩ T, ∀ a' ∈ U ∩ T, ∀ b b', (e b : X) = ψ (e a) →
      (e b' : X) = ψ (e a') → ENNReal.ofReal c * d a a' ≤ d b b') ∧
    ¬ ∀ a₀ ∈ T, ∃ U ∈ 𝓝 a₀, ∀ a ∈ U ∩ T, ∀ a' ∈ U ∩ T, ∀ b b', (e b : X) = ψ (e a) →
      (e b' : X) = ψ (e a') → ENNReal.ofReal c * d b b' ≤ d a a' := by
  obtain ⟨f, hf⟩ := exists_thickHomeo e ψ hT h1 h2
  have hd' : ∀ x y : Σ _ : Bool, triangle.chamber, x.1 = y.1 →
      d (orbitOf x) (orbitOf y) = edist (x.2 : ℍ) y.2 := by
    rintro ⟨s, p⟩ ⟨t, q⟩ (rfl : s = t)
    exact hd s p q
  have hcont : Continuous fun x : ThickPoint σ => orbitOf x.1 :=
    (triangle.orbitHomeo (Homeomorph.refl _)).symm.continuous.comp continuous_subtype_val
  have key : ∀ {x y z w : ℍ}, ENNReal.ofReal c * edist x y ≤ edist z w → c * dist x y ≤ dist z w :=
    fun h => by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (by linarith)] at h
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h
  constructor <;> intro h
  · refine not_expanding hσ hσ' f hc fun x => ?_
    obtain ⟨U, hU, hle⟩ := h _ ((hT x.1).2 x.2)
    refine ⟨_, hcont.continuousAt.preimage_mem_nhds hU, fun a ha b hb hab hab' => key ?_⟩
    have h4 := hle _ ⟨ha, (hT a.1).2 a.2⟩ _ ⟨hb, (hT b.1).2 b.2⟩ _ _ (hf a) (hf b)
    rwa [hd' _ _ hab, hd' _ _ hab'] at h4
  · refine not_expanding hσ hσ' f.symm hc fun y => ?_
    obtain ⟨U, hU, hle⟩ := h _ ((hT (f.symm y).1).2 (f.symm y).2)
    refine ⟨_, (hcont.comp f.symm.continuous).continuousAt.preimage_mem_nhds hU,
      fun a ha b hb hab hab' => key ?_⟩
    have h4 := hle (orbitOf (f.symm a).1) ⟨ha, (hT _).2 (f.symm a).2⟩ (orbitOf (f.symm b).1)
      ⟨hb, (hT _).2 (f.symm b).2⟩ (orbitOf a.1) (orbitOf b.1)
      (by rw [← hf, f.apply_symm_apply]) (by rw [← hf, f.apply_symm_apply])
    rwa [hd' _ _ hab, hd' _ _ hab'] at h4

end ComplementaryLemmas.Pinching
