import Canon.Geometry.Manifold.Corners.Face
import Canon.Lemmas.ComplementaryLemmas.SingleEndPoint
import Canon.Lemmas.Manifold.CornerIndex
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Models.TeardropCollar
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.LocalAtTarget

open Set Topology Manifold ChartedSpace Bundle
open scoped ContDiff

noncomputable section

namespace FaceSanity

/-- `ℝ₊` is Hausdorff (a subspace of `ℝ¹`). -/
instance quadrantOneT2Space : T2Space (EuclideanQuadrant 1) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // ∀ i, 0 ≤ x i})

/-- `ℝᵐ₊` is Hausdorff (a subspace of `ℝᵐ`). -/
instance quadrantT2Space (m : ℕ) : T2Space (EuclideanQuadrant m) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin m) // ∀ i, 0 ≤ x i})

/-- `ℝᵐ₊` is second countable (a subspace of `ℝᵐ`). -/
instance quadrantSecondCountable (m : ℕ) : SecondCountableTopology (EuclideanQuadrant m) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin m) // ∀ i, 0 ≤ x i})

/-- In `ℝ₊`, `x = 0` iff its coordinate vanishes. -/
theorem quadrantOne_eq_zero_iff (x : EuclideanQuadrant 1) : x = 0 ↔ x.1 0 = 0 := by
  constructor
  · rintro rfl
    rfl
  · intro h
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i
    exact h

/-- The index of a point of `ℝ₊` is `1` if its coordinate vanishes and `0` otherwise. -/
theorem cornerIndex_quadrantOne (x : EuclideanQuadrant 1) :
    cornerIndex (m := 1) x = if x.1 0 = 0 then 1 else 0 := by
  simp only [cornerIndex, chartAt_self_eq, OpenPartialHomeomorph.cornerIndex,
    OpenPartialHomeomorph.refl_apply, id]
  split_ifs with h
  · rw [Finset.filter_true_of_mem fun i _ => by rwa [Subsingleton.elim i 0]]
    simp
  · rw [Finset.filter_false_of_mem fun i _ => by rwa [Subsingleton.elim i 0]]
    simp

/-- `c(0) = 1` in `ℝ₊`. -/
theorem cornerIndex_quadrantOne_zero : cornerIndex (m := 1) (0 : EuclideanQuadrant 1) = 1 := by
  rw [cornerIndex_quadrantOne, if_pos ((quadrantOne_eq_zero_iff 0).1 rfl)]

/-- `c(x) = 0` in `ℝ₊` for `x ≠ 0`. -/
theorem cornerIndex_quadrantOne_of_ne {x : EuclideanQuadrant 1} (h : x ≠ 0) :
    cornerIndex (m := 1) x = 0 := by
  rw [cornerIndex_quadrantOne, if_neg ((quadrantOne_eq_zero_iff x).not.1 h)]

/-- The stratum `{c = 1}` of `ℝ₊` is `{0}`. -/
theorem cornerIndex_eq_one_quadrantOne :
    {y : EuclideanQuadrant 1 | cornerIndex (m := 1) y = 1} = {0} := by
  ext y
  show cornerIndex (m := 1) y = 1 ↔ y = 0
  by_cases h : y = 0
  · subst h
    exact ⟨fun _ => rfl, fun _ => cornerIndex_quadrantOne_zero⟩
  · rw [cornerIndex_quadrantOne_of_ne h]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

/-- The connected faces of `ℝ₊` are the single face `{0}`. -/
theorem connectedFaces_quadrantOne :
    connectedFaces (m := 1) (EuclideanQuadrant 1) = {{0}} := by
  have hC : connectedComponentIn ({0} : Set (EuclideanQuadrant 1)) 0 = {0} :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (singleton_subset_iff.2 (mem_connectedComponentIn rfl))
  ext F
  show (∃ x : EuclideanQuadrant 1, cornerIndex (m := 1) x = 1 ∧
    F = closure (connectedComponentIn {y : EuclideanQuadrant 1 | cornerIndex (m := 1) y = 1} x)) ↔
      F = {0}
  rw [cornerIndex_eq_one_quadrantOne]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x ∈ ({0} : Set (EuclideanQuadrant 1)) := cornerIndex_eq_one_quadrantOne ▸ hx
    rw [mem_singleton_iff.1 hx0, hC, closure_singleton]
  · rintro rfl
    exact ⟨0, cornerIndex_quadrantOne_zero, by rw [hC, closure_singleton]⟩

/-- The index of a point of `ℝᵐ₊` is the number of its zero coordinates. -/
theorem cornerIndex_quadrant {m : ℕ} (x : EuclideanQuadrant m) :
    cornerIndex (m := m) x = (Finset.univ.filter fun i => x.1 i = 0).card := by
  simp only [cornerIndex, chartAt_self_eq, OpenPartialHomeomorph.cornerIndex,
    OpenPartialHomeomorph.refl_apply, id]

/-- Two distinct indices of `Fin 2` exhaust it. -/
theorem fin_two_eq_or {k l : Fin 2} (h : k ≠ l) (i : Fin 2) : i = k ∨ i = l := by
  revert k l i
  decide

/-- The face `{xₗ = 0}` of `ℝ²₊`. -/
def quadrantTwoFace (l : Fin 2) : Set (EuclideanQuadrant 2) := {x | x.1 l = 0}

/-- The point `max t 0 • eₖ` of `ℝ²₊`. -/
def quadrantTwoRay (k : Fin 2) (t : ℝ) : EuclideanQuadrant 2 :=
  ⟨max t 0 • EuclideanSpace.single k (1 : ℝ), fun i => by
    by_cases h : i = k
    · subst h
      simp
    · simp [h]⟩

theorem continuous_quadrantTwoRay (k : Fin 2) : Continuous (quadrantTwoRay k) :=
  Continuous.subtype_mk (by fun_prop) _

theorem quadrantTwoRay_apply_self (k : Fin 2) (t : ℝ) : (quadrantTwoRay k t).1 k = max t 0 := by
  simp [quadrantTwoRay]

theorem quadrantTwoRay_apply_of_ne {k l : Fin 2} (h : k ≠ l) (t : ℝ) :
    (quadrantTwoRay k t).1 l = 0 := by
  simp [quadrantTwoRay, h.symm]

/-- A point of the face `{xₗ = 0}` lies on the ray along `eₖ`, `k ≠ l`. -/
theorem quadrantTwoRay_eq {k l : Fin 2} (h : k ≠ l) {y : EuclideanQuadrant 2} (hy : y.1 l = 0) :
    quadrantTwoRay k (y.1 k) = y := by
  apply EuclideanQuadrant.ext
  ext i
  rcases fin_two_eq_or h i with rfl | rfl
  · rw [quadrantTwoRay_apply_self, max_eq_left (y.2 i)]
  · rw [quadrantTwoRay_apply_of_ne h, hy]

theorem continuous_quadrantTwo_apply (k : Fin 2) :
    Continuous fun y : EuclideanQuadrant 2 => y.1 k := by
  fun_prop

/-- The index of a point of `ℝ²₊`, counted through two distinct indices. -/
theorem cornerIndex_quadrantTwo {k l : Fin 2} (h : k ≠ l) (x : EuclideanQuadrant 2) :
    cornerIndex (m := 2) x = (if x.1 k = 0 then 1 else 0) + (if x.1 l = 0 then 1 else 0) := by
  have hu : (Finset.univ : Finset (Fin 2)) = {k, l} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin_two_eq_or h i
  rw [cornerIndex_quadrant, Finset.card_filter, hu, Finset.sum_pair h]

/-- The open ray `{xₗ = 0, xₖ > 0}` of the stratum `{c = 1}` of `ℝ²₊`. -/
theorem cornerIndex_eq_one_and_iff {k l : Fin 2} (h : k ≠ l) (x : EuclideanQuadrant 2) :
    cornerIndex (m := 2) x = 1 ∧ x.1 l = 0 ↔ x.1 l = 0 ∧ 0 < x.1 k := by
  rw [cornerIndex_quadrantTwo h]
  constructor
  · rintro ⟨hc, hl⟩
    refine ⟨hl, lt_of_le_of_ne (x.2 k) fun hk => ?_⟩
    rw [if_pos hk.symm, if_pos hl] at hc
    exact absurd hc (by decide)
  · rintro ⟨hl, hk⟩
    rw [if_neg hk.ne', if_pos hl]
    exact ⟨rfl, hl⟩

/-- The stratum `{c = 1}` of `ℝ²₊` is the union of the two open rays. -/
theorem cornerIndex_eq_one_subset {k l : Fin 2} (h : k ≠ l) :
    {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} ⊆
      {y | y.1 l = 0 ∧ 0 < y.1 k} ∪ {y | y.1 k = 0 ∧ 0 < y.1 l} := by
  intro y hy
  by_cases hl : y.1 l = 0
  · exact Or.inl ((cornerIndex_eq_one_and_iff h y).1 ⟨hy, hl⟩)
  · have hk : y.1 k = 0 := by
      by_contra hk
      have hy' : cornerIndex (m := 2) y = 1 := hy
      rw [cornerIndex_quadrantTwo h, if_neg hk, if_neg hl] at hy'
      exact absurd hy' (by decide)
    exact Or.inr ((cornerIndex_eq_one_and_iff h.symm y).1 ⟨hy, hk⟩)

/-- The open ray `{xₗ = 0, xₖ > 0}` is the image of `(0, ∞)`. -/
theorem quadrantTwo_openRay_eq {k l : Fin 2} (h : k ≠ l) :
    {y : EuclideanQuadrant 2 | y.1 l = 0 ∧ 0 < y.1 k} = quadrantTwoRay k '' Ioi 0 := by
  ext y
  constructor
  · rintro ⟨hl, hk⟩
    exact ⟨y.1 k, hk, quadrantTwoRay_eq h hl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨quadrantTwoRay_apply_of_ne h t, ?_⟩
    rw [quadrantTwoRay_apply_self, max_eq_left (le_of_lt ht)]
    exact ht

/-- The connected component of the stratum `{c = 1}` at a point of the open ray
`{xₗ = 0, xₖ > 0}` is that ray. -/
theorem connectedComponentIn_quadrantTwo {k l : Fin 2} (h : k ≠ l) {x : EuclideanQuadrant 2}
    (hx : x.1 l = 0 ∧ 0 < x.1 k) :
    connectedComponentIn {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} x =
      {y | y.1 l = 0 ∧ 0 < y.1 k} := by
  have hxS : x ∈ {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} :=
    ((cornerIndex_eq_one_and_iff h x).2 hx).1
  apply Subset.antisymm
  · have hC := isPreconnected_connectedComponentIn (F := {y : EuclideanQuadrant 2 |
      cornerIndex (m := 2) y = 1}) (x := x)
    have hsub := connectedComponentIn_subset {y : EuclideanQuadrant 2 |
      cornerIndex (m := 2) y = 1} x
    have hcov : connectedComponentIn {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} x ⊆
        {y | 0 < y.1 k} ∪ {y | 0 < y.1 l} := by
      intro y hy
      rcases cornerIndex_eq_one_subset h (hsub hy) with hA | hA
      · exact Or.inl hA.2
      · exact Or.inr hA.2
    have hdisj : connectedComponentIn {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} x ∩
        ({y | 0 < y.1 k} ∩ {y | 0 < y.1 l}) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hy, hk, hl⟩
      rcases cornerIndex_eq_one_subset h (hsub hy) with hA | hA
      · exact hl.ne' hA.1
      · exact hk.ne' hA.1
    rcases isPreconnected_iff_subset_of_disjoint.1 hC {y | 0 < y.1 k} {y | 0 < y.1 l}
        (isOpen_lt continuous_const (continuous_quadrantTwo_apply k))
        (isOpen_lt continuous_const (continuous_quadrantTwo_apply l)) hcov hdisj with hu | hv
    · intro y hy
      rcases cornerIndex_eq_one_subset h (hsub hy) with hA | hA
      · exact hA
      · exact absurd hA.1 (hu hy).ne'
    · exact absurd hx.1 (hv (mem_connectedComponentIn hxS)).ne'
  · refine IsPreconnected.subset_connectedComponentIn ?_ hx fun y hy =>
      ((cornerIndex_eq_one_and_iff h y).2 hy).1
    rw [quadrantTwo_openRay_eq h]
    exact isPreconnected_Ioi.image _ (continuous_quadrantTwoRay k).continuousOn

/-- The closure of the open ray `{xₗ = 0, xₖ > 0}` is the face `{xₗ = 0}`. -/
theorem closure_quadrantTwo_openRay {k l : Fin 2} (h : k ≠ l) :
    closure {y : EuclideanQuadrant 2 | y.1 l = 0 ∧ 0 < y.1 k} = quadrantTwoFace l := by
  apply Subset.antisymm
  · exact closure_minimal (fun y hy => hy.1)
      (isClosed_eq (continuous_quadrantTwo_apply l) continuous_const)
  · intro y hy
    rw [quadrantTwo_openRay_eq h]
    refine image_closure_subset_closure_image (continuous_quadrantTwoRay k) ?_
    refine ⟨y.1 k, ?_, quadrantTwoRay_eq h hy⟩
    rw [closure_Ioi]
    exact y.2 k

/-- The connected faces of `ℝ²₊` are the two coordinate faces. -/
theorem connectedFaces_quadrantTwo :
    connectedFaces (m := 2) (EuclideanQuadrant 2) = {quadrantTwoFace 0, quadrantTwoFace 1} := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext F
  show (∃ x : EuclideanQuadrant 2, cornerIndex (m := 2) x = 1 ∧ F = closure
    (connectedComponentIn {y : EuclideanQuadrant 2 | cornerIndex (m := 2) y = 1} x)) ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases cornerIndex_eq_one_subset h10 hx with hA | hA
    · rw [connectedComponentIn_quadrantTwo h10 hA, closure_quadrantTwo_openRay h10]
      exact Or.inl rfl
    · rw [connectedComponentIn_quadrantTwo h10.symm hA, closure_quadrantTwo_openRay h10.symm]
      exact Or.inr rfl
  · have hray : ∀ {k l : Fin 2}, k ≠ l → quadrantTwoRay k 1 ∈
        {y : EuclideanQuadrant 2 | y.1 l = 0 ∧ 0 < y.1 k} := fun {k l} h =>
      ⟨quadrantTwoRay_apply_of_ne h 1, by rw [quadrantTwoRay_apply_self]; norm_num⟩
    rintro (rfl | rfl)
    · refine ⟨quadrantTwoRay 1 1, ((cornerIndex_eq_one_and_iff h10 _).2 (hray h10)).1, ?_⟩
      rw [connectedComponentIn_quadrantTwo h10 (hray h10), closure_quadrantTwo_openRay h10]
    · refine ⟨quadrantTwoRay 0 1,
        ((cornerIndex_eq_one_and_iff h10.symm _).2 (hray h10.symm)).1, ?_⟩
      rw [connectedComponentIn_quadrantTwo h10.symm (hray h10.symm),
        closure_quadrantTwo_openRay h10.symm]

/-- The point `eₖ` lies on the face `{xₗ = 0}`, `k ≠ l`, and not on `{xₖ = 0}`. -/
theorem quadrantTwoRay_one_mem {k l : Fin 2} (h : k ≠ l) :
    quadrantTwoRay k 1 ∈ quadrantTwoFace l ∧ quadrantTwoRay k 1 ∉ quadrantTwoFace k := by
  refine ⟨quadrantTwoRay_apply_of_ne h 1, fun hk => ?_⟩
  have hk' : (quadrantTwoRay k 1).1 k = 0 := hk
  rw [quadrantTwoRay_apply_self] at hk'
  norm_num at hk'

/-- The two faces of `ℝ²₊` differ. -/
theorem quadrantTwoFace_zero_ne_one : quadrantTwoFace 0 ≠ quadrantTwoFace 1 := fun h =>
  (quadrantTwoRay_one_mem (k := 1) (l := 0) (by decide)).2 (h ▸ (quadrantTwoRay_one_mem
    (k := 1) (l := 0) (by decide)).1)

open Classical in
/-- The number of elements of `{a, b}` (`a ≠ b`) containing a point. -/
theorem encard_sep_pair {α : Type*} {a b : Set α} (hab : a ≠ b) (x : α) :
    {F ∈ ({a, b} : Set (Set α)) | x ∈ F}.encard =
      (if x ∈ a then 1 else 0) + (if x ∈ b then 1 else 0) := by
  by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> simp only [ha, hb, if_true, if_false]
  · have : {F ∈ ({a, b} : Set (Set α)) | x ∈ F} = {a, b} := by
      ext F
      exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
    rw [this, encard_pair hab]
    norm_num
  · have : {F ∈ ({a, b} : Set (Set α)) | x ∈ F} = {a} := by
      ext F
      simp only [mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hx⟩ => h.resolve_right (by rintro rfl; exact hb hx),
        fun h => ⟨Or.inl h, by rw [h]; exact ha⟩⟩
    rw [this, encard_singleton]
    norm_num
  · have : {F ∈ ({a, b} : Set (Set α)) | x ∈ F} = {b} := by
      ext F
      simp only [mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨h, hx⟩ => h.resolve_left (by rintro rfl; exact ha hx),
        fun h => ⟨Or.inr h, by rw [h]; exact hb⟩⟩
    rw [this, encard_singleton]
    norm_num
  · have : {F ∈ ({a, b} : Set (Set α)) | x ∈ F} = ∅ := by
      ext F
      simp only [mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, hx⟩
      exacts [ha hx, hb hx]
    rw [this, encard_empty]
    norm_num

/-- Sanity (Schommer-Pries Example 3.6 at `m = 2`): the quadrant `ℝ²₊` is a manifold
with faces; its corner `0` lies in both faces `{x₀ = 0}`, `{x₁ = 0}`. -/
theorem isManifoldWithFaces_quadrantTwo :
    IsManifoldWithFaces (m := 2) (EuclideanQuadrant 2) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun x => ?_⟩
  rw [connectedFaces_quadrantTwo, encard_sep_pair quadrantTwoFace_zero_ne_one,
    cornerIndex_quadrantTwo (k := 0) (l := 1) (by decide)]
  by_cases h0 : x.1 0 = 0 <;> by_cases h1 : x.1 1 = 0 <;>
    first
    | (simp [quadrantTwoFace, h0, h1]; done)
    | (simp [quadrantTwoFace, h0, h1]; norm_num)

/-- Schommer-Pries Example 3.6 at `m = 1`: the half-line `ℝ₊` is a manifold with
faces, its boundary point lying in its one face `{0}`. -/
theorem isManifoldWithFaces_quadrantOne :
    IsManifoldWithFaces (m := 1) (EuclideanQuadrant 1) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun x => ?_⟩
  rw [connectedFaces_quadrantOne]
  by_cases h : x = 0
  · subst h
    rw [cornerIndex_quadrantOne_zero]
    have : {F ∈ ({{0}} : Set (Set (EuclideanQuadrant 1))) | (0 : EuclideanQuadrant 1) ∈ F} =
        {{0}} := by
      ext F
      simp only [mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; exact mem_singleton _⟩⟩
    rw [this, encard_singleton]
    norm_num
  · rw [cornerIndex_quadrantOne_of_ne h]
    have : {F ∈ ({{0}} : Set (Set (EuclideanQuadrant 1))) | x ∈ F} = ∅ := by
      ext F
      simp only [mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hx⟩
      exact h hx
    rw [this, encard_empty]
    norm_num

/-- Sanity (degenerate, dimension `0`): there are no zero coordinates, so `c = 0` and there are
no faces; a manifold with faces of dimension `0` is a Hausdorff second countable manifold. -/
theorem isManifoldWithFaces_dim_zero_iff {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant 0) X] :
    IsManifoldWithFaces (m := 0) X ↔ T2Space X ∧ SecondCountableTopology X ∧
      IsManifold (modelWithCornersEuclideanQuadrant 0) ∞ X := by
  have h0 : ∀ y : X, cornerIndex (m := 0) y = 0 := fun y => by
    simp only [cornerIndex, OpenPartialHomeomorph.cornerIndex, Finset.univ_eq_empty,
      Finset.filter_empty, Finset.card_empty]
  have hF : connectedFaces (m := 0) X = ∅ := by
    ext F
    simp only [connectedFaces, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨y, hy, -⟩
    rw [h0 y] at hy
    exact absurd hy (by decide)
  refine ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, fun x => ?_⟩⟩
  rw [hF, h0 x]
  simp

/-- The closed unit disc of `ℝ²`, carrier of the teardrop. -/
abbrev Disc : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The unit circle minus a point `p` is preconnected in the disc (the image of the line
`(ℝ ∙ p)ᗮ` under the inverse stereographic projection from `p`). -/
theorem isPreconnected_circle_diff (p : Disc) (hp : ‖p.1‖ = 1) :
    IsPreconnected {x : Disc | x ≠ p ∧ ‖x.1‖ = 1} := by
  let φ := stereographic (v := p.1) hp
  let incl : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Disc :=
    fun y => ⟨y.1, Metric.sphere_subset_closedBall y.2⟩
  have hincl : Continuous incl := by fun_prop
  have hset : {x : Disc | x ≠ p ∧ ‖x.1‖ = 1} = incl '' (φ.symm '' univ) := by
    rw [← stereographic_target hp, φ.symm_image_target_eq_source, stereographic_source hp]
    ext x
    constructor
    · rintro ⟨hxp, hx⟩
      refine ⟨⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩, fun h => hxp (Subtype.ext ?_), rfl⟩
      exact congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        (z : EuclideanSpace ℝ (Fin 2))) (mem_singleton_iff.1 h)
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun h => hy (mem_singleton_iff.2 (Subtype.ext ?_)), mem_sphere_zero_iff_norm.1 y.2⟩
      exact congrArg (fun z : Disc => (z : EuclideanSpace ℝ (Fin 2))) h
  rw [hset]
  refine (isPreconnected_univ.image _ ?_).image _ hincl.continuousOn
  rw [← stereographic_target hp]
  exact φ.continuousOn_symm

/-- Non-example (Calaque–Scheimbauer Figure 28, the teardrop): for any corner
structure on the closed disc with the teardrop's index function (`c = 2` at a point `p` of the
circle, `c = 1` on the rest of the circle, `c = 0` inside), the disc is not a manifold with faces:
the circle minus `p` is connected, so there is one face, and `p` lies in it alone. -/
theorem teardrop_not (p : Disc) (hp : ‖p.1‖ = 1) [ChartedSpace (EuclideanQuadrant 2) Disc]
    (hc : ∀ x : Disc, cornerIndex (m := 2) x =
      if x = p then 2 else if ‖x.1‖ = 1 then 1 else 0) :
    ¬ IsManifoldWithFaces (m := 2) Disc := by
  rintro ⟨-, -, -, h⟩
  have hS : {y : Disc | cornerIndex (m := 2) y = 1} = {x : Disc | x ≠ p ∧ ‖x.1‖ = 1} := by
    ext y
    show cornerIndex (m := 2) y = 1 ↔ y ≠ p ∧ ‖y.1‖ = 1
    rw [hc]
    by_cases hy : y = p
    · simp [hy]
    · by_cases hn : ‖y.1‖ = 1 <;> simp [hy, hn]
  have hF : connectedFaces (m := 2) Disc ⊆ {closure {x : Disc | x ≠ p ∧ ‖x.1‖ = 1}} := by
    rintro F ⟨x, hx, rfl⟩
    have hx' : x ∈ {x : Disc | x ≠ p ∧ ‖x.1‖ = 1} := hS ▸ hx
    rw [hS, (isPreconnected_circle_diff p hp).connectedComponentIn hx']
    rfl
  have h1 : {F ∈ connectedFaces (m := 2) Disc | p ∈ F}.encard ≤ 1 :=
    (encard_le_encard fun F hF' => hF hF'.1).trans (encard_singleton _).le
  rw [h p, hc, if_pos rfl] at h1
  norm_num at h1

/-- As in the source, the count `c(x)` does not depend on the chart: on a manifold with faces
the number of faces through `x` is the number of vanishing coordinates of `x` in every chart of
the maximal smooth atlas around `x`, not only in the preferred chart. -/
theorem isManifoldWithFaces_encard_eq_of_mem_maximalAtlas {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X] (h : IsManifoldWithFaces (m := m) X)
    {e : OpenPartialHomeomorph X (EuclideanQuadrant m)}
    (he : e ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanQuadrant m) ∞ X) {x : X}
    (hx : x ∈ e.source) :
    {F ∈ connectedFaces (m := m) X | x ∈ F}.encard =
      (Finset.univ.filter fun i : Fin m => (e x).1 i = 0).card := by
  obtain ⟨-, -, hM, hf⟩ := h
  rw [hf x]
  exact congrArg _ (OpenPartialHomeomorph.cornerIndex_eq_of_mem_maximalAtlas (by simp)
    (IsManifold.chart_mem_maximalAtlas x) he (mem_chart_source _ x) hx)

/-- A diffeomorphism of manifolds with corners keeps the index of each point (a chart of
the target composed with the diffeomorphism is a chart of the maximal atlas of the source). -/
theorem cornerIndex_diffeomorph_apply {m : ℕ} {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X] [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanQuadrant m) Y]
    [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ Y]
    (Φ : X ≃ₘ^∞⟮modelWithCornersEuclideanQuadrant m, modelWithCornersEuclideanQuadrant m⟯ Y)
    (x : X) : cornerIndex (m := m) (Φ x) = cornerIndex (m := m) x := by
  set e' := chartAt (EuclideanQuadrant m) (Φ x) with he'
  have he'm : e' ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanQuadrant m) ∞ Y :=
    IsManifold.chart_mem_maximalAtlas (Φ x)
  set e : OpenPartialHomeomorph X (EuclideanQuadrant m) :=
    Φ.toHomeomorph.toOpenPartialHomeomorph.trans e' with he
  have hem : e ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanQuadrant m) ∞ X := by
    refine e.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · refine (contMDiffOn_of_mem_maximalAtlas he'm).comp Φ.contMDiff.contMDiffOn ?_
      intro u hu
      simpa [he] using hu
    · refine Φ.symm.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas he'm).mono ?_)
      intro u hu
      simpa [he] using hu
  have hx : x ∈ e.source := by
    simp [he, he']
  exact (OpenPartialHomeomorph.cornerIndex_eq_of_mem_maximalAtlas (by simp)
    (IsManifold.chart_mem_maximalAtlas x) hem (mem_chart_source _ x) hx).symm

/-- Sanity (the notion is intrinsic): a manifold with corners diffeomorphic to a manifold with
faces is a manifold with faces; the diffeomorphism carries the faces through `x` bijectively to
the faces through its image. -/
theorem isManifoldWithFaces_of_diffeomorph {m : ℕ} {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanQuadrant m) Y] [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ Y]
    (Φ : X ≃ₘ^∞⟮modelWithCornersEuclideanQuadrant m, modelWithCornersEuclideanQuadrant m⟯ Y)
    (h : IsManifoldWithFaces (m := m) X) : IsManifoldWithFaces (m := m) Y := by
  obtain ⟨h1, h2, h3, hf⟩ := h
  have hc : ∀ x : X, cornerIndex (m := m) (Φ x) = cornerIndex (m := m) x :=
    cornerIndex_diffeomorph_apply Φ
  have hS : {y : Y | cornerIndex (m := m) y = 1} =
      Φ '' {x : X | cornerIndex (m := m) x = 1} := by
    ext y
    constructor
    · intro hy
      refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
      show cornerIndex (m := m) (Φ.symm y) = 1
      rw [← hc, Φ.apply_symm_apply]
      exact hy
    · rintro ⟨x, hx, rfl⟩
      show cornerIndex (m := m) (Φ x) = 1
      rw [hc]
      exact hx
  have hF : connectedFaces (m := m) Y =
      (fun F : Set X => Φ '' F) '' connectedFaces (m := m) X := by
    ext G
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hx : cornerIndex (m := m) (Φ.symm y) = 1 := by
        rw [← hc, Φ.apply_symm_apply]
        exact hy
      refine ⟨_, ⟨Φ.symm y, hx, rfl⟩, ?_⟩
      show Φ.toHomeomorph '' _ = _
      rw [Φ.toHomeomorph.image_closure, Φ.toHomeomorph.image_connectedComponentIn hx, hS]
      congr 2
      exact Φ.apply_symm_apply y
    · rintro ⟨F, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨Φ x, (hc x).trans hx, ?_⟩
      show Φ.toHomeomorph '' _ = _
      rw [Φ.toHomeomorph.image_closure, Φ.toHomeomorph.image_connectedComponentIn hx, hS]
      rfl
  refine ⟨Φ.toHomeomorph.t2Space, Φ.toHomeomorph.symm.secondCountableTopology,
    inferInstance, fun y => ?_⟩
  have hy : {G ∈ connectedFaces (m := m) Y | y ∈ G} =
      (fun F : Set X => Φ '' F) '' {F ∈ connectedFaces (m := m) X | Φ.symm y ∈ F} := by
    rw [hF]
    ext G
    constructor
    · rintro ⟨⟨F, hF', rfl⟩, ⟨x, hx, hxy⟩⟩
      refine ⟨F, ⟨hF', ?_⟩, rfl⟩
      rw [← hxy, Φ.symm_apply_apply]
      exact hx
    · rintro ⟨F, ⟨hF', hx⟩, rfl⟩
      exact ⟨⟨F, hF', rfl⟩, ⟨_, hx, Φ.apply_symm_apply y⟩⟩
  have hinj : Function.Injective fun F : Set X => Φ '' F := Φ.injective.image_injective
  rw [hy, hinj.encard_image, hf, ← hc, Φ.apply_symm_apply]

/-- Non-example (the teardrop in general form): when the stratum of index `1` is connected
there is at most one face, so a space with such a stratum and a point of index at least `2` is
not a manifold with faces. -/
theorem not_isManifoldWithFaces_of_isPreconnected {m : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant m) X]
    (hS : IsPreconnected {y : X | cornerIndex (m := m) y = 1}) {p : X}
    (hp : 2 ≤ cornerIndex (m := m) p) : ¬ IsManifoldWithFaces (m := m) X := by
  rintro ⟨-, -, -, h⟩
  have hF : connectedFaces (m := m) X ⊆ {closure {y : X | cornerIndex (m := m) y = 1}} := by
    rintro F ⟨x, hx, rfl⟩
    rw [hS.connectedComponentIn hx]
    rfl
  have h1 : {F ∈ connectedFaces (m := m) X | p ∈ F}.encard ≤ 1 :=
    (encard_le_encard fun F hF' => hF hF'.1).trans (encard_singleton _).le
  rw [h p] at h1
  have h2 : (2 : ℕ∞) ≤ cornerIndex (m := m) p := by exact_mod_cast hp
  exact absurd (h2.trans h1) (by norm_num)

/-- Non-example (the teardrop): there is a Hausdorff, second countable smooth surface
with corners that is not a manifold with faces. Its stratum of index `1` is one arc that leaves
the corner `p` and returns to it, so `p`, of index `2`, lies on one face only. -/
theorem exists_isPreconnected_not_isManifoldWithFaces :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanQuadrant 2) X) (p : X),
      T2Space X ∧ SecondCountableTopology X ∧
      IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ X ∧
      cornerIndex (m := 2) p = 2 ∧ IsPreconnected {y : X | cornerIndex (m := 2) y = 1} ∧
      {F ∈ connectedFaces (m := 2) X | p ∈ F}.encard = 1 ∧
      ¬ IsManifoldWithFaces (m := 2) X := by
  obtain ⟨X, _, _, p, h1, h2, h3, hp, hS, hcl⟩ := Manifold.exists_teardropCollar
  refine ⟨X, _, _, p, h1, h2, h3, hp, hS, ?_,
    not_isManifoldWithFaces_of_isPreconnected hS hp.ge⟩
  obtain ⟨z, hz⟩ : {y : X | cornerIndex (m := 2) y = 1}.Nonempty :=
    closure_nonempty_iff.1 ⟨p, hcl⟩
  have hset : {F ∈ connectedFaces (m := 2) X | p ∈ F} =
      {closure {y : X | cornerIndex (m := 2) y = 1}} := by
    ext F
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, -⟩
      rw [hS.connectedComponentIn hx]
      rfl
    · rintro rfl
      exact ⟨⟨z, hz, by rw [hS.connectedComponentIn hz]⟩, hcl⟩
  rw [hset, encard_singleton]

/-- Example 4.3.8 / Remark 4.3.5: a singularity datum of length `0` has empty
`E₀` (the fibres are manifolds over the datum of length `-1`, hence empty), so it is exactly a
space `X₀` with a rank-`n` inner-product bundle `ζ₀`. -/
theorem isEmpty_E_of_length_zero {n : ℕ} (D : SingularityDatum n 0) : IsEmpty D.E := by
  refine ⟨fun e => ?_⟩
  have h : IsEmpty ↥(D.p ⁻¹' {D.p e}) := (D.fiber (D.p e)).down.down
  exact h.false ⟨e, rfl⟩

/-- Sanity (Example 4.3.8): an `(X₀, ζ₀)`-manifold is its smooth stratum: for a datum of
length `0`, the stratum `M₀` is all of `M`. -/
theorem range_ι_eq_univ_of_length_zero {n : ℕ} (D : SingularityDatum n 0) {V : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {M : Type} [TopologicalSpace M]
    (s : SingularityDatum.Step.Structure D V M) : range s.ι = univ := by
  have h : IsEmpty ↥(range s.ι)ᶜ := s.regular.down.down
  exact compl_empty_iff.1 (isEmpty_coe_sort.1 h)

/-- Sanity (degenerate): in codimension `V` with `dim V > n - k` the stratum `M_k` is empty (the
source only allows `dim V ≤ n - k`; `T ⊕ V ≃ q*ζ` forces the emptiness). -/
theorem isEmpty_S_of_lt_finrank {n k : ℕ} {P : SingularityDatum.Stage}
    (D : SingularityDatum.Step n k P) {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [FiniteDimensional ℝ V] {M : Type} [TopologicalSpace M]
    (s : SingularityDatum.Step.Structure D V M) (h : n - k < Module.finrank ℝ V) :
    IsEmpty s.S := by
  refine ⟨fun y => ?_⟩
  have e1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - k)) × V) =
      Module.finrank ℝ (D.ζ (s.q y)) := (s.tangentEquiv y).toLinearEquiv.finrank_eq
  have e2 : Module.finrank ℝ (D.ζ (s.q y)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - k))) :=
    (Trivialization.continuousLinearEquivAt ℝ
      (trivializationAt (EuclideanSpace ℝ (Fin (n - k))) D.ζ (s.q y)) (s.q y)
      (FiberBundle.mem_baseSet_trivializationAt' (s.q y))).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, finrank_euclideanSpace_fin] at e1
  rw [finrank_euclideanSpace_fin] at e2
  omega

/-- Sanity (characterisation, Remark 4.3.6): an `X⃗`-manifold of dimension `m < n` over an
`n`-dimensional singularity datum has empty deepest stratum `M_n`, since there is no room for
a stratum of that codimension. -/
theorem isEmpty_S_of_dim_lt {n m : ℕ} (D : SingularityDatum n n)
    (M : D.XManifoldOfDim m) (h : m < n) : IsEmpty M.str.S :=
  isEmpty_S_of_lt_finrank D M.str (by rw [finrank_euclideanSpace_fin]; omega)

/-- The total space `E₀ = ∅` over a point. -/
abbrev pointE : Type := TotalSpace Empty (Bundle.Trivial PUnit Empty)

/-- The point datum `X₀ = pt`, `ζ₀ = ℝ⁰`, `E₀ = ∅`, `n = 0`. -/
def pointDatum : SingularityDatum 0 0 where
  prev := PUnit.unit
  X := PUnit
  ζ := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (0 - 0)))
  E := pointE
  p := TotalSpace.proj
  compactSpace_fiber x := by
    have : IsEmpty ↥((TotalSpace.proj : pointE → PUnit) ⁻¹' {x}) := ⟨fun z => z.1.2.elim⟩
    infer_instance
  fiber x := ⟨⟨⟨fun z => z.1.2.elim⟩⟩⟩
  exists_trivialization x := by
    refine ⟨Empty, inferInstance, Bundle.Trivial.trivialization PUnit Empty, ⟨⟨⟨fun z => z.elim⟩⟩⟩,
      mem_univ _, fun _ => ⟨IsOpenEmbedding.of_isEmpty _, fun z => z.1.2.elim⟩⟩

/-- The dimension `0 - dim ℝ⁰ - 0` of the stratum of a point. -/
abbrev pointDim : ℕ := 0 - Module.finrank ℝ (EuclideanSpace ℝ (Fin (0 - 0))) - 0

instance : Subsingleton (EuclideanSpace ℝ (Fin pointDim)) := by
  rw [show pointDim = 0 by simp [pointDim]]
  infer_instance

instance : IsEmpty pointE := ⟨fun z => z.2.elim⟩

instance : IsEmpty pointDatum.E := inferInstanceAs (IsEmpty pointE)

/-- Example 4.3.8 / Remark 4.3.15 at `n = 0`: over the point datum, the point is a
nonempty `X⃗`-manifold of dimension `0`. This separates the mapping-cylinder reading of (v) from the
literal one, under which every `(X₀, ζ₀)`-manifold is empty. -/
theorem nonempty_structure_point :
    ∃ M : SingularityDatum.XManifoldOfDim pointDatum 0, Nonempty M.carrier := by
  refine ⟨⟨EuclideanSpace ℝ (Fin pointDim), {
    S := EuclideanSpace ℝ (Fin pointDim)
    ι := id
    isClosedEmbedding := IsClosedEmbedding.id
    q := fun _ => PUnit.unit
    continuous_q := continuous_const
    tangentEquiv := fun _ =>
      (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) :
        (EuclideanSpace ℝ (Fin pointDim) × EuclideanSpace ℝ (Fin (0 - 0))) ≃L[ℝ]
          EuclideanSpace ℝ (Fin (0 - 0)))
    continuous_tangentEquiv := by
      apply continuous_of_const
      intro a b
      have : Subsingleton (TotalSpace (EuclideanSpace ℝ (Fin (0 - 0))) pointDatum.ζ) := by
        refine ⟨fun u v => ?_⟩
        obtain ⟨bu, fu⟩ := u
        obtain ⟨bv, fv⟩ := v
        have hf : ∀ w w' : EuclideanSpace ℝ (Fin (0 - 0)), w = w' := fun w w' => by
          ext i; exact i.elim0
        cases bu; cases bv
        exact congrArg _ (hf fu fv)
      exact Subsingleton.elim _ _
    link := ⟨⟨⟨fun z => z.1.1.2.elim⟩⟩⟩
    link_fiber := fun y => ⟨univ, ⟨y, mem_univ _⟩, fun w => isEmptyElim w.1.1,
      ⟨⟨⟨fun z => z.1.2.elim⟩⟩⟩, ⟨⟨⟨fun w => w.1.1.2.elim⟩⟩⟩, id, isOpen_univ,
      fun e => isEmptyElim e.1, rfl, isOpen_univ.isOpenEmbedding_subtypeVal, contMDiffOn_id,
      mfderiv_id, fun e => isEmptyElim e.1, IsOpenEmbedding.of_isEmpty _, trivial,
      IsOpenEmbedding.of_isEmpty _⟩
    regular := ⟨⟨by simp⟩⟩
    cone := fun w => w.2.1.1.2.elim
    cone_one := fun z => z.1.1.2.elim
    cone_notMem := fun _ z => z.1.1.2.elim
    isOpenEmbedding_cone := IsOpenEmbedding.of_isEmpty _
    isOpen_range := by
      convert isOpen_univ
      exact eq_univ_of_forall fun x => ⟨.inr x, rfl⟩
    isQuotientMap := by
      refine isQuotientMap_iff_isClosed.2 ⟨?_, fun s => ?_⟩
      · rintro ⟨x, hx⟩
        exact ⟨.inr x, Subtype.ext rfl⟩
      · rcases s.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
        · simp
        · have : s = univ := eq_univ_of_forall fun v =>
            (Subsingleton.elim (α := ↥(range (Sum.elim _ id))) u v) ▸ hu
          simp [this]
    range_subset_cone := fun h => absurd h (lt_irrefl 0)
    isEmb_cone := ⟨⟨⟨⟨fun w => w.1.1.1.2.elim⟩⟩⟩, trivial, IsOpenEmbedding.of_isEmpty _⟩ }⟩,
    ⟨0⟩⟩

/-- Example 4.3.8: some datum with empty link has a point as a manifold of dimension `0`,
so a stratum point need not lie in the image of the cone. -/
theorem exists_point_manifold : ∃ D : SingularityDatum 0 0, IsEmpty D.E ∧
    ∃ M : SingularityDatum.XManifoldOfDim D 0, Nonempty M.carrier :=
  ⟨pointDatum, inferInstance, nonempty_structure_point⟩

/-- The dimension of the codimension of a manifold over a datum. -/
@[simp] def codimRank {n k : ℕ} {P : SingularityDatum.Stage} {D : SingularityDatum.Step n k P}
    {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (_ : D.XManifold V) : ℕ :=
  Module.finrank ℝ V

/-- Sanity (value): a point in dimension `1` over a datum with `n = 0` has codimension zero. -/
theorem exists_codimRank_eq_zero : ∃ D : SingularityDatum 0 0,
    ∃ M : SingularityDatum.XManifoldOfDim D 1, Nonempty M.carrier ∧ codimRank M = 0 := by
  obtain ⟨M, hM⟩ := nonempty_structure_point
  exact ⟨pointDatum, M, hM, by simp⟩

/-- Outside `m ≤ n` the codimension is zero. -/
theorem exists_point_manifold_default : ∃ D : SingularityDatum 0 0,
    ∃ M : SingularityDatum.XManifoldOfDim D 1, Nonempty M.carrier :=
  ⟨pointDatum, nonempty_structure_point⟩

variable {n k : ℕ} {P : SingularityDatum.Stage} {D : SingularityDatum.Step n k P} {V : Type}
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The boundary of an `X⃗`-manifold with collared boundary lies in the
closure of the interior, `∂W ⊆ closure (W - ∂W)` (along the collar, `c(b, t) → c(b, 0)`). -/
theorem boundary_mem_closure_compl (W : SingularityDatum.Step.XManifoldWithBoundary D V)
    (b : W.boundary.carrier) :
    W.collar (b, ⟨0, left_mem_Ico.2 zero_lt_one⟩) ∈
      closure (range fun b' => W.collar (b', ⟨0, left_mem_Ico.2 zero_lt_one⟩))ᶜ := by
  set z : ↥(Ico (0 : ℝ) 1) := ⟨0, left_mem_Ico.2 zero_lt_one⟩
  let t : ℕ → ↥(Ico (0 : ℝ) 1) := fun j => ⟨1 / 2 * (1 / ((j : ℝ) + 1)), by
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact ⟨by positivity, by linarith⟩⟩
  have htpos : ∀ j, (0 : ℝ) < (t j : ℝ) := fun j => by
    show (0 : ℝ) < 1 / 2 * (1 / ((j : ℝ) + 1)); positivity
  have ht : Filter.Tendsto t Filter.atTop (𝓝 z) := by
    refine tendsto_subtype_rng.2 ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
    simpa [t, z] using this
  have hlim : Filter.Tendsto (fun j => W.collar (b, t j)) Filter.atTop (𝓝 (W.collar (b, z))) :=
    (W.isOpenEmbedding_collar.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds ht)
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun j => ?_)
  rintro ⟨b', hb'⟩
  have h2 := congrArg (fun p : W.boundary.carrier × ↥(Ico (0 : ℝ) 1) => (p.2 : ℝ))
    (W.isOpenEmbedding_collar.injective hb')
  have h3 : (0 : ℝ) = (t j : ℝ) := h2
  linarith [htpos j]

/-- The source `M₀` of a bordism `M₀ → M₁` of `X⃗`-manifolds is
compact (a closed subspace of the compact total space, via its collar). -/
theorem compactSpace_source {M₀ M₁ : SingularityDatum.Step.XManifold D (V × ℝ)}
    (W : SingularityDatum.Step.XBordism D V M₀ M₁) : CompactSpace M₀.carrier := by
  set z : ↥(Ico (0 : ℝ) 1) := ⟨0, left_mem_Ico.2 zero_lt_one⟩
  set z' : ↥(Ioc (-1 : ℝ) 0) := ⟨0, right_mem_Ioc.2 neg_one_lt_zero⟩
  have hrange : (range fun b => W.collar₀ (b, z)) =
      ((range fun b => W.collar₀ (b, z)) ∪ range fun b => W.collar₁ (b, z')) ∩
        (range W.collar₁)ᶜ := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨Or.inl ⟨b, rfl⟩, fun h => W.disjoint.ne_of_mem ⟨(b, z), rfl⟩ h rfl⟩
    · rintro ⟨h | ⟨b, rfl⟩, h'⟩
      · exact h
      · exact absurd ⟨(b, z'), rfl⟩ h'
  have hc : IsClosedEmbedding fun b => W.collar₀ (b, z) :=
    ⟨W.isOpenEmbedding_collar₀.isEmbedding.comp (isEmbedding_prodMkLeft z), by
      rw [hrange]
      exact W.isClosed_boundary.inter W.isOpenEmbedding_collar₁.isOpen_range.isClosed_compl⟩
  exact hc.compactSpace

/-- Sanity (degenerate case): if `∂W` is empty, the interior structure is an `X⃗`-manifold of
codimension `V` on a space homeomorphic to `W` (the complement of the empty boundary). -/
theorem exists_xManifold_homeomorph_of_isEmpty_boundary
    (W : SingularityDatum.Step.XManifoldWithBoundary D V) [IsEmpty W.boundary.carrier] :
    ∃ M : SingularityDatum.Step.XManifold D V, Nonempty (M.carrier ≃ₜ W.carrier) := by
  refine ⟨⟨_, W.interior⟩, ⟨?_⟩⟩
  have h : (range fun b => W.collar (b, ⟨0, left_mem_Ico.2 zero_lt_one⟩))ᶜ = univ := by
    rw [range_eq_empty, compl_empty]
  exact (Homeomorph.setCongr h).trans (Homeomorph.Set.univ _)

namespace Framed

open Manifold

/-- The empty total space over `X`. -/
abbrev EmptyE (X : Type) : Type := TotalSpace Empty (Bundle.Trivial X Empty)

instance (X : Type) : IsEmpty (EmptyE X) := ⟨fun z => z.2.elim⟩

/-- The datum of length `0` with `X₀ = X`, `ζ₀ = ℝⁿ` trivial, `E₀ = ∅` (Example 4.3.8). -/
def trivDatum (X : Type) [TopologicalSpace X] (n : ℕ) : SingularityDatum n 0 where
  prev := PUnit.unit
  X := X
  ζ := Bundle.Trivial X (EuclideanSpace ℝ (Fin (n - 0)))
  E := EmptyE X
  p := TotalSpace.proj
  compactSpace_fiber x := by
    have : IsEmpty ↥((TotalSpace.proj : EmptyE X → X) ⁻¹' {x}) := ⟨fun z => z.1.2.elim⟩
    infer_instance
  fiber x := ⟨⟨⟨fun z => z.1.2.elim⟩⟩⟩
  exists_trivialization x := ⟨Empty, inferInstance, Bundle.Trivial.trivialization X Empty,
    ⟨⟨⟨fun z => z.elim⟩⟩⟩, mem_univ _, fun _ => ⟨IsOpenEmbedding.of_isEmpty _, fun z => z.1.2.elim⟩⟩

/-- The framed datum of length `0` (Remark 4.3.15): `X₀ = pt`, `ζ₀ = ℝⁿ`, `E₀ = ∅`. -/
abbrev framedDatum (n : ℕ) : SingularityDatum n 0 := trivDatum PUnit n

instance (X : Type) [TopologicalSpace X] (n : ℕ) : IsEmpty (trivDatum X n).E :=
  inferInstanceAs (IsEmpty (EmptyE X))

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The model stratum `ℝ^(n - dim V)` of a framed manifold of codimension `V`. -/
abbrev Str (n : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V] : Type :=
  EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - 0))

/-- The fibre `ℝⁿ` of `ζ₀`. -/
abbrev Fib (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n - 0))

/-- An `(X₀, ζ₀)`-manifold over `trivDatum X n`: a manifold `M` parametrised
homeomorphically by `ℝ^(n - dim V)` (through `ι`), with `q` and `F y : T_y ⊕ V ≃ ℝⁿ` continuous. -/
abbrev framedStructureOn {X : Type} [TopologicalSpace X] {M : Type} [TopologicalSpace M]
    (ι : Str n V → M) (hι : IsClosedEmbedding ι) (hs : Function.Surjective ι) (q : Str n V → X)
    (hq : Continuous q) (F : Str n V → (Str n V × V) ≃L[ℝ] Fib n)
    (hF : Continuous fun p : Str n V × Str n V × V => F p.1 p.2) :
    (trivDatum X n).Structure V M where
  hausdorff := (hι.isEmbedding.toHomeomorphOfSurjective hs).t2Space
  S := Str n V
  ι := ι
  isClosedEmbedding := hι
  q := q
  continuous_q := hq
  tangentEquiv := F
  continuous_tangentEquiv := by
    refine (Bundle.Trivial.isInducing_toProd X (Fib n)).continuous_iff.2 ?_
    have h1 := (tangentBundleModelSpaceHomeomorph (𝓡 (n - Module.finrank ℝ V - 0))).continuous
    refine (hq.comp (continuous_fst.comp (h1.comp continuous_fst))).prodMk ?_
    exact hF.comp (((continuous_fst.comp (h1.comp continuous_fst))).prodMk
      ((continuous_snd.comp (h1.comp continuous_fst)).prodMk continuous_snd))
  link := ⟨⟨⟨fun z => isEmptyElim z.1.1⟩⟩⟩
  link_fiber := fun y => ⟨univ, ⟨y, mem_univ _⟩, fun w => isEmptyElim w.1.1,
    ⟨⟨⟨fun z => isEmptyElim z.1⟩⟩⟩, ⟨⟨⟨fun w => isEmptyElim w.1.1⟩⟩⟩, id, isOpen_univ,
    fun e => isEmptyElim e.1, rfl, isOpen_univ.isOpenEmbedding_subtypeVal, contMDiffOn_id,
    mfderiv_id, fun e => isEmptyElim e.1, IsOpenEmbedding.of_isEmpty _, trivial,
    IsOpenEmbedding.of_isEmpty _⟩
  regular := ⟨⟨⟨fun x => x.2 (hs x.1)⟩⟩⟩
  cone := fun w => isEmptyElim w.2.1.1
  cone_one := fun z => isEmptyElim z.1.1
  cone_notMem := fun _ z => isEmptyElim z.1.1
  isOpenEmbedding_cone := IsOpenEmbedding.of_isEmpty _
  isOpen_range := by
    convert isOpen_univ
    exact eq_univ_of_forall fun x => ⟨.inr (hs x).choose, (hs x).choose_spec⟩
  isQuotientMap := by
    have he : IsClosedEmbedding (Sum.elim (fun w : ↥(Ioc (0 : ℝ) 1) ×
        {z : (trivDatum X n).E × Str n V // (trivDatum X n).p z.1 = q z.2} =>
          (isEmptyElim w.2.1.1 : M)) ι) := by
      refine IsClosedEmbedding.sumElim ?_ hι ?_
      · exact ⟨IsOpenEmbedding.of_isEmpty _ |>.isEmbedding, by
          convert isClosed_empty; exact range_eq_empty _⟩
      · rintro (a | a) (b | b) h
        · exact isEmptyElim a.2.1.1
        · exact isEmptyElim a.2.1.1
        · exact isEmptyElim b.2.1.1
        · exact congrArg Sum.inr (hι.injective h)
    exact (IsInducing.of_comp he.continuous.rangeFactorization continuous_subtype_val
      he.isInducing).isQuotientMap_of_surjective rangeFactorization_surjective
  range_subset_cone := fun h => absurd h (lt_irrefl 0)
  isEmb_cone := ⟨⟨⟨⟨fun w => isEmptyElim w.1.1.1⟩⟩⟩, trivial, IsOpenEmbedding.of_isEmpty _⟩

/-- `framedStructureOn` over the framed datum (`X₀ = pt`). -/
abbrev framedStructure {M : Type} [TopologicalSpace M] (ι : Str n V → M)
    (hι : IsClosedEmbedding ι) (hs : Function.Surjective ι)
    (F : Str n V → (Str n V × V) ≃L[ℝ] Fib n)
    (hF : Continuous fun p : Str n V × Str n V × V => F p.1 p.2) :
    (framedDatum n).Structure V M :=
  framedStructureOn ι hι hs (fun _ => PUnit.unit) continuous_const F hF

/-- The codimension `ℝ^(n - m)` of a top-dimensional framed manifold, `m = n = 1`. -/
abbrev Cod : Type := EuclideanSpace ℝ (Fin (1 - 1))

instance : Subsingleton Cod := ⟨fun a b => by ext i; exact i.elim0⟩

/-- The stratum `ℝ^(1 - dim (Cod ⊕ ℝ))` of a framed point. -/
abbrev PtS : Type := Str 1 (Cod × ℝ)

theorem dim_ptS : 1 - Module.finrank ℝ (Cod × ℝ) - 0 = 0 := by simp [Module.finrank_prod]

local instance : Unique PtS where
  default := 0
  uniq a := by
    ext i
    have := i.2
    have := dim_ptS
    omega

instance : Subsingleton PtS := inferInstance

/-- The stratum `ℝ^(1 - dim Cod)` of a framed `1`-manifold. -/
abbrev LineS : Type := Str 1 Cod

/-- The coordinate `ℝ^(1 - dim Cod) ≃ ℝ`. -/
def ell : LineS ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The coordinate `ℝ^(1 - 0) ≃ ℝ` of the fibre of `ζ₀`. -/
def fibEquiv : Fib 1 ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- `T pt ⊕ (Cod ⊕ ℝ) ≃ ℝ`, `(a, (w, r)) ↦ r`. -/
def ptLin : (PtS × (Cod × ℝ)) ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.snd ℝ Cod ℝ).comp (ContinuousLinearMap.snd ℝ PtS (Cod × ℝ)))
    ((ContinuousLinearMap.inr ℝ PtS (Cod × ℝ)).comp (ContinuousLinearMap.inr ℝ Cod ℝ))
    (fun _ => Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl))
    (fun _ => rfl)

theorem ptLin_apply (x : PtS × (Cod × ℝ)) : ptLin x = x.2.2 := rfl

/-- `T ℝ ⊕ Cod ≃ ℝ`, `(v, w) ↦ ell v`. -/
def lineLin : (LineS × Cod) ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (ell.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ LineS Cod))
    ((ContinuousLinearMap.inl ℝ LineS Cod).comp ell.symm.toContinuousLinearMap)
    (fun x => Prod.ext (by simp) (Subsingleton.elim _ _)) (fun r => by simp)

theorem lineLin_apply (x : LineS × Cod) : lineLin x = ell x.1 := rfl

/-- The framing `x ↦ c · L x` of `ζ₀ = ℝ¹`, for `c ≠ 0`. -/
def frame {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] (L : X ≃L[ℝ] ℝ)
    (c : ℝ) (hc : c ≠ 0) : X ≃L[ℝ] Fib 1 :=
  (L.trans (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc))).trans fibEquiv.symm

theorem frame_apply {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (L : X ≃L[ℝ] ℝ) (c : ℝ) (hc : c ≠ 0) (x : X) : frame L c hc x = fibEquiv.symm (L x * c) :=
  rfl

open Real

/-- `θ = (2 / π) arctan : ℝ ≅ (-1, 1)`. -/
def θ (x : ℝ) : ℝ := 2 / π * arctan x

/-- The derivative of `θ`. -/
def θd (x : ℝ) : ℝ := 2 / π * (1 / (1 + x ^ 2))

theorem hasDerivAt_θ (x : ℝ) : HasDerivAt θ (θd x) x := (hasDerivAt_arctan x).const_mul _

theorem θd_pos (x : ℝ) : 0 < θd x := by unfold θd; have := pi_pos; positivity

theorem continuous_θd : Continuous θd := by
  unfold θd
  exact continuous_const.mul (continuous_const.div (continuous_const.add (continuous_pow 2))
    fun x => by positivity)

theorem contDiff_θ : ContDiff ℝ ∞ θ := contDiff_const.mul contDiff_arctan

theorem θ_strictMono : StrictMono θ :=
  arctan_strictMono.const_mul (by have := pi_pos; positivity)

theorem θ_zero : θ 0 = 0 := by simp [θ]

theorem θ_mem (x : ℝ) : θ x ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := neg_pi_div_two_lt_arctan x
  have h2 := arctan_lt_pi_div_two x
  have hp := pi_pos
  unfold θ
  rw [div_mul_eq_mul_div]
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem θ_tan {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : θ (tan (π / 2 * y)) = y := by
  have hp := pi_pos
  rw [θ, arctan_tan (by nlinarith [hy.1]) (by nlinarith [hy.2])]
  field_simp

/-- `θ : ℝ ≅ (-1, 1)`, an order isomorphism, hence a homeomorphism. -/
def Θ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
  (StrictMono.orderIsoOfSurjective _ (θ_strictMono.codRestrict θ_mem) fun y =>
    ⟨_, Subtype.ext (θ_tan y.2)⟩).toHomeomorph

theorem coe_Θ (x : ℝ) : (Θ x : ℝ) = θ x := rfl

/-- `G₀ x = -exp (-x)`, a diffeomorphism `ℝ ≅ (-∞, 0)`. -/
def G₀ (x : ℝ) : ℝ := -exp (-x)

/-- `G₁ x = exp x`, a diffeomorphism `ℝ ≅ (0, ∞)`. -/
def G₁ (x : ℝ) : ℝ := exp x

theorem hasDerivAt_G₀ (x : ℝ) : HasDerivAt G₀ (exp (-x)) x := by
  have := ((hasDerivAt_neg x).exp).neg
  have e : G₀ = -fun x => exp (-x) := rfl
  rw [e]
  simpa using this

theorem hasDerivAt_G₁ (x : ℝ) : HasDerivAt G₁ (exp x) x := hasDerivAt_exp x

theorem contDiff_G₀ : ContDiff ℝ ∞ G₀ := (contDiff_exp.comp contDiff_neg).neg

theorem contDiff_G₁ : ContDiff ℝ ∞ G₁ := contDiff_exp

theorem isOpenEmbedding_exp : IsOpenEmbedding exp := by
  have := isOpen_Ioi.isOpenEmbedding_subtypeVal.comp expOrderIso.toHomeomorph.isOpenEmbedding
  exact this

theorem isOpenEmbedding_G₀ : IsOpenEmbedding G₀ :=
  (Homeomorph.neg ℝ).isOpenEmbedding.comp
    (isOpenEmbedding_exp.comp (Homeomorph.neg ℝ).isOpenEmbedding)

theorem isOpenEmbedding_G₁ : IsOpenEmbedding G₁ := isOpenEmbedding_exp

/-- `u₀ = 1 + θ ∘ G₀ : ℝ ≅ (0, 1)`: the collar coordinate `t` with `-1 + t = θ (G₀ x)`. -/
def u₀ (x : ℝ) : ℝ := 1 + θ (G₀ x)

/-- `u₁ = θ ∘ G₁ - 1 : ℝ ≅ (-1, 0)`: the collar coordinate `t` with `1 + t = θ (G₁ x)`. -/
def u₁ (x : ℝ) : ℝ := θ (G₁ x) - 1

theorem θ_neg_iff (x : ℝ) : θ x < 0 ↔ x < 0 := by
  conv_lhs => rw [← θ_zero]
  exact θ_strictMono.lt_iff_lt

theorem θ_pos_iff (x : ℝ) : 0 < θ x ↔ 0 < x := by
  conv_lhs => rw [← θ_zero]
  exact θ_strictMono.lt_iff_lt

theorem u₀_mem (x : ℝ) : u₀ x ∈ Ioo (0 : ℝ) 1 := by
  have h1 := (θ_mem (G₀ x)).1
  have h2 := (θ_neg_iff (G₀ x)).2 (by unfold G₀; linarith [exp_pos (-x)])
  constructor <;> unfold u₀ <;> linarith

theorem u₁_mem (x : ℝ) : u₁ x ∈ Ioo (-1 : ℝ) 0 := by
  have h1 := (θ_mem (G₁ x)).2
  have h2 := (θ_pos_iff (G₁ x)).2 (exp_pos x)
  constructor <;> unfold u₁ <;> linarith

theorem u₀_strictMono : StrictMono u₀ := fun a b h => by
  unfold u₀
  have : G₀ a < G₀ b := by unfold G₀; simp only [neg_lt_neg_iff, exp_lt_exp]; linarith
  linarith [θ_strictMono this]

theorem u₁_strictMono : StrictMono u₁ := fun a b h => by
  unfold u₁
  have : G₁ a < G₁ b := by unfold G₁; simp only [exp_lt_exp]; linarith
  linarith [θ_strictMono this]

theorem u₀_surj (t : Ioo (0 : ℝ) 1) : ∃ x, u₀ x = t := by
  have hy : (t : ℝ) - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hs : tan (π / 2 * ((t : ℝ) - 1)) < 0 := by
    rw [← θ_neg_iff, θ_tan hy]; linarith [t.2.2]
  refine ⟨-log (-tan (π / 2 * ((t : ℝ) - 1))), ?_⟩
  rw [u₀, G₀, neg_neg, exp_log (by linarith), neg_neg, θ_tan hy]
  ring

theorem u₁_surj (t : Ioo (-1 : ℝ) 0) : ∃ x, u₁ x = t := by
  have hy : (t : ℝ) + 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hs : 0 < tan (π / 2 * ((t : ℝ) + 1)) := by
    rw [← θ_pos_iff, θ_tan hy]; linarith [t.2.1]
  refine ⟨log (tan (π / 2 * ((t : ℝ) + 1))), ?_⟩
  rw [u₁, G₁, exp_log hs, θ_tan hy]
  ring

/-- `u₀ : ℝ ≅ (0, 1)`. -/
def U₀ : ℝ ≃ₜ Ioo (0 : ℝ) 1 :=
  (StrictMono.orderIsoOfSurjective _ (u₀_strictMono.codRestrict u₀_mem) fun t =>
    (u₀_surj t).imp fun _ h => Subtype.ext h).toHomeomorph

/-- `u₁ : ℝ ≅ (-1, 0)`. -/
def U₁ : ℝ ≃ₜ Ioo (-1 : ℝ) 0 :=
  (StrictMono.orderIsoOfSurjective _ (u₁_strictMono.codRestrict u₁_mem) fun t =>
    (u₁_surj t).imp fun _ h => Subtype.ext h).toHomeomorph

theorem coe_U₀ (x : ℝ) : (U₀ x : ℝ) = u₀ x := rfl

theorem coe_U₁ (x : ℝ) : (U₁ x : ℝ) = u₁ x := rfl

/-- The framing coefficient on the incoming collar chart: `(θ ∘ G₀)'`. -/
def c₀ (x : ℝ) : ℝ := θd (G₀ x) * exp (-x)

/-- The framing coefficient on the outgoing collar chart: `(θ ∘ G₁)'`. -/
def c₁ (x : ℝ) : ℝ := θd (G₁ x) * exp x

theorem c₀_ne (x : ℝ) : c₀ x ≠ 0 := (mul_pos (θd_pos _) (exp_pos _)).ne'

theorem c₁_ne (x : ℝ) : c₁ x ≠ 0 := (mul_pos (θd_pos _) (exp_pos _)).ne'

theorem hasDerivAt_u₀ (x : ℝ) : HasDerivAt u₀ (c₀ x) x := by
  have := ((hasDerivAt_θ (G₀ x)).comp x (hasDerivAt_G₀ x)).const_add 1
  exact this

theorem hasDerivAt_u₁ (x : ℝ) : HasDerivAt u₁ (c₁ x) x := by
  have := ((hasDerivAt_θ (G₁ x)).comp x (hasDerivAt_G₁ x)).sub_const 1
  exact this

theorem continuous_c₀ : Continuous c₀ :=
  (continuous_θd.comp contDiff_G₀.continuous).mul (continuous_exp.comp continuous_neg)

theorem continuous_c₁ : Continuous c₁ :=
  (continuous_θd.comp contDiff_G₁.continuous).mul continuous_exp

/-- The total space `W = [-1, 1]` of the bordism. -/
abbrev Wc : Type := Icc (-1 : ℝ) 1

/-- `0 ∈ [0, 1)`. -/
abbrev z0 : ↥(Ico (0 : ℝ) 1) := ⟨0, left_mem_Ico.2 zero_lt_one⟩

/-- The incoming collar `pt × [0, 1) → W`, `t ↦ -1 + t`. -/
def collar₀ (p : PtS × ↥(Ico (0 : ℝ) 1)) : Wc :=
  ⟨-1 + p.2.1, by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩

/-- `0 ∈ (-1, 0]`. -/
abbrev z1 : ↥(Ioc (-1 : ℝ) 0) := ⟨0, right_mem_Ioc.2 neg_one_lt_zero⟩

/-- The outgoing collar `pt × (-1, 0] → W`, `t ↦ 1 + t` (outward normal at `1`). -/
def collar₁ (p : PtS × ↥(Ioc (-1 : ℝ) 0)) : Wc :=
  ⟨1 + p.2.1, by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩

/-- The boundary `∂W = {-1, 1}`. -/
abbrev Bd : Set Wc := (range fun b => collar₀ (b, z0)) ∪ range fun b => collar₁ (b, z1)

theorem mem_Bd (x : Wc) : x ∈ Bd ↔ (x : ℝ) = -1 ∨ (x : ℝ) = 1 := by
  constructor
  · rintro (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · left; simp [collar₀]
    · right; simp [collar₁]
  · rintro (h | h)
    · exact Or.inl ⟨default, Subtype.ext (by simp [collar₀, h])⟩
    · exact Or.inr ⟨default, Subtype.ext (by simp [collar₁, h])⟩

/-- The interior `W - ∂W`. -/
abbrev Int' : Type := ↥Bdᶜ

/-- `(-1, 1) ≅ W - ∂W`. -/
def K : Ioo (-1 : ℝ) 1 ≃ₜ Int' where
  toFun x := ⟨⟨x.1, Ioo_subset_Icc_self x.2⟩, by
    rw [mem_compl_iff, mem_Bd]; rintro (h | h) <;> simp only at h <;> linarith [x.2.1, x.2.2]⟩
  invFun y := ⟨y.1.1, lt_of_le_of_ne y.1.2.1 fun h => y.2 ((mem_Bd _).2 (Or.inl h.symm)),
    lt_of_le_of_ne y.1.2.2 fun h => y.2 ((mem_Bd _).2 (Or.inr h))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 (continuous_induced_rng.2 continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.2
    (continuous_subtype_val.comp continuous_subtype_val : Continuous fun y : Int' => (y.1.1 : ℝ))

/-- The stratum of the interior: `ℝ ≅ W - ∂W`, `z ↦ θ (ell z)`. -/
def hInt : LineS ≃ₜ Int' := ell.toHomeomorph.trans (Θ.trans K)

theorem coe_hInt (z : LineS) : ((hInt z : Wc) : ℝ) = θ (ell z) := by
  simp [hInt, K, coe_Θ]

/-- The incoming product chart `ℝ ≅ pt × (0, 1)`, `z ↦ (pt, u₀ (ell z))`. -/
def hCol₀ : LineS ≃ₜ PtS × ↥(Ioo (0 : ℝ) 1) :=
  ell.toHomeomorph.trans (U₀.trans (Homeomorph.uniqueProd PtS _).symm)

/-- The outgoing product chart `ℝ ≅ pt × (-1, 0)`, `z ↦ (pt, u₁ (ell z))`. -/
def hCol₁ : LineS ≃ₜ PtS × ↥(Ioo (-1 : ℝ) 0) :=
  ell.toHomeomorph.trans (U₁.trans (Homeomorph.uniqueProd PtS _).symm)

theorem coe_hCol₀ (z : LineS) : ((hCol₀ z).2 : ℝ) = u₀ (ell z) := rfl

theorem coe_hCol₁ (z : LineS) : ((hCol₁ z).2 : ℝ) = u₁ (ell z) := rfl

theorem continuous_frame_line {c : ℝ → ℝ} (hc : Continuous c) (hne : ∀ x, c x ≠ 0) :
    Continuous fun p : LineS × LineS × Cod => frame lineLin (c (ell p.1)) (hne _) p.2 := by
  simp only [frame_apply, lineLin_apply]
  exact fibEquiv.symm.continuous.comp
    ((ell.continuous.comp (continuous_fst.comp continuous_snd)).mul
      (hc.comp (ell.continuous.comp continuous_fst)))

/-- The positively framed point `pt₊`: `T pt ⊕ (Cod ⊕ ℝ) ≃ ℝ¹`, `(a, (w, r)) ↦ r`. -/
abbrev ptPos : (framedDatum 1).XManifold (Cod × ℝ) where
  carrier := PtS
  str := framedStructure id IsClosedEmbedding.id Function.surjective_id
    (fun _ => frame ptLin 1 one_ne_zero)
    ((frame ptLin 1 one_ne_zero).continuous.comp continuous_snd)

/-- The framed open interval `W - ∂W = (-1, 1)`: stratum `ℝ` through `θ`, framing the
`W`-velocity `v ↦ θ' · v`. -/
abbrev intStr : (framedDatum 1).Structure Cod Int' :=
  framedStructure hInt hInt.isClosedEmbedding hInt.surjective
    (fun z => frame lineLin (θd (ell z)) (θd_pos _).ne')
    (continuous_frame_line continuous_θd fun x => (θd_pos x).ne')

/-- The product of `pt₊` with `(0, 1)` (incoming collar). -/
abbrev colStr₀ : (framedDatum 1).Structure Cod (PtS × ↥(Ioo (0 : ℝ) 1)) :=
  framedStructure hCol₀ hCol₀.isClosedEmbedding hCol₀.surjective
    (fun z => frame lineLin (c₀ (ell z)) (c₀_ne _)) (continuous_frame_line continuous_c₀ c₀_ne)

/-- The product of `pt₊` with `(-1, 0)` (outgoing collar). -/
abbrev colStr₁ : (framedDatum 1).Structure Cod (PtS × ↥(Ioo (-1 : ℝ) 0)) :=
  framedStructure hCol₁ hCol₁.isClosedEmbedding hCol₁.surjective
    (fun z => frame lineLin (c₁ (ell z)) (c₁_ne _)) (continuous_frame_line continuous_c₁ c₁_ne)

theorem range_collar₀ : range collar₀ = {x : Wc | (x : ℝ) < 0} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    show -1 + (p.2 : ℝ) < 0
    linarith [p.2.2.2]
  · intro hx
    have hx' : (x : ℝ) < 0 := hx
    refine ⟨(default, ⟨x + 1, by linarith [x.2.1], by linarith⟩), Subtype.ext ?_⟩
    show -1 + ((x : ℝ) + 1) = x
    ring

theorem range_collar₁ : range collar₁ = {x : Wc | 0 < (x : ℝ)} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    show 0 < 1 + (p.2 : ℝ)
    linarith [p.2.2.1]
  · intro hx
    have hx' : 0 < (x : ℝ) := hx
    refine ⟨(default, ⟨x - 1, by linarith, by linarith [x.2.2]⟩), Subtype.ext ?_⟩
    show 1 + ((x : ℝ) - 1) = x
    ring

theorem isOpenEmbedding_collar₀ : IsOpenEmbedding collar₀ := by
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_, ?_⟩
  · have := (Homeomorph.addLeft (-1 : ℝ)).isEmbedding.comp
      (IsEmbedding.subtypeVal.comp (Homeomorph.uniqueProd PtS ↥(Ico (0 : ℝ) 1)).isEmbedding)
    exact this
  · rw [range_collar₀]; exact isOpen_Iio.preimage continuous_subtype_val

theorem isOpenEmbedding_collar₁ : IsOpenEmbedding collar₁ := by
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_, ?_⟩
  · have := (Homeomorph.addLeft (1 : ℝ)).isEmbedding.comp
      (IsEmbedding.subtypeVal.comp (Homeomorph.uniqueProd PtS ↥(Ioc (-1 : ℝ) 0)).isEmbedding)
    exact this
  · rw [range_collar₁]; exact isOpen_Ioi.preimage continuous_subtype_val

theorem disjoint_collar : Disjoint (range collar₀) (range collar₁) := by
  rw [range_collar₀, range_collar₁, Set.disjoint_left]
  intro x h0 h1
  exact absurd (lt_trans (show (0 : ℝ) < x from h1) h0) (lt_irrefl 0)

theorem isClosed_Bd : IsClosed Bd := by
  have : Bd = {x : Wc | (x : ℝ) = -1} ∪ {x : Wc | (x : ℝ) = 1} := Set.ext mem_Bd
  rw [this]
  exact (isClosed_eq continuous_subtype_val continuous_const).union
    (isClosed_eq continuous_subtype_val continuous_const)

theorem collar₀_notMem (w : PtS × ↥(Ioo (0 : ℝ) 1)) :
    collar₀ (w.1, ⟨w.2.1, Ioo_subset_Ico_self w.2.2⟩) ∉ Bd := by
  rw [mem_Bd]
  rintro (h | h) <;> simp only [collar₀] at h <;> linarith [w.2.2.1, w.2.2.2]

theorem collar₁_notMem (w : PtS × ↥(Ioo (-1 : ℝ) 0)) :
    collar₁ (w.1, ⟨w.2.1, Ioo_subset_Ioc_self w.2.2⟩) ∉ Bd := by
  rw [mem_Bd]
  rintro (h | h) <;> simp only [collar₁] at h <;> linarith [w.2.2.1, w.2.2.2]

theorem fderiv_comp_ell {u : ℝ → ℝ} {u' : ℝ} {y : LineS} (h : HasDerivAt u u' (ell y))
    (v : LineS) : fderiv ℝ (fun y => u (ell y)) y v = ell v * u' := by
  have := h.hasFDerivAt.comp y ell.hasFDerivAt
  rw [show (fun y => u (ell y)) = u ∘ ell from rfl, this.fderiv]
  simp [mul_comm]

theorem ell_fderiv_conj {G : ℝ → ℝ} {G' : ℝ} {y : LineS} (h : HasDerivAt G G' (ell y))
    (v : LineS) : ell (fderiv ℝ (fun y => ell.symm (G (ell y))) y v) = ell v * G' := by
  have := ell.symm.hasFDerivAt.comp y (h.hasFDerivAt.comp y ell.hasFDerivAt)
  rw [show (fun y => ell.symm (G (ell y))) = ell.symm ∘ G ∘ ell from rfl, this.fderiv]
  simp [mul_comm]

instance : IsEmpty (↥(range ptPos.str.ι)ᶜ × ↥(Ioo (0 : ℝ) 1)) := ⟨fun x => x.1.2 ⟨_, rfl⟩⟩

instance : IsEmpty (↥(range ptPos.str.ι)ᶜ × ↥(Ioo (-1 : ℝ) 0)) := ⟨fun x => x.1.2 ⟨_, rfl⟩⟩

instance : IsEmpty ↥(range colStr₀.ι)ᶜ := ⟨fun x => x.2 (hCol₀.surjective x.1)⟩

instance : IsEmpty ↥(range colStr₁.ι)ᶜ := ⟨fun x => x.2 (hCol₁.surjective x.1)⟩

theorem contMDiff_fst_hCol₀ : ContMDiff (𝓡 (1 - Module.finrank ℝ Cod - 0))
    (𝓡 (1 - Module.finrank ℝ (Cod × ℝ) - 0)) ∞ (fun y => (hCol₀ y).1) := by
  rw [show (fun y => (hCol₀ y).1) = fun _ => default from funext fun _ => Subsingleton.elim _ _]
  exact contMDiff_const

theorem contMDiff_fst_hCol₁ : ContMDiff (𝓡 (1 - Module.finrank ℝ Cod - 0))
    (𝓡 (1 - Module.finrank ℝ (Cod × ℝ) - 0)) ∞ (fun y => (hCol₁ y).1) := by
  rw [show (fun y => (hCol₁ y).1) = fun _ => default from funext fun _ => Subsingleton.elim _ _]
  exact contMDiff_const

/-- The stratum map of the incoming collar: `ell⁻¹ ∘ G₀ ∘ ell`. -/
def g₀ (y : LineS) : LineS := ell.symm (G₀ (ell y))

/-- The stratum map of the outgoing collar: `ell⁻¹ ∘ G₁ ∘ ell`. -/
def g₁ (y : LineS) : LineS := ell.symm (G₁ (ell y))

theorem frame_pt_eq (a : PtS) (w : Cod) (m ε : ℝ) (hε : ε ≠ 0) (v : LineS) (c : ℝ) (hc : c ≠ 0)
    (h : m * ε = ell v * c) : frame ptLin ε hε (a, (w, m)) = frame lineLin c hc (v, w) :=
  congrArg fibEquiv.symm h

theorem frame_line_eq (a b : LineS) (w : Cod) (c : ℝ) (hc : c ≠ 0) (c' : ℝ) (hc' : c' ≠ 0)
    (h : ell a * c = ell b * c') : frame lineLin c hc (a, w) = frame lineLin c' hc' (b, w) :=
  congrArg fibEquiv.symm h

theorem mfderiv_u₀ (y v : LineS) :
    (mfderiv (𝓡 (1 - Module.finrank ℝ Cod - 0)) 𝓘(ℝ, ℝ) (fun y => ((hCol₀ y).2 : ℝ)) y v : ℝ) =
      ell v * c₀ (ell y) := by
  rw [mfderiv_eq_fderiv]
  exact fderiv_comp_ell (hasDerivAt_u₀ _) v

theorem mfderiv_u₁ (y v : LineS) :
    (mfderiv (𝓡 (1 - Module.finrank ℝ Cod - 0)) 𝓘(ℝ, ℝ) (fun y => ((hCol₁ y).2 : ℝ)) y v : ℝ) =
      ell v * c₁ (ell y) := by
  rw [mfderiv_eq_fderiv]
  exact fderiv_comp_ell (hasDerivAt_u₁ _) v

theorem ell_mfderiv_g₀ (y v : LineS) :
    ell (mfderiv (𝓡 (1 - Module.finrank ℝ Cod - 0)) (𝓡 (1 - Module.finrank ℝ Cod - 0)) g₀ y v) =
      ell v * exp (-ell y) := by
  rw [mfderiv_eq_fderiv]
  exact ell_fderiv_conj (hasDerivAt_G₀ _) v

theorem ell_mfderiv_g₁ (y v : LineS) :
    ell (mfderiv (𝓡 (1 - Module.finrank ℝ Cod - 0)) (𝓡 (1 - Module.finrank ℝ Cod - 0)) g₁ y v) =
      ell v * exp (ell y) := by
  rw [mfderiv_eq_fderiv]
  exact ell_fderiv_conj (hasDerivAt_G₁ _) v

/-- The incoming collar chart `pt₊ × (0, 1)` is the product of `pt₊` with `(0, 1)`. -/
theorem isProd₀ : (framedDatum 1).IsProd (Ioo (0 : ℝ) 1) ptPos.str colStr₀ := by
  refine ⟨hCol₀, contMDiff_fst_hCol₀, ?_, fun _ => rfl, fun y v w => ?_, ?_⟩
  · exact contMDiff_iff_contDiff.2
      ((contDiff_const.add (contDiff_θ.comp contDiff_G₀)).comp ell.contDiff)
  · show (⟨PUnit.unit, _⟩ : TotalSpace (Fib 1) (framedDatum 1).ζ) = ⟨PUnit.unit, _⟩
    congr 1
    exact frame_pt_eq _ _ _ _ _ _ _ _
      ((congrArg (fun m : ℝ => m * 1) (mfderiv_u₀ y v)).trans (by ring))
  · exact ⟨⟨⟨⟨fun x => x.1.2 ⟨_, rfl⟩⟩⟩⟩, trivial, fun x => absurd ⟨_, rfl⟩ x.1.2,
      IsOpenEmbedding.of_isEmpty _⟩

/-- The outgoing collar chart `pt₊ × (-1, 0)` is the product of `pt₊` with `(-1, 0)`. -/
theorem isProd₁ : (framedDatum 1).IsProd (Ioo (-1 : ℝ) 0) ptPos.str colStr₁ := by
  refine ⟨hCol₁, contMDiff_fst_hCol₁, ?_, fun _ => rfl, fun y v w => ?_, ?_⟩
  · exact contMDiff_iff_contDiff.2
      (((contDiff_θ.comp contDiff_G₁).sub contDiff_const).comp ell.contDiff)
  · show (⟨PUnit.unit, _⟩ : TotalSpace (Fib 1) (framedDatum 1).ζ) = ⟨PUnit.unit, _⟩
    congr 1
    exact frame_pt_eq _ _ _ _ _ _ _ _
      ((congrArg (fun m : ℝ => m * 1) (mfderiv_u₁ y v)).trans (by ring))
  · exact ⟨⟨⟨⟨fun x => x.1.2 ⟨_, rfl⟩⟩⟩⟩, trivial, fun x => absurd ⟨_, rfl⟩ x.1.2,
      IsOpenEmbedding.of_isEmpty _⟩

theorem collar₀_hCol₀ (y : LineS) :
    (⟨collar₀ ((hCol₀ y).1, ⟨(hCol₀ y).2.1, Ioo_subset_Ico_self (hCol₀ y).2.2⟩),
      collar₀_notMem (hCol₀ y)⟩ : Int') = hInt (g₀ y) := by
  refine Subtype.ext (Subtype.ext ?_)
  show -1 + u₀ (ell y) = ((hInt (g₀ y) : Wc) : ℝ)
  rw [coe_hInt, g₀, ContinuousLinearEquiv.apply_symm_apply, u₀]
  ring

theorem collar₁_hCol₁ (y : LineS) :
    (⟨collar₁ ((hCol₁ y).1, ⟨(hCol₁ y).2.1, Ioo_subset_Ioc_self (hCol₁ y).2.2⟩),
      collar₁_notMem (hCol₁ y)⟩ : Int') = hInt (g₁ y) := by
  refine Subtype.ext (Subtype.ext ?_)
  show 1 + u₁ (ell y) = ((hInt (g₁ y) : Wc) : ℝ)
  rw [coe_hInt, g₁, ContinuousLinearEquiv.apply_symm_apply, u₁]
  ring

/-- On `pt₊ × (0, 1)` the incoming collar is an open embedding of framed manifolds. -/
theorem isEmb₀ : (framedDatum 1).IsEmb (ContinuousLinearEquiv.refl ℝ Cod) colStr₀ intStr
    fun w => ⟨collar₀ (w.1, ⟨w.2.1, Ioo_subset_Ico_self w.2.2⟩), collar₀_notMem w⟩ := by
  have hg : IsOpenEmbedding g₀ := ell.symm.toHomeomorph.isOpenEmbedding.comp
    (isOpenEmbedding_G₀.comp ell.toHomeomorph.isOpenEmbedding)
  refine ⟨?_, g₀, hg, ?_, collar₀_hCol₀, fun y v w => ?_,
    fun x hx => absurd (hCol₀.surjective x) hx,
    IsOpenEmbedding.of_isEmpty _⟩
  · have e : (fun w : PtS × ↥(Ioo (0 : ℝ) 1) =>
        (⟨collar₀ (w.1, ⟨w.2.1, Ioo_subset_Ico_self w.2.2⟩), collar₀_notMem w⟩ : Int')) =
        hInt ∘ g₀ ∘ hCol₀.symm := by
      funext w
      conv_lhs => rw [← hCol₀.apply_symm_apply w]
      exact collar₀_hCol₀ _
    rw [e]
    exact hInt.isOpenEmbedding.comp (hg.comp hCol₀.symm.isOpenEmbedding)
  · exact contMDiff_iff_contDiff.2 (ell.symm.contDiff.comp (contDiff_G₀.comp ell.contDiff))
  · show (⟨PUnit.unit, _⟩ : TotalSpace (Fib 1) (framedDatum 1).ζ) = ⟨PUnit.unit, _⟩
    congr 1
    refine frame_line_eq _ _ _ _ _ _ _
      ((congrArg (fun m : ℝ => m * θd (ell (g₀ y))) (ell_mfderiv_g₀ y v)).trans ?_)
    rw [g₀, ContinuousLinearEquiv.apply_symm_apply, c₀]
    ring

/-- On `pt₊ × (-1, 0)` the outgoing collar is an open embedding of framed manifolds. -/
theorem isEmb₁ : (framedDatum 1).IsEmb (ContinuousLinearEquiv.refl ℝ Cod) colStr₁ intStr
    fun w => ⟨collar₁ (w.1, ⟨w.2.1, Ioo_subset_Ioc_self w.2.2⟩), collar₁_notMem w⟩ := by
  have hg : IsOpenEmbedding g₁ := ell.symm.toHomeomorph.isOpenEmbedding.comp
    (isOpenEmbedding_G₁.comp ell.toHomeomorph.isOpenEmbedding)
  refine ⟨?_, g₁, hg, ?_, collar₁_hCol₁, fun y v w => ?_,
    fun x hx => absurd (hCol₁.surjective x) hx,
    IsOpenEmbedding.of_isEmpty _⟩
  · have e : (fun w : PtS × ↥(Ioo (-1 : ℝ) 0) =>
        (⟨collar₁ (w.1, ⟨w.2.1, Ioo_subset_Ioc_self w.2.2⟩), collar₁_notMem w⟩ : Int')) =
        hInt ∘ g₁ ∘ hCol₁.symm := by
      funext w
      conv_lhs => rw [← hCol₁.apply_symm_apply w]
      exact collar₁_hCol₁ _
    rw [e]
    exact hInt.isOpenEmbedding.comp (hg.comp hCol₁.symm.isOpenEmbedding)
  · exact contMDiff_iff_contDiff.2 (ell.symm.contDiff.comp (contDiff_G₁.comp ell.contDiff))
  · show (⟨PUnit.unit, _⟩ : TotalSpace (Fib 1) (framedDatum 1).ζ) = ⟨PUnit.unit, _⟩
    congr 1
    refine frame_line_eq _ _ _ _ _ _ _
      ((congrArg (fun m : ℝ => m * θd (ell (g₁ y))) (ell_mfderiv_g₁ y v)).trans ?_)
    rw [g₁, ContinuousLinearEquiv.apply_symm_apply, c₁]
    ring

/-- The interval `W = [-1, 1]` as a bordism `pt₊ → pt₊` of framed `0`-manifolds (`n = 1`):
collars `t ↦ -1 + t` (`t ∈ [0, 1)`) and `t ↦ 1 + t` (`t ∈ (-1, 0]`), interior `(-1, 1)` framed by
its `W`-velocity, which restricts to `+∂_t` on both collars. -/
def interval : SingularityDatum.Step.XBordism (framedDatum 1) Cod ptPos ptPos where
  carrier := Wc
  compactSpace := isCompact_iff_compactSpace.1 isCompact_Icc
  collar₀ := collar₀
  collar₁ := collar₁
  isOpenEmbedding_collar₀ := isOpenEmbedding_collar₀
  isOpenEmbedding_collar₁ := isOpenEmbedding_collar₁
  disjoint := disjoint_collar
  isClosed_boundary := isClosed_Bd
  interior := intStr
  isEmb_collar₀ := ⟨colStr₀, isProd₀, collar₀_notMem, isEmb₀⟩
  isEmb_collar₁ := ⟨colStr₁, isProd₁, collar₁_notMem, isEmb₁⟩

theorem isOpen_of_subsingleton {Y : Type} [TopologicalSpace Y] [Subsingleton Y] (s : Set Y) :
    IsOpen s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact isOpen_empty
  · have hs : s = univ := eq_univ_of_forall fun z => (Subsingleton.elim y z) ▸ hy
    rw [hs]; exact isOpen_univ

theorem isOpenEmbedding_of_subsingleton {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Subsingleton X] [Subsingleton Y] (f : X → Y) : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap (continuous_def.2 fun _ _ => isOpen_of_subsingleton _)
    (fun a b _ => Subsingleton.elim a b) fun _ _ => isOpen_of_subsingleton _

theorem isClosedEmbedding_of_subsingleton {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Subsingleton X] [Subsingleton Y] (f : X → Y) : IsClosedEmbedding f :=
  ⟨(isOpenEmbedding_of_subsingleton f).isEmbedding, isOpen_compl_iff.1 (isOpen_of_subsingleton _)⟩

theorem isQuotientMap_of_rightInverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {r : Y → X} (hf : Continuous f) (hr : Continuous r) (h : ∀ y, f (r y) = y) :
    IsQuotientMap f :=
  (isQuotientMap_iff f).2 ⟨IsCoinducing.of_comp hr hf
    (by rw [show f ∘ r = id from funext h]; exact IsCoinducing.id _), fun y => ⟨r y, h y⟩⟩

/-- A homeomorphism between two one-point spaces. -/
def homeoPt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Subsingleton X]
    [Subsingleton Y] (a : X) (b : Y) : X ≃ₜ Y where
  toFun _ := b
  invFun _ := a
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- `T pt ⊕ (A ⊕ ℝ) ≃ ℝ`, `(a, (w, r)) ↦ r`, for zero-dimensional `P`, `A`. -/
def ptLinOf (P A : Type) [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] [Subsingleton P]
    [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [Subsingleton A] :
    (P × (A × ℝ)) ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.snd ℝ A ℝ).comp (ContinuousLinearMap.snd ℝ P (A × ℝ)))
    ((ContinuousLinearMap.inr ℝ P (A × ℝ)).comp (ContinuousLinearMap.inr ℝ A ℝ))
    (fun _ => Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl))
    (fun _ => rfl)

/-- The fibre `ζ₁ x = ℝ⁰` of the rank-`0` bundle of a length-`1` datum with `n = 1`. -/
abbrev Z1 (X : Type) (x : X) : Type := Bundle.Trivial X Cod x

instance (X : Type) (x : X) : Subsingleton (Z1 X x) := inferInstanceAs (Subsingleton Cod)

theorem dim_fib (X : Type) (x : X) : 1 - Module.finrank ℝ (Z1 X x × ℝ) - 0 = 0 := by
  show 1 - Module.finrank ℝ (Cod × ℝ) - 0 = 0
  simp [Module.finrank_prod]

instance (X : Type) (x : X) : Subsingleton (Str 1 (Z1 X x × ℝ)) :=
  ⟨fun a b => by ext i; have := i.2; have := dim_fib X x; omega⟩

/-- The total space `E₁ = X × pt` of `diagDatum X`. -/
abbrev DiagE (X : Type) : Type := TotalSpace Unit (Bundle.Trivial X Unit)

instance (X : Type) (x : X) : Subsingleton ↥((TotalSpace.proj : DiagE X → X) ⁻¹' {x}) :=
  ⟨fun a b => Subtype.ext ((Bundle.TotalSpace.toProd X Unit).injective
    (Prod.ext (show a.1.proj = b.1.proj from a.2.trans b.2.symm) rfl))⟩

/-- The point of the fibre of `E₁ → X₁` over `x`. -/
def fibPt (X : Type) (x : X) : ↥((TotalSpace.proj : DiagE X → X) ⁻¹' {x}) := ⟨⟨x, ()⟩, rfl⟩

/-- The fibre over `x`: the point, positively framed, with `q = x`. -/
abbrev fibStr (X : Type) [TopologicalSpace X] (x : X) : (trivDatum X 1).Structure (Z1 X x × ℝ)
    ↥((TotalSpace.proj : DiagE X → X) ⁻¹' {x}) :=
  framedStructureOn (fun _ => fibPt X x) (isClosedEmbedding_of_subsingleton _)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩) (fun _ => x) continuous_const
    (fun _ => frame (ptLinOf (Str 1 (Z1 X x × ℝ)) (Z1 X x)) 1 one_ne_zero)
    ((frame (ptLinOf (Str 1 (Z1 X x × ℝ)) (Z1 X x)) 1 one_ne_zero).continuous.comp
      continuous_snd)

/-- The model fibre of `diagDatum X` near `x`. -/
abbrev modelStr (X : Type) [TopologicalSpace X] (x : X) :
    (trivDatum X 1).Structure (EuclideanSpace ℝ (Fin (1 - 1)) × ℝ) Unit :=
  framedStructureOn (fun _ => ()) (isClosedEmbedding_of_subsingleton _)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩) (fun _ => x) continuous_const
    (fun _ => frame ptLin 1 one_ne_zero)
    ((frame ptLin 1 one_ne_zero).continuous.comp continuous_snd)

/-- The datum of length `1` with `X₀ = X₁ = E₁ = X`, `q = id` on the links: `ζ₀ = ℝ¹`, `ζ₁ = ℝ⁰`,
and the fibre of `E₁ → X₁` over `x` the positively framed point over `x ∈ X₀`. -/
def diagDatum (X : Type) [TopologicalSpace X] : SingularityDatum 1 1 where
  prev := trivDatum X 1
  X := X
  ζ := Bundle.Trivial X (EuclideanSpace ℝ (Fin (1 - 1)))
  E := DiagE X
  p := TotalSpace.proj
  compactSpace_fiber _ := inferInstance
  fiber x := fibStr X x
  exists_trivialization x := by
    refine ⟨Unit, inferInstance, Bundle.Trivial.trivialization X Unit, modelStr X x, mem_univ _,
      fun _ => ContinuousLinearEquiv.bijective _,
      fun b => ⟨isOpenEmbedding_of_subsingleton _, fun z => ⟨(), Subsingleton.elim _ _⟩⟩,
      fun _ _ => 0,
      fun b => ⟨isOpenEmbedding_of_subsingleton _, fun z => ⟨0, Subsingleton.elim _ _⟩,
        contMDiff_const⟩,
      fun b _ => ⟨fun v w _ => Subsingleton.elim (α := PtS) v w,
        fun z => ⟨0, Subsingleton.elim (α := Str 1 (Z1 X b.1 × ℝ)) _ _⟩⟩,
      fun _ _ => Subsingleton.elim _ _, ?_,
      ⟨fun _ => (), continuous_const, fun w => w.1.2.1.2.elim⟩,
      fun b z hz => absurd ⟨0, Subsingleton.elim _ _⟩ hz,
      fun b => ⟨isOpenEmbedding_of_subsingleton _, fun z => absurd ⟨0, Subsingleton.elim _ _⟩ z.2⟩⟩
    refine (Bundle.Trivial.isInducing_toProd X (Fib 1)).continuous_iff.2 ?_
    exact (continuous_subtype_val.comp continuous_fst).prodMk (fibEquiv.symm.continuous.comp
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).mul continuous_const))

/-- The empty `X⃗`-manifold structure over `trivDatum X n`. -/
abbrev emptyStructure (X : Type) [TopologicalSpace X] (n : ℕ) (V : Type) [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (M : Type) [TopologicalSpace M] [IsEmpty M] :
    (trivDatum X n).Structure V M :=
  letI := ChartedSpace.empty (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - 0))) M
  { S := M
    ι := id
    isClosedEmbedding := IsClosedEmbedding.id
    q := isEmptyElim
    continuous_q := continuous_of_const fun a => isEmptyElim a
    tangentEquiv := fun y => isEmptyElim y
    continuous_tangentEquiv := continuous_of_const fun a => isEmptyElim a.1.proj
    link := ⟨⟨⟨fun z => isEmptyElim z.1.2⟩⟩⟩
    link_fiber := fun y => isEmptyElim y
    regular := ⟨⟨⟨fun x => isEmptyElim x.1⟩⟩⟩
    cone := fun w => isEmptyElim w.2.1.2
    cone_one := fun z => isEmptyElim z.1.2
    cone_notMem := fun _ z => isEmptyElim z.1.2
    isOpenEmbedding_cone := IsOpenEmbedding.of_isEmpty _
    isOpen_range := isOpen_of_subsingleton _
    isQuotientMap := isQuotientMap_of_rightInverse (continuous_of_const fun a => isEmptyElim a)
      (r := fun y => isEmptyElim y.1) (continuous_of_const fun a => isEmptyElim a.1)
      fun y => isEmptyElim y.1
    range_subset_cone := fun h => absurd h (lt_irrefl 0)
    isEmb_cone := ⟨⟨⟨⟨fun w => isEmptyElim w.1.1.2⟩⟩⟩, trivial, IsOpenEmbedding.of_isEmpty _⟩ }

/-- The codimension `ℝ¹` of a framed point for `n = 1`. -/
abbrev R1 : Type := EuclideanSpace ℝ (Fin 1)

instance : Subsingleton (Str 1 R1) := ⟨fun a b => by ext i; have := i.2; simp at this⟩

/-- The empty framed manifold of codimension `ℝ¹ ⊕ ℝ`. -/
abbrev emptyX : (framedDatum 1).XManifold (R1 × ℝ) := ⟨Empty, emptyStructure PUnit 1 _ Empty⟩

/-- The point as a bordism `∅ → ∅` of framed manifolds of codimension `ℝ¹ ⊕ ℝ`. -/
def emptyBordism : (framedDatum 1).XBordism R1 emptyX emptyX where
  carrier := Unit
  collar₀ w := w.1.elim
  collar₁ w := w.1.elim
  isOpenEmbedding_collar₀ := IsOpenEmbedding.of_isEmpty _
  isOpenEmbedding_collar₁ := IsOpenEmbedding.of_isEmpty _
  disjoint := by rw [range_eq_empty]; exact empty_disjoint _
  isClosed_boundary := by simp only [range_eq_empty, union_empty, isClosed_empty]
  interior := framedStructure (fun _ => ⟨(), by rintro (⟨⟨e, _⟩, _⟩ | ⟨⟨e, _⟩, _⟩)⟩)
    (isClosedEmbedding_of_subsingleton _) (fun _ => ⟨0, Subsingleton.elim _ _⟩)
    (fun _ => ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]))
    ((ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) :
      (Str 1 R1 × R1) ≃L[ℝ] Fib 1).continuous.comp continuous_snd)
  isEmb_collar₀ := ⟨emptyStructure PUnit 1 _ _, ⟨Homeomorph.refl _, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun y => isEmptyElim y, fun y => isEmptyElim y,
      ⟨⟨⟨fun x => isEmptyElim x.1.1⟩⟩⟩, trivial, fun x => isEmptyElim x.1.1,
        IsOpenEmbedding.of_isEmpty _⟩, fun w => w.1.elim,
    IsOpenEmbedding.of_isEmpty _, fun x => isEmptyElim x, IsOpenEmbedding.of_isEmpty _,
      fun x => isEmptyElim x, fun y => isEmptyElim y, fun y => isEmptyElim y,
      fun x => isEmptyElim x, IsOpenEmbedding.of_isEmpty _⟩
  isEmb_collar₁ := ⟨emptyStructure PUnit 1 _ _, ⟨Homeomorph.refl _, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun y => isEmptyElim y, fun y => isEmptyElim y,
      ⟨⟨⟨fun x => isEmptyElim x.1.1⟩⟩⟩, trivial, fun x => isEmptyElim x.1.1,
        IsOpenEmbedding.of_isEmpty _⟩, fun w => w.1.elim,
    IsOpenEmbedding.of_isEmpty _, fun x => isEmptyElim x, IsOpenEmbedding.of_isEmpty _,
      fun x => isEmptyElim x, fun y => isEmptyElim y, fun y => isEmptyElim y,
      fun x => isEmptyElim x, IsOpenEmbedding.of_isEmpty _⟩

/-- The stratum `ℝ^(1 - dim Cod - 1) = ℝ⁰` of a `1`-dimensional manifold over a length-`1`
datum (`n = 1`). -/
abbrev Tn : Type := EuclideanSpace ℝ (Fin (1 - Module.finrank ℝ Cod - 1))

instance : Subsingleton Tn := ⟨fun a b => by ext i; have := i.2; simp at this⟩

instance : Subsingleton (DiagE PUnit) := ⟨fun a b => by cases a; cases b; rfl⟩

instance : Subsingleton (Str 1 ((Cod × ℝ) × Tn)) :=
  ⟨fun a b => by ext i; have := i.2; simp [Module.finrank_prod] at this⟩

/-- The point `1` of `(0, 1]`. -/
abbrev one₁ : ↥(Ioc (0 : ℝ) 1) := ⟨1, right_mem_Ioc.2 zero_lt_one⟩

/-- The stratum inclusion `M₁ = {1} → (0, 1]`. -/
def ιH : Tn → ↥(Ioc (0 : ℝ) 1) := fun _ => one₁

/-- The pull-back `q*E = E₁ ×_{X₁} M₁` (a point). -/
abbrev QE : Type := {z : DiagE PUnit × Tn // TotalSpace.proj z.1 = PUnit.unit}

/-- The point of `q*E`. -/
def qePt : QE := ⟨(⟨PUnit.unit, ()⟩, 0), rfl⟩

local instance : Unique QE where
  default := qePt
  uniq _ := Subsingleton.elim _ _

theorem isClosedEmbedding_ιH : IsClosedEmbedding ιH := by
  refine .of_continuous_injective_isClosedMap continuous_const
    (fun a b _ => Subsingleton.elim a b) fun s _ => ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [image_empty]; exact isClosed_empty
  · rw [show ιH = fun _ => one₁ from rfl, hs.image_const]; exact isClosed_singleton

/-- The link `q*E` as the positively framed point, of codimension `Cod ⊕ ℝ`. -/
abbrev linkH : (framedDatum 1).Structure (Cod × ℝ) QE :=
  framedStructure (fun _ => qePt) (isClosedEmbedding_of_subsingleton _)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩) (fun _ => frame ptLin 1 one_ne_zero)
    ((frame ptLin 1 one_ne_zero).continuous.comp continuous_snd)

/-- The product chart `ℝ ≅ q*E × (0, 1)`, `z ↦ (pt, u₀ (ell z))`. -/
def hColQ : LineS ≃ₜ QE × ↥(Ioo (0 : ℝ) 1) :=
  ell.toHomeomorph.trans (U₀.trans (Homeomorph.uniqueProd QE _).symm)

/-- The product of the link with `(0, 1)`. -/
abbrev colStrQ : (framedDatum 1).Structure Cod (QE × ↥(Ioo (0 : ℝ) 1)) :=
  framedStructure hColQ hColQ.isClosedEmbedding hColQ.surjective
    (fun z => frame lineLin (c₀ (ell z)) (c₀_ne _)) (continuous_frame_line continuous_c₀ c₀_ne)

instance : IsEmpty (↥(range linkH.ι)ᶜ × ↥(Ioo (0 : ℝ) 1)) :=
  ⟨fun x => x.1.2 ⟨0, Subsingleton.elim _ _⟩⟩

instance : IsEmpty ↥(range colStrQ.ι)ᶜ := ⟨fun x => x.2 (hColQ.surjective x.1)⟩

/-- `q*E × (0, 1)` is the product of the link with `(0, 1)`. -/
theorem isProdQ : (framedDatum 1).IsProd (Ioo (0 : ℝ) 1) linkH colStrQ := by
  refine ⟨hCol₀, contMDiff_fst_hCol₀, ?_, fun _ => Prod.ext (Subsingleton.elim _ _) rfl,
    fun y v w => ?_, ?_⟩
  · exact contMDiff_iff_contDiff.2
      ((contDiff_const.add (contDiff_θ.comp contDiff_G₀)).comp ell.contDiff)
  · show (⟨PUnit.unit, _⟩ : TotalSpace (Fib 1) (framedDatum 1).ζ) = ⟨PUnit.unit, _⟩
    congr 1
    exact frame_pt_eq _ _ _ _ _ _ _ _
      ((congrArg (fun m : ℝ => m * 1) (mfderiv_u₀ y v)).trans (by ring))
  · exact ⟨⟨⟨⟨fun x => x.1.2 ⟨0, Subsingleton.elim _ _⟩⟩⟩⟩, trivial,
      fun x => absurd ⟨0, Subsingleton.elim _ _⟩ x.1.2, IsOpenEmbedding.of_isEmpty _⟩

/-- `(0, 1) ≅ (0, 1] - {1}`. -/
def KH : Ioo (0 : ℝ) 1 ≃ₜ ↥(range ιH)ᶜ where
  toFun x := ⟨⟨x.1, Ioo_subset_Ioc_self x.2⟩, by
    rintro ⟨_, h⟩; exact x.2.2.ne (congrArg Subtype.val h).symm⟩
  invFun y := ⟨y.1.1, y.1.2.1, lt_of_le_of_ne y.1.2.2 fun h => y.2 ⟨0, Subtype.ext h.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 (continuous_induced_rng.2 continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.2
    (continuous_subtype_val.comp continuous_subtype_val :
      Continuous fun y : ↥(range ιH)ᶜ => (y.1.1 : ℝ))

/-- The stratum of the regular part: `ℝ ≅ (0, 1] - {1}`, `z ↦ u₀ (ell z)`. -/
def hReg : LineS ≃ₜ ↥(range ιH)ᶜ := ell.toHomeomorph.trans (U₀.trans KH)

/-- The regular part `(0, 1)`, framed by `v ↦ u₀' · v` (the velocity of `u₀`). -/
abbrev regH : (framedDatum 1).Structure Cod ↥(range ιH)ᶜ :=
  framedStructure hReg hReg.isClosedEmbedding hReg.surjective
    (fun z => frame lineLin (c₀ (ell z)) (c₀_ne _)) (continuous_frame_line continuous_c₀ c₀_ne)

/-- The cone `f : (0, 1] × q*E → (0, 1]`, `f(t, z) = t`. -/
def coneH (w : ↥(Ioc (0 : ℝ) 1) × QE) : ↥(Ioc (0 : ℝ) 1) := w.1

theorem coneH_notMem (t : ↥(Ioc (0 : ℝ) 1)) (z : QE) (ht : t.1 < 1) : coneH (t, z) ∉ range ιH := by
  rintro ⟨_, h⟩
  exact ht.ne (congrArg Subtype.val h).symm

theorem isOpenEmbedding_coneH : IsOpenEmbedding fun w : ↥(Ioo (0 : ℝ) 1) × QE =>
    coneH (⟨w.1.1, Ioo_subset_Ioc_self w.1.2⟩, w.2) := by
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_, ?_⟩
  · have := IsEmbedding.subtypeVal.comp (Homeomorph.prodUnique ↥(Ioo (0 : ℝ) 1) QE).isEmbedding
    exact this
  · have : range (fun w : ↥(Ioo (0 : ℝ) 1) × QE =>
        coneH (⟨w.1.1, Ioo_subset_Ioc_self w.1.2⟩, w.2)) =
          {x : ↥(Ioc (0 : ℝ) 1) | (x : ℝ) < 1} := by
      ext x
      constructor
      · rintro ⟨w, rfl⟩; exact w.1.2.2
      · intro hx; exact ⟨(⟨x.1, x.2.1, hx⟩, default), rfl⟩
    rw [this]
    exact isOpen_Iio.preimage continuous_subtype_val

/-- On `q*E × (0, 1)` the cone is an open embedding of framed manifolds into the regular part. -/
theorem isEmbQ : (framedDatum 1).IsEmb (ContinuousLinearEquiv.refl ℝ Cod) colStrQ regH
    fun w => ⟨coneH (⟨w.2.1, Ioo_subset_Ioc_self w.2.2⟩, w.1), coneH_notMem _ _ w.2.2.2⟩ := by
  have e : (fun w : QE × ↥(Ioo (0 : ℝ) 1) =>
      (⟨coneH (⟨w.2.1, Ioo_subset_Ioc_self w.2.2⟩, w.1), coneH_notMem _ _ w.2.2.2⟩ :
        ↥(range ιH)ᶜ)) = hReg ∘ hColQ.symm := by
    funext w
    conv_lhs => rw [← hColQ.apply_symm_apply w]
    rfl
  refine ⟨?_, id, IsOpenEmbedding.id, contMDiff_id, fun y => rfl, fun y v w => ?_,
    fun x hx => absurd (hColQ.surjective x) hx, IsOpenEmbedding.of_isEmpty _⟩
  · rw [e]
    exact hReg.isOpenEmbedding.comp hColQ.symm.isOpenEmbedding
  · rw [mfderiv_id]
    rfl

/-- `T pt ⊕ ((A ⊕ ℝ) ⊕ B) ≃ ℝ`, `(a, ((w, r), b)) ↦ r`, for zero-dimensional `P`, `A`, `B`. -/
def ptLinOf₂ (P A B : Type) [AddCommGroup P] [Module ℝ P] [TopologicalSpace P] [Subsingleton P]
    [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [Subsingleton A]
    [AddCommGroup B] [Module ℝ B] [TopologicalSpace B] [Subsingleton B] :
    (P × ((A × ℝ) × B)) ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.snd ℝ A ℝ).comp ((ContinuousLinearMap.fst ℝ (A × ℝ) B).comp
      (ContinuousLinearMap.snd ℝ P ((A × ℝ) × B))))
    ((ContinuousLinearMap.inr ℝ P ((A × ℝ) × B)).comp ((ContinuousLinearMap.inl ℝ (A × ℝ) B).comp
      (ContinuousLinearMap.inr ℝ A ℝ)))
    (fun _ => Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) (Subsingleton.elim _ _)))
    (fun _ => rfl)

/-- The fibre `p⁻¹(pt)` of `E₁ → X₁`. -/
abbrev FibH : Type := ↥((TotalSpace.proj : DiagE PUnit → PUnit) ⁻¹' {PUnit.unit})

/-- The fibre `p⁻¹(pt)` recoded to codimension `(Cod ⊕ ℝ) ⊕ T M₁` (`σ` of `link_fiber`). -/
abbrev σH : (framedDatum 1).Structure ((Cod × ℝ) × Tn) FibH :=
  framedStructure (fun _ => fibPt PUnit PUnit.unit) (isClosedEmbedding_of_subsingleton _)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩)
    (fun _ => frame (ptLinOf₂ (Str 1 ((Cod × ℝ) × Tn)) Cod Tn) 1 one_ne_zero)
    ((frame (ptLinOf₂ (Str 1 ((Cod × ℝ) × Tn)) Cod Tn) 1 one_ne_zero).continuous.comp
      continuous_snd)

/-- The slice of `q*E` over `T M₁ = ℝ⁰` (`τ` of `link_fiber`). -/
abbrev τH : (framedDatum 1).Structure (Cod × ℝ) (FibH × ↥(univ : Set Tn)) :=
  framedStructure (fun _ => (fibPt PUnit PUnit.unit, ⟨0, mem_univ _⟩))
    (isClosedEmbedding_of_subsingleton _) (fun _ => ⟨0, Subsingleton.elim _ _⟩)
    (fun _ => frame ptLin 1 one_ne_zero)
    ((frame ptLin 1 one_ne_zero).continuous.comp continuous_snd)

/-- The map `Φ : p⁻¹(q y) × U → q*E` of `link_fiber`. -/
def ΦH (y : Tn) (w : FibH × ↥(univ : Set Tn)) : QE := ⟨(w.1.1, y), rfl⟩

/-- The fibre of `E₁ → X₁`, recoded along any `L` keeping the normal coordinate, embeds in `σH`. -/
theorem isEmb_fibH (L : (Z1 PUnit PUnit.unit × ℝ) ≃L[ℝ] ((Cod × ℝ) × Tn))
    (hL : ∀ w, (L w).1.2 = w.2) :
    (framedDatum 1).IsEmb L (fibStr PUnit PUnit.unit) σH id := by
  have : IsEmpty ↥(range (fibStr PUnit PUnit.unit).ι)ᶜ :=
    ⟨fun x => x.2 ⟨0, Subsingleton.elim _ _⟩⟩
  refine ⟨IsOpenEmbedding.id, fun _ => 0, isOpenEmbedding_of_subsingleton _, contMDiff_const,
    fun _ => Subsingleton.elim _ _, fun y v w => ?_,
    fun x hx => absurd ⟨0, Subsingleton.elim _ _⟩ hx, IsOpenEmbedding.of_isEmpty _⟩
  show (⟨PUnit.unit, _⟩ : TotalSpace (Fib 1) (framedDatum 1).ζ) = ⟨PUnit.unit, _⟩
  congr 1
  exact congrArg (fun r : ℝ => fibEquiv.symm (r * 1)) (hL w)

/-- `τH` is the slice of the product of `σH` with `ℝ⁰` over `0`. -/
theorem isSlice_τH : (framedDatum 1).IsSlice (univ : Set Tn) ⟨0, mem_univ _⟩ σH τH := by
  have : IsEmpty (↥(range σH.ι)ᶜ × ↥(univ : Set Tn)) :=
    ⟨fun x => x.1.2 ⟨0, Subsingleton.elim _ _⟩⟩
  refine ⟨homeoPt 0 (0, ⟨0, mem_univ _⟩), ?_, ?_, fun _ => Subsingleton.elim _ _,
    fun _ _ _ _ => rfl, ⟨⟨⟨fun x => x.1.2 ⟨0, Subsingleton.elim _ _⟩⟩⟩⟩, trivial,
    fun x => absurd ⟨0, Subsingleton.elim _ _⟩ x.1.2, IsOpenEmbedding.of_isEmpty _⟩
  · rw [show (fun y => (homeoPt (0 : PtS) ((0 : Str 1 ((Cod × ℝ) × Tn)),
      (⟨0, mem_univ _⟩ : ↥(univ : Set Tn))) y).1) = fun _ => 0 from
        funext fun _ => Subsingleton.elim _ _]
    exact contMDiff_const
  · rw [show (fun y => ((homeoPt (0 : PtS) ((0 : Str 1 ((Cod × ℝ) × Tn)),
      (⟨0, mem_univ _⟩ : ↥(univ : Set Tn))) y).2 : Tn)) = fun _ => 0 from
        funext fun _ => Subsingleton.elim _ _]
    exact contMDiff_const

/-- `Φ` is an open embedding of framed manifolds from the slice into the link. -/
theorem isEmb_ΦH (y : Tn) :
    (framedDatum 1).IsEmb (ContinuousLinearEquiv.refl ℝ (Cod × ℝ)) τH linkH (ΦH y) := by
  have : IsEmpty ↥(range τH.ι)ᶜ := ⟨fun x => x.2 ⟨0, Subsingleton.elim _ _⟩⟩
  exact ⟨isOpenEmbedding_of_subsingleton _, fun _ => 0, isOpenEmbedding_of_subsingleton _,
    contMDiff_const, fun _ => Subsingleton.elim _ _, fun _ _ _ => rfl,
    fun x hx => absurd ⟨0, Subsingleton.elim _ _⟩ hx, IsOpenEmbedding.of_isEmpty _⟩

/-- The half-open interval `(0, 1]` over `diagDatum PUnit` (`X₀ = X₁ = E₁ = pt`, `n = 1`):
stratum `M₁ = {1}`, link `q*E = pt₊`, cone `f(t, z) = t`, regular part `(0, 1)`. -/
def halfOpen : (diagDatum PUnit).Structure Cod ↥(Ioc (0 : ℝ) 1) where
  S := Tn
  ι := ιH
  isClosedEmbedding := isClosedEmbedding_ιH
  q _ := PUnit.unit
  continuous_q := continuous_const
  tangentEquiv _ := (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) :
    (Tn × Cod) ≃L[ℝ] EuclideanSpace ℝ (Fin (1 - 1)))
  continuous_tangentEquiv := by
    apply continuous_of_const
    intro a b
    have : Subsingleton (TotalSpace (EuclideanSpace ℝ (Fin (1 - 1))) (diagDatum PUnit).ζ) := by
      refine ⟨fun u v => ?_⟩
      obtain ⟨bu, fu⟩ := u
      obtain ⟨bv, fv⟩ := v
      have hf : ∀ w w' : EuclideanSpace ℝ (Fin (1 - 1)), w = w' := fun w w' => by
        ext i; exact i.elim0
      cases bu; cases bv
      exact congrArg _ (hf fu fv)
    exact Subsingleton.elim _ _
  link := linkH
  link_fiber y := ⟨univ, ⟨0, mem_univ _⟩, ΦH y, σH, τH, fun _ => y, isOpen_univ, fun _ => rfl,
    rfl, isOpenEmbedding_of_subsingleton _, contMDiffOn_const,
    ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Tn) _ _, fun _ _ => rfl,
    isEmb_fibH _ fun _ => rfl, isSlice_τH, isEmb_ΦH y⟩
  regular := regH
  cone := coneH
  cone_one _ := rfl
  cone_notMem := coneH_notMem
  isOpenEmbedding_cone := isOpenEmbedding_coneH
  isOpen_range := by
    convert isOpen_univ
    exact eq_univ_of_forall fun x => ⟨.inl (x, qePt), rfl⟩
  isQuotientMap := isQuotientMap_of_rightInverse
    ((Continuous.sumElim (show Continuous coneH from continuous_fst)
      continuous_const).rangeFactorization)
    (r := fun y => Sum.inl (y.1, qePt))
    (continuous_inl.comp (continuous_subtype_val.prodMk continuous_const))
    fun _ => Subtype.ext rfl
  range_subset_cone := fun _ x hx => ⟨(one₁, qePt), by
    obtain ⟨a, rfl⟩ := hx
    rfl⟩
  isEmb_cone := ⟨colStrQ, isProdQ, isEmbQ⟩

/-- The collar `pt × [0, 1) → [0, 1)`, `(b, t) ↦ t`. -/
def collarB (p : PtS × ↥(Ico (0 : ℝ) 1)) : ↥(Ico (0 : ℝ) 1) := p.2

/-- The boundary `{0}` of `[0, 1)`. -/
abbrev BdB : Set ↥(Ico (0 : ℝ) 1) := range fun b => collarB (b, z0)

/-- `(0, 1) ≅ [0, 1) - {0}`. -/
def KB : Ioo (0 : ℝ) 1 ≃ₜ ↥BdBᶜ where
  toFun x := ⟨⟨x.1, Ioo_subset_Ico_self x.2⟩, by
    rintro ⟨_, h⟩; exact x.2.1.ne (congrArg Subtype.val h)⟩
  invFun y := ⟨y.1.1, lt_of_le_of_ne y.1.2.1 fun h => y.2 ⟨default, Subtype.ext h⟩, y.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 (continuous_induced_rng.2 continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.2
    (continuous_subtype_val.comp continuous_subtype_val : Continuous fun y : ↥BdBᶜ => (y.1.1 : ℝ))

/-- The stratum of the interior: `ℝ ≅ [0, 1) - {0}`, `z ↦ u₀ (ell z)`. -/
def hB : LineS ≃ₜ ↥BdBᶜ := ell.toHomeomorph.trans (U₀.trans KB)

/-- The interior `(0, 1)`, framed by `v ↦ u₀' · v`. -/
abbrev intB : (framedDatum 1).Structure Cod ↥BdBᶜ :=
  framedStructure hB hB.isClosedEmbedding hB.surjective
    (fun z => frame lineLin (c₀ (ell z)) (c₀_ne _)) (continuous_frame_line continuous_c₀ c₀_ne)

theorem collarB_notMem (w : PtS × ↥(Ioo (0 : ℝ) 1)) :
    collarB (w.1, ⟨w.2.1, Ioo_subset_Ico_self w.2.2⟩) ∉ BdB := by
  rintro ⟨_, h⟩
  exact w.2.2.1.ne (congrArg Subtype.val h)

/-- On `pt₊ × (0, 1)` the collar is an open embedding of framed manifolds into the interior. -/
theorem isEmbB : (framedDatum 1).IsEmb (ContinuousLinearEquiv.refl ℝ Cod) colStr₀ intB
    fun w => ⟨collarB (w.1, ⟨w.2.1, Ioo_subset_Ico_self w.2.2⟩), collarB_notMem w⟩ := by
  have e : (fun w : PtS × ↥(Ioo (0 : ℝ) 1) =>
      (⟨collarB (w.1, ⟨w.2.1, Ioo_subset_Ico_self w.2.2⟩), collarB_notMem w⟩ : ↥BdBᶜ)) =
        hB ∘ hCol₀.symm := by
    funext w
    conv_lhs => rw [← hCol₀.apply_symm_apply w]
    rfl
  refine ⟨?_, id, IsOpenEmbedding.id, contMDiff_id, fun y => rfl, fun y v w => ?_,
    fun x hx => absurd (hCol₀.surjective x) hx, IsOpenEmbedding.of_isEmpty _⟩
  · rw [e]
    exact hB.isOpenEmbedding.comp hCol₀.symm.isOpenEmbedding
  · rw [mfderiv_id]
    rfl

/-- `[0, 1)` as a framed `1`-manifold (`n = 1`) with collared boundary `pt₊`: collar
`(b, t) ↦ t`, interior `(0, 1)` framed by `u₀'`, restricting to `+∂_t` on the collar. -/
def halfLine : (framedDatum 1).XManifoldWithBoundary Cod where
  carrier := ↥(Ico (0 : ℝ) 1)
  boundary := ptPos
  collar := collarB
  isOpenEmbedding_collar := (Homeomorph.uniqueProd PtS ↥(Ico (0 : ℝ) 1)).isOpenEmbedding
  isClosed_boundary := by
    rw [show (fun b : PtS => collarB (b, z0)) = fun _ => z0 from rfl, range_const]
    exact isClosed_singleton
  interior := intB
  isEmb_collar := ⟨colStr₀, isProd₀, collarB_notMem, isEmbB⟩

end Framed

/-- Sanity (Definition Sketch 4.3.2 (b)): the cube `y ↦ y³` of the framed line, a smooth
homeomorphism whose derivative is `0` at the origin, is not a family of framed lines over a point:
the stratum maps of a family have bijective derivative everywhere. -/
theorem not_isFamily_cube :
    let R := EuclideanSpace ℝ (Fin (1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) - 0))
    let e : R ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by
        simp only [Nat.sub_zero, finrank_euclideanSpace, Fintype.card_eq_zero, tsub_zero,
          Fintype.card_unique, Module.finrank_self, R])
    let F : (R × EuclideanSpace ℝ (Fin 0)) ≃L[ℝ] EuclideanSpace ℝ (Fin (1 - 0)) :=
      ContinuousLinearEquiv.ofFinrankEq (by
        simp only [Nat.sub_zero, Module.finrank_prod, finrank_euclideanSpace, Fintype.card_eq_zero,
          tsub_zero, Fintype.card_unique, add_zero, R])
    let t : SingularityDatum.Step.Structure (n := 1) (k := 0)
        ({ prev := PUnit.unit
           X := PUnit
           ζ := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 - 0)))
           E := TotalSpace Empty (Bundle.Trivial PUnit Empty)
           p := TotalSpace.proj
           compactSpace_fiber := fun x => by
             have : IsEmpty ↥((TotalSpace.proj : TotalSpace Empty (Bundle.Trivial PUnit Empty) →
               PUnit) ⁻¹' {x}) := ⟨fun z => z.1.2.elim⟩
             infer_instance
           fiber := fun _ => ⟨⟨⟨fun z => z.1.2.elim⟩⟩⟩
           exists_trivialization := fun _ => ⟨Empty, inferInstance,
             Bundle.Trivial.trivialization PUnit Empty, ⟨⟨⟨fun z => z.elim⟩⟩⟩, mem_univ _,
             fun _ => ⟨IsOpenEmbedding.of_isEmpty _, fun z => z.1.2.elim⟩⟩ } : SingularityDatum 1 0)
        (EuclideanSpace ℝ (Fin 0)) R :=
      { S := R
        ι := id
        isClosedEmbedding := IsClosedEmbedding.id
        q := fun _ => PUnit.unit
        continuous_q := continuous_const
        tangentEquiv := fun _ => F
        continuous_tangentEquiv := by
          refine (Bundle.Trivial.isInducing_toProd PUnit
            (EuclideanSpace ℝ (Fin (1 - 0)))).continuous_iff.2 ?_
          have h1 := (tangentBundleModelSpaceHomeomorph (𝓡 (1 - Module.finrank ℝ
            (EuclideanSpace ℝ (Fin 0)) - 0))).continuous
          exact continuous_const.prodMk (F.continuous.comp
            ((continuous_snd.comp (h1.comp continuous_fst)).prodMk continuous_snd))
        link := ⟨⟨⟨fun z => z.1.1.2.elim⟩⟩⟩
        link_fiber := fun y => ⟨univ, ⟨y, mem_univ _⟩, fun w => w.1.1.2.elim,
          ⟨⟨⟨fun z => z.1.2.elim⟩⟩⟩, ⟨⟨⟨fun w => w.1.1.2.elim⟩⟩⟩, id, isOpen_univ,
          fun e => e.1.2.elim, rfl, isOpen_univ.isOpenEmbedding_subtypeVal, contMDiffOn_id,
          mfderiv_id, fun e => e.1.2.elim, IsOpenEmbedding.id, trivial,
          @IsOpenEmbedding.of_isEmpty _ _ _ _ ⟨fun w => w.1.1.2.elim⟩ _⟩
        regular := ⟨⟨⟨fun x => x.2 ⟨x.1, rfl⟩⟩⟩⟩
        cone := fun w => w.2.1.1.2.elim
        cone_one := fun z => z.1.1.2.elim
        cone_notMem := fun _ z => z.1.1.2.elim
        isOpenEmbedding_cone := @IsOpenEmbedding.of_isEmpty _ _ _ _ ⟨fun w => w.2.1.1.2.elim⟩ _
        isOpen_range := by
          convert isOpen_univ
          exact eq_univ_of_forall fun x => ⟨.inr x, rfl⟩
        isQuotientMap := (isQuotientMap_iff _).2 ⟨IsCoinducing.of_comp
          (continuous_inr.comp continuous_subtype_val)
          ((continuous_of_const fun a => a.2.1.1.2.elim).sumElim continuous_id).rangeFactorization
          (IsCoinducing.id _), fun y => ⟨.inr y.1, Subtype.ext rfl⟩⟩
        range_subset_cone := fun h => absurd h (lt_irrefl 0)
        isEmb_cone := ⟨⟨⟨⟨fun w => w.1.1.1.2.elim⟩⟩⟩, trivial,
          @IsOpenEmbedding.of_isEmpty _ _ _ _ ⟨fun w => w.1.1.1.2.elim⟩ _⟩ }
    ¬ SingularityDatum.Step.IsFamily
        ({ prev := PUnit.unit
           X := PUnit
           ζ := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 - 0)))
           E := TotalSpace Empty (Bundle.Trivial PUnit Empty)
           p := TotalSpace.proj
           compactSpace_fiber := fun x => by
             have : IsEmpty ↥((TotalSpace.proj : TotalSpace Empty (Bundle.Trivial PUnit Empty) →
               PUnit) ⁻¹' {x}) := ⟨fun z => z.1.2.elim⟩
             infer_instance
           fiber := fun _ => ⟨⟨⟨fun z => z.1.2.elim⟩⟩⟩
           exists_trivialization := fun _ => ⟨Empty, inferInstance,
             Bundle.Trivial.trivialization PUnit Empty, ⟨⟨⟨fun z => z.elim⟩⟩⟩, mem_univ _,
             fun _ => ⟨IsOpenEmbedding.of_isEmpty _, fun z => z.1.2.elim⟩⟩ } : SingularityDatum 1 0)
      (B := PUnit) (V := fun _ => EuclideanSpace ℝ (Fin 0)) (M := fun _ => R)
      (fun _ => ContinuousLinearMap.id ℝ _) t (fun _ => t) (fun _ y => e.symm (e y ^ 3)) := by
  intro R e F t
  rintro ⟨-, -, g, -, hbij, hfg, -⟩
  have hg : g PUnit.unit = fun y => e.symm (e y ^ 3) := funext fun y => (hfg PUnit.unit y).symm
  have key : ∀ v : R, e (mfderiv (𝓡 (1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) - 0))
      (𝓡 (1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) - 0))
        (fun y => e.symm (e y ^ 3)) 0 v) = 0 := by
    intro v
    have h := e.symm.hasFDerivAt.comp (0 : R)
      ((hasDerivAt_pow 3 (e 0)).hasFDerivAt.comp (0 : R) e.hasFDerivAt)
    rw [mfderiv_eq_fderiv, show (fun y => e.symm (e y ^ 3)) = e.symm ∘ (fun x => x ^ 3) ∘ e
      from rfl, h.fderiv]
    simp only [Nat.sub_zero, Nat.cast_ofNat, map_zero, Nat.add_one_sub_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      ContinuousLinearMap.toSpanSingleton_zero, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
    exact map_zero e
  have h0 : Function.Injective (mfderiv (𝓡 (1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) - 0))
      (𝓡 (1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) - 0))
        (fun y => e.symm (e y ^ 3)) 0) := hg ▸ (hbij PUnit.unit 0).1
  have h1 : e.symm 1 = 0 := h0 (e.injective ((key _).trans (key 0).symm))
  exact one_ne_zero (e.symm.injective (h1.trans e.symm.map_zero.symm))

/-- Over a one-point base every `X⃗`-manifold is a family modelled on
itself through the identity, codimensions compared by the identity; the identity's derivative is
bijective, so the clause on derivatives is met at every stage. -/
theorem isFamily_punit_id {n : ℕ} : ∀ {k : ℕ} (d : (SingularityDatum.stage n k).Datum) {V : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {M : Type} [TopologicalSpace M]
    (t : (SingularityDatum.stage n k).Structure d V M),
    (SingularityDatum.stage n k).IsFamily d (B := PUnit) (V := fun _ => V) (M := fun _ => M)
      (fun _ => ContinuousLinearMap.id ℝ V) t (fun _ => t) (fun _ => id)
  | 0, _, _, _, _, _, _, _, _ => fun _ => ⟨IsOpenEmbedding.id, Function.surjective_id⟩
  | k + 1, d, V, _, _, _, M, _, t => by
    change SingularityDatum.Step.Structure (P := SingularityDatum.stage n k) d V M at t
    let := t.topologicalSpace
    let := t.chartedSpace
    have := t.isManifold
    let := d.topologicalSpaceTotal
    refine ⟨fun _ => Function.bijective_id,
      fun _ => ⟨IsOpenEmbedding.id, Function.surjective_id⟩, fun _ => id,
      fun _ => ⟨IsOpenEmbedding.id, Function.surjective_id, contMDiff_id⟩, fun _ y => ?_,
      fun _ _ => rfl, ?_, ⟨fun w => t.cone (w.1.1.2, ⟨w.1.2, w.2⟩), ?_, fun _ => rfl⟩,
      fun _ _ hx => hx, isFamily_punit_id d.prev t.regular⟩
    · rw [mfderiv_id]
      exact Function.bijective_id
    · simp only [mfderiv_id, ContinuousLinearMap.id_apply, id]
      exact t.continuous_tangentEquiv.comp continuous_snd
    · let := d.topologicalSpaceE
      exact (continuous_subtype_val.comp (t.isQuotientMap.continuous.comp continuous_inl)).comp
        ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))

/-- Example (Definition Sketch 4.3.2 (b)): a family compares codimensions along
isomorphisms. The framed point of codimension `ℝ` over the framed datum of length `0` (`n = 1`)
is not a family over a point modelled on itself through the identity when the codimensions are
compared by the zero map `ℝ → ℝ`. -/
theorem exists_not_isFamily_zero :
    ∃ (D : SingularityDatum 1 0)
      (t : SingularityDatum.Step.Structure D ℝ
        (EuclideanSpace ℝ (Fin (1 - Module.finrank ℝ ℝ - 0)))),
      ¬ SingularityDatum.Step.IsFamily D (B := PUnit) (V := fun _ => ℝ)
        (M := fun _ => EuclideanSpace ℝ (Fin (1 - Module.finrank ℝ ℝ - 0)))
        (fun _ => (0 : ℝ →L[ℝ] ℝ)) t (fun _ => t) (fun _ => id) := by
  let F : (Framed.Str 1 ℝ × ℝ) ≃L[ℝ] Framed.Fib 1 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  refine ⟨Framed.framedDatum 1, Framed.framedStructure id IsClosedEmbedding.id
    Function.surjective_id (fun _ => F) (F.continuous.comp continuous_snd), ?_⟩
  rintro ⟨hL, -⟩
  exact one_ne_zero ((hL PUnit.unit).1 (show (0 : ℝ →L[ℝ] ℝ) 1 = (0 : ℝ →L[ℝ] ℝ) 0 by simp))

/-- On the range of allowed dimensions (Definition Sketch 4.3.2 (c)): a
nonempty stratum forces `V` finite-dimensional with `dim V ≤ n - k`, so for `k ≤ n`, the
stratum dimension `n - dim V - k` is not truncated there. -/
theorem finiteDimensional_and_finrank_le_of_S {n k : ℕ} {P : SingularityDatum.Stage}
    (D : SingularityDatum.Step n k P) {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {M : Type} [TopologicalSpace M]
    (s : SingularityDatum.Step.Structure D V M) (y : s.S) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ n - k := by
  let e : D.ζ (s.q y) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - k)) :=
    Trivialization.continuousLinearEquivAt ℝ
      (trivializationAt (EuclideanSpace ℝ (Fin (n - k))) D.ζ (s.q y)) (s.q y)
      (FiberBundle.mem_baseSet_trivializationAt' (s.q y))
  let φ : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - k)) :=
    (e.toLinearEquiv.toLinearMap.comp (s.tangentEquiv y).toLinearEquiv.toLinearMap).comp
      (LinearMap.inr ℝ _ V)
  have hφ : Function.Injective φ :=
    e.injective.comp ((s.tangentEquiv y).injective.comp (LinearMap.inr_injective (R := ℝ)))
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective φ hφ
  refine ⟨this, le_of_not_gt fun h => ?_⟩
  exact (isEmpty_S_of_lt_finrank D s h).false y

/-- Sanity (regime, the range of codimensions): at the source's range (`V = ℝ⁰`, `n = k = 0`) a
nonempty `X⃗`-manifold is `nonempty_structure_point`; off it (`V = ℝ²`, `n = 1`, `k = 0`,
`dim V > n - k`) `X⃗`-manifolds still exist, all with empty stratum. -/
theorem nonempty_structure_off_range :
    Nonempty ((Framed.framedDatum 1).Structure (EuclideanSpace ℝ (Fin 2)) Empty) ∧
      ∀ s : (Framed.framedDatum 1).Structure (EuclideanSpace ℝ (Fin 2)) Empty, IsEmpty s.S :=
  ⟨⟨Framed.emptyStructure PUnit 1 _ Empty⟩, fun s => isEmpty_S_of_lt_finrank _ s (by simp)⟩

/-- A datum of length `0` exists, built inside the proof (the point,
`ζ₀ = ℝ⁰`, `E₀ = ∅`); a `Step` demanding nonempty `E_k` admits none. -/
theorem nonempty_singularityDatum_zero : Nonempty (SingularityDatum 0 0) := by
  let E : Type := TotalSpace Empty (Bundle.Trivial PUnit Empty)
  exact ⟨{
    prev := PUnit.unit
    X := PUnit
    ζ := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (0 - 0)))
    E := E
    p := TotalSpace.proj
    compactSpace_fiber := fun x => by
      have : IsEmpty ↥((TotalSpace.proj : E → PUnit) ⁻¹' {x}) := ⟨fun z => z.1.2.elim⟩
      infer_instance
    fiber := fun x => ⟨⟨⟨fun z => z.1.2.elim⟩⟩⟩
    exists_trivialization := fun x => ⟨Empty, inferInstance,
      Bundle.Trivial.trivialization PUnit Empty, ⟨⟨⟨fun z => z.elim⟩⟩⟩, mem_univ _,
      fun _ => ⟨IsOpenEmbedding.of_isEmpty _, fun z => z.1.2.elim⟩⟩ }⟩

theorem nonempty_structure_interval : Nonempty (SingularityDatum.Step.Structure
    (Framed.framedDatum 1) Framed.Cod Framed.Int') := ⟨Framed.intStr⟩

/-- Sanity (Example 4.3.22's shape: fibres of `E₁ → X₁` varying with the base point): the
datum `X₀ = X₁ = E₁ = ℝ` whose fibre over `x` is the framed point mapped to `x ∈ X₀` (`q = id`) is
a singularity datum of length `1`. A local triviality forcing locally constant fibre maps to
`X₀` excludes it. -/
theorem exists_lengthOne_q_id : ∃ (D : SingularityDatum 1 1)
    (φ : D.X → SingularityDatum.Step.X (P := SingularityDatum.stage 1 0) D.prev),
    Function.Injective φ ∧ Nonempty D.E ∧ ∀ x y, SingularityDatum.Step.Structure.q (n := 1)
      (k := 0) (P := SingularityDatum.stage 1 0) (D := D.prev) (D.fiber x) y = φ x :=
  ⟨Framed.diagDatum ℝ, id, Function.injective_id, ⟨⟨0, ()⟩⟩, fun _ _ => rfl⟩

/-- The cylinder `M × [0, 1]` is a bordism `M → M`, for `M` the positively framed
point, `n = 1`: in particular `[-1, 1]` is a bordism `pt₊ → pt₊`. With both collars inward it would be one
`pt₊ → pt₋` only. -/
theorem nonempty_xBordism_cylinder_point :
    Nonempty ((Framed.framedDatum 1).XBordism Framed.Cod Framed.ptPos Framed.ptPos) :=
  ⟨Framed.interval⟩

/-- Sanity (degenerate: empty boundaries): the point, a compact framed `0`-manifold (`n = 1`), is a
bordism `∅ → ∅`. -/
theorem nonempty_xBordism_empty :
    ∃ W : (Framed.framedDatum 1).XBordism Framed.R1 Framed.emptyX Framed.emptyX,
      Nonempty W.carrier :=
  ⟨Framed.emptyBordism, ⟨()⟩⟩

/-- Parts (iii)-(v) with a nonempty link (Example 4.3.22's boundary datum): over
the length-`1` datum `X₀ = X₁ = E₁ = pt` (`n = 1`, `ζ₀ = ℝ¹`, `ζ₁ = ℝ⁰`, the fibre of
`E₁ → X₁` the positively framed point), the half-open interval `(0, 1]` is an `X⃗`-manifold of
dimension `1` with stratum `M₁ = {1}`, nonempty link `q*E = pt₊`, cone `f(t, z) = t` and
regular part `(0, 1)`. So `link`, `link_fiber`, `cone`, `isQuotientMap` and `isEmb_cone` hold
non-vacuously. The conjuncts on `ψ` in `link_fiber` hold trivially here, since `M₁ = ℝ⁰`; no
structure here has a nonempty link over a stratum of positive dimension. -/
theorem nonempty_xManifold_lengthOne_link :
    ∃ M : SingularityDatum.XManifoldOfDim (Framed.diagDatum PUnit) 1,
      Nonempty M.carrier ∧ Nonempty M.str.S ∧
        Nonempty {z : (Framed.diagDatum PUnit).E × M.str.S //
          (Framed.diagDatum PUnit).p z.1 = M.str.q z.2} :=
  ⟨⟨↥(Ioc (0 : ℝ) 1), Framed.halfOpen⟩, ⟨Framed.one₁⟩, ⟨(0 : Framed.Tn)⟩, ⟨Framed.qePt⟩⟩

/-- Example 4.3.22's collared manifolds with boundary, `n = 1`: `[0, 1)` over the
framed datum is an `X⃗`-manifold of codimension `ℝ⁰` with nonempty collared boundary `pt₊`
(collar `(b, t) ↦ t`, interior `(0, 1)`). -/
theorem nonempty_xManifoldWithBoundary_Ico :
    ∃ W : (Framed.framedDatum 1).XManifoldWithBoundary Framed.Cod, Nonempty W.boundary.carrier :=
  ⟨Framed.halfLine, ⟨(default : Framed.PtS)⟩⟩

/-- The stage holding the `1`-dimensional singularity data of length `1` (the data of
Example 4.3.21: `X₀`, `X₁`, a rank-`1` `ζ₀`, a bundle `E₁ → X₁` of framed `0`-manifolds);
`Framed.diagDatum ℝ` is one of them. -/
abbrev stageLengthOne : SingularityDatum.Stage := SingularityDatum.stage 1 2

/-- Sanity: the stage of length-`1` data is inhabited by `Framed.diagDatum ℝ`. -/
theorem nonempty_stageLengthOne_datum : Nonempty stageLengthOne.Datum :=
  ⟨(Framed.diagDatum ℝ : SingularityDatum 1 1)⟩

/-- The length-`1` datum `X₀ = X₁ = E₁ = ℝ`, `q = id` on the links (`Framed.diagDatum ℝ`, with
`ζ₀ = ℝ¹`, `ζ₁ = ℝ⁰`, nonempty `E₁`), as a `Step` over the stage of length-`0` data. -/
abbrev diagDatumReal : SingularityDatum.Step 1 1 (SingularityDatum.stage 1 1) :=
  Framed.diagDatum ℝ

/-- Sanity: `diagDatumReal` has a nonempty total space `E₁` (so it is not a length-`0` datum in
disguise, `isEmpty_E_of_length_zero`). -/
theorem nonempty_E_diagDatumReal : Nonempty diagDatumReal.E := ⟨⟨0, ()⟩⟩

/-- The framed open interval `(-1, 1)` (`Framed.intStr`: stratum `ℝ` through `θ`, framing the
`W`-velocity `v ↦ θ' · v`) as an `X⃗`-manifold of codimension `ℝ⁰`, i.e. of dimension `1`. -/
abbrev openInterval : (Framed.framedDatum 1).XManifold Framed.Cod :=
  ⟨Framed.Int', Framed.intStr⟩

/-- Sanity: the open interval has more than one point. -/
theorem nontrivial_openInterval : Nontrivial openInterval.carrier :=
  (Framed.Θ.trans Framed.K).injective.nontrivial

/-- Helper (invariance of the boundary of `ℝ₊`): a partial homeomorphism of `ℝ₊` with open source
and target sends a point of coordinate `0` to a point of coordinate `0`. Removing `0` from a
connected neighbourhood of it in `ℝ₊` leaves it connected; removing an interior point `c > 0`
from a small interval around it does not. -/
theorem coord_eq_zero_of_openPartialHomeomorph
    (τ : OpenPartialHomeomorph (EuclideanQuadrant 1) (EuclideanQuadrant 1))
    {a : EuclideanQuadrant 1} (ha : a ∈ τ.source) (h0 : a.1 0 = 0) : (τ a).1 0 = 0 := by
  set e : EuclideanQuadrant 1 → ℝ := fun y => y.1 0 with he_def
  have hind : IsInducing e := by
    have h1 : Isometry fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
      Isometry.of_dist_eq fun y z => by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]
    exact h1.isEmbedding.isInducing.comp
      (IsInducing.subtypeVal : IsInducing
        (Subtype.val : {x : EuclideanSpace ℝ (Fin 1) // ∀ i, 0 ≤ x i} → _))
  have hcont : Continuous e := hind.continuous
  have hinj : Function.Injective e := by
    intro y z h
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i
    exact h
  let pt : ℝ → EuclideanQuadrant 1 := fun t =>
    ⟨max t 0 • EuclideanSpace.single 0 (1 : ℝ), fun i => by fin_cases i; simp⟩
  have pt_apply : ∀ t, (pt t).1 0 = max t 0 := fun t => by simp [pt]
  have hnn : ∀ y, 0 ≤ e y := fun y => y.2 0
  have hea : e a = 0 := h0
  have hbT : τ a ∈ τ.target := τ.map_source ha
  by_contra hc
  have hcpos : 0 < e (τ a) := lt_of_le_of_ne (hnn _) (Ne.symm hc)
  obtain ⟨U, hU, hUT⟩ := hind.isOpen_iff.1 τ.open_target
  have hcU : e (τ a) ∈ U := by
    have : τ a ∈ e ⁻¹' U := hUT ▸ hbT
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hcU
  set c := e (τ a) with hc_def
  set δ := min ε c with hδ
  have hδpos : 0 < δ := lt_min hε hcpos
  have hδε : δ ≤ ε := min_le_left ε c
  have hδc : δ ≤ c := min_le_right ε c
  set B : Set (EuclideanQuadrant 1) := e ⁻¹' Ioo (c - δ) (c + δ) with hB_def
  have hBT : B ⊆ τ.target := fun y hy => by
    obtain ⟨h1, h2⟩ := hy
    rw [← hUT]
    exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hpt : ∀ t ∈ Ioo (c - δ) (c + δ), pt t ∈ B ∧ e (pt t) = t := by
    intro t ht
    have he : e (pt t) = t := by
      show (pt t).1 0 = t
      rw [pt_apply, max_eq_left (by linarith [ht.1])]
    exact ⟨show e (pt t) ∈ Ioo (c - δ) (c + δ) by rw [he]; exact ht, he⟩
  have heB : e '' B = Ioo (c - δ) (c + δ) := by
    refine Subset.antisymm (image_preimage_subset _ _) fun t ht => ?_
    exact ⟨pt t, (hpt t ht).1, (hpt t ht).2⟩
  have hBc : IsPreconnected B := hind.isPreconnected_image.1 (heB ▸ isPreconnected_Ioo)
  set P := τ.symm '' B with hP_def
  have hPs : P ⊆ τ.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact τ.map_target (hBT hz)
  have hPc : IsPreconnected P := hBc.image _ (τ.continuousOn_symm.mono hBT)
  set S := P \ {a} with hS_def
  have heS : e '' S = e '' P ∩ Ioi 0 := by
    ext t
    constructor
    · rintro ⟨y, ⟨hy, hya⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, lt_of_le_of_ne (hnn y) fun h => hya ?_⟩
      exact hinj (h.symm.trans hea.symm)
    · rintro ⟨⟨y, hy, rfl⟩, hpos⟩
      refine ⟨y, ⟨hy, fun hya => ?_⟩, rfl⟩
      rw [mem_singleton_iff.1 hya, hea] at hpos
      exact lt_irrefl (0 : ℝ) hpos
  have hSc : IsPreconnected S := by
    refine hind.isPreconnected_image.1 ?_
    rw [heS, isPreconnected_iff_ordConnected]
    exact (isPreconnected_iff_ordConnected.1 (hPc.image e hcont.continuousOn)).inter
      ordConnected_Ioi
  have hTc : IsPreconnected (τ '' S) :=
    hSc.image τ (τ.continuousOn.mono fun y hy => hPs hy.1)
  have hmem : ∀ t ∈ Ioo (c - δ) (c + δ), t ≠ c → t ∈ e '' (τ '' S) := by
    intro t ht htc
    obtain ⟨hp, hpe⟩ := hpt t ht
    refine ⟨pt t, ⟨τ.symm (pt t), ⟨⟨_, hp, rfl⟩, fun h => ?_⟩,
      τ.right_inv (hBT hp)⟩, hpe⟩
    have h' : pt t = τ a := by
      rw [← τ.right_inv (hBT hp), mem_singleton_iff.1 h]
    exact htc (by rw [← hpe, h'])
  have hord := isPreconnected_iff_ordConnected.1 (hTc.image e hcont.continuousOn)
  have hcm : c ∈ e '' (τ '' S) :=
    hord.out (hmem (c - δ / 2) ⟨by linarith, by linarith⟩ (by linarith))
      (hmem (c + δ / 2) ⟨by linarith, by linarith⟩ (by linarith)) ⟨by linarith, by linarith⟩
  obtain ⟨_, ⟨y, ⟨⟨z, hz, rfl⟩, hya⟩, rfl⟩, hzc⟩ := hcm
  have hzb : z = τ a := hinj (by rw [τ.right_inv (hBT hz)] at hzc; exact hzc)
  exact hya (by rw [mem_singleton_iff, hzb, τ.left_inv ha])

namespace CornerCompatible

/-- Agreement (the source's remark, in dimension `1`): if `φ, φ'` are compatible charts
`U → ℝ₊`, `U' → ℝ₊` at a common point `x`, then `φ` and `φ'` have the same index at `x`
(`OpenPartialHomeomorph.CornerCompatible.cornerIndex_eq`, for `m = 1`). In
dimension `1` the index is a topological invariant (invariance of the boundary point of `ℝ₊`
under the transition homeomorphism between open subsets), so the compatibility hypothesis is
not used; in higher dimension it is (a corner of `ℝ²₊` is homeomorphic to an edge point).
Catalogue: qt-def-compatible-charts-manifold-with-corners. -/
theorem cornerIndex_eq {X : Type*} [TopologicalSpace X]
    {φ φ' : OpenPartialHomeomorph X (EuclideanQuadrant 1)} (_h : φ.CornerCompatible φ')
    {x : X} (hx : x ∈ φ.source) (hx' : x ∈ φ'.source) :
    φ.cornerIndex x = φ'.cornerIndex x := by
  have key : ∀ ψ ψ' : OpenPartialHomeomorph X (EuclideanQuadrant 1), x ∈ ψ.source →
      x ∈ ψ'.source → (ψ x).1 0 = 0 → (ψ' x).1 0 = 0 := by
    intro ψ ψ' hs hs' h0
    have ha : ψ x ∈ (ψ.symm.trans ψ').source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨ψ.map_source hs, by simpa [ψ.left_inv hs] using hs'⟩
    simpa [ψ.left_inv hs] using coord_eq_zero_of_openPartialHomeomorph _ ha h0
  have hiff : (φ x).1 0 = 0 ↔ (φ' x).1 0 = 0 := ⟨key φ φ' hx hx', key φ' φ hx' hx⟩
  unfold OpenPartialHomeomorph.cornerIndex
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [Subsingleton.elim i 0]
  exact hiff

end CornerCompatible

/-- For `k > 0` the neighbourhood `U` is the image of the cone, so every point of the stratum has a
nonempty link: without links there is no stratum. -/
theorem isEmpty_stratum_of_isEmpty_links {n k : ℕ} (hk : 0 < k) {P : SingularityDatum.Stage}
    (D : SingularityDatum.Step n k P) [IsEmpty D.E] {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {M : Type} [TopologicalSpace M] (σ : D.Structure V M) : IsEmpty σ.S :=
  ⟨fun y => by
    obtain ⟨w, -⟩ := σ.range_subset_cone hk (Set.mem_range_self y)
    exact isEmptyElim w.2.1.1⟩

/-- For `k > 0` the image of the cone is open and contains the stratum. -/
theorem isOpen_range_cone {n k : ℕ} (hk : 0 < k) {P : SingularityDatum.Stage}
    (D : SingularityDatum.Step n k P) {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {M : Type} [TopologicalSpace M] (σ : D.Structure V M) :
    IsOpen (Set.range σ.cone) ∧ Set.range σ.ι ⊆ Set.range σ.cone := by
  have h := σ.range_subset_cone hk
  refine ⟨?_, h⟩
  have e : Set.range (Sum.elim σ.cone σ.ι) = Set.range σ.cone := by
    rw [Set.Sum.elim_range, Set.union_eq_left.2 h]
  exact e ▸ σ.isOpen_range

/-- For `k > 0` the map from `(0, 1] × q*E` alone onto its image is a quotient map. -/
theorem isQuotientMap_cone {n k : ℕ} (hk : 0 < k) {P : SingularityDatum.Stage}
    (D : SingularityDatum.Step n k P) {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {M : Type} [TopologicalSpace M] (σ : D.Structure V M) :
    IsQuotientMap (Set.rangeFactorization σ.cone) := by
  have hsub := σ.range_subset_cone hk
  have hp : IsOpenMap D.p := IsOpenMap.of_nhds_le fun x => by
    obtain ⟨F, _, e, -, hx, -⟩ := D.exists_trivialization (D.p x)
    rw [e.map_proj_nhds (e.mem_source.2 hx)]
  have hpr : IsOpenMap fun z : {z : D.E × σ.S // D.p z.1 = σ.q z.2} => z.1.2 := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hs
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨⟨⟨e, y⟩, hz⟩, hmem, rfl⟩
    obtain ⟨A, B, hA, hB, he, hy, hAB⟩ := isOpen_prod_iff.1 ht e y hmem
    refine ⟨B ∩ σ.q ⁻¹' (D.p '' A), ?_, hB.inter ((hp A hA).preimage σ.continuous_q),
      hy, e, he, hz⟩
    rintro y' ⟨hy', e', he', h'⟩
    exact ⟨⟨(e', y'), h'⟩, hAB ⟨he', hy'⟩, rfl⟩
  have hsame : Set.range (Sum.elim σ.cone σ.ι) = Set.range σ.cone := by
    rw [Set.Sum.elim_range, Set.union_eq_left.2 hsub]
  let h := Homeomorph.setCongr hsame
  have hq : IsQuotientMap (h ∘ Set.rangeFactorization (Sum.elim σ.cone σ.ι)) :=
    h.isQuotientMap.comp σ.isQuotientMap
  refine (isQuotientMap_iff _).2 ⟨.of_isOpen_preimage_iff_isOpen fun s => ⟨fun hs => ?_,
    fun hs => hs.preimage (hq.continuous.comp continuous_inl)⟩, Set.rangeFactorization_surjective⟩
  rw [← hq.isOpen_preimage, isOpen_sum_iff]
  refine ⟨hs, ?_⟩
  have key : ∀ y, (h ∘ Set.rangeFactorization (Sum.elim σ.cone σ.ι)) (Sum.inr y) ∈ s ↔
      ∃ z, Set.rangeFactorization σ.cone (⟨1, Set.right_mem_Ioc.2 zero_lt_one⟩, z) ∈ s ∧
        z.1.2 = y := by
    intro y
    constructor
    · intro hy
      obtain ⟨⟨t, z⟩, hz⟩ := hsub (Set.mem_range_self y)
      have ht : t = ⟨1, Set.right_mem_Ioc.2 zero_lt_one⟩ := Subtype.ext
        (le_antisymm t.2.2 (not_lt.1 fun hlt => σ.cone_notMem t z hlt ⟨y, hz.symm⟩))
      subst ht
      refine ⟨z, ?_, σ.isClosedEmbedding.injective ((σ.cone_one z).symm.trans hz)⟩
      convert hy using 1
      exact Subtype.ext hz
    · rintro ⟨z, hz, rfl⟩
      convert hz using 1
      exact Subtype.ext (σ.cone_one z).symm
  rw [show Sum.inr ⁻¹' ((h ∘ Set.rangeFactorization (Sum.elim σ.cone σ.ι)) ⁻¹' s) =
      (fun z : {z : D.E × σ.S // D.p z.1 = σ.q z.2} => z.1.2) ''
        {z | Set.rangeFactorization σ.cone (⟨1, Set.right_mem_Ioc.2 zero_lt_one⟩, z) ∈ s} from
    Set.ext key]
  exact hpr _ (hs.preimage (by fun_prop))

/-- A stage whose manifolds carry a function; a slice adds the distance from its point. -/
abbrev slopeStage : SingularityDatum.Stage where
  Datum := PUnit
  Structure := fun _ _ _ _ _ M _ => ULift.{1} (M → ℝ)
  IsEmb := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ s t f =>
    IsOpenEmbedding f ∧ ∀ x, t.down (f x) = s.down x
  IsProd := fun _ _ _ _ _ _ _ _ _ _ _ s t => ∀ x, t.down x = s.down x.1
  IsSlice := fun _ _ _ _ _ _ _ _ _ u₀ _ _ s t =>
    ∀ x, |t.down x - s.down x.1| = ‖x.2.1 - u₀.1‖
  IsFamily := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True

/-- The total space `E = ℝ` of the one-point links over `ℝ`. -/
abbrev slopeE : Type := TotalSpace PUnit.{1} (Bundle.Trivial ℝ PUnit.{1})

/-- The codimension `ℝ⁰`. -/
abbrev slopeV : Type := EuclideanSpace ℝ (Fin 0)

/-- The dimension `1 - dim ℝ⁰ - 0` of the stratum. -/
abbrev slopeDim : ℕ := 1 - Module.finrank ℝ slopeV - 0

/-- The model of the stratum. -/
abbrev slopeLine : Type := EuclideanSpace ℝ (Fin slopeDim)

theorem subsingleton_slopeFibre (x : ℝ) :
    Subsingleton ↥((TotalSpace.proj : slopeE → ℝ) ⁻¹' {x}) :=
  ⟨fun a b => Subtype.ext (TotalSpace.toProd ℝ PUnit |>.injective
    (Prod.ext (a.2.trans b.2.symm) (Subsingleton.elim (α := PUnit) _ _)))⟩

/-- The datum over `X = ℝ` with one point over `x`, of value `2 * x`. -/
abbrev slopeDatum : SingularityDatum.Step 1 0 slopeStage where
  prev := PUnit.unit
  X := ℝ
  ζ := Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin (1 - 0)))
  E := slopeE
  p := TotalSpace.proj
  compactSpace_fiber x := have := subsingleton_slopeFibre x; inferInstance
  fiber x := ⟨fun _ => 2 * x⟩
  exists_trivialization _ :=
    ⟨PUnit, inferInstance, Bundle.Trivial.trivialization ℝ PUnit, ⟨fun _ => 0⟩, mem_univ _, trivial⟩

/-- The link over a point of the stratum carries the value of the fibre of `E` over its image. -/
theorem link_slope {M : Type} [TopologicalSpace M] (σ : slopeDatum.Structure slopeV M)
    (z : {z : slopeDatum.E × σ.S // slopeDatum.p z.1 = σ.q z.2}) :
    σ.link.down z = 2 * (σ.q z.1.2 : ℝ) := by
  obtain ⟨⟨e, y'⟩, he⟩ := z
  obtain ⟨U, u₀, Φ, σ₀, τ, ψ, -, hΦ, -, -, -, -, -, ⟨-, hf⟩, hs, -, hl⟩ := σ.link_fiber y'
  have hz : Φ (⟨e, he⟩, u₀) = ⟨(e, y'), he⟩ := Subtype.ext (hΦ _)
  have h1 := hs (⟨e, he⟩, u₀)
  rw [sub_self, norm_zero, abs_eq_zero, sub_eq_zero] at h1
  rw [← hz, hl, h1, hz]
  exact hf _

/-- The cone respects the structures: on the regular part the value at a point of the cone is that
of its link. -/
theorem regular_cone_slope : ∀ (M : Type) [TopologicalSpace M]
    (σ : slopeDatum.Structure slopeV M) (t : ↥(Ioc (0 : ℝ) 1))
    (z : {z : slopeDatum.E × σ.S // slopeDatum.p z.1 = σ.q z.2}) (ht : t.1 < 1),
    σ.regular.down ⟨σ.cone (t, z), σ.cone_notMem t z ht⟩ = 2 * (σ.q z.1.2 : ℝ) := by
  intro M _ σ t z ht
  obtain ⟨τ, h1, -, h2⟩ := σ.isEmb_cone
  exact ((h2 (z, ⟨t.1, t.2.1, ht⟩)).trans (h1 _)).trans (link_slope σ z)

/-- The links are induced through one germ of the stratum tangent to the identity at its point, so
values growing twice as fast as `q` along links force `q` to have slope `1 / 2`. -/
theorem abs_mfderiv_q_slope : ∀ (M : Type) [TopologicalSpace M]
    (σ : slopeDatum.Structure slopeV M) (y : σ.S)
    (_ : MDifferentiableAt (𝓡 slopeDim) 𝓘(ℝ, ℝ) (fun z => (σ.q z : ℝ)) y) (v : slopeLine),
    |(show ℝ from mfderiv (𝓡 slopeDim) 𝓘(ℝ, ℝ) (fun z => (σ.q z : ℝ)) y v)| = ‖v‖ / 2 := by
  intro M _ σ y hq v
  obtain ⟨U, u₀, Φ, σ₀, τ, ψ, hU, -, hψ, -, hψs, hd, hΦψ, ⟨-, hf⟩, hs, -, hl⟩ := σ.link_fiber y
  let e₀ : ↥(slopeDatum.p ⁻¹' {σ.q y}) := ⟨⟨σ.q y, PUnit.unit⟩, rfl⟩
  have hdist : ∀ u : U, |2 * (σ.q (ψ u) : ℝ) - 2 * (σ.q y : ℝ)| = ‖u.1 - u₀.1‖ := by
    intro u
    rw [← hs (e₀, u), ← hl, link_slope, hΦψ]
    congr 2
    exact (hf e₀).symm
  subst hψ
  have hψd : MDifferentiableAt (𝓡 slopeDim) (𝓡 slopeDim) ψ u₀.1 :=
    (hψs.contMDiffAt (hU.mem_nhds u₀.2)).mdifferentiableAt (by simp)
  have hA : HasFDerivAt (fun u : slopeLine => (σ.q (ψ u) : ℝ))
      (fderiv ℝ (fun u : slopeLine => (σ.q (ψ u) : ℝ)) u₀.1) u₀.1 :=
    (mdifferentiableAt_iff_differentiableAt.1 (hq.comp u₀.1 hψd)).hasFDerivAt
  have hv : (show ℝ from mfderiv (𝓡 slopeDim) 𝓘(ℝ, ℝ) (fun z => (σ.q z : ℝ)) (ψ u₀.1) v) =
      fderiv ℝ (fun u : slopeLine => (σ.q (ψ u) : ℝ)) u₀.1 v := by
    rw [← mfderiv_eq_fderiv, show (fun u : slopeLine => (σ.q (ψ u) : ℝ)) =
      (fun z => (σ.q z : ℝ)) ∘ ψ from rfl, mfderiv_comp u₀.1 hq hψd, hd]
    rfl
  rw [hv]
  generalize fderiv ℝ (fun u : slopeLine => (σ.q (ψ u) : ℝ)) u₀.1 = A at hA
  have hg := hA.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u₀.1) (by simp)
  rw [one_smul] at hg
  refine tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.1 hg).abs)
    (Filter.Tendsto.congr' ?_ tendsto_const_nhds)
  have hnear : ∀ᶠ t in 𝓝[≠] (0 : ℝ), u₀.1 + id t • v ∈ U :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun t : ℝ => u₀.1 + id t • v).continuousAt
      |>.preimage_mem_nhds (hU.mem_nhds (by simp)))
  filter_upwards [hnear, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
  have h := hdist ⟨_, ht⟩
  simp only [id_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
  rw [← mul_sub, abs_mul, abs_two] at h
  simp only [slope_def_field, Function.comp, id_eq, zero_smul, add_zero, sub_zero, abs_div]
  field_simp
  linarith

end FaceSanity

/-! Laws of open embeddings and products, for the tests after them. -/

namespace Manifold.SingularityDatum

open Function

/-- A map whose product with the identity of a nonempty space is an open embedding is one. -/
theorem isOpenEmbedding_of_prodMap_id {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [Nonempty Z] {j : X → Y}
    (h : IsOpenEmbedding (Prod.map j (id : Z → Z))) : IsOpenEmbedding j := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  refine .of_continuous_injective_isOpenMap ?_ (fun a b hab => ?_) fun s hs => ?_
  · exact continuous_fst.comp
      (h.continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ => z)))
  · exact congrArg Prod.fst (h.injective (a₁ := (a, z)) (a₂ := (b, z)) (Prod.ext hab rfl))
  · have h1 := isOpenMap_fst _ (h.isOpenMap _ (hs.prod isOpen_univ))
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(j x, z), ⟨(x, z), ⟨hx, mem_univ _⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨x, u⟩, ⟨hx, -⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩

/-- Two bijections onto fibres of a bundle that agree in the total space along a map `φ` of their
domains make `φ` a bijection. -/
theorem bijective_of_totalSpace_mk_eq {B F : Type*} {ζ : B → Type*} {b b' : B} {A A' : Type*}
    [Nonempty A] {e : A → ζ b} {e' : A' → ζ b'} (he : Bijective e) (he' : Bijective e')
    {φ : A → A'} (h : ∀ x, (⟨b', e' (φ x)⟩ : TotalSpace F ζ) = ⟨b, e x⟩) : Bijective φ := by
  obtain ⟨x₀⟩ := ‹Nonempty A›
  obtain rfl : b' = b := congrArg TotalSpace.proj (h x₀)
  have h' : e' ∘ φ = e := funext fun x => TotalSpace.mk_inj.1 (h x)
  subst h'
  exact (Bijective.of_comp_iff' he' φ).1 he

variable {n k : ℕ} {P : Stage}

/-- The stratum map of an open embedding has bijective derivative: with the identity of `V` it is
carried by the stable tangent identifications to the identity of the fibres of `ζ`. -/
theorem Step.Structure.bijective_mfderiv {D : Step n k P} {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (s : D.Structure V M) (t : D.Structure V N) {g : s.S → t.S} {y : s.S}
    (h : ∀ (v : TangentSpace (𝓡 (n - Module.finrank ℝ V - k)) y) (w : V),
      (⟨t.q (g y), t.tangentEquiv (g y) (mfderiv (𝓡 (n - Module.finrank ℝ V - k))
        (𝓡 (n - Module.finrank ℝ V - k)) g y v, w)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n - k))) D.ζ) = ⟨s.q y, s.tangentEquiv y (v, w)⟩) :
    Bijective (mfderiv (𝓡 (n - Module.finrank ℝ V - k)) (𝓡 (n - Module.finrank ℝ V - k)) g y) := by
  have h1 := bijective_of_totalSpace_mk_eq (s.tangentEquiv y).bijective
    (t.tangentEquiv (g y)).bijective (φ := Prod.map (mfderiv (𝓡 (n - Module.finrank ℝ V - k))
        (𝓡 (n - Module.finrank ℝ V - k)) g y) id) fun x => h x.1 x.2
  exact (Prod.map_bijective.1 h1).1

/-- The map `q*E → q*E` over a map of the strata that respects the maps to `D.X`. -/
def Step.Structure.mapLink {D : Step n k P} {V V' : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V'] {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N] (s : D.Structure V M) (t : D.Structure V' N)
    {g : s.S → t.S} (hg : ∀ y, t.q (g y) = s.q y) (z : {z : D.E × s.S // D.p z.1 = s.q z.2}) :
    {z : D.E × t.S // D.p z.1 = t.q z.2} :=
  ⟨(z.1.1, g z.1.2), z.2.trans (hg _).symm⟩

/-- The map `q*E → q*E` is continuous, at a fixed parameter of the ray. -/
theorem Step.Structure.continuous_mapLink {D : Step n k P} {V V' : Type} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (s : D.Structure V M)
    (t : D.Structure V' N) {g : s.S → t.S} (hg : ∀ y, t.q (g y) = s.q y) (hc : Continuous g) :
    Continuous fun w : ↥(Ioc (0 : ℝ) 1) × {z : D.E × s.S // D.p z.1 = s.q z.2} =>
      (w.1, s.mapLink t hg w.2) :=
  continuous_fst.prodMk (Continuous.subtype_mk ((continuous_fst.comp
    (continuous_subtype_val.comp continuous_snd)).prodMk (hc.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_snd)))) _)

/-- The middle of a ray does not lie in the stratum. -/
theorem Step.Structure.cone_half_notMem {D : Step n k P} {V : Type} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] {M : Type} [TopologicalSpace M] (s : D.Structure V M)
    (z : {z : D.E × s.S // D.p z.1 = s.q z.2}) :
    s.cone (⟨1 / 2, by norm_num, by norm_num⟩, z) ∉ range s.ι :=
  s.cone_notMem _ z (by norm_num)

/-- The step of `isEmb_comp`. -/
theorem Step.isEmb_comp {D : Step n k P} {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {M N K : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace K] {s : D.Structure V M} {t : D.Structure V N} {u : D.Structure V K}
    {f : M → N} {g : N → K}
    (hP : ∀ {M N K : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace K]
      {s : P.Structure D.prev V M} {t : P.Structure D.prev V N} {u : P.Structure D.prev V K}
      {f : M → N} {g : N → K}, P.IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) s t f →
      P.IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) t u g →
      P.IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) s u (g ∘ f))
    (hf : D.IsEmb (ContinuousLinearEquiv.refl ℝ V) s t f)
    (hg : D.IsEmb (ContinuousLinearEquiv.refl ℝ V) t u g) :
    D.IsEmb (ContinuousLinearEquiv.refl ℝ V) s u (g ∘ f) := by
  obtain ⟨hf, F, hF, hFs, hfF, hFT, hfc, hfr⟩ := hf
  obtain ⟨hg, G, hG, hGs, hgG, hGT, hgc, hgr⟩ := hg
  refine ⟨hg.comp hf, G ∘ F, hG.comp hF, hGs.comp hFs, fun y => ?_, fun y v w => ?_,
    fun x hx => ⟨(hgc _ (hfc x hx).1).1, fun r z hz => ?_⟩, hP hfr hgr⟩
  · rw [comp_apply, hfF, hgG]
    rfl
  · rw [mfderiv_comp y ((hGs _).mdifferentiableAt (by simp))
      ((hFs _).mdifferentiableAt (by simp))]
    exact (hGT (F y) _ w).trans (hFT y v w)
  · have hq : ∀ y, t.q (F y) = s.q y := fun y => congrArg TotalSpace.proj (hFT y 0 0)
    have h := ((s.continuous_mapLink t hq hF.continuous).tendsto (_, z)).eventually
      ((hgc _ (t.cone_half_notMem (s.mapLink t hq z))).2 _ _ rfl)
    filter_upwards [(hfc x hx).2 r z hz, h] with w h₁ h₂ z' hz'
    exact (congrArg g (h₁ (s.mapLink t hq w.2) rfl)).trans (h₂ z' hz')

/-- Open embeddings of manifolds over a datum compose. -/
theorem isEmb_comp {n : ℕ} : ∀ {k : ℕ} (d : (stage n k).Datum) {V : Type} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] {M N K : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace K] {s : (stage n k).Structure d V M} {t : (stage n k).Structure d V N}
    {u : (stage n k).Structure d V K} {f : M → N} {g : N → K},
    (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) s t f →
    (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) t u g →
    (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) s u (g ∘ f)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun hf hg => IsOpenEmbedding.comp hg hf
  | _ + 1, d, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    Step.isEmb_comp (fun hf hg => isEmb_comp (Step.prev d) hf hg)

/-- The step of `isEmb_of_comp`. -/
theorem Step.isEmb_of_comp {D : Step n k P} {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {M N K : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace K] {s : D.Structure V M} {t : D.Structure V N} {u : D.Structure V K}
    {f : M → N} {g : N → K}
    (hP : ∀ {M N K : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace K]
      {s : P.Structure D.prev V M} {t : P.Structure D.prev V N} {u : P.Structure D.prev V K}
      {f : M → N} {g : N → K}, P.IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) t u g →
      P.IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) s u (g ∘ f) →
      P.IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) s t f)
    (hg : D.IsEmb (ContinuousLinearEquiv.refl ℝ V) t u g)
    (h : D.IsEmb (ContinuousLinearEquiv.refl ℝ V) s u (g ∘ f)) :
    D.IsEmb (ContinuousLinearEquiv.refl ℝ V) s t f := by
  obtain ⟨hg, G, hG, hGs, hgG, hGT, hgc, hgr⟩ := hg
  obtain ⟨h, H, hH, hHs, hgH, hHT, hc, hr⟩ := h
  have hf : ∀ y, ∃ z, t.ι z = f (s.ι y) := fun y => by
    by_contra hn
    exact (hgc _ hn).1 ⟨H y, (hgH y).symm⟩
  choose F hF using hf
  obtain rfl : H = G ∘ F := funext fun y => u.isClosedEmbedding.injective (by
    rw [← hgH, comp_apply, comp_apply, ← hF, hgG])
  have hFo : IsOpenEmbedding F := hG.of_comp F hH
  have hFs : ContMDiff (𝓡 (n - Module.finrank ℝ V - k)) (𝓡 (n - Module.finrank ℝ V - k)) ∞ F :=
    fun y => ((isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun z => hGs z)
      (t.bijective_mfderiv u (hGT (F y)))).contMDiffAt_comp_iff_left
        hFo.continuous.continuousAt).1 (hHs y)
  have hfc : ∀ x, x ∉ range s.ι → f x ∉ range t.ι := by
    rintro x hx ⟨z, hz⟩
    exact (hc x hx).1 ⟨G z, by rw [← hgG, hz, comp_apply]⟩
  refine ⟨hg.of_comp f h, F, hFo, hFs, fun y => (hF y).symm, fun y v w => ?_,
    fun x hx => ⟨hfc x hx, fun r z hz => ?_⟩, hP hgr hr⟩
  · refine (hGT (F y) _ w).symm.trans ?_
    rw [← hHT y v w, mfderiv_comp y ((hGs _).mdifferentiableAt (by simp))
      ((hFs _).mdifferentiableAt (by simp))]
    rfl
  · have hG' : ∀ y, u.q (G y) = t.q y := fun y => congrArg TotalSpace.proj (hGT y 0 0)
    have hq : ∀ y, t.q (F y) = s.q y := fun y =>
      (hG' (F y)).symm.trans (congrArg TotalSpace.proj (hHT y 0 0))
    have h := ((s.continuous_mapLink t hq hFo.continuous).tendsto (_, z)).eventually
      ((hgc _ (t.cone_half_notMem (s.mapLink t hq z))).2 _ _ rfl)
    filter_upwards [(hc x hx).2 r z hz, h] with w h₁ h₂ z' hz'
    obtain rfl : z' = s.mapLink t hq w.2 := Subtype.ext hz'
    exact hg.injective ((h₁ (t.mapLink u hG' (s.mapLink t hq w.2)) rfl).trans (h₂ _ rfl).symm)

/-- If `g` and `g ∘ f` are open embeddings of manifolds over a datum, then so is `f`. -/
theorem isEmb_of_comp {n : ℕ} : ∀ {k : ℕ} (d : (stage n k).Datum) {V : Type} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] {M N K : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace K] {s : (stage n k).Structure d V M} {t : (stage n k).Structure d V N}
    {u : (stage n k).Structure d V K} {f : M → N} {g : N → K},
    (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) t u g →
    (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) s u (g ∘ f) →
    (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) s t f
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f, _ => fun hg h => IsOpenEmbedding.of_comp f hg h
  | _ + 1, d, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    Step.isEmb_of_comp (fun hg h => isEmb_of_comp (Step.prev d) hg h)

/-- The identity is an open embedding of manifolds over a datum. -/
theorem isEmb_id {n : ℕ} : ∀ {k : ℕ} (d : (stage n k).Datum) {V : Type} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] {M : Type} [TopologicalSpace M]
    (s : (stage n k).Structure d V M),
    (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) s s id
  | 0, _, _, _, _, _, _, _, _ => IsOpenEmbedding.id
  | k + 1, d, V, _, _, _, M, _, s => by
    have h : ∀ {D : Step n k (stage n k)} (s : D.Structure V M),
        D.IsEmb (ContinuousLinearEquiv.refl ℝ V) s s id := fun {D} s =>
      ⟨IsOpenEmbedding.id, id, IsOpenEmbedding.id, contMDiff_id, fun _ => rfl,
        fun y v w => by rw [mfderiv_id]; rfl, fun _ hx => ⟨hx, fun _ _ _ => .of_forall fun _ _ h =>
          congrArg s.cone (Prod.ext rfl (Subtype.ext h.symm))⟩, isEmb_id D.prev s.regular⟩
    exact h s

/-- Open embeddings of manifolds over a datum are open embeddings of spaces. -/
theorem isOpenEmbedding_of_isEmb {n : ℕ} : ∀ {k : ℕ} (d : (stage n k).Datum) {V : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] {s : (stage n k).Structure d V M} {t : (stage n k).Structure d V N}
    {f : M → N}, (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) s t f → IsOpenEmbedding f
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => id
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, _ => And.left

/-- The image of a quotient map onto its range under a homeomorphism. -/
theorem isQuotientMap_rangeFactorization_comp {A M N : Type*} [TopologicalSpace A]
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) {f : A → M}
    (h : IsQuotientMap (rangeFactorization f)) : IsQuotientMap (rangeFactorization (e ∘ f)) := by
  have h1 : ∀ x, x ∈ range f ↔ e x ∈ range (e ∘ f) := fun x =>
    ⟨fun ⟨a, ha⟩ => ⟨a, congrArg e ha⟩, fun ⟨a, ha⟩ => ⟨a, e.injective ha⟩⟩
  exact (e.subtype h1).isQuotientMap.comp h

/-- A manifold over a datum is a Hausdorff space. -/
theorem t2Space_of_structure {n : ℕ} : ∀ {k : ℕ} (d : (stage n k).Datum) {V : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {M : Type} [TopologicalSpace M],
    (stage n k).Structure d V M → T2Space M
  | 0, _, _, _, _, _, _, _, s => have := s.down.down; inferInstance
  | _ + 1, _, _, _, _, _, _, _, s => Step.Structure.hausdorff s

/-- A structure of manifold over a datum is carried along a homeomorphism. -/
theorem exists_isEmb_homeomorph {n : ℕ} : ∀ {k : ℕ} (d : (stage n k).Datum) {V : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] (e : M ≃ₜ N) (s : (stage n k).Structure d V M),
    ∃ t : (stage n k).Structure d V N,
      (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) s t e
  | 0, _, _, _, _, _, _, _, _, _, e, s =>
    ⟨⟨⟨e.symm.toEquiv.isEmpty_congr.2 s.down.down⟩⟩, e.isOpenEmbedding⟩
  | k + 1, d, V, _, _, _, M, N, _, _, e, s => by
    have h : ∀ {D : Step n k (stage n k)} (s : D.Structure V M), ∃ t : D.Structure V N,
        D.IsEmb (ContinuousLinearEquiv.refl ℝ V) s t e := fun {D} s => by
      have hc : ∀ x, x ∈ (range s.ι)ᶜ ↔ e x ∈ (range (e ∘ s.ι))ᶜ := fun x =>
        not_congr ⟨fun ⟨a, ha⟩ => ⟨a, congrArg e ha⟩, fun ⟨a, ha⟩ => ⟨a, e.injective ha⟩⟩
      obtain ⟨r, hr⟩ := exists_isEmb_homeomorph D.prev (e.subtype hc) s.regular
      obtain ⟨τ, hτ, hτr⟩ := s.isEmb_cone
      have hE : Sum.elim (e ∘ s.cone) (e ∘ s.ι) = e ∘ Sum.elim s.cone s.ι := by
        rw [Sum.comp_elim]
      refine ⟨{
        hausdorff := have := s.hausdorff; e.t2Space
        S := s.S
        ι := e ∘ s.ι
        isClosedEmbedding := e.isClosedEmbedding.comp s.isClosedEmbedding
        q := s.q
        continuous_q := s.continuous_q
        tangentEquiv := s.tangentEquiv
        continuous_tangentEquiv := s.continuous_tangentEquiv
        link := s.link
        link_fiber := s.link_fiber
        regular := r
        cone := e ∘ s.cone
        cone_one := fun z => congrArg e (s.cone_one z)
        cone_notMem := fun t z ht => (hc _).1 (s.cone_notMem t z ht)
        isOpenEmbedding_cone := e.isOpenEmbedding.comp s.isOpenEmbedding_cone
        isOpen_range := by
          rw [hE, range_comp]
          exact e.isOpenMap _ s.isOpen_range
        isQuotientMap := by
          rw [hE]
          exact isQuotientMap_rangeFactorization_comp e s.isQuotientMap
        range_subset_cone := fun hk => by
          rw [range_comp, range_comp]
          exact image_mono (s.range_subset_cone hk)
        isEmb_cone := ⟨τ, hτ, isEmb_comp D.prev hτr hr⟩ }, e.isOpenEmbedding, id,
        IsOpenEmbedding.id, contMDiff_id, fun _ => rfl, fun y v w => by rw [mfderiv_id]; rfl,
        fun x hx => ⟨(hc x).1 hx, fun _ _ _ => .of_forall fun _ _ h =>
          congrArg (e ∘ s.cone) (Prod.ext rfl (Subtype.ext h.symm))⟩, hr⟩
    exact h s

/-- The inverse of an isomorphism of manifolds over a datum is one. -/
theorem isEmb_symm {n k : ℕ} (d : (stage n k).Datum) {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {e : M ≃ₜ N}
    {s : (stage n k).Structure d V M} {t : (stage n k).Structure d V N}
    (h : (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) s t e) :
    (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) t s e.symm := by
  refine isEmb_of_comp d h ?_
  rw [e.self_comp_symm]
  exact isEmb_id d t

section Product

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- The differential of the coordinates of a product with an open set of `W` is bijective. -/
theorem Step.Structure.bijective_mfderiv_prod {D : Step n k P} {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] (s : D.Structure (V × W) M) (t : D.Structure V N) {a : t.S → s.S}
    {b : t.S → W} {y : t.S}
    (ha : MDifferentiableAt (𝓡 (n - Module.finrank ℝ V - k))
      (𝓡 (n - Module.finrank ℝ (V × W) - k)) a y)
    (hb : MDifferentiableAt (𝓡 (n - Module.finrank ℝ V - k)) 𝓘(ℝ, W) b y)
    (h : ∀ (v : TangentSpace (𝓡 (n - Module.finrank ℝ V - k)) y) (w : V),
      (⟨s.q (a y), s.tangentEquiv (a y)
        (mfderiv (𝓡 (n - Module.finrank ℝ V - k)) (𝓡 (n - Module.finrank ℝ (V × W) - k)) a y v,
         (w, mfderiv (𝓡 (n - Module.finrank ℝ V - k)) 𝓘(ℝ, W) b y v))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n - k))) D.ζ) = ⟨t.q y, t.tangentEquiv y (v, w)⟩) :
    Bijective (mfderiv (𝓡 (n - Module.finrank ℝ V - k))
      ((𝓡 (n - Module.finrank ℝ (V × W) - k)).prod 𝓘(ℝ, W)) (fun y => (a y, b y)) y) := by
  have h1 := bijective_of_totalSpace_mk_eq (t.tangentEquiv y).bijective
    (s.tangentEquiv (a y)).bijective fun x => h x.1 x.2
  rw [mfderiv_prodMk ha hb]
  have h2 : Bijective (Prod.map ((mfderiv (𝓡 (n - Module.finrank ℝ V - k))
      (𝓡 (n - Module.finrank ℝ (V × W) - k)) a y).prod
        (mfderiv (𝓡 (n - Module.finrank ℝ V - k)) 𝓘(ℝ, W) b y)) (id : V → V)) :=
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm V W)).trans
      (Equiv.prodAssoc _ W V).symm).bijective.comp h1
  exact (Prod.map_bijective.1 h2).1

variable {U : Set W}

/-- A point off the stratum of a product lies over one off the stratum of the factor. -/
theorem Step.notMem_range_of_prod {D : Step n k P} {N : Type} [TopologicalSpace N]
    {s : D.Structure (V × W) N} {t : D.Structure V (N × U)} {h : t.S ≃ₜ s.S × U}
    (hι : ∀ y, t.ι y = (s.ι (h y).1, (h y).2)) {x : N × U} (hx : x ∉ range t.ι) :
    x.1 ∉ range s.ι := by
  rintro ⟨a, ha⟩
  exact hx ⟨h.symm (a, x.2), by rw [hι, h.apply_symm_apply, ha]⟩

variable [CompleteSpace W] [Nonempty U]

/-- The step of `isEmb_of_isProd`. -/
theorem Step.isEmb_of_isProd {D : Step n k (stage n k)} {N N' : Type} [TopologicalSpace N]
    [TopologicalSpace N'] {s : D.Structure (V × W) N} {s' : D.Structure (V × W) N'}
    {t : D.Structure V (N × U)} {t' : D.Structure V (N' × U)} {j : N → N'}
    (hP : ∀ {N N' : Type} [TopologicalSpace N] [TopologicalSpace N']
      {s : (stage n k).Structure D.prev (V × W) N} {s' : (stage n k).Structure D.prev (V × W) N'}
      {t : (stage n k).Structure D.prev V (N × U)} {t' : (stage n k).Structure D.prev V (N' × U)}
      {j : N → N'}, (stage n k).IsProd D.prev U s t → (stage n k).IsProd D.prev U s' t' →
      (stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) t t' (Prod.map j id) →
      (stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ (V × W)) s s' j)
    (h : D.IsProd U s t) (h' : D.IsProd U s' t')
    (hj : D.IsEmb (ContinuousLinearEquiv.refl ℝ V) t t' (Prod.map j id)) :
    D.IsEmb (ContinuousLinearEquiv.refl ℝ (V × W)) s s' j := by
  obtain ⟨h, h₁, h₂, hι, hT, u, hu, hm, hur⟩ := h
  obtain ⟨h', h₁', h₂', hι', hT', u', hu', hm', hur'⟩ := h'
  obtain ⟨ho, G, hG, hGs, hGι, hGT, hGc, hGr⟩ := hj
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have key : ∀ y, s'.ι (h' (G y)).1 = j (s.ι (h y).1) ∧ (h' (G y)).2 = (h y).2 := fun y => by
    have e := hGι y
    rw [hι, hι'] at e
    exact ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
  let g : s.S → s'.S := fun a => (h' (G (h.symm (a, u₀)))).1
  have hg : ∀ y, g (h y).1 = (h' (G y)).1 := fun y => s'.isClosedEmbedding.injective (by
    have e := (key (h.symm ((h y).1, u₀))).1
    rw [h.apply_symm_apply] at e
    exact e.trans (key y).1.symm)
  have hgo : IsOpenEmbedding g := by
    refine isOpenEmbedding_of_prodMap_id (Z := U) ?_
    convert h'.isOpenEmbedding.comp (hG.comp h.symm.isOpenEmbedding) using 1
    refine funext fun x => ?_
    obtain ⟨y, rfl⟩ := h.surjective x
    refine Prod.ext ?_ ?_
    · simpa using hg y
    · simpa using (key y).2.symm
  have hloc : ∀ y, Bijective (mfderiv (𝓡 (n - Module.finrank ℝ V - k))
      ((𝓡 (n - Module.finrank ℝ (V × W) - k)).prod 𝓘(ℝ, W))
        (fun y => ((h y).1, ((h y).2 : W))) y) := fun y =>
    s.bijective_mfderiv_prod t ((h₁ y).mdifferentiableAt (by simp))
      ((h₂ y).mdifferentiableAt (by simp)) (hT y)
  have hr : ContMDiff (𝓡 (n - Module.finrank ℝ (V × W) - k)) (𝓡 (n - Module.finrank ℝ V - k)) ∞
      fun a => h.symm (a, u₀) := fun a => by
    refine ((isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun z => (h₁ z).prodMk (h₂ z))
      (hloc (h.symm (a, u₀)))).contMDiffAt_comp_iff_left (f := fun a => h.symm (a, u₀)) (x := a)
        (h.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt).1 ?_
    refine (contMDiffAt_id.prodMk (contMDiffAt_const (c := (u₀ : W)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun b => ?_)
    simp
  have hgs : ContMDiff (𝓡 (n - Module.finrank ℝ (V × W) - k))
      (𝓡 (n - Module.finrank ℝ (V × W) - k)) ∞ g := h₁'.comp (hGs.comp hr)
  have hc : ∀ x, x ∉ range s.ι → j x ∉ range s'.ι := by
    rintro x hx ⟨b, hb⟩
    refine (hGc (x, u₀) (hm (⟨x, hx⟩, u₀)).1).1 ⟨h'.symm (b, u₀), ?_⟩
    rw [hι', h'.apply_symm_apply, hb]
    rfl
  have hreg := SingularityDatum.isEmb_comp D.prev hur hGr
  refine ⟨isOpenEmbedding_of_prodMap_id ho, g, hgo, hgs, fun a => ?_, fun a v w => ?_,
    fun x hx => ⟨hc x hx, fun r z _ => ?_⟩,
    hP hu hu' (SingularityDatum.isEmb_of_comp D.prev hur' hreg)⟩
  · have e := (key (h.symm (a, u₀))).1
    rw [h.apply_symm_apply] at e
    exact e.symm
  · obtain ⟨y, rfl⟩ : ∃ y, (h y).1 = a := ⟨h.symm (a, u₀), by simp⟩
    obtain ⟨w₁, w₂⟩ := w
    have hbij := hloc y
    rw [mfderiv_prodMk ((h₁ y).mdifferentiableAt (by simp))
      ((h₂ y).mdifferentiableAt (by simp))] at hbij
    obtain ⟨v', hv'⟩ := hbij.2 (v, w₂)
    obtain rfl : mfderiv (𝓡 (n - Module.finrank ℝ V - k)) (𝓡 (n - Module.finrank ℝ (V × W) - k))
      (fun y => (h y).1) y v' = v := congrArg Prod.fst hv'
    obtain rfl : mfderiv (𝓡 (n - Module.finrank ℝ V - k)) 𝓘(ℝ, W)
      (fun y => ((h y).2 : W)) y v' = w₂ := congrArg Prod.snd hv'
    have hΨ : ∀ {b b' : s'.S} (_ : b = b')
        {x x' : EuclideanSpace ℝ (Fin (n - Module.finrank ℝ (V × W) - k))} (_ : x = x') {z z' : W}
        (_ : z = z'), (⟨s'.q b, s'.tangentEquiv b (x, (w₁, z))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n - k))) D.ζ) =
            ⟨s'.q b', s'.tangentEquiv b' (x', (w₁, z'))⟩ := by
      rintro b _ rfl x _ rfl z _ rfl
      rfl
    refine (hΨ (hg y) ?_ ?_).trans
      ((hT' (G y) _ w₁).trans ((hGT y v' w₁).trans (hT y v' w₁).symm))
    · have hF : ∀ {F F' : t.S → s'.S}, F = F' → (show EuclideanSpace ℝ (Fin (n -
          Module.finrank ℝ (V × W) - k)) from mfderiv (𝓡 (n - Module.finrank ℝ V - k))
            (𝓡 (n - Module.finrank ℝ (V × W) - k)) F y v') =
          mfderiv (𝓡 (n - Module.finrank ℝ V - k))
            (𝓡 (n - Module.finrank ℝ (V × W) - k)) F' y v' := by
        rintro F _ rfl
        rfl
      exact (DFunLike.congr_fun (mfderiv_comp y ((hgs (h y).1).mdifferentiableAt (by simp))
        ((h₁ y).mdifferentiableAt (by simp))) v').symm.trans ((hF (funext hg)).trans
          (DFunLike.congr_fun (mfderiv_comp y ((h₁' (G y)).mdifferentiableAt (by simp))
            ((hGs y).mdifferentiableAt (by simp))) v'))
    · have hF : ∀ {F F' : t.S → W}, F = F' → (show W from
          mfderiv (𝓡 (n - Module.finrank ℝ V - k)) 𝓘(ℝ, W) F y v') =
          mfderiv (𝓡 (n - Module.finrank ℝ V - k)) 𝓘(ℝ, W) F' y v' := by
        rintro F _ rfl
        rfl
      exact (hF (funext fun y => congrArg Subtype.val (key y).2.symm)).trans
        (DFunLike.congr_fun (mfderiv_comp y ((h₂' (G y)).mdifferentiableAt (by simp))
          ((hGs y).mdifferentiableAt (by simp))) v')
  · have hG' : ∀ y, t'.q (G y) = t.q y := fun y => congrArg TotalSpace.proj (hGT y 0 0)
    have hr' : ∀ a, t.q (h.symm (a, u₀)) = s.q a := fun a =>
      (congrArg TotalSpace.proj (hT (h.symm (a, u₀)) 0 0)).symm.trans (by simp)
    have hc₁ := s.continuous_mapLink t hr'
      (h.symm.continuous.comp (continuous_id.prodMk continuous_const))
    have hc₂ := (t.continuous_mapLink t' hG' hG.continuous).comp hc₁
    have e₁ := (hm (⟨_, notMem_range_of_prod hι (t.cone_half_notMem (s.mapLink t hr' z))⟩, _)).2
      _ _ rfl
    have e₂ := (hGc _ (t.cone_half_notMem (s.mapLink t hr' z))).2 _ _ rfl
    have e₃ := (hm' (⟨_, notMem_range_of_prod hι'
      (t'.cone_half_notMem (t.mapLink t' hG' (s.mapLink t hr' z)))⟩, _)).2 _ _ rfl
    filter_upwards [(hc₁.tendsto (_, z)).eventually e₁, (hc₁.tendsto (_, z)).eventually e₂,
      (hc₂.tendsto (_, z)).eventually e₃] with w k₁ k₂ k₃ z' hz'
    have k := (k₂ _ rfl).trans (k₃ z' hz')
    rw [k₁ w.2 (Prod.ext rfl (by simp [Structure.mapLink]))] at k
    exact congrArg Prod.fst k

/-- If two manifolds over a datum have products with a nonempty open set `U`, and `j × id` is an
open embedding of these products, then `j` is an open embedding. -/
theorem isEmb_of_isProd {n : ℕ} : ∀ {k : ℕ} (d : (stage n k).Datum) {N N' : Type}
    [TopologicalSpace N] [TopologicalSpace N'] {s : (stage n k).Structure d (V × W) N}
    {s' : (stage n k).Structure d (V × W) N'} {t : (stage n k).Structure d V (N × U)}
    {t' : (stage n k).Structure d V (N' × U)} {j : N → N'}, (stage n k).IsProd d U s t →
    (stage n k).IsProd d U s' t' →
    (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) t t' (Prod.map j id) →
    (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ (V × W)) s s' j
  | 0, _, _, _, _, _, _, _, _, _, _ => fun _ _ h => isOpenEmbedding_of_prodMap_id h
  | _ + 1, d, _, _, _, _, _, _, _, _, _ =>
    Step.isEmb_of_isProd fun hs hs' h => isEmb_of_isProd (Step.prev d) hs hs' h

end Product

section Empty

variable {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The stratum of a manifold on an empty space is empty. -/
theorem Step.Structure.isEmpty_S {D : Step n k P} {M : Type} [TopologicalSpace M] [IsEmpty M]
    (s : D.Structure V M) : IsEmpty s.S :=
  ⟨fun y => isEmptyElim (s.ι y)⟩

/-- Every map from an empty manifold over a datum is an open embedding. -/
theorem isEmb_of_isEmpty {n : ℕ} : ∀ {k : ℕ} (d : (stage n k).Datum) {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N] [IsEmpty M] (s : (stage n k).Structure d V M)
    (t : (stage n k).Structure d V N) (f : M → N),
    (stage n k).IsEmb d (ContinuousLinearEquiv.refl ℝ V) s t f
  | 0, _, _, _, _, _, _, _, _, _ => IsOpenEmbedding.of_isEmpty _
  | k + 1, d, M, N, _, _, _, s, t, f => by
    have h : ∀ {D : Step n k (stage n k)} (s : D.Structure V M) (t : D.Structure V N),
        D.IsEmb (ContinuousLinearEquiv.refl ℝ V) s t f := fun {D} s t => by
      have := s.isEmpty_S
      exact ⟨IsOpenEmbedding.of_isEmpty _, isEmptyElim, IsOpenEmbedding.of_isEmpty _,
        fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y,
        fun x => isEmptyElim x, isEmb_of_isEmpty D.prev _ _ _⟩
    exact h s t

/-- Over every datum the empty space is a manifold, and the structures on empty spaces are
products with every open set. -/
theorem nonempty_structure_and_isProd_of_isEmpty {n : ℕ} : ∀ {k : ℕ} (d : (stage n k).Datum),
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (M : Type)
      [TopologicalSpace M] [IsEmpty M], Nonempty ((stage n k).Structure d V M)) ∧
    ∀ {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [NormedAddCommGroup W]
      [InnerProductSpace ℝ W] (U : Set W) {N : Type} [TopologicalSpace N] [IsEmpty N]
      (s : (stage n k).Structure d (V × W) N) (t : (stage n k).Structure d V (N × U)),
      (stage n k).IsProd d U s t
  | 0, _ => ⟨fun _ _ _ _ _ _ h => ⟨⟨⟨h⟩⟩⟩, fun _ _ _ _ _ _ => trivial⟩
  | k + 1, d => by
    have h : ∀ D : Step n k (stage n k), (∀ (V : Type) [AddCommGroup V] [Module ℝ V]
        [TopologicalSpace V] (M : Type) [TopologicalSpace M] [IsEmpty M],
          Nonempty (D.Structure V M)) ∧
        ∀ {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [NormedAddCommGroup W]
          [InnerProductSpace ℝ W] (U : Set W) {N : Type} [TopologicalSpace N] [IsEmpty N]
          (s : D.Structure (V × W) N) (t : D.Structure V (N × U)), D.IsProd U s t := fun D => by
      obtain ⟨h1, h2⟩ := nonempty_structure_and_isProd_of_isEmpty D.prev
      refine ⟨fun V _ _ _ M _ _ => ?_, fun {V W} _ _ _ _ _ U N _ _ s t => ?_⟩
      · let := ChartedSpace.empty (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - k))) M
        obtain ⟨l⟩ := h1 (V × ℝ) {z : D.E × M // D.p z.1 = isEmptyElim z.2}
        obtain ⟨r⟩ := h1 V ↥(range (id : M → M))ᶜ
        obtain ⟨τ⟩ := h1 V ({z : D.E × M // D.p z.1 = isEmptyElim z.2} × ↥(Ioo (0 : ℝ) 1))
        exact ⟨{
          S := M
          ι := id
          isClosedEmbedding := IsClosedEmbedding.id
          q := isEmptyElim
          continuous_q := continuous_of_const fun a => isEmptyElim a
          tangentEquiv := fun y => isEmptyElim y
          continuous_tangentEquiv := continuous_of_const fun a => isEmptyElim a.1.proj
          link := l
          link_fiber := fun y => isEmptyElim y
          regular := r
          cone := fun w => isEmptyElim w.2.1.2
          cone_one := fun z => isEmptyElim z.1.2
          cone_notMem := fun _ z => isEmptyElim z.1.2
          isOpenEmbedding_cone := IsOpenEmbedding.of_isEmpty _
          isOpen_range := by rw [eq_empty_of_isEmpty (range _)]; exact isOpen_empty
          isQuotientMap := ((IsOpenEmbedding.of_isEmpty _).isOpenMap).isQuotientMap
            (continuous_of_const fun a => isEmptyElim a) rangeFactorization_surjective
          range_subset_cone := fun _ x => isEmptyElim x
          isEmb_cone := ⟨τ, h2 _ _ _, isEmb_of_isEmpty D.prev _ _ _⟩ }⟩
      · have := s.isEmpty_S
        have := t.isEmpty_S
        obtain ⟨u⟩ := h1 V (↥(range s.ι)ᶜ × U)
        exact ⟨⟨Equiv.equivOfIsEmpty _ _, continuous_of_const fun a => isEmptyElim a,
          continuous_of_const fun a => isEmptyElim a⟩, fun y => isEmptyElim y,
          fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y, u, h2 _ _ _,
          fun x => isEmptyElim x.1.1, isEmb_of_isEmpty D.prev _ _ _⟩
    exact h d

/-- The complement of the empty stratum is everything. -/
def complRangeHomeomorph {S M : Type*} [TopologicalSpace M] [IsEmpty S] (ι : S → M) :
    ↥(range ι)ᶜ ≃ₜ M :=
  (Homeomorph.setCongr (by rw [range_eq_empty, compl_empty])).trans (Homeomorph.Set.univ M)

theorem coe_complRangeHomeomorph {S M : Type*} [TopologicalSpace M] [IsEmpty S] (ι : S → M) :
    ⇑(complRangeHomeomorph ι) = Subtype.val :=
  rfl

/-- Every manifold over the previous datum is a manifold over the datum, with empty stratum. -/
theorem exists_isEmpty_S_isEmb (D : SingularityDatum n k) {M : Type} [TopologicalSpace M]
    (r : (stage n k).Structure D.prev V M) : ∃ t : D.Structure V M, IsEmpty t.S ∧
      (stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) t.regular r Subtype.val := by
  let := ChartedSpace.empty (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - k))) Empty
  obtain ⟨h1, h2⟩ := nonempty_structure_and_isProd_of_isEmpty D.prev
  obtain ⟨l⟩ := h1 (V × ℝ) {z : D.E × Empty // D.p z.1 = isEmptyElim z.2}
  obtain ⟨τ⟩ := h1 V ({z : D.E × Empty // D.p z.1 = isEmptyElim z.2} × ↥(Ioo (0 : ℝ) 1))
  obtain ⟨r', hr⟩ := exists_isEmb_homeomorph D.prev
    (complRangeHomeomorph (isEmptyElim : Empty → M)).symm r
  exact ⟨{
    hausdorff := t2Space_of_structure D.prev r
    S := Empty
    ι := isEmptyElim
    isClosedEmbedding := ⟨(IsOpenEmbedding.of_isEmpty _).isEmbedding, by
      rw [range_eq_empty]
      exact isClosed_empty⟩
    q := isEmptyElim
    continuous_q := continuous_of_const fun a => isEmptyElim a
    tangentEquiv := fun y => isEmptyElim y
    continuous_tangentEquiv := continuous_of_const fun a => isEmptyElim a.1.proj
    link := l
    link_fiber := fun y => isEmptyElim y
    regular := r'
    cone := fun w => isEmptyElim w.2.1.2
    cone_one := fun z => isEmptyElim z.1.2
    cone_notMem := fun _ z => isEmptyElim z.1.2
    isOpenEmbedding_cone := IsOpenEmbedding.of_isEmpty _
    isOpen_range := by
      rw [range_eq_empty]
      exact isOpen_empty
    isQuotientMap := ((IsOpenEmbedding.of_isEmpty _).isOpenMap).isQuotientMap
      (continuous_of_const fun a => isEmptyElim a) rangeFactorization_surjective
    range_subset_cone := fun _ => by
      rw [range_eq_empty]
      exact empty_subset _
    isEmb_cone := ⟨τ, h2 _ _ _, isEmb_of_isEmpty D.prev _ _ _⟩ }, inferInstance,
    isEmb_symm D.prev hr⟩

/-- A manifold over a datum with empty stratum is a manifold over the previous datum. -/
theorem exists_isEmb_of_isEmpty_S {D : SingularityDatum n k} {M : Type} [TopologicalSpace M]
    (s : D.Structure V M) [IsEmpty s.S] : ∃ r : (stage n k).Structure D.prev V M,
      (stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) s.regular r Subtype.val :=
  exists_isEmb_homeomorph D.prev (complRangeHomeomorph s.ι) s.regular

/-- The open embeddings of manifolds over a datum with empty strata are those of the manifolds over
the previous datum. -/
theorem isEmb_iff_of_isEmpty_S {D : SingularityDatum n k} {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] {s : D.Structure V M} {t : D.Structure V N} [IsEmpty s.S] [IsEmpty t.S]
    {r : (stage n k).Structure D.prev V M} {r' : (stage n k).Structure D.prev V N}
    (hr : (stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) s.regular r Subtype.val)
    (hr' : (stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) t.regular r' Subtype.val)
    {f : M → N} : D.IsEmb (ContinuousLinearEquiv.refl ℝ V) s t f ↔
      (stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) r r' f := by
  have hs := isEmb_symm (e := complRangeHomeomorph s.ι) D.prev hr
  refine ⟨fun ⟨_, _, _, _, _, _, _, h⟩ => ?_, fun h => ?_⟩
  · have h' := isEmb_comp D.prev hs (isEmb_comp D.prev h hr')
    exact h'
  have h' := isEmb_comp D.prev hr h
  exact ⟨isOpenEmbedding_of_isEmb D.prev h, isEmptyElim, IsOpenEmbedding.of_isEmpty _,
    fun y => isEmptyElim y, fun y => isEmptyElim y, fun y => isEmptyElim y,
    fun x _ => ⟨by rw [range_eq_empty]; exact notMem_empty _, fun _ z => isEmptyElim z.1.2⟩,
    isEmb_of_comp D.prev hr' h'⟩

end Empty

end Manifold.SingularityDatum

namespace FaceSanity

/-- Along the collar the structure is that of the boundary: off the strata the values agree. -/
theorem interior_regular_slope : ∀ {n k : ℕ} (D : SingularityDatum.Step n k slopeStage) (V : Type)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (W : D.XManifoldWithBoundary V)
    (b : W.boundary.carrier) (hb : b ∉ range W.boundary.str.ι) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1),
    ∃ h h', W.interior.regular.down ⟨⟨W.collar (b, ⟨t, Ioo_subset_Ico_self ht⟩), h⟩, h'⟩ =
      W.boundary.str.regular.down ⟨b, hb⟩ := by
  intro n k D V _ _ _ W b hb t ht
  obtain ⟨τ, ⟨e, -, -, -, -, u, hu, hm, -, hur⟩, hc, -, g, -, -, -, -, hgc, -, hgr⟩ :=
    W.isEmb_collar
  exact ⟨hc (b, ⟨t, ht⟩), (hgc (b, ⟨t, ht⟩) (hm (⟨b, hb⟩, ⟨t, ht⟩)).1).1,
    (hgr ⟨(b, ⟨t, ht⟩), (hm (⟨b, hb⟩, ⟨t, ht⟩)).1⟩).trans
      ((hur (⟨b, hb⟩, ⟨t, ht⟩)).trans (hu (⟨b, hb⟩, ⟨t, ht⟩)))⟩

/-- The bundle `p : E → X` is proper: over a compact part of `X` it is compact. -/
theorem isCompact_preimage_p : ∀ {n k : ℕ} {P : SingularityDatum.Stage}
    (D : SingularityDatum.Step n k P) (K : Set D.X), IsCompact K → IsCompact (D.p ⁻¹' K) := by
  intro n k P D K hK
  choose F _ e σ he _ using D.exists_trivialization
  have hc : Continuous D.p := continuous_iff_continuousAt.2 fun z =>
    (e (D.p z)).continuousAt_proj ((e (D.p z)).mem_source.2 (he _))
  have hcl : IsClosedMap D.p := by
    refine (TopologicalSpace.IsOpenCover.of_sets (fun x => (e x).open_baseSet)
      (eq_univ_of_forall fun x => mem_iUnion.2
        ⟨x, he x⟩)).isClosedMap_iff_restrictPreimage.2 fun x => ?_
    have := D.compactSpace_fiber x
    have : CompactSpace (F x) := ((e x).preimageSingletonHomeomorph (he x)).compactSpace
    convert isClosedMap_fst_of_compactSpace.comp
      ((e x).preimageHomeomorph Subset.rfl).isClosedMap using 1
    exact funext fun z => by rw [Function.comp, Trivialization.preimageHomeomorph_apply]; rfl
  exact (isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨hc, hcl, fun x =>
    isCompact_iff_compactSpace.2 (D.compactSpace_fiber x)⟩).isCompact_preimage hK

/-- The empty space is a manifold over every datum. -/
theorem exists_isEmpty_xManifold : ∀ {n k : ℕ} (D : SingularityDatum n k) (V : Type)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V], ∃ M : D.XManifold V, IsEmpty M.carrier := by
  intro n k D V _ _ _
  obtain ⟨s⟩ := (SingularityDatum.nonempty_structure_and_isProd_of_isEmpty (k := k + 1) D).1 V Empty
  exact ⟨⟨Empty, s⟩, inferInstanceAs (IsEmpty Empty)⟩

/-- The structure on the pull-back `q*E` is no choice: the cone determines it.  If the cone is an
open embedding for the product of `(0, 1)` with another structure `l` on `q*E`, then the identity
is an isomorphism of `l` with the given one. -/
theorem isEmb_link {n k : ℕ} (D : SingularityDatum n k) {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {M : Type} [TopologicalSpace M] (σ : D.Structure V M)
    {l : (SingularityDatum.stage n k).Structure D.prev (V × ℝ)
      {z : D.E × σ.S // D.p z.1 = σ.q z.2}}
    {τ : (SingularityDatum.stage n k).Structure D.prev V
      ({z : D.E × σ.S // D.p z.1 = σ.q z.2} × ↥(Ioo (0 : ℝ) 1))}
    (hl : (SingularityDatum.stage n k).IsProd D.prev (Ioo (0 : ℝ) 1) l τ)
    (hτ : (SingularityDatum.stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) τ σ.regular
      fun w => ⟨σ.cone (⟨w.2.1, Ioo_subset_Ioc_self w.2.2⟩, w.1), σ.cone_notMem _ _ w.2.2.2⟩) :
    (SingularityDatum.stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ (V × ℝ)) l σ.link id ∧
      (SingularityDatum.stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ (V × ℝ)) σ.link l
        id := by
  have : Nonempty ↥(Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  obtain ⟨τ₀, h₀, h₀'⟩ := σ.isEmb_cone
  exact ⟨SingularityDatum.isEmb_of_isProd D.prev hl h₀
      (SingularityDatum.isEmb_of_comp D.prev h₀' hτ),
    SingularityDatum.isEmb_of_isProd D.prev h₀ hl (SingularityDatum.isEmb_of_comp D.prev hτ h₀')⟩

/-- For `dim V > n - k` a manifold over a datum of length `k` is just one over the previous datum:
the structures correspond, and so do their open embeddings. -/
theorem structure_of_lt_finrank {n k : ℕ} (D : SingularityDatum n k) {V : Type} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [FiniteDimensional ℝ V] (hV : n - k < Module.finrank ℝ V)
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N] :
    (∀ r : (SingularityDatum.stage n k).Structure D.prev V M, ∃ s : D.Structure V M,
      (SingularityDatum.stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) s.regular r
        Subtype.val) ∧
    (∀ s : D.Structure V M, ∃ r : (SingularityDatum.stage n k).Structure D.prev V M,
      (SingularityDatum.stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) s.regular r
        Subtype.val) ∧
    ∀ (s : D.Structure V M) (t : D.Structure V N)
      (r : (SingularityDatum.stage n k).Structure D.prev V M)
      (u : (SingularityDatum.stage n k).Structure D.prev V N),
      (SingularityDatum.stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) s.regular r
        Subtype.val →
      (SingularityDatum.stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) t.regular u
        Subtype.val → ∀ f : M → N, D.IsEmb (ContinuousLinearEquiv.refl ℝ V) s t f ↔
      (SingularityDatum.stage n k).IsEmb D.prev (ContinuousLinearEquiv.refl ℝ V) r u f := by
  refine ⟨fun r => ?_, fun s => ?_, fun s t r u hr hu f => ?_⟩
  · obtain ⟨s, -, hs⟩ := SingularityDatum.exists_isEmpty_S_isEmb D r
    exact ⟨s, hs⟩
  · have := isEmpty_S_of_lt_finrank D s hV
    exact SingularityDatum.exists_isEmb_of_isEmpty_S s
  · have := isEmpty_S_of_lt_finrank D s hV
    have := isEmpty_S_of_lt_finrank D t hV
    exact SingularityDatum.isEmb_iff_of_isEmpty_S hr hu

/-- A manifold of codimension `n` over a datum is discrete. -/
theorem discreteTopology_of_finrank_eq {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = n) {M : Type}
    [TopologicalSpace M] : ∀ {k : ℕ}, k ≤ n → ∀ {D : SingularityDatum n k}, D.Structure V M →
      DiscreteTopology M
  | 0, _, D, s => by
    have : DiscreteTopology (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - 0))) := by
      have : IsEmpty (Fin (n - Module.finrank ℝ V - 0)) := ⟨fun i => by have := i.2; omega⟩
      infer_instance
    have := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin (n - Module.finrank ℝ V - 0))) s.S
    exact (s.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective
      (range_eq_univ.1 (range_ι_eq_univ_of_length_zero D s))).discreteTopology
  | k + 1, hk, D, s => by
    have := isEmpty_S_of_lt_finrank D s (by omega)
    obtain ⟨r, -⟩ := SingularityDatum.exists_isEmb_of_isEmpty_S s
    exact discreteTopology_of_finrank_eq hV (Nat.le_of_succ_le hk) (D := D.prev) r

/-- A manifold of dimension `0` over an `n`-dimensional singularity datum is discrete. -/
theorem discreteTopology_of_dim_zero {n : ℕ} (D : SingularityDatum n n) (M : D.XManifoldOfDim 0) :
    DiscreteTopology M.carrier :=
  discreteTopology_of_finrank_eq (by simp) le_rfl M.str

/-- The half-open interval has dimension `1` and codimension `0` over a datum with `n = 1`. -/
theorem exists_codimRank_eq_zero_dim_one : ∃ D : SingularityDatum 1 1,
    ∃ M : SingularityDatum.XManifoldOfDim D 1, Nonempty M.carrier ∧ codimRank M = 0 :=
  ⟨Framed.diagDatum PUnit, ⟨↥(Ioc (0 : ℝ) 1), Framed.halfOpen⟩, ⟨Framed.one₁⟩, by simp⟩

/-- A manifold of dimension `1` need not be discrete: the half-open interval. -/
theorem exists_not_discreteTopology_dim_one :
    ∃ (D : SingularityDatum 1 1) (M : D.XManifoldOfDim 1), ¬ DiscreteTopology M.carrier := by
  refine ⟨Framed.diagDatum PUnit, ⟨↥(Ioc (0 : ℝ) 1), Framed.halfOpen⟩,
    fun (_ : DiscreteTopology ↥(Ioc (0 : ℝ) 1)) => ?_⟩
  have : PreconnectedSpace ↥(Ioc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioc
  have h : (1 : ℝ) = 1 / 2 := congrArg Subtype.val (isPreconnected_univ.subsingleton
    (mem_univ (⟨1, by norm_num⟩ : ↥(Ioc (0 : ℝ) 1))) (mem_univ ⟨1 / 2, by norm_num⟩))
  norm_num at h

namespace Framed

/-- The signs of the points of `pt₊ ⊔ pt₋`. -/
def pairSign : PtS ⊕ PtS → ℝ := Sum.elim (fun _ => 1) fun _ => -1

theorem pairSign_ne (y : PtS ⊕ PtS) : pairSign y ≠ 0 := by
  rcases y with y | y <;> simp [pairSign]

theorem continuous_pairSign : Continuous pairSign :=
  continuous_const.sumElim continuous_const

/-- The inclusion of a framed point in the pair. -/
def pairChart : PtS ⊕ PtS → PtS → PtS ⊕ PtS := Sum.elim (fun _ => Sum.inl) fun _ => Sum.inr

theorem isOpenEmbedding_pairChart (y : PtS ⊕ PtS) : IsOpenEmbedding (pairChart y) := by
  rcases y with y | y
  exacts [IsOpenEmbedding.inl, IsOpenEmbedding.inr]

theorem contMDiff_pairChart (y : PtS ⊕ PtS) :
    ContMDiff (𝓡 (1 - Module.finrank ℝ (Cod × ℝ) - 0)) (𝓡 (1 - Module.finrank ℝ (Cod × ℝ) - 0)) ∞
      (pairChart y) := by
  rcases y with y | y
  exacts [ContMDiff.inl, ContMDiff.inr]

/-- The pair `pt₊ ⊔ pt₋` of framed points with opposite framings. -/
abbrev ptPair : (framedDatum 1).XManifold (Cod × ℝ) where
  carrier := PtS ⊕ PtS
  str := {
    S := PtS ⊕ PtS
    ι := id
    isClosedEmbedding := IsClosedEmbedding.id
    q := fun _ => PUnit.unit
    continuous_q := continuous_const
    tangentEquiv := fun y => frame ptLin (pairSign y) (pairSign_ne y)
    continuous_tangentEquiv := by
      refine (Bundle.Trivial.isInducing_toProd PUnit (Fib 1)).continuous_iff.2 ?_
      refine continuous_const.prodMk (fibEquiv.symm.continuous.comp ?_)
      exact (continuous_snd.comp continuous_snd).mul
        (continuous_pairSign.comp ((FiberBundle.continuous_proj _ _).comp continuous_fst))
    link := ⟨⟨⟨fun z => isEmptyElim z.1.1⟩⟩⟩
    link_fiber := fun y => ⟨univ, ⟨0, mem_univ _⟩, fun w => isEmptyElim w.1.1,
      ⟨⟨⟨fun z => isEmptyElim z.1⟩⟩⟩, ⟨⟨⟨fun w => isEmptyElim w.1.1⟩⟩⟩, pairChart y, isOpen_univ,
      fun e => isEmptyElim e.1, by rcases y with y | y <;> exact congrArg _ (Subsingleton.elim _ _),
      (isOpenEmbedding_pairChart y).comp isOpen_univ.isOpenEmbedding_subtypeVal,
      (contMDiff_pairChart y).contMDiffOn,
      ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := PtS) _ _, fun e => isEmptyElim e.1,
      IsOpenEmbedding.of_isEmpty _, trivial, IsOpenEmbedding.of_isEmpty _⟩
    regular := ⟨⟨⟨fun x => x.2 ⟨x.1, rfl⟩⟩⟩⟩
    cone := fun w => isEmptyElim w.2.1.1
    cone_one := fun z => isEmptyElim z.1.1
    cone_notMem := fun _ z => isEmptyElim z.1.1
    isOpenEmbedding_cone := IsOpenEmbedding.of_isEmpty _
    isOpen_range := by
      convert isOpen_univ
      exact eq_univ_of_forall fun x => ⟨.inr x, rfl⟩
    isQuotientMap := isQuotientMap_of_rightInverse
      ((continuous_of_const fun a => isEmptyElim a.2.1.1).sumElim continuous_id).rangeFactorization
      (r := fun y => Sum.inr y.1) (continuous_inr.comp continuous_subtype_val)
      fun _ => Subtype.ext rfl
    range_subset_cone := fun h => absurd h (lt_irrefl 0)
    isEmb_cone := ⟨⟨⟨⟨fun w => isEmptyElim w.1.1.1⟩⟩⟩, trivial, IsOpenEmbedding.of_isEmpty _⟩ }

/-- The negatively framed point `pt₋`. -/
abbrev ptNeg : (framedDatum 1).XManifold (Cod × ℝ) where
  carrier := PtS
  str := framedStructure id IsClosedEmbedding.id Function.surjective_id
    (fun _ => frame ptLin (-1) (by norm_num))
    ((frame ptLin (-1) (by norm_num)).continuous.comp continuous_snd)

/-- The positively framed point is one part of the pair. -/
theorem isEmb_inl_ptPair : (framedDatum 1).IsEmb (ContinuousLinearEquiv.refl ℝ (Cod × ℝ)) ptPos.str
    ptPair.str Sum.inl :=
  ⟨IsOpenEmbedding.inl, Sum.inl, IsOpenEmbedding.inl, ContMDiff.inl, fun _ => rfl,
    fun _ _ _ => rfl, fun x hx => (hx ⟨x, rfl⟩).elim,
    @IsOpenEmbedding.of_isEmpty _ _ _ _ ⟨fun x => x.2 ⟨x.1, rfl⟩⟩ _⟩

/-- The negatively framed point is the other part. -/
theorem isEmb_inr_ptPair : (framedDatum 1).IsEmb (ContinuousLinearEquiv.refl ℝ (Cod × ℝ)) ptNeg.str
    ptPair.str Sum.inr :=
  ⟨IsOpenEmbedding.inr, Sum.inr, IsOpenEmbedding.inr, ContMDiff.inr, fun _ => rfl,
    fun _ _ _ => rfl, fun x hx => (hx ⟨x, rfl⟩).elim,
    @IsOpenEmbedding.of_isEmpty _ _ _ _ ⟨fun x => x.2 ⟨x.1, rfl⟩⟩ _⟩

/-- The two framings differ: no map embeds `pt₊` in `pt₋`. -/
theorem not_isEmb_ptPos_ptNeg (f : PtS → PtS) : ¬ (framedDatum 1).IsEmb
    (ContinuousLinearEquiv.refl ℝ (Cod × ℝ)) ptPos.str ptNeg.str f := by
  rintro ⟨-, g, -, -, -, h, -⟩
  have h1 := h (0 : PtS) (0 : PtS) ((0 : Cod), (1 : ℝ))
  have h2 := eq_of_heq (TotalSpace.mk.inj h1).2
  have h3 : (1 : ℝ) * -1 = 1 * 1 := fibEquiv.symm.injective h2
  norm_num at h3
end Framed

/-- The compact parts of a manifold over a datum are closed. -/
theorem isClosed_of_isCompact : ∀ {n k : ℕ} {P : SingularityDatum.Stage}
    (D : SingularityDatum.Step n k P) (V : Type) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (M : D.XManifold V) (K : Set M.carrier), IsCompact K → IsClosed K := by
  intro n k P D V _ _ _ M K hK
  have := M.str.hausdorff
  exact hK.isClosed

/-- The compact parts of a manifold with boundary over a datum are closed. -/
theorem isClosed_of_isCompact_boundary : ∀ {n k : ℕ} {P : SingularityDatum.Stage}
    (D : SingularityDatum.Step n k P) (V : Type) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (W : D.XManifoldWithBoundary V) (K : Set W.carrier), IsCompact K →
      IsClosed K := by
  intro n k P D V _ _ _ W K hK
  have := W.t2Space
  exact hK.isClosed

/-- The compact parts of a bordism over a datum are closed. -/
theorem isClosed_of_isCompact_bordism : ∀ {n k : ℕ} {P : SingularityDatum.Stage}
    (D : SingularityDatum.Step n k P) (V : Type) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (M₀ M₁ : D.XManifold (V × ℝ)) (W : D.XBordism V M₀ M₁)
    (K : Set W.carrier), IsCompact K → IsClosed K := by
  intro n k P D V _ _ _ M₀ M₁ W K hK
  have := W.t2Space
  exact hK.isClosed

namespace Framed

/-- A framed curve and one more point do not make up a compact Hausdorff space in which a half-line
starts at this point. -/
theorem not_isOpenEmbedding_Ico {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    {c : ↥(Ico (0 : ℝ) 1) → W} {A : Set W} (hA : A = {c z0}ᶜ)
    (s : (framedDatum 1).Structure Cod ↥A) : ¬ IsOpenEmbedding c := by
  have hs : Function.Surjective s.ι := range_eq_univ.1 (range_ι_eq_univ_of_length_zero _ s)
  have hj : IsOpenEmbedding (Subtype.val ∘ s.ι) :=
    (hA ▸ isOpen_compl_singleton : IsOpen A).isOpenEmbedding_subtypeVal.comp
      (s.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective hs).isOpenEmbedding
  have h1 : 1 - Module.finrank ℝ Cod - 0 = 1 := by simp
  have h2 : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 1)) s.S) := by
    have := s.chartedSpace
    rw [h1] at this
    exact ⟨this⟩
  obtain ⟨_⟩ := h2
  exact ComplementaryLemmas.EndPoint.not_isOpenEmbedding_of_range_eq_compl hj
    (by rw [range_comp, hs.range_eq, image_univ, Subtype.range_val, hA])

/-- The half-line at a point of the boundary. -/
theorem isOpenEmbedding_collar_point {B W : Type} [TopologicalSpace B] [TopologicalSpace W]
    [Subsingleton B] {c : B × ↥(Ico (0 : ℝ) 1) → W} (hc : IsOpenEmbedding c) (b : B) :
    IsOpenEmbedding fun t => c (b, t) := by
  let _ : Unique B := ⟨⟨b⟩, fun _ => Subsingleton.elim _ _⟩
  exact hc.comp (Homeomorph.uniqueProd B ↥(Ico (0 : ℝ) 1)).symm.isOpenEmbedding

/-- A single framed point is not the boundary of a compact framed curve. -/
theorem isEmpty_xBordism_point (M : (framedDatum 1).XManifold (Cod × ℝ)) [IsEmpty M.carrier] :
    IsEmpty ((framedDatum 1).XBordism Cod ptPos M) := by
  refine ⟨fun W => have := W.t2Space; not_isOpenEmbedding_Ico ?_ W.interior
    (isOpenEmbedding_collar_point W.isOpenEmbedding_collar₀ 0)⟩
  rw [range_eq_empty fun b => W.collar₁ (b, _), union_empty]
  refine congrArg compl (Set.ext fun x => ⟨?_, fun hx => ⟨0, hx.symm⟩⟩)
  rintro ⟨b, rfl⟩
  exact congrArg (fun b => W.collar₀ (b, z0)) (Subsingleton.elim (α := PtS) b 0)

/-- A framed curve with exactly one boundary point, such as `[0, 1)`, is not compact. -/
theorem not_compactSpace_of_boundary_point (W : (framedDatum 1).XManifoldWithBoundary Cod)
    [Subsingleton W.boundary.carrier] (b : W.boundary.carrier) : ¬ CompactSpace W.carrier := by
  intro _
  have := W.t2Space
  refine not_isOpenEmbedding_Ico ?_ W.interior
    (isOpenEmbedding_collar_point W.isOpenEmbedding_collar b)
  refine congrArg compl (Set.ext fun x => ⟨?_, fun hx => ⟨b, hx.symm⟩⟩)
  rintro ⟨b', rfl⟩
  exact congrArg (fun b => W.collar (b, z0)) (Subsingleton.elim b' b)

/-- Over `diagDatum`, a curve with exactly one singular point, such as `(0, 1]`, is not compact. -/
theorem not_compactSpace_of_singular_point (M : (diagDatum PUnit).XManifold Cod)
    [Subsingleton M.str.S] (y : M.str.S) : ¬ CompactSpace M.carrier := by
  intro _
  have := M.str.hausdorff
  let Q := {z : (diagDatum PUnit).E × M.str.S // (diagDatum PUnit).p z.1 = M.str.q z.2}
  have : Subsingleton Q :=
    ⟨fun a b => Subtype.ext (Prod.ext (Subsingleton.elim (α := DiagE PUnit) _ _)
      (Subsingleton.elim _ _))⟩
  let _ : Unique Q := ⟨⟨⟨(⟨PUnit.unit, ()⟩, y), rfl⟩⟩, fun _ => Subsingleton.elim _ _⟩
  have hinj : Function.Injective M.str.cone := by
    rintro ⟨t, a⟩ ⟨u, b⟩ h
    obtain rfl : a = b := Subsingleton.elim a b
    have key (t u : ↥(Ioc (0 : ℝ) 1)) (h : M.str.cone (t, a) = M.str.cone (u, a)) (hu : u.1 = 1) :
        t.1 = 1 := t.2.2.eq_of_not_lt fun ht => M.str.cone_notMem t a ht (by
      rw [h, show u = ⟨1, right_mem_Ioc.2 zero_lt_one⟩ from Subtype.ext hu, M.str.cone_one]
      exact mem_range_self _)
    by_cases ht : t.1 = 1
    · exact Prod.ext (Subtype.ext (ht.trans (key u t h.symm ht).symm)) rfl
    · have hu : u.1 ≠ 1 := fun hu => ht (key t u h hu)
      have h' := M.str.isOpenEmbedding_cone.injective
        (a₁ := (⟨t, t.2.1, t.2.2.lt_of_ne ht⟩, a)) (a₂ := (⟨u, u.2.1, u.2.2.lt_of_ne hu⟩, a)) h
      exact Prod.ext (Subtype.ext (congrArg (fun w => w.1.1) h')) rfl
  have hc : IsOpenEmbedding M.str.cone :=
    (isOpen_range_cone zero_lt_one _ M.str).1.isOpenEmbedding_subtypeVal.comp
      (isHomeomorph_iff_isQuotientMap_injective.2
        ⟨isQuotientMap_cone zero_lt_one _ M.str, hinj.codRestrict _⟩).isOpenEmbedding
  let r : ↥(Ico (0 : ℝ) 1) ≃ₜ ↥(Ioc (0 : ℝ) 1) :=
    { toFun := fun t => ⟨1 - t, sub_pos.2 t.2.2, sub_le_self 1 t.2.1⟩
      invFun := fun t => ⟨1 - t, sub_nonneg.2 t.2.2, sub_lt_self 1 t.2.1⟩
      left_inv := fun t => Subtype.ext (sub_sub_cancel 1 _)
      right_inv := fun t => Subtype.ext (sub_sub_cancel 1 _)
      continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _ }
  refine not_isOpenEmbedding_Ico (c := fun t => M.str.cone (r t, default)) ?_ M.str.regular
    (hc.comp ((Homeomorph.prodUnique _ Q).symm.isOpenEmbedding.comp r.isOpenEmbedding))
  have h1 : r z0 = ⟨1, right_mem_Ioc.2 zero_lt_one⟩ := Subtype.ext (sub_zero 1)
  rw [h1, M.str.cone_one]
  refine congrArg compl (Set.ext fun x => ⟨?_, fun hx => ⟨_, hx.symm⟩⟩)
  rintro ⟨y', rfl⟩
  exact congrArg M.str.ι (Subsingleton.elim y' _)

end Framed

/-! Two rays that end in one point, with their labels: the cone is part of the structure. -/

namespace Rays

/-- A stage whose manifolds are spaces without further structure. -/
abbrev bareStage : SingularityDatum.Stage where
  Datum := PUnit
  Structure := fun _ _ _ _ _ _ _ => PUnit
  IsEmb := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  IsProd := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  IsSlice := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  IsFamily := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True

/-- The total space of the link of two points. -/
abbrev TwoE : Type := TotalSpace Bool (Bundle.Trivial PUnit.{1} Bool)

instance : DiscreteTopology TwoE :=
  (Bundle.Trivial.homeomorphProd PUnit Bool).isEmbedding.discreteTopology

instance : Finite TwoE := .of_equiv _ (Bundle.Trivial.homeomorphProd PUnit Bool).symm.toEquiv

/-- The datum whose singular points have the link `{false, true}`. -/
abbrev twoDatum : SingularityDatum.Step 1 1 bareStage where
  prev := PUnit.unit
  X := PUnit
  ζ := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (1 - 1)))
  E := TwoE
  p := TotalSpace.proj
  compactSpace_fiber _ := inferInstance
  fiber _ := PUnit.unit
  exists_trivialization _ :=
    ⟨Bool, inferInstance, Bundle.Trivial.trivialization PUnit Bool, PUnit.unit, mem_univ _, trivial⟩

variable (V : Type) [AddCommGroup V] [Module ℝ V]

/-- The singular point, as a manifold of dimension `1 - dim V - 1`. -/
abbrev Pt : Type := EuclideanSpace ℝ (Fin (1 - Module.finrank ℝ V - 1))

instance : Subsingleton (Pt V) := ⟨fun a b => by ext i; have := i.2; omega⟩

/-- The link of the singular point. -/
abbrev Lk : Type := {z : TwoE × Pt V // z.1.proj = PUnit.unit}

variable {V} in
/-- The direction of the ray over a point of the link, `1` over `true` and `-1` over `false`. -/
def dir (z : Lk V) : ℝ := if z.1.1.2 then 1 else -1

theorem dir_injective {z z' : Lk V} (h : dir z = dir z') : z = z' := by
  obtain ⟨⟨⟨⟨⟩, b⟩, s⟩, hz⟩ := z
  obtain ⟨⟨⟨⟨⟩, b'⟩, s'⟩, hz'⟩ := z'
  obtain rfl := Subsingleton.elim s s'
  obtain rfl : b = b' := by cases b <;> cases b' <;> first | rfl | norm_num [dir] at h
  rfl

variable {V} in
theorem abs_dir (z : Lk V) : |dir z| = 1 := by
  unfold dir; split_ifs <;> norm_num

variable {V} in
theorem exists_dir_eq {x : ℝ} (hx : |x| = 1) : ∃ z : Lk V, dir z = x := by
  rcases (abs_eq zero_le_one).1 hx with rfl | rfl
  · exact ⟨⟨(⟨PUnit.unit, true⟩, 0), rfl⟩, rfl⟩
  · exact ⟨⟨(⟨PUnit.unit, false⟩, 0), rfl⟩, rfl⟩

/-- The rays, in the directions `c` and `-c`. -/
def ray (c : ℝ) (w : ↥(Ioc (0 : ℝ) 1) × Lk V) : ℝ := c * dir w.2 * (1 - w.1)

theorem continuous_ray (c : ℝ) : Continuous (ray V c) :=
  continuous_prod_of_discrete_right.2 fun b => by unfold ray; fun_prop

variable {V} in
theorem abs_ray {c : ℝ} (hc : |c| = 1) (w : ↥(Ioc (0 : ℝ) 1) × Lk V) : |ray V c w| = 1 - w.1 := by
  rw [ray, abs_mul, abs_mul, hc, abs_dir, one_mul, one_mul, abs_of_nonneg (sub_nonneg.2 w.1.2.2)]

theorem isOpenEmbedding_ray {c : ℝ} (hc : |c| = 1) :
    IsOpenEmbedding fun w : ↥(Ioo (0 : ℝ) 1) × Lk V =>
      ray V c (⟨w.1.1, Ioo_subset_Ioc_self w.1.2⟩, w.2) := by
  have h0 : c ≠ 0 := fun h => by norm_num [h] at hc
  refine .of_continuous_injective_isOpenMap ((continuous_ray V c).comp (by fun_prop))
    (fun w w' h => ?_) (isOpenMap_prod_of_discrete_right.2 fun b => ?_)
  · have h1 : (w.1 : ℝ) = w'.1 := by
      have := congrArg abs h
      simp only [abs_ray hc] at this
      linarith
    have h2 : (1 - w.1 : ℝ) ≠ 0 := (sub_pos.2 w.1.2.2).ne'
    refine Prod.ext (Subtype.ext h1) (dir_injective V ?_)
    simp only [ray, ← h1] at h
    exact mul_left_cancel₀ h0 (mul_right_cancel₀ h2 h)
  · have hb : c * dir b ≠ 0 := mul_ne_zero h0 fun h => by
      have := abs_dir b
      norm_num [h] at this
    exact ((Homeomorph.subLeft (1 : ℝ)).trans (Homeomorph.mulLeft₀ _ hb)).isOpenMap.comp
      isOpen_Ioo.isOpenMap_subtype_val

/-- The point of the ray over `z` to which a point of the line belongs, if it does to any. -/
def lift (c : ℝ) (z : Lk V) (x : {x : ℝ // |x| < 1}) (hc : |c| = 1) : ↥(Ioc (0 : ℝ) 1) × Lk V :=
  (⟨1 - max (c * dir z * x) 0, by
    have h : c * dir z * x ≤ |(x : ℝ)| := (le_abs_self _).trans_eq (by
      rw [abs_mul, abs_mul, hc, abs_dir, one_mul, one_mul])
    exact ⟨sub_pos.2 (max_lt (h.trans_lt x.2) zero_lt_one), sub_le_self _ (le_max_right _ _)⟩⟩, z)

variable {V} in
theorem ray_lift {c : ℝ} (hc : |c| = 1) (z : Lk V) (x : {x : ℝ // |x| < 1})
    (h : 0 ≤ c * dir z * x) : ray V c (lift V c z x hc) = x := by
  have h1 : (c * dir z) * (c * dir z) = 1 := by
    rw [← abs_mul_abs_self, abs_mul, hc, abs_dir, one_mul, one_mul]
  simp only [ray, lift, max_eq_left h]
  linear_combination (x : ℝ) * h1

variable {V} in
theorem exists_nonneg {c : ℝ} (hc : |c| = 1) (x : ℝ) : ∃ z : Lk V, 0 ≤ c * dir z * x := by
  have h1 : c * c = 1 := by rw [← abs_mul_abs_self, hc, one_mul]
  rcases le_total 0 x with hx | hx
  · obtain ⟨z, hz⟩ := exists_dir_eq (V := V) hc
    exact ⟨z, by rwa [hz, h1, one_mul]⟩
  · obtain ⟨z, hz⟩ := exists_dir_eq (V := V) ((abs_neg c).trans hc)
    exact ⟨z, by rw [hz]; nlinarith⟩

theorem mem_range_iff {c : ℝ} (hc : |c| = 1) (x : ℝ) :
    x ∈ range (Sum.elim (ray V c) fun _ : Pt V => 0) ↔ |x| < 1 := by
  constructor
  · rintro ⟨w | w, rfl⟩
    · rw [Sum.elim_inl, abs_ray hc]
      linarith [w.1.2.1]
    · simp
  · intro hx
    obtain ⟨z, hz⟩ := exists_nonneg (V := V) hc x
    exact ⟨.inl (lift V c z ⟨x, hx⟩ hc), ray_lift hc z ⟨x, hx⟩ hz⟩

theorem isQuotientMap_ray {c : ℝ} (hc : |c| = 1) :
    IsQuotientMap (rangeFactorization (Sum.elim (ray V c) fun _ : Pt V => 0)) := by
  have hf : Continuous (Sum.elim (ray V c) fun _ : Pt V => 0) :=
    (continuous_ray V c).sumElim continuous_const
  refine isQuotientMap_iff_isClosed.2 ⟨rangeFactorization_surjective, fun s =>
    ⟨fun hs => hs.preimage (hf.subtype_mk _), fun hs => ?_⟩⟩
  let g (z : Lk V) (x : range (Sum.elim (ray V c) fun _ : Pt V => 0)) :=
    lift V c z ⟨x, (mem_range_iff V hc x).1 x.2⟩ hc
  have hg (z : Lk V) : Continuous (g z) :=
    (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const
  have e : s = ⋃ z : Lk V, {x | 0 ≤ c * dir z * x.1} ∩ (fun x => Sum.inl (g z x)) ⁻¹'
      (rangeFactorization (Sum.elim (ray V c) fun _ => 0) ⁻¹' s) := by
    ext x
    have h (z : Lk V) (hz : 0 ≤ c * dir z * x) :
        rangeFactorization (Sum.elim (ray V c) fun _ : Pt V => 0) (Sum.inl (g z x)) = x :=
      Subtype.ext (ray_lift hc z _ hz)
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    refine ⟨fun hx => ?_, fun ⟨z, hz, hx⟩ => h z hz ▸ hx⟩
    obtain ⟨z, hz⟩ := exists_nonneg (V := V) hc x
    exact ⟨z, hz, (h z hz).symm ▸ hx⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun z => (isClosed_le continuous_const (by fun_prop)).inter
    (hs.preimage (continuous_inl.comp (hg z)))

variable [TopologicalSpace V] [Subsingleton V]

/-- The line, or a space `M` homeomorphic to it, with its rays to `0`: the label `true` belongs to
the ray in the direction `c`. -/
def star {M : Type} [TopologicalSpace M] (e : ℝ ≃ₜ M) (c : ℝ) (hc : |c| = 1) :
    twoDatum.Structure V M where
  hausdorff := e.t2Space
  S := Pt V
  ι := fun _ => e 0
  isClosedEmbedding := have := e.t2Space; ⟨.of_subsingleton _, (subsingleton_range _).isClosed⟩
  q := fun _ => PUnit.unit
  continuous_q := continuous_const
  tangentEquiv := fun _ => ContinuousLinearEquiv.equivOfInverse 0 0
    (fun _ => Subsingleton.elim (α := Pt V × V) _ _)
    fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin (1 - 1))) _ _
  continuous_tangentEquiv := continuous_of_const fun _ _ => rfl
  link := PUnit.unit
  link_fiber := fun y => ⟨univ, ⟨y, mem_univ _⟩, fun w => ⟨(w.1.1, w.2.1), rfl⟩, PUnit.unit,
    PUnit.unit, id, isOpen_univ, fun _ => rfl, rfl, isOpen_univ.isOpenEmbedding_subtypeVal,
    contMDiffOn_id, mfderiv_id, fun _ _ => rfl, trivial, trivial, trivial⟩
  regular := PUnit.unit
  cone := e ∘ ray V c
  cone_one := fun z => congrArg e (by simp [ray])
  cone_notMem := fun t z ht ⟨_, h⟩ => by
    have := abs_ray hc (t, z)
    rw [← e.injective h, abs_zero] at this
    linarith
  isOpenEmbedding_cone := e.isOpenEmbedding.comp (isOpenEmbedding_ray V hc)
  isOpen_range := by
    rw [show Sum.elim (e ∘ ray V c) (fun _ : Pt V => e 0) = e ∘ Sum.elim (ray V c) fun _ => 0 from
      (Sum.comp_elim _ _ _).symm, range_comp, show range (Sum.elim (ray V c) fun _ : Pt V => 0) =
        {x | |x| < 1} from Set.ext (mem_range_iff V hc)]
    exact e.isOpenMap _ (isOpen_lt continuous_abs continuous_const)
  isQuotientMap := by
    rw [show Sum.elim (e ∘ ray V c) (fun _ : Pt V => e 0) = e ∘ Sum.elim (ray V c) fun _ => 0 from
      (Sum.comp_elim _ _ _).symm]
    exact SingularityDatum.isQuotientMap_rangeFactorization_comp e (isQuotientMap_ray V hc)
  range_subset_cone := fun _ => by
    rintro _ ⟨y, rfl⟩
    exact ⟨(⟨1, right_mem_Ioc.2 zero_lt_one⟩, ⟨(⟨PUnit.unit, true⟩, y), rfl⟩),
      congrArg e (by simp [ray])⟩
  isEmb_cone := ⟨PUnit.unit, trivial, trivial⟩

/-- The codimension `ℝ⁰`. -/
abbrev V₀ : Type := EuclideanSpace ℝ (Fin 0)

/-- Near its end every ray has other points. -/
theorem exists_lt_one {Z : Type} [TopologicalSpace Z] {z : Z} {p : ↥(Ioc (0 : ℝ) 1) × Z → Prop}
    (h : ∀ᶠ w in 𝓝 (⟨1, right_mem_Ioc.2 zero_lt_one⟩, z), p w) :
    ∃ t : ↥(Ioc (0 : ℝ) 1), t.1 < 1 ∧ p (t, z) := by
  have hn (n : ℕ) : 1 - 1 / (n + 2 : ℝ) ∈ Ioo 0 1 := by
    have : (0 : ℝ) < n + 2 := by positivity
    constructor
    · rw [sub_pos, div_lt_one this]
      linarith [n.cast_nonneg (α := ℝ)]
    · linarith [one_div_pos.2 this]
  have ht : Filter.Tendsto (fun n : ℕ => 1 - 1 / (n + 2 : ℝ)) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop))
  obtain ⟨n, h⟩ := (((tendsto_subtype_rng.2 ht : Filter.Tendsto
    (fun n => (⟨_, Ioo_subset_Ioc_self (hn n)⟩ : ↥(Ioc (0 : ℝ) 1))) _ (𝓝 ⟨1, _⟩)).prodMk_nhds
      (tendsto_const_nhds (x := z))).eventually h).exists
  exact ⟨_, (hn n).2, h⟩

/-- The point of the link with the label `true`. -/
abbrev tt : Lk V := ⟨(⟨PUnit.unit, true⟩, 0), rfl⟩

/-- Rays with the same label are equal at one point only if they have the same direction. -/
theorem eq_of_ray_eq {V V' : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    {c c' : ℝ} {t : ↥(Ioc (0 : ℝ) 1)} (ht : t.1 < 1) {z : Lk V} {z' : Lk V'}
    (hz : z'.1.1 = z.1.1) (h : ray V c (t, z) = ray V' c' (t, z')) : c = c' := by
  have hd : dir z' = dir z := by rw [dir, dir, hz]
  have hd0 : dir z ≠ 0 := fun h => by
    have := abs_dir z
    norm_num [h] at this
  simp only [ray, hd] at h
  exact mul_right_cancel₀ hd0 (mul_right_cancel₀ (sub_pos.2 ht).ne' h)

/-- The rays depend on the label and the parameter alone. -/
theorem ray_eq {V V' : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] (c : ℝ)
    {w : ↥(Ioc (0 : ℝ) 1) × Lk V} {z' : Lk V'} {y : Pt V'} (h : z'.1 = (w.2.1.1, y)) :
    ray V c w = ray V' c (w.1, z') := by
  rw [ray, ray, dir, dir, h]

/-- The identity is an embedding only if it respects the labels of the rays. -/
theorem isEmb_star_iff {c c' : ℝ} (hc : |c| = 1) (hc' : |c'| = 1) :
    twoDatum.IsEmb (ContinuousLinearEquiv.refl ℝ V₀) (star V₀ (.refl ℝ) c hc)
      (star V₀ (.refl ℝ) c' hc') id ↔ c = c' := by
  constructor
  · rintro ⟨-, g, -, -, -, -, h, -⟩
    obtain ⟨t, ht, h⟩ := exists_lt_one
      ((h _ ((star V₀ (.refl ℝ) c hc).cone_half_notMem (tt V₀))).2 _ (tt V₀) rfl)
    exact eq_of_ray_eq ht rfl (h ⟨(_, g _), rfl⟩ rfl)
  · rintro rfl
    exact ⟨.id, id, .id, contMDiff_id, fun _ => rfl, fun _ _ _ => rfl,
      fun _ hx => ⟨hx, fun _ _ _ => .of_forall fun _ _ h => ray_eq c h⟩, trivial⟩

/-- The reflection exchanges the rays, and respects the labels if these are exchanged as well. -/
theorem isEmb_neg_star {c : ℝ} (hc : |c| = 1) :
    twoDatum.IsEmb (ContinuousLinearEquiv.refl ℝ V₀) (star V₀ (.refl ℝ) c hc)
      (star V₀ (.refl ℝ) (-c) ((abs_neg c).trans hc)) (fun x => -x) := by
  refine ⟨(Homeomorph.neg ℝ).isOpenEmbedding, id, .id, contMDiff_id, fun _ => neg_zero,
    fun y v w => rfl, fun x hx => ⟨?_, fun _ _ _ => .of_forall fun w z' h => ?_⟩, trivial⟩
  · rintro ⟨y, h⟩
    exact hx ⟨y, (neg_eq_zero.1 (Eq.symm h)).symm⟩
  · obtain rfl : w.2 = z' := Subtype.ext h.symm
    change -(c * dir w.2 * (1 - w.1)) = -c * dir w.2 * (1 - w.1)
    ring

local instance : Unique ↥(univ : Set V₀) := ⟨⟨⟨0, mem_univ _⟩⟩, fun _ => Subsingleton.elim _ _⟩

/-- The homeomorphism of the line with its product with a point. -/
abbrev lineProd : ℝ ≃ₜ ℝ × ↥(univ : Set V₀) := (Homeomorph.prodUnique ℝ _).symm

/-- The singular point of a product with a point. -/
abbrev ptProd : Pt V₀ ≃ₜ Pt (V₀ × V₀) × ↥(univ : Set V₀) :=
  Framed.homeoPt 0 (0, ⟨0, mem_univ _⟩)

/-- A product with a point has the labels of the factor. -/
theorem isProd_star_iff {c c' : ℝ} (hc : |c| = 1) (hc' : |c'| = 1) :
    twoDatum.IsProd (univ : Set V₀) (star (V₀ × V₀) (.refl ℝ) c hc) (star V₀ lineProd c' hc') ↔
      c = c' := by
  constructor
  · rintro ⟨h, -, -, hι, -, -, -, hm, -⟩
    obtain ⟨t, ht, k⟩ := exists_lt_one ((hm (⟨_, SingularityDatum.Step.notMem_range_of_prod hι
      ((star V₀ lineProd c' hc').cone_half_notMem (tt V₀))⟩, _)).2 _ (tt V₀) rfl)
    exact (eq_of_ray_eq ht rfl (congrArg Prod.fst (k ⟨(_, (h _).1), rfl⟩ rfl))).symm
  · rintro rfl
    refine ⟨ptProd, contMDiff_const, contMDiff_const, fun _ => rfl, fun _ _ _ => rfl, PUnit.unit,
      trivial, fun x => ⟨fun ⟨_, h⟩ => x.1.2 ⟨(0 : Pt (V₀ × V₀)), congrArg Prod.fst h⟩,
        fun _ _ _ => .of_forall fun w z' h => Prod.ext (ray_eq c h) rfl⟩, trivial⟩

/-- A slice has the labels of the given structure. -/
theorem isSlice_star_iff {c c' : ℝ} (hc : |c| = 1) (hc' : |c'| = 1) :
    twoDatum.IsSlice (univ : Set V₀) ⟨0, mem_univ _⟩ (star (V₀ × V₀) (.refl ℝ) c hc)
      (star V₀ lineProd c' hc') ↔ c = c' := by
  constructor
  · rintro ⟨h, -, -, hι, -, -, -, hm, -⟩
    obtain ⟨t, ht, k⟩ := exists_lt_one ((hm (⟨_, SingularityDatum.Step.notMem_range_of_prod hι
      ((star V₀ lineProd c' hc').cone_half_notMem (tt V₀))⟩, _)).2 _ (tt V₀) rfl
        (Subsingleton.elim _ _))
    exact (eq_of_ray_eq ht rfl (congrArg Prod.fst
      (k (Subsingleton.elim _ _) ⟨(_, (h _).1), rfl⟩ rfl))).symm
  · rintro rfl
    exact ⟨ptProd, contMDiff_const, contMDiff_const, fun _ => rfl, fun _ _ _ _ => rfl, PUnit.unit,
      trivial, fun x => ⟨fun ⟨_, h⟩ => x.1.2 ⟨(0 : Pt (V₀ × V₀)), congrArg Prod.fst h⟩,
        fun _ _ _ _ => .of_forall fun w _ z' h => Prod.ext (ray_eq c h) rfl⟩, trivial⟩

/-- In a family the labels of the rays depend continuously on the parameter. -/
theorem isFamily_star_iff {c : ℝ → ℝ} (hc : ∀ b, |c b| = 1) :
    twoDatum.IsFamily (V := fun _ => V₀) (M := fun _ => ℝ)
      (fun _ : ℝ => ContinuousLinearMap.id ℝ V₀) (star V₀ (.refl ℝ) 1 abs_one)
      (fun b => star V₀ (.refl ℝ) (c b) (hc b)) (fun _ => id) ↔ Continuous c := by
  constructor
  · rintro ⟨-, -, g, -, -, -, -, ⟨f, hf, hfc⟩, -⟩
    have h (b : ℝ) : c b = 2 * f ⟨((b, ⟨1 / 2, by norm_num, by norm_num⟩), (tt V₀).1), rfl⟩ := by
      have k := hfc ⟨((b, ⟨1 / 2, by norm_num, by norm_num⟩), (tt V₀).1), rfl⟩
      rw [show f _ = _ from k]
      simp [star, ray, dir]
      ring
    rw [funext h]
    exact continuous_const.mul (hf.comp (by fun_prop))
  · intro h
    refine ⟨fun _ => Function.bijective_id, fun _ => ⟨.id, Function.surjective_id⟩, fun _ => id,
      fun _ => ⟨.id, Function.surjective_id, contMDiff_id⟩, fun _ _ => ?_, fun _ _ => rfl,
      continuous_of_const fun _ _ => rfl, ⟨fun w => ray V₀ (c w.1.1.1) (w.1.1.2, ⟨w.1.2, rfl⟩), ?_,
        fun _ => rfl⟩, fun _ _ hx => hx, trivial⟩
    · exact ⟨fun v w _ => Subsingleton.elim (α := Pt V₀) v w,
        fun z => ⟨0, Subsingleton.elim (α := Pt V₀) _ _⟩⟩
    · have hd : Continuous fun z : Lk V₀ => dir z := continuous_of_discreteTopology
      exact ((h.comp (by fun_prop)).mul (hd.comp (Continuous.subtype_mk (by fun_prop) _))).mul
        (by fun_prop)

end Rays

end FaceSanity
