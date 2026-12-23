/-
Regular triangulations are the regular polyhedral subdivisions into simplices.
-/
import Canon.Lemmas.Geometry.RegularSubdivision
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Regular triangulations as sets of lower faces

A face of a finite set of points consists of those at which a linear form is greatest. A polyhedral
subdivision of a configuration is a set of cells, subsets of the configuration, that contains the
faces of its cells, whose hulls cover that of the configuration, and of which different cells have
disjoint relative interiors. Heights lift the configuration by one dimension, and the lower faces
of the lifted configuration form a polyhedral subdivision. It is a regular triangulation if its
cells are simplices.

## Main results

* `Checks.RegularTriangulation.isPolyhedralSubdivision_lowerFaces`: the lower faces form a
  polyhedral subdivision.
* `Checks.RegularTriangulation.isRegularTriangulation_iff`: the sets of the cells of full dimension
  of these triangulations are those of `Geometry.IsRegularTriangulation`.
* `Checks.RegularTriangulation.relint_eq_intrinsicInterior`: the relative interiors are Mathlib's.
-/

open Geometry

namespace Checks.RegularTriangulation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The set `F` is the face of the configuration `C` in the direction of a linear form `ψ`: it
consists of the points at which `ψ` is greatest. -/
def IsFaceIn (C : Finset E) (ψ : E →ₗ[ℝ] ℝ) (F : Finset E) : Prop :=
  ∀ p, p ∈ F ↔ p ∈ C ∧ ∀ q ∈ C, ψ q ≤ ψ p

/-- The relative interior of the hull of `C`: the combinations of its points with positive
weights. -/
def relint (C : Finset E) : Set E :=
  {x | ∃ w : E → ℝ, (∀ p ∈ C, 0 < w p) ∧ ∑ p ∈ C, w p = 1 ∧ ∑ p ∈ C, w p • p = x}

/-- The set `𝒮` of subsets of the configuration `A` is a polyhedral subdivision of it. -/
structure IsPolyhedralSubdivision (A : Finset E) (𝒮 : Set (Finset E)) : Prop where
  /-- The cells are subsets of the configuration. -/
  subset : ∀ C ∈ 𝒮, C ⊆ A
  /-- The faces of a cell are cells. -/
  face_mem : ∀ C ∈ 𝒮, ∀ ψ F, IsFaceIn C ψ F → F ∈ 𝒮
  /-- The hulls of the cells cover the hull of the configuration. -/
  cover : convexHull ℝ (A : Set E) ⊆ ⋃ C ∈ 𝒮, convexHull ℝ (C : Set E)
  /-- Different cells have disjoint relative interiors. -/
  disjoint : ∀ C ∈ 𝒮, ∀ C' ∈ 𝒮, C ≠ C' → Disjoint (relint C) (relint C')

/-- The set `F` consists of the points of a lower face of the configuration lifted by the heights
`ω`: the face in the direction of a linear form that is negative on the last coordinate. -/
def IsLowerFace (A : Finset E) (ω : E → ℝ) (F : Finset E) : Prop :=
  ∃ ψ : E × ℝ →ₗ[ℝ] ℝ, ψ (0, 1) < 0 ∧ ∀ p, p ∈ F ↔ p ∈ A ∧ ∀ q ∈ A, ψ (q, ω q) ≤ ψ (p, ω p)

/-- The set `𝒮` of cells is a regular triangulation of the configuration `A`: the set of the lower
faces for some heights, a polyhedral subdivision all of whose cells are simplices. -/
def IsRegularSubdivisionIntoSimplices (A : Finset E) (𝒮 : Set (Finset E)) : Prop :=
  (∃ ω : E → ℝ, 𝒮 = {F | IsLowerFace A ω F}) ∧ IsPolyhedralSubdivision A 𝒮 ∧
    ∀ C ∈ 𝒮, AffineIndependent ℝ ((↑) : C → E)

variable {A : Finset E} {ω : E → ℝ}

/-- A lower face consists of the points at which an affine function that is at most the heights
takes them. -/
theorem isLowerFace_iff {F : Finset E} :
    IsLowerFace A ω F ↔ (A.Nonempty → F.Nonempty) ∧
      ∃ f : E →ᵃ[ℝ] ℝ, (∀ p ∈ A, f p ≤ ω p) ∧ ∀ p, p ∈ F ↔ p ∈ A ∧ f p = ω p := by
  constructor
  · rintro ⟨ψ, hψ, hF⟩
    have hne : A.Nonempty → F.Nonempty := fun hA => by
      obtain ⟨p, hp, hmax⟩ := A.exists_max_image (fun p => ψ (p, ω p)) hA
      exact ⟨p, (hF p).2 ⟨hp, hmax⟩⟩
    refine ⟨hne, ?_⟩
    have hdec : ∀ (p : E) (s : ℝ), ψ (p, s) = ψ (p, 0) + s * ψ (0, 1) := fun p s => by
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      simp
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact ⟨AffineMap.const ℝ E 0, by simp, fun p => by simpa using hF p⟩
    obtain ⟨p₀, hp₀⟩ := hne hA
    obtain ⟨h₀, h₁⟩ := (hF p₀).1 hp₀
    obtain ⟨f, hval⟩ : ∃ f : E →ᵃ[ℝ] ℝ, ∀ p,
        f p = (-ψ (0, 1))⁻¹ * (ψ (p, 0) - ψ (p₀, ω p₀)) :=
      ⟨(-ψ (0, 1))⁻¹ • ((ψ ∘ₗ LinearMap.inl ℝ E ℝ).toAffineMap -
        AffineMap.const ℝ E (ψ (p₀, ω p₀))), fun p => by simp⟩
    refine ⟨f, fun p hp => ?_, fun p => (hF p).trans (and_congr_right fun hp => ?_)⟩
    · rw [hval, inv_mul_le_iff₀ (neg_pos.2 hψ)]
      linarith [h₁ p hp, hdec p (ω p)]
    · rw [hval, inv_mul_eq_iff_eq_mul₀ (neg_pos.2 hψ).ne']
      constructor
      · intro h
        linarith [h₁ p hp, h p₀ h₀, hdec p (ω p)]
      · intro h q hq
        linarith [h₁ q hq, hdec p (ω p)]
  · rintro ⟨hne, f, hf, hF⟩
    have hval : ∀ p, (f.linear ∘ₗ LinearMap.fst ℝ E ℝ - LinearMap.snd ℝ E ℝ) (p, ω p) =
        f p - ω p - f 0 := fun p => by
      have := f.linearMap_vsub p 0
      simp only [vsub_eq_sub, sub_zero] at this
      simp [this]
      ring
    refine ⟨f.linear ∘ₗ LinearMap.fst ℝ E ℝ - LinearMap.snd ℝ E ℝ, by simp, fun p =>
      (hF p).trans (and_congr_right fun hp => ?_)⟩
    simp only [hval]
    constructor
    · intro h q hq
      linarith [hf q hq]
    · intro h
      obtain ⟨q, hq⟩ := hne ⟨p, hp⟩
      obtain ⟨hq, hq'⟩ := (hF q).1 hq
      linarith [hf p hp, h q hq]

/-- The value of an affine function at a combination of points. -/
theorem affine_sum (f : E →ᵃ[ℝ] ℝ) {C : Finset E} {w : E → ℝ} (hw : ∑ p ∈ C, w p = 1) :
    f (∑ p ∈ C, w p • p) = ∑ p ∈ C, w p * f p := by
  have h : ∀ x, f x = f.linear x + f 0 := fun x => by
    have := f.linearMap_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at this
    linarith
  rw [h, map_sum, Finset.sum_congr rfl fun p _ => congrArg (w p * ·) (h p)]
  simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw]

/-- An affine function that is at most the heights, but not below them at an inner point of the
lifted hull of `C`, takes them on `C`. -/
theorem eq_of_sum_le {f : E →ᵃ[ℝ] ℝ} {C : Finset E} (hf : ∀ p ∈ C, f p ≤ ω p) {w : E → ℝ}
    (hw : ∀ p ∈ C, 0 < w p) (hw1 : ∑ p ∈ C, w p = 1)
    (h : ∑ p ∈ C, w p * ω p ≤ f (∑ p ∈ C, w p • p)) : ∀ p ∈ C, f p = ω p := by
  rw [affine_sum f hw1] at h
  have h0 : ∑ p ∈ C, w p * (ω p - f p) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun p hp =>
      mul_nonneg (hw p hp).le (sub_nonneg.2 (hf p hp)))
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  intro p hp
  have := (Finset.sum_eq_zero_iff_of_nonneg fun p hp =>
    mul_nonneg (hw p hp).le (sub_nonneg.2 (hf p hp))).1 h0 p hp
  linarith [(mul_eq_zero.1 this).resolve_left (hw p hp).ne']

/-- A lower face is contained in every lower face whose relative interior it meets with its own. -/
theorem subset_of_mem_relint {C C' : Finset E} (hC : IsLowerFace A ω C)
    (hC' : IsLowerFace A ω C') {x : E} (hx : x ∈ relint C) (hx' : x ∈ relint C') : C ⊆ C' := by
  obtain ⟨-, f, hf, hC⟩ := isLowerFace_iff.1 hC
  obtain ⟨-, f', hf', hC'⟩ := isLowerFace_iff.1 hC'
  obtain ⟨w, hw, hw1, rfl⟩ := hx
  obtain ⟨w', hw', hw1', hx⟩ := hx'
  have h := eq_of_sum_le (fun p hp => hf' p ((hC p).1 hp).1) hw hw1 <| by
    calc ∑ p ∈ C, w p * ω p = f (∑ p ∈ C, w p • p) := by
          rw [affine_sum f hw1]
          exact Finset.sum_congr rfl fun p hp => by rw [((hC p).1 hp).2]
      _ ≤ f' (∑ p ∈ C, w p • p) := by
          rw [← hx, affine_sum f hw1', affine_sum f' hw1']
          refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hw' p hp).le
          exact (hf p ((hC' p).1 hp).1).trans_eq ((hC' p).1 hp).2.symm
  exact fun p hp => (hC' p).2 ⟨((hC p).1 hp).1, h p hp⟩

/-- **The lower faces of a lifted configuration form a polyhedral subdivision.** -/
theorem isPolyhedralSubdivision_lowerFaces (A : Finset E) (ω : E → ℝ) :
    IsPolyhedralSubdivision A {F | IsLowerFace A ω F} := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro C ⟨ψ, -, hC⟩ p hp
    exact ((hC p).1 hp).1
  · intro C hC ψ F hF
    obtain ⟨hne, f, hf, hC⟩ := isLowerFace_iff.1 hC
    refine isLowerFace_iff.2 ⟨fun hA => ?_, ?_⟩
    · obtain ⟨p, hp, hmax⟩ := C.exists_max_image ψ (hne hA)
      exact ⟨p, (hF p).2 ⟨hp, hmax⟩⟩
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · exact ⟨f, hf, fun p => by simpa [← hC] using hF p⟩
    obtain ⟨p₀, hp₀, hmax⟩ := C.exists_max_image ψ hCne
    obtain ⟨s, hs, hlt⟩ : ∃ s > (0 : ℝ), ∀ p ∈ A, p ∉ C → f p + s * (ψ p - ψ p₀) < ω p := by
      have : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ p ∈ A, p ∉ C →
          f p + s * (ψ p - ψ p₀) < ω p := by
        refine (Finset.eventually_all A).2 fun p hp => ?_
        by_cases hpC : p ∈ C
        · exact Filter.Eventually.of_forall fun _ h => absurd hpC h
        · have hlt : f p < ω p := (hf p hp).lt_of_ne fun h => hpC ((hC p).2 ⟨hp, h⟩)
          have hc : Continuous fun s : ℝ => f p + s * (ψ p - ψ p₀) := by fun_prop
          have h0 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), f p + s * (ψ p - ψ p₀) < ω p :=
            nhdsWithin_le_nhds ((hc.tendsto 0).eventually (eventually_lt_nhds (by simpa)))
          exact h0.mono fun _ h _ => h
      obtain ⟨s, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
      exact ⟨s, h2, h1⟩
    obtain ⟨f', hf'⟩ : ∃ f' : E →ᵃ[ℝ] ℝ, ∀ p, f' p = f p + s * (ψ p - ψ p₀) :=
      ⟨f + s • (ψ.toAffineMap - AffineMap.const ℝ E (ψ p₀)), fun p => by simp⟩
    refine ⟨f', fun p hp => ?_, fun p => ?_⟩
    · rw [hf']
      by_cases hpC : p ∈ C
      · rw [← ((hC p).1 hpC).2]
        nlinarith [hmax p hpC]
      · exact (hlt p hp hpC).le
    · rw [hF, hf']
      constructor
      · rintro ⟨hpC, h⟩
        rw [le_antisymm (hmax p hpC) (h p₀ hp₀), sub_self, mul_zero, add_zero]
        exact (hC p).1 hpC
      · rintro ⟨hp, h⟩
        have hpC : p ∈ C := by_contra fun hpC => (hlt p hp hpC).ne h
        rw [((hC p).1 hpC).2] at h
        have : ψ p = ψ p₀ := by nlinarith
        exact ⟨hpC, fun q hq => (hmax q hq).trans_eq this.symm⟩
  · intro x hx
    obtain ⟨F, ⟨f, hf, rfl, -⟩, hxF⟩ := exists_isLowerFacet_mem_convexHull A.finite_toSet ω hx
    have e : ((A.filter fun p => f p = ω p : Finset E) : Set E) =
        {p ∈ (A : Set E) | f p = ω p} := by
      simp
    refine Set.mem_biUnion (x := A.filter fun p => f p = ω p) (isLowerFace_iff.2
      ⟨fun _ => ?_, f, hf, fun p => Finset.mem_filter⟩) (e ▸ hxF)
    rw [← Finset.coe_nonempty, e]
    exact convexHull_nonempty_iff.1 ⟨x, hxF⟩
  · intro C hC C' hC' hne
    exact Set.disjoint_left.2 fun x hx hx' =>
      hne ((subset_of_mem_relint hC hC' hx hx').antisymm (subset_of_mem_relint hC' hC hx' hx))

/-- The lower facets are the lower faces of full dimension. -/
theorem isLowerFacet_iff {F : Set E} :
    IsLowerFacet (A : Set E) ω F ↔
      ∃ C, IsLowerFace A ω C ∧ (C : Set E) = F ∧ affineSpan ℝ F = affineSpan ℝ (A : Set E) := by
  classical
  constructor
  · rintro ⟨f, hf, rfl, hs⟩
    have e : ((A.filter fun p => f p = ω p : Finset E) : Set E) =
        {p ∈ (A : Set E) | f p = ω p} := by
      simp
    refine ⟨_, isLowerFace_iff.2 ⟨fun hA => ?_, f, hf, fun p => Finset.mem_filter⟩, e, hs⟩
    rw [← Finset.coe_nonempty, e, ← affineSpan_nonempty ℝ, hs, affineSpan_nonempty]
    exact hA
  · rintro ⟨C, hC, rfl, hs⟩
    obtain ⟨-, f, hf, hC⟩ := isLowerFace_iff.1 hC
    exact ⟨f, hf, Set.ext hC, hs⟩

/-- Every lower face lies in a lower facet. -/
theorem exists_isLowerFacet_superset {C : Finset E} (hC : IsLowerFace A ω C) (hne : C.Nonempty) :
    ∃ F, IsLowerFacet (A : Set E) ω F ∧ (C : Set E) ⊆ F := by
  obtain ⟨-, f, hf, hC⟩ := isLowerFace_iff.1 hC
  have hc : (0 : ℝ) < C.card := Nat.cast_pos.2 hne.card_pos
  have hw1 : ∑ p ∈ C, (C.card : ℝ)⁻¹ = 1 := by simp [hc.ne']
  have hx : ∑ p ∈ C, (C.card : ℝ)⁻¹ • p ∈ convexHull ℝ (A : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun p _ => (inv_pos.2 hc).le) hw1 fun p hp =>
      subset_convexHull ℝ _ ((hC p).1 hp).1
  obtain ⟨f', hf', hs, hle⟩ := exists_isLowerFacet_ge A.finite_toSet hx f hf
  refine ⟨_, ⟨f', hf', rfl, hs⟩, fun p hp => ⟨((hC p).1 hp).1, ?_⟩⟩
  refine eq_of_sum_le (w := fun _ => (C.card : ℝ)⁻¹) (fun p hp => hf' p ((hC p).1 hp).1)
    (fun _ _ => inv_pos.2 hc) hw1 (hle.trans' ?_) p hp
  rw [affine_sum f hw1]
  exact Finset.sum_le_sum fun p hp => by rw [((hC p).1 hp).2]

/-- **Regular triangulations are the regular polyhedral subdivisions into simplices**, given by
their cells of full dimension. -/
theorem isRegularTriangulation_iff (A : Finset E) (R : Set (Set E)) :
    Geometry.IsRegularTriangulation (A : Set E) R ↔
      ∃ 𝒮, IsRegularSubdivisionIntoSimplices A 𝒮 ∧
        R = {F | ∃ C ∈ 𝒮, (C : Set E) = F ∧ affineSpan ℝ F = affineSpan ℝ (A : Set E)} := by
  constructor
  · rintro ⟨-, ω, hω, rfl⟩
    refine ⟨_, ⟨⟨ω, rfl⟩, isPolyhedralSubdivision_lowerFaces A ω, fun C hC => ?_⟩,
      Set.ext fun F => isLowerFacet_iff⟩
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨F, hF, hCF⟩ := exists_isLowerFacet_superset hC hne
      exact (hω F hF).mono hCF
  · rintro ⟨𝒮, ⟨⟨ω, rfl⟩, -, hind⟩, rfl⟩
    refine ⟨A.finite_toSet, ω, fun F hF => ?_, Set.ext fun F => isLowerFacet_iff.symm⟩
    obtain ⟨C, hC, rfl, -⟩ := isLowerFacet_iff.1 hF
    exact hind C hC

section Intrinsic

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The intrinsic interior of a convex set contains the points between one of its points and a point
of the set. -/
theorem smul_sub_add_mem_intrinsicInterior {s : Set E} (hs : Convex ℝ s) {z y : E}
    (hz : z ∈ intrinsicInterior ℝ s) (hy : y ∈ s) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ε • (z - y) + y ∈ intrinsicInterior ℝ s := by
  obtain ⟨z, hz, rfl⟩ := mem_intrinsicInterior.1 hz
  have hyS := subset_affineSpan ℝ s hy
  let c (r : ℝ) (u : affineSpan ℝ s) : affineSpan ℝ s :=
    ⟨r • ((u : E) - y) + y, AffineSubspace.smul_vsub_vadd_mem _ r u.2 hyS hyS⟩
  have hc : Continuous (c ε⁻¹) := by fun_prop
  refine mem_intrinsicInterior.2 ⟨c ε z, mem_interior.2 ⟨c ε⁻¹ ⁻¹' interior ((↑) ⁻¹' s),
    fun u hu => ?_, isOpen_interior.preimage hc, ?_⟩, rfl⟩
  · have hu : c ε⁻¹ u ∈ ((↑) ⁻¹' s : Set (affineSpan ℝ s)) := interior_subset hu
    simpa [c, smul_smul, h0.ne'] using hs.add_smul_sub_mem hy hu ⟨h0.le, h1⟩
  · have : c ε⁻¹ (c ε z) = z := Subtype.ext (by simp [c, smul_smul, h0.ne'])
    rwa [mem_preimage, this]

/-- In a normed space of finite dimension the relative interior of the hull is Mathlib's intrinsic
interior. -/
theorem relint_eq_intrinsicInterior [FiniteDimensional ℝ E] (C : Finset E) :
    relint C = intrinsicInterior ℝ (convexHull ℝ (C : Set E)) := by
  have hH := convex_convexHull ℝ (C : Set E)
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨w, hw, hw1, rfl⟩ := hx
    have hC : C.Nonempty := Finset.nonempty_of_ne_empty fun h => by simp [h] at hw1
    obtain ⟨z, hz⟩ := (convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 hC)).intrinsicInterior hH
    obtain ⟨v, hv, hv1, rfl⟩ := Finset.mem_convexHull'.1 (intrinsicInterior_subset hz)
    obtain ⟨q, hq, hmin⟩ := C.exists_min_image w hC
    have hq0 := hw q hq
    have hq1 : w q ≤ 1 := hw1 ▸ Finset.single_le_sum (fun p hp => (hw p hp).le) hq
    have h1 : 0 < 1 - w q / 2 := by linarith
    have h := smul_sub_add_mem_intrinsicInterior hH hz (Finset.mem_convexHull'.2
      ⟨fun p => (1 - w q / 2)⁻¹ * (w p - w q / 2 * v p), fun p hp => ?_, ?_, rfl⟩)
      (half_pos hq0) (by linarith)
    · simp only [mul_smul, sub_smul, ← Finset.smul_sum, Finset.sum_sub_distrib] at h
      convert h using 1
      linear_combination (norm := module) (-1 : ℝ) • smul_inv_smul₀ h1.ne'
        (∑ p ∈ C, w p • p - (w q / 2) • ∑ p ∈ C, v p • p)
    · have := hv1 ▸ Finset.single_le_sum hv hp
      have := hmin p hp
      have := hv p hp
      have : 0 ≤ w p - w q / 2 * v p := by nlinarith
      positivity
    · rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hv1, mul_one,
        inv_mul_cancel₀ h1.ne']
  · have hC : C.Nonempty := Finset.coe_nonempty.1
      (convexHull_nonempty_iff.1 ⟨x, intrinsicInterior_subset hx⟩)
    have hc : (0 : ℝ) < C.card := Nat.cast_pos.2 hC.card_pos
    have hb : ∑ p ∈ C, (C.card : ℝ)⁻¹ • p ∈ convexHull ℝ (C : Set E) :=
      Finset.mem_convexHull'.2 ⟨_, fun _ _ => (inv_pos.2 hc).le, by simp [hc.ne'], rfl⟩
    obtain ⟨x, hxi, rfl⟩ := mem_intrinsicInterior.1 hx
    let c (r : ℝ) : affineSpan ℝ (convexHull ℝ (C : Set E)) := ⟨r • (x - _) + x,
      AffineSubspace.smul_vsub_vadd_mem _ r x.2 (subset_affineSpan ℝ _ hb) x.2⟩
    have h : ∀ᶠ r in nhdsWithin 0 (Ioi 0), c r ∈ ((↑) ⁻¹' convexHull ℝ (C : Set E) : Set _) :=
      nhdsWithin_le_nhds ((show Continuous c by fun_prop).continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.1 ((Subtype.ext (by simp [c]) : x = c 0) ▸ hxi)))
    obtain ⟨r, h, hr : 0 < r⟩ := (h.and self_mem_nhdsWithin).exists
    obtain ⟨v, hv, hv1, hvz⟩ := Finset.mem_convexHull'.1 h
    refine ⟨fun p => (1 + r)⁻¹ * (v p + r * (C.card : ℝ)⁻¹), fun p hp => ?_, ?_, ?_⟩
    · have := hv p hp
      positivity
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, hv1, Finset.sum_const, nsmul_eq_mul]
      field_simp
    · simp only [mul_smul, add_smul, ← Finset.smul_sum, Finset.sum_add_distrib, hvz]
      rw [inv_smul_eq_iff₀ (by positivity)]
      module

end Intrinsic

end Checks.RegularTriangulation
