/-
Piecewise-linear maps are affine on the polyhedra of a finite subdivision near every point.
-/
import Canon.Geometry.Manifold.GeometricStructure.Pseudogroup
import Canon.PL.Groupoid
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Piecewise-linear maps and polyhedra

A map between open subsets of `ℝⁿ` is usually called piecewise linear if every point of its domain
has a neighbourhood covered by finitely many convex polyhedra on each of which the map is affine.
The pseudogroup `PL.plGroupoid` asks instead that near every point each value is the value of one
of finitely many affine maps.  For continuous maps the two agree: a continuous choice between
affine maps can only change where two of them take the same value, and the hyperplanes in which
this happens cut the space into polyhedra.  The same holds in a half-space and in every other model
with corners.

## Main definitions

* `Checks.IsPolyhedralAt f x`: near `x` the map `f` is affine on the members of a finite cover by
  polyhedra.
* `Checks.IsPolyhedralIn I f x`: the same in the coordinates `I`.

## Main results

* `Checks.isAffineSelectionAt_iff_isPolyhedralIn`: the two notions of a piecewise-linear map agree.
* `Checks.mem_plGroupoid_iff_isPolyhedralIn`: the pseudogroup of local piecewise-linear
  homeomorphisms of a model with corners.
* `Checks.mem_plGroupoid_iff_isPolyhedralAt`: the pseudogroup for a vector space.
* `Checks.isPLManifold_iff_isPolyhedralAt`: manifolds with piecewise-linear transition functions.
-/

open Set Filter Topology PL
open scoped Manifold

namespace Checks

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]

/-- Near `x` the map `f` is affine on polyhedra in the coordinates `ι`: the coordinates of the
points of some neighbourhood of `x` are covered by finitely many convex polyhedra, and where they
lie in one of these `f` is an affine map of them. -/
def IsPolyhedralIn {X : Type*} [TopologicalSpace X] (ι : X → E) (f : X → F) (x : X) : Prop :=
  ∃ u ∈ 𝓝 x, ∃ S : Finset (Finset (E →ᵃ[ℝ] ℝ)), (∀ y ∈ u, ∃ s ∈ S, ι y ∈ affinePolyhedron s) ∧
    ∀ s ∈ S, ∃ a : E →ᵃ[ℝ] F, ∀ y ∈ u, ι y ∈ affinePolyhedron s → f y = a (ι y)

/-- Near `x` the map `f` is affine on polyhedra: some neighbourhood of `x` is covered by finitely
many convex polyhedra, and on the part of each of them in the neighbourhood `f` is affine. -/
def IsPolyhedralAt (f : E → F) (x : E) : Prop := IsPolyhedralIn id f x

/-- An affine function on a line, in terms of its values at two points. -/
theorem apply_lineMap_eq (g : E →ᵃ[ℝ] ℝ) (y z : E) (t : ℝ) :
    g (AffineMap.lineMap y z t) = (1 - t) * g y + t * g z := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]

/-- Finitely many affine functions, none of them zero, have a point where none vanishes. -/
theorem exists_forall_ne_zero (G : Finset (E →ᵃ[ℝ] ℝ)) (hG : ∀ g ∈ G, g ≠ 0) :
    ∃ z, ∀ g ∈ G, g z ≠ 0 := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert g G hg ih =>
    obtain ⟨z, hz⟩ := ih fun h hh => hG h (Finset.mem_insert_of_mem hh)
    obtain ⟨w, hw⟩ : ∃ w, g w ≠ 0 := by
      by_contra! h
      exact hG g (Finset.mem_insert_self g G) (AffineMap.ext h)
    -- on the line through `z` and `w` each of the functions vanishes at most once
    have hfin : ∀ h ∈ insert g G, {t : ℝ | h (AffineMap.lineMap z w t) = 0}.Finite := by
      intro h hh
      refine Set.Subsingleton.finite fun s hs t ht => ?_
      rw [mem_ofPred_eq, apply_lineMap_eq] at hs ht
      by_contra hst
      have h1 : (s - t) * (h w - h z) = 0 := by linarith
      have h2 : h w = h z := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hst))
      rw [h2, ← add_mul, sub_add_cancel, one_mul] at hs
      rcases Finset.mem_insert.1 hh with rfl | hh
      · exact hw (h2.trans hs)
      · exact hz h hh hs
    obtain ⟨t, ht⟩ := (Set.Finite.biUnion (insert g G).finite_toSet hfin).infinite_compl.nonempty
    exact ⟨_, fun h hh h0 => ht (mem_iUnion₂.2 ⟨h, hh, h0⟩)⟩

/-- On the line from `y` to a point where an affine function does not vanish, it does not vanish
near `y` either. -/
theorem eventually_lineMap_ne_zero {g : E →ᵃ[ℝ] ℝ} {z : E} (hz : g z ≠ 0) (y : E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g (AffineMap.lineMap y z t) ≠ 0 := by
  simp only [apply_lineMap_eq]
  by_cases hy : g y = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [hy, hz] using ne_of_gt (show (0 : ℝ) < t from ht)
  · have h : Continuous fun t : ℝ => (1 - t) * g y + t * g z := by fun_prop
    refine ((h.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_ne ?_
    simpa using hy

/-- On the part of a convex set with interior points in a convex open set a continuous choice
between finitely many affine maps is affine on the polyhedra of a finite cover. -/
theorem exists_polyhedra [FiniteDimensional ℝ E] {f : E → F} {u C : Set E} (hu : IsOpen u)
    (hc : Convex ℝ u) (hC : Convex ℝ C) (hi : (interior C).Nonempty) (hf : ContinuousOn f (u ∩ C))
    (A : Finset (E →ᵃ[ℝ] F)) (hA : ∀ y ∈ u ∩ C, ∃ a ∈ A, f y = a y) :
    ∃ S : Finset (Finset (E →ᵃ[ℝ] ℝ)), (∀ y ∈ C, ∃ s ∈ S, y ∈ affinePolyhedron s) ∧
      ∀ s ∈ S, ∃ a : E →ᵃ[ℝ] F, ∀ y ∈ u ∩ C, y ∈ affinePolyhedron s → f y = a y := by
  classical
  -- functions that vanish where two of the affine maps agree
  have hsep : ∀ p : (E →ᵃ[ℝ] F) × (E →ᵃ[ℝ] F), ∃ g : E →ᵃ[ℝ] ℝ, p.1 ≠ p.2 →
      g ≠ 0 ∧ ∀ y, p.1 y = p.2 y → g y = 0 := by
    rintro ⟨a, b⟩
    by_cases hab : a = b
    · exact ⟨0, fun h => absurd hab h⟩
    obtain ⟨x, hx⟩ : ∃ x, a x ≠ b x := by
      by_contra! h
      exact hab (AffineMap.ext h)
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.2 hx)
    refine ⟨(φ : F →ₗ[ℝ] ℝ).toAffineMap.comp (a - b), fun _ => ⟨fun h0 => hφ ?_, fun y hy => ?_⟩⟩
    · simpa using congrArg (fun k : E →ᵃ[ℝ] ℝ => k x) h0
    · simp [hy]
  choose γ hγ using hsep
  set G : Finset (E →ᵃ[ℝ] ℝ) := A.offDiag.image γ with hG
  have hGne : ∀ g ∈ G, g ≠ 0 := fun g hg => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hg
    exact (hγ p (Finset.mem_offDiag.1 hp).2.2).1
  -- the cells with interior points of `C`
  let ineq : Finset (E →ᵃ[ℝ] ℝ) → Finset (E →ᵃ[ℝ] ℝ) := fun T => T ∪ (G \ T).image fun g => -g
  have hineq : ∀ T ⊆ G, ∀ y, y ∈ affinePolyhedron (ineq T) ↔
      (∀ g ∈ T, 0 ≤ g y) ∧ ∀ g ∈ G \ T, g y ≤ 0 := fun T _ y => by
    simp only [affinePolyhedron, ineq, mem_ofPred_eq, Finset.mem_union, Finset.mem_image, or_imp,
      forall_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, AffineMap.coe_neg,
      Pi.neg_apply, Left.nonneg_neg_iff]
  let cell : Finset (E →ᵃ[ℝ] ℝ) → Set E := fun T =>
    {y | (∀ g ∈ T, 0 < g y) ∧ ∀ g ∈ G \ T, g y < 0} ∩ interior C
  have hline {y z : E} (hy : y ∈ C) (hz : z ∈ interior C) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
      AffineMap.lineMap y z t ∈ interior C :=
    hC.openSegment_self_interior_subset_interior hy hz
      ⟨1 - t, t, sub_pos.2 h1, h0, sub_add_cancel 1 t, (AffineMap.lineMap_apply_module y z t).symm⟩
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun _ h => h
  refine ⟨(G.powerset.filter fun T => (cell T).Nonempty).image ineq, fun y hyC => ?_,
    fun s hs => ?_⟩
  · -- every point lies in the closure of a cell: move it a little towards a general point
    obtain ⟨z, hz, hzC⟩ : ∃ z, (∀ g ∈ G, g z ≠ 0) ∧ z ∈ interior C := by
      obtain ⟨z, hz⟩ := exists_forall_ne_zero G hGne
      obtain ⟨w, hw⟩ := hi
      have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), AffineMap.lineMap w z t ∈ interior C := by
        have h : Continuous fun t : ℝ => AffineMap.lineMap w z t := AffineMap.lineMap_continuous
        refine ((h.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (isOpen_interior.mem_nhds ?_)
        simpa using hw
      obtain ⟨t, ht, ht'⟩ := (((Filter.eventually_all_finset G).2 fun g hg =>
        eventually_lineMap_ne_zero (hz g hg) w).and hmem).exists
      exact ⟨_, ht, ht'⟩
    let T := G.filter fun g => 0 < g y ∨ g y = 0 ∧ 0 < g z
    have hT : T ⊆ G := Finset.filter_subset _ _
    refine ⟨ineq T, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT, ?_⟩),
      (hineq T hT y).2 ⟨fun g hg => ?_, fun g hg => ?_⟩⟩
    · have key : ∀ g ∈ G, ∀ᶠ t in 𝓝[>] (0 : ℝ), (g ∈ T → 0 < g (AffineMap.lineMap y z t)) ∧
          (g ∉ T → g (AffineMap.lineMap y z t) < 0) := by
        intro g hg
        have hcont : Tendsto (fun t : ℝ => g (AffineMap.lineMap y z t)) (𝓝[>] 0) (𝓝 (g y)) := by
          have : Continuous fun t : ℝ => g (AffineMap.lineMap y z t) := by
            simp only [apply_lineMap_eq]
            fun_prop
          have h := this.tendsto 0
          rw [AffineMap.lineMap_apply_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        have hmem : g ∈ T ↔ 0 < g y ∨ g y = 0 ∧ 0 < g z := by simp [T, hg]
        rcases lt_trichotomy (g y) 0 with h | h | h
        · filter_upwards [hcont.eventually (gt_mem_nhds h)] with t ht
          exact ⟨fun hgT => absurd (hmem.1 hgT) (by simp [h.not_gt, h.ne]), fun _ => ht⟩
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : (0 : ℝ) < t := ht
          rw [apply_lineMap_eq, h, mul_zero, zero_add]
          refine ⟨fun hgT => mul_pos ht' ?_, fun hgT => mul_neg_of_pos_of_neg ht' ?_⟩
          · simpa [h] using hmem.1 hgT
          · refine lt_of_le_of_ne (not_lt.1 fun h0 => hgT (hmem.2 (Or.inr ⟨h, h0⟩))) (hz g hg)
        · filter_upwards [hcont.eventually (lt_mem_nhds h)] with t ht
          exact ⟨fun _ => ht, fun hgT => absurd (hmem.2 (Or.inl h)) hgT⟩
      obtain ⟨t, ht, ht0, ht1⟩ := (((Filter.eventually_all_finset G).2 key).and hsmall).exists
      exact ⟨_, ⟨fun g hg => (ht g (hT hg)).1 hg, fun g hg =>
        (ht g (Finset.mem_sdiff.1 hg).1).2 (Finset.mem_sdiff.1 hg).2⟩, hline hyC hzC ht0 ht1⟩
    · rcases (Finset.mem_filter.1 hg).2 with h | h
      exacts [h.le, h.1.ge]
    · obtain ⟨hgG, hgT⟩ := Finset.mem_sdiff.1 hg
      exact not_lt.1 fun h => hgT (Finset.mem_filter.2 ⟨hgG, Or.inl h⟩)
  · obtain ⟨T, hT', rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨hT, z, hz⟩ := Finset.mem_filter.1 hT'
    rw [Finset.mem_powerset] at hT
    -- points of the polyhedron are limits of points of the cell
    have hseg : ∀ y ∈ C, y ∈ affinePolyhedron (ineq T) → ∀ w ∈ cell T,
        openSegment ℝ y w ⊆ cell T := by
      rintro y hyC hy w hw x hx
      refine ⟨?_, hC.openSegment_self_interior_subset_interior hyC hw.2 hx⟩
      obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hx
      obtain ⟨h1, h2⟩ := (hineq T hT y).1 hy
      refine ⟨fun g hg => ?_, fun g hg => ?_⟩ <;> rw [Convex.combo_affine_apply hpq]
      · have := mul_pos hq (hw.1.1 g hg)
        have := mul_nonneg hp.le (h1 g hg)
        simp only [smul_eq_mul]
        linarith
      · have := mul_neg_of_pos_of_neg hq (hw.1.2 g hg)
        have := mul_nonpos_of_nonneg_of_nonpos hp.le (h2 g hg)
        simp only [smul_eq_mul]
        linarith
    have hsub : cell T ⊆ affinePolyhedron (ineq T) := fun y hy =>
      (hineq T hT y).2 ⟨fun g hg => (hy.1.1 g hg).le, fun g hg => (hy.1.2 g hg).le⟩
    have hclosure : ∀ y ∈ u ∩ C, y ∈ affinePolyhedron (ineq T) → y ∈ closure (u ∩ cell T) := by
      intro y hyu hy
      have h1 : y ∈ closure (openSegment ℝ y z) :=
        segment_subset_closure_openSegment (left_mem_segment ℝ y z)
      exact hu.inter_closure ⟨hyu.1, closure_mono (hseg y hyu.2 hy z hz) h1⟩
    have hcell : u ∩ cell T ⊆ u ∩ C := fun y hy => ⟨hy.1, interior_subset hy.2.2⟩
    by_cases hne : (u ∩ cell T).Nonempty
    · obtain ⟨w, hwu, hw⟩ := hne
      obtain ⟨a, ha, haw⟩ := hA w (hcell ⟨hwu, hw⟩)
      -- on the cell the choice cannot change
      have hconv : Convex ℝ (u ∩ cell T) := by
        refine hc.inter fun y hy y' hy' p q hp hq hpq => ?_
        rcases hp.eq_or_lt with rfl | hp
        · rw [zero_add] at hpq
          simpa [hpq] using hy'
        rcases hq.eq_or_lt with rfl | hq
        · rw [add_zero] at hpq
          simpa [hpq] using hy
        exact hseg y (interior_subset hy.2) (hsub hy) y' hy' ⟨p, q, hp, hq, hpq, rfl⟩
      have : PreconnectedSpace ↥(u ∩ cell T) :=
        isPreconnected_iff_preconnectedSpace.1 hconv.isPreconnected
      have hfc : Continuous fun y : ↥(u ∩ cell T) => f y :=
        continuousOn_iff_continuous_domRestrict.1 (hf.mono hcell)
      have hbc : ∀ b : E →ᵃ[ℝ] F, Continuous fun y : ↥(u ∩ cell T) => b y := fun b =>
        (AffineMap.continuous_of_finiteDimensional b).comp continuous_subtype_val
      have hclopen : IsClopen {y : ↥(u ∩ cell T) | f y = a y} := by
        refine ⟨isClosed_eq hfc (hbc a), ?_⟩
        have : {y : ↥(u ∩ cell T) | f y = a y}ᶜ =
            ⋃ b ∈ A.erase a, {y : ↥(u ∩ cell T) | f y = b y} := by
          ext y
          simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
          refine ⟨fun h => ?_, ?_⟩
          · obtain ⟨b, hb, hby⟩ := hA y (hcell y.2)
            exact ⟨b, Finset.mem_erase.2 ⟨fun e => h (e ▸ hby), hb⟩, hby⟩
          · rintro ⟨b, hb, hby⟩ hay
            obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb
            have h0 := (hγ (b, a) hba).2 y (hby.symm.trans hay)
            have hmem : γ (b, a) ∈ G :=
              Finset.mem_image_of_mem _ (Finset.mem_offDiag.2 ⟨hb, ha, hba⟩)
            by_cases hgT : γ (b, a) ∈ T
            · exact (y.2.2.1.1 _ hgT).ne' h0
            · exact (y.2.2.1.2 _ (Finset.mem_sdiff.2 ⟨hmem, hgT⟩)).ne h0
        rw [← isClosed_compl_iff, this]
        exact (A.erase a).finite_toSet.isClosed_biUnion fun b _ => isClosed_eq hfc (hbc b)
      have huniv : ∀ y ∈ u ∩ cell T, f y = a y := fun y hy => by
        have h := hclopen.eq_univ ⟨⟨w, hwu, hw⟩, haw⟩
        exact (h ▸ mem_univ (⟨y, hy⟩ : ↥(u ∩ cell T)) : _ ∈ {y : ↥(u ∩ cell T) | f y = a y})
      refine ⟨a, fun y hyu hy => ?_⟩
      exact Set.EqOn.of_subset_closure (s := u ∩ cell T) (t := u ∩ C ∩ affinePolyhedron (ineq T))
        huniv (hf.mono inter_subset_left)
        (AffineMap.continuous_of_finiteDimensional a).continuousOn
        (fun x hx => ⟨hcell hx, hsub hx.2⟩) (fun x hx => hclosure x hx.1 hx.2) ⟨hyu, hy⟩
    · refine ⟨0, fun y hyu hy => absurd (hclosure y hyu hy) ?_⟩
      rw [not_nonempty_iff_eq_empty.1 hne, closure_empty]
      exact notMem_empty y

/-- **The two notions of a piecewise-linear map agree.** On a model with corners, a map that is
continuous near `x` is, near `x`, a choice between finitely many affine maps of the coordinates
exactly if it is affine on polyhedra there. -/
theorem isAffineSelectionAt_iff_isPolyhedralIn [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H)
    {f : H → F} {x : H} (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    IsAffineSelectionAt I f x ↔ IsPolyhedralIn I f x := by
  classical
  constructor
  · rintro ⟨u, hu, A, hA⟩
    have hI : I.symm ⁻¹' (u ∩ {y | ContinuousAt f y}) ∈ 𝓝 (I x) :=
      I.continuous_symm.continuousAt (by rw [I.left_inv]; exact inter_mem hu hf)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hI
    obtain ⟨S, hS, h⟩ := exists_polyhedra (f := f ∘ I.symm) Metric.isOpen_ball (convex_ball (I x) r)
      I.convex_range I.nonempty_interior
      (fun y hy => ((hball hy.1).2.comp I.continuous_symm.continuousAt).continuousWithinAt) A
      fun y hy => by simpa [I.right_inv hy.2] using hA _ (hball hy.1).1
    refine ⟨_, I.continuous.continuousAt (Metric.ball_mem_nhds (I x) hr), S,
      fun y _ => hS _ (mem_range_self y), fun s hs => ?_⟩
    obtain ⟨a, ha⟩ := h s hs
    exact ⟨a, fun y hy hys => by simpa using ha _ ⟨hy, mem_range_self y⟩ hys⟩
  · rintro ⟨u, hu, S, hS, h⟩
    choose! a ha using h
    refine ⟨u, hu, S.image a, fun y hy => ?_⟩
    obtain ⟨s, hs, hys⟩ := hS y hy
    exact ⟨a s, Finset.mem_image_of_mem a hs, ha s hs y hy hys⟩

/-- The same for a map between vector spaces. -/
theorem isAffineSelectionAt_iff_isPolyhedralAt [FiniteDimensional ℝ E] {f : E → F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    IsAffineSelectionAt id f x ↔ IsPolyhedralAt f x :=
  isAffineSelectionAt_iff_isPolyhedralIn 𝓘(ℝ, E) hf

/-- A local homeomorphism of a model with corners belongs to the piecewise-linear pseudogroup
exactly if it and its inverse are affine on polyhedra near every point. -/
theorem mem_plGroupoid_iff_isPolyhedralIn [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    {e : OpenPartialHomeomorph H H} :
    e ∈ plGroupoid I ↔ (∀ x ∈ e.source, IsPolyhedralIn I (I ∘ e) x) ∧
      ∀ x ∈ e.target, IsPolyhedralIn I (I ∘ e.symm) x :=
  and_congr
    (forall₂_congr fun x hx => isAffineSelectionAt_iff_isPolyhedralIn I <| by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
        using I.continuousAt.comp (e.continuousAt hy))
    (forall₂_congr fun x hx => isAffineSelectionAt_iff_isPolyhedralIn I <| by
      filter_upwards [e.open_target.mem_nhds hx] with y hy
        using I.continuousAt.comp (e.symm.continuousAt hy))

/-- A local homeomorphism of a vector space belongs to the piecewise-linear pseudogroup exactly if
it and its inverse are affine on polyhedra near every point. -/
theorem mem_plGroupoid_iff_isPolyhedralAt [FiniteDimensional ℝ E]
    {e : OpenPartialHomeomorph E E} :
    e ∈ plGroupoid 𝓘(ℝ, E) ↔ (∀ x ∈ e.source, IsPolyhedralAt e x) ∧
      ∀ x ∈ e.target, IsPolyhedralAt e.symm x :=
  mem_plGroupoid_iff_isPolyhedralIn

/-- **Piecewise-linear manifolds.** A space covered with charts into `E` is a piecewise-linear
manifold exactly if the transition functions between its charts are affine on polyhedra near every
point. -/
theorem isPLManifold_iff_isPolyhedralAt [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] :
    IsPLManifold 𝓘(ℝ, E) M ↔ ∀ e ∈ atlas E M, ∀ e' ∈ atlas E M,
      ∀ x ∈ (e.symm ≫ₕ e').source, IsPolyhedralAt (e.symm ≫ₕ e') x := by
  refine ⟨fun h e he e' he' => (mem_plGroupoid_iff_isPolyhedralAt.1 (h.compatible he he')).1,
    fun h => { compatible := ?_ }⟩
  intro e e' he he'
  refine mem_plGroupoid_iff_isPolyhedralAt.2 ⟨h e he e' he', ?_⟩
  have hs : (e.symm ≫ₕ e').symm = e'.symm ≫ₕ e := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  intro x hx
  rw [← OpenPartialHomeomorph.symm_source, hs] at hx
  rw [hs]
  exact h e' he' e he x hx

end Checks
