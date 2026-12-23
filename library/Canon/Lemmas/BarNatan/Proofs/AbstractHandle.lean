/-
The abstract cobordism that underlies a handle on a strand.
-/
import Canon.Lemmas.BarNatan.DiskCob3l.Forget
import Canon.Lemmas.BarNatan.MarkedComponent.Dots
import Canon.Lemmas.BarNatan.Proofs.AbstractDiscs
import Canon.Lemmas.BarNatan.Proofs.StrandMerge

/-!
# The abstract cobordism that underlies a handle on a strand

A circle that splits off a strand and merges with it again is a handle on the curtain over the
strand.

## Main results

* `BarNatan.DiskCob3.AddsDisc.underlying_merge`: the underlying abstract cobordism.
* `BarNatan.DiskCob3l.forget_map_split_comp_merge`: the same modulo the local relations.
-/

open Set Metric Filter Topology

noncomputable section

namespace BarNatan

namespace Reading

open Underlying (component eq_of_mem_pieces)

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C A : Set (ℂ × ℝ)} {O O' : BarNatan.Smoothing k}
  {l : O.Loop → Set ℂ} {l' : O'.Loop → Set ℂ} {X : Cobordism O O'}

/-- Two ports on a connected part of the surface are on one component. -/
theorem IsUnderlying.rel_of_isPreconnected (hX : IsUnderlying b l l' C X) (hS : IsReading b S O l)
    (hS' : IsReading b S' O' l') (hC : IsSurface b S S' C) (hA : IsPreconnected A)
    (hAC : A ⊆ C) {x y : Port O O'} {p q : ℂ × ℝ} (hp : p ∈ A)
    (hpx : p ∈ component C (edge b l l' x)) (hq : q ∈ A) (hqy : q ∈ component C (edge b l l' y)) :
    X.rel.r x y := by
  have h1 := component_edge_mem_pieces hS hS' hC
  refine (hX.rel_iff x y).2 (eq_of_mem_pieces (x := q) (h1 x) (h1 y) ?_ hqy)
  rw [eq_of_mem_pieces (h1 x) ⟨p, hAC hp, rfl⟩ hpx (mem_connectedComponentIn (hAC hp))]
  exact hA.subset_connectedComponentIn hp hAC hq

end Reading

namespace DiskCob3

/-! ### The merging surface -/

theorem mem_frontier_mergeSolid {w : ℂ} {t : ℝ} (h : (w, t) ∈ mergeSolid)
    (hre : w.re ∈ Icc (-2) (-1)) (him : w.im = 1) : (w, t) ∈ frontier mergeSolid := by
  refine ⟨subset_closure h, fun hi => ?_⟩
  have h1 : Tendsto (fun s : ℝ => (w + s * (1 + Complex.I), t)) (𝓝[>] 0) (𝓝 (w, t)) := by
    have : Continuous fun s : ℝ => (w + s * (1 + Complex.I), t) := by fun_prop
    have h2 := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0, hs1⟩ := ((h1.eventually_mem (mem_interior_iff_mem_nhds.1 hi)).and
    (Ioo_mem_nhdsGT (one_pos (α := ℝ)))).exists
  have h3 : (w + s * (1 + Complex.I)).re = w.re + s := by simp
  have h4 : (w + s * (1 + Complex.I)).im = 1 + s := by simp [him]
  simp only [mergeSolid, windowSolid, sides, square, mem_union, mem_prod, Complex.mem_reProdIm, h3,
    h4, mem_Icc, mem_Iic, mem_Ici, mem_univ, and_true] at hs
  grind

/-- The circle and the strand are connected on the merging surface. -/
theorem exists_isPreconnected_mergeSolid : ∃ A ⊆ frontier mergeSolid, IsPreconnected A ∧
    (∀ p ∈ A, p.2 ∈ Icc (0 : ℝ) 1) ∧ ((⟨-1, 1⟩ : ℂ), (1 : ℝ)) ∈ A ∧
      ((⟨-2, 1⟩ : ℂ), (1 : ℝ)) ∈ A := by
  let f : ℝ × ℝ → ℂ × ℝ := fun p => (⟨p.1, 1⟩, p.2)
  have hf : Continuous f := by
    have : f = fun p => ((p.1 : ℂ) + Complex.I, p.2) :=
      funext fun p => Prod.ext (Complex.ext (by simp [f]) (by simp [f])) rfl
    rw [this]
    fun_prop
  let A : Set (ℝ × ℝ) := {-1} ×ˢ Icc (3 / 4) 1 ∪ Icc (-2) (-1) ×ˢ {3 / 4} ∪ {-2} ×ˢ Icc (3 / 4) 1
  have hA : IsPreconnected A := by
    refine IsPreconnected.union (-2, 3 / 4) (Or.inr ⟨?_, rfl⟩) ⟨rfl, ?_⟩
      (IsPreconnected.union (-1, 3 / 4) ⟨rfl, ?_⟩ ⟨?_, rfl⟩
        (isPreconnected_singleton.prod isPreconnected_Icc)
        (isPreconnected_Icc.prod isPreconnected_singleton))
      (isPreconnected_singleton.prod isPreconnected_Icc) <;> norm_num
  refine ⟨f '' A, ?_, hA.image f hf.continuousOn, ?_, ⟨(-1, 1), Or.inl (Or.inl ⟨rfl, ?_⟩), rfl⟩,
    ⟨(-2, 1), Or.inr ⟨rfl, ?_⟩, rfl⟩⟩
  · rintro _ ⟨⟨x, t⟩, hx, rfl⟩
    simp only [A, mem_union, mem_prod, mem_singleton_iff, mem_Icc] at hx
    refine mem_frontier_mergeSolid ?_ ?_ rfl
    · simp only [mergeSolid, windowSolid, sides, square, mem_union, mem_prod,
        Complex.mem_reProdIm, mem_Icc, mem_Iic, mem_Ici, mem_univ, and_true]
      grind
    · change x ∈ Icc (-2) (-1)
      rw [mem_Icc]
      grind
  · rintro _ ⟨⟨x, t⟩, hx, rfl⟩
    simp only [A, mem_union, mem_prod, mem_singleton_iff, mem_Icc] at hx
    change t ∈ Icc (0 : ℝ) 1
    rw [mem_Icc]
    grind
  · norm_num
  · norm_num

/-- The circle and the strand are connected on the merging surface. -/
theorem IsWindow.exists_isPreconnected {S D : Set ℂ} {φ : ℂ → ℂ} (hφ : IsWindow S D φ) :
    ∃ A ⊆ windowSurface S φ mergeSolid, IsPreconnected A ∧ ∃ x ∈ frontier D,
      (x, (1 : ℝ)) ∈ A ∧ (φ ⟨-2, 1⟩, (1 : ℝ)) ∈ A := by
  obtain ⟨A, hA, hAc, hA1, h1, h2⟩ := exists_isPreconnected_mergeSolid
  refine ⟨Prod.map φ id '' A, ?_, hAc.image (Prod.map φ id)
    (hφ.isOpenEmbedding.continuous.prodMap continuous_id).continuousOn, φ ⟨-1, 1⟩, ?_,
    mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩
  · rintro _ ⟨⟨w, t⟩, hw, rfl⟩
    exact (apply_mem_windowSurface hφ.injective).2 ⟨hA1 _ hw, hA hw⟩
  · rw [hφ.apply_mem_frontier_iff, square, Complex.frontier_reProdIm, frontier_Icc (by norm_num)]
    exact Or.inr (by simp [Complex.mem_reProdIm])

open CategoryTheory

variable {k : ℕ} {S T : DiskCob3 (circlePoints k)} {O : BarNatan.Smoothing k}
  {c : O.Loop → Set ℂ} {D : Set ℂ} {φ : ℂ → ℂ}

/-- **A circle that splits off a strand and merges with it again** is a handle on the strand. -/
theorem AddsDisc.underlying_merge (h : AddsDisc S T D) (hφ : IsWindow S.curve D φ)
    (hS : S.IsReading O c) (hSc : S.IsCircleFree) {j : Fin k}
    (hj : φ ⟨-2, 1⟩ ∈ connectedComponentIn S.curve (boundaryPoint k j)) :
    underlying hS hS ((h.isCobordism_merge hφ).reverse.stack (h.isCobordism_merge hφ)) =
      (Cobordism.id O).join (Sum.inl j) (Sum.inl j) := by
  have := hSc.isEmpty_loop hS
  have hT := h.isReading hS
  have hC := h.isCobordism_merge hφ
  obtain ⟨A, hA, hAc, x, hx, h1, h2⟩ := hφ.exists_isPreconnected
  have hj' := connectedComponentIn_mono (boundaryPoint k j) (h.curve_eq ▸ subset_union_left) hj
  rw [underlying_stack hS hT hS]
  refine Cobordism.comp_eq_join ?_ ?_ ?_ ?_
  · rw [← IsDiscs.underlying_eq ((homMk_eq_discs S.finite h.isCobordism_death).1
      (h.death_eq_discs hSc)) hT hS h.isCobordism_death]
    refine underlying_comp_eq_id hS hT ?_
    have h3 := congrArg reverse (h.birth_comp_merge hφ)
    rwa [reverse_comp, reverse_id, h.reverse_birth] at h3
  · rw [← IsDiscs.underlying_eq ((homMk_eq_discs S.finite h.isCobordism_birth).1
      (h.birth_eq_discs hSc)) hS hT h.isCobordism_birth]
    exact underlying_comp_eq_id hS hT (h.birth_comp_merge hφ)
  · refine (isUnderlying_underlying hS hT hC.reverse).rel_of_isPreconnected hS hT
      hC.reverse.isSurface (A := flip ⁻¹' A) ?_ (preimage_mono hA) (p := (x, 0)) ?_
      (Reading.part_prod_subset_lower hS hT hC.reverse.isSurface (Sum.inr (O.newLoop 0))
        ⟨hx, rfl⟩) (q := (φ ⟨-2, 1⟩, 0)) ?_
      (Reading.part_prod_subset_lower hS hT hC.reverse.isSurface (Sum.inl j) ⟨hj', rfl⟩)
    · rw [← flip.image_symm]
      exact hAc.image _ flip.symm.continuous.continuousOn
    · rwa [mem_preimage, flip_apply, sub_zero]
    · rwa [mem_preimage, flip_apply, sub_zero]
  · exact (isUnderlying_underlying hT hS hC).rel_of_isPreconnected hT hS hC.isSurface hAc hA h1
      (Reading.part_prod_subset_upper hT hS hC.isSurface (Sum.inr (O.newLoop 0)) ⟨hx, rfl⟩) h2
      (Reading.part_prod_subset_upper hT hS hC.isSurface (Sum.inl j) ⟨hj', rfl⟩)

end DiskCob3

namespace DiskCob3l

open CategoryTheory DiskCob3

variable {k : ℕ} {S T : DiskCob3 (circlePoints k)} {D : Set ℂ} {g : ℂ ≃ₜ ℂ}

/-- **A handle on a strand**, as an abstract cobordism modulo the local relations. -/
theorem forget_map_split_comp_merge (h : AddsDisc S T D) (hg : IsStrand S g)
    (hD : D ⊆ g '' ball 0 1) (hS : S.IsCircleFree) {j : Fin k}
    (hj : g 0 ∈ connectedComponentIn S.curve (boundaryPoint k j)) :
    (forget k).map (split g h ≫ merge g h) =
      Cob3l.tube (O := S.type) (Sum.inl j) (Sum.inl j) := by
  obtain ⟨φ, hφ, hφg, h1, h2⟩ := exists_merge_eq_map h hg hD
  have h3 : φ ⟨-2, 1⟩ ∈ connectedComponentIn S.curve (boundaryPoint k j) := by
    obtain ⟨w, hw, hw'⟩ := hφg (mem_range_self ⟨-2, 1⟩)
    have h4 : ∀ v ∈ ball (0 : ℂ) 1, g v ∈ S.curve ↔ v.im = 0 := fun v hv =>
      hg.mem_iff v (ball_subset_closedBall hv)
    have h5 : w.im = 0 := (h4 w hw).1 (hw' ▸ (hφ.mem_iff _).2 (by simp))
    have h6 : _root_.IsPreconnected (g '' (ball 0 1 ∩ {v | v.im = 0})) :=
      (((convex_ball (0 : ℂ) 1).inter
        (convex_hyperplane Complex.imLm.isLinear 0)).isPreconnected).image g
          g.continuous.continuousOn
    rw [connectedComponentIn_eq hj, ← hw']
    exact h6.subset_connectedComponentIn (mem_image_of_mem g ⟨mem_ball_self one_pos, rfl⟩)
      (image_subset_iff.2 fun v hv => (h4 v hv.1).2 hv.2) (mem_image_of_mem g ⟨hw, h5⟩)
  rw [h1, h2, ← Functor.map_comp]
  have h4 := h.underlying_merge hφ (isReading_type S) hS h3
  exact (forget_map_homMk _).trans (congrArg Cob3l.homMk h4)

end DiskCob3l

end BarNatan

end
