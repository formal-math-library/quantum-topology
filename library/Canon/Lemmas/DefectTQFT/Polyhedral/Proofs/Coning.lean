/-
Disjoint unions of triangulations, and cones over balls: refinements and strata.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Pullback
import Canon.Lemmas.DefectTQFT.Polyhedral.Refinement
import Canon.Lemmas.Triangulation.ConedBalls
import Canon.Lemmas.Triangulation.FundamentalClassMap

/-!
# Refinements and strata under disjoint unions and cones

If the open simplices of two triangulations lie in strata, then so do those of their disjoint union,
which refines its parts.  A triangulation that extends a given one over balls by cones refines it,
and its open simplices lie in strata if the given ones do and the strata contain the radii of the
balls.

## Main results

* `TriangulationB.refines_of_symm_apply`: a triangulation refines those of its subcomplexes.
* `TriangulationB.InStrata.sum`, `TriangulationB.refines_inl`, `TriangulationB.refines_inr`
* `TriangulationB.IsConing.inStrata`, `TriangulationB.IsConing.refines`
-/

open Set Function Metric Topology AbstractSimplicialComplex

universe u

namespace TriangulationB

section Points

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- A point has a coordinate. -/
theorem exists_symm_apply_ne_zero (x : X) : ∃ v, (T.toHomeomorph.symm x).1 v ≠ 0 := by
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((T.complex.realization_subset_stdSimplex (T.toHomeomorph.symm x).2).2.trans_ne one_ne_zero)
  exact ⟨v, hv⟩

/-- The points of an open simplex. -/
theorem mem_openSimplex_iff {s : Finset (Fin T.numVertices)} {x : X} :
    (T.toHomeomorph.symm x).1 ∈ openSimplex s ↔ ∀ v, v ∈ s ↔ (T.toHomeomorph.symm x).1 v ≠ 0 := by
  have hx := T.complex.realization_subset_stdSimplex (T.toHomeomorph.symm x).2
  refine ⟨fun h v => ⟨fun hv => (h.2.1 v hv).ne', fun hv => by_contra fun hs => hv (h.1 v hs)⟩,
    fun h => Canon.mem_openSimplex_of_mem_closedFace ⟨hx, fun v hv => by_contra fun h0 =>
      hv ((h v).2 h0)⟩ fun v hv => (hx.1 v).lt_of_ne' ((h v).1 hv)⟩

/-- An open simplex has a point. -/
theorem exists_mem_openSimplex {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    ∃ x, (T.toHomeomorph.symm x).1 ∈ openSimplex s := by
  obtain ⟨β, hβ⟩ := ComplementaryLemmas.SConstructible.nonempty_openSimplex (T.nonempty_of_mem s hs)
  exact ⟨T.toHomeomorph ⟨β, mem_iUnion₂.2 ⟨s, hs, Canon.openSimplex_subset_closedFace s hβ⟩⟩,
    mem_of_eq_of_mem (congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)) hβ⟩

variable {s : Finset (Fin T.numVertices)}

/-- An open simplex as a subset of the realisation. -/
theorem image_val_preimage_openSimplex (hs : s ∈ T.faces) :
    (Subtype.val '' (Subtype.val ⁻¹' openSimplex s : Set T.complex.stdRealization)) =
      openSimplex s := by
  rw [Subtype.image_preimage_coe, inter_eq_right]
  exact fun x hx => mem_iUnion₂.2 ⟨s, hs, Canon.openSimplex_subset_closedFace s hx⟩

/-- The open simplices are connected. -/
theorem isPreconnected_openSimplex (hs : s ∈ T.faces) :
    IsPreconnected {x | (T.toHomeomorph.symm x).1 ∈ openSimplex s} := by
  refine T.toHomeomorph.symm.isPreconnected_preimage (s := Subtype.val ⁻¹' openSimplex s) |>.2 ?_
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  exact (T.image_val_preimage_openSimplex hs).symm ▸
    (ComplementaryLemmas.SConstructible.convex_openSimplex s).isPreconnected

/-- The closed simplices are the closures of the open ones. -/
theorem mem_closure_openSimplex (hs : s ∈ T.faces) {y : X}
    (hy : ∀ v, v ∉ s → (T.toHomeomorph.symm y).1 v = 0) :
    y ∈ closure {x | (T.toHomeomorph.symm x).1 ∈ openSimplex s} := by
  change y ∈ closure (T.toHomeomorph.symm ⁻¹' (Subtype.val ⁻¹' openSimplex s))
  rw [← T.toHomeomorph.symm.preimage_closure, mem_preimage, closure_subtype]
  refine (T.image_val_preimage_openSimplex hs).symm ▸ ?_
  rw [Canon.closure_openSimplex (T.nonempty_of_mem s hs)]
  exact ⟨T.complex.realization_subset_stdSimplex (T.toHomeomorph.symm y).2, hy⟩

/-- A closed set is a subcomplex if it contains each open simplex that it meets. -/
theorem mem_of_isClosed {A : Set X} (hA : IsClosed A)
    (h : ∀ s ∈ T.faces, ∀ x ∈ A, (T.toHomeomorph.symm x).1 ∈ openSimplex s →
      ∀ y, (T.toHomeomorph.symm y).1 ∈ openSimplex s → y ∈ A)
    {x y : X} (hxy : ∀ v, (T.toHomeomorph.symm x).1 v = 0 → (T.toHomeomorph.symm y).1 v = 0)
    (hx : x ∈ A) : y ∈ A := by
  obtain ⟨s, hs, hxs⟩ := Canon.exists_mem_openSimplex (K := T.complex) (T.toHomeomorph.symm x).2
  exact closure_minimal (fun z hz => h s hs x hx hxs z hz) hA
    (T.mem_closure_openSimplex hs fun v hv => hxy v (hxs.1 v hv))

end Points

/-- A triangulation refines one of a subcomplex. -/
theorem refines_of_symm_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {j : Y → X}
    {T : TriangulationB X} {T' : TriangulationB Y}
    (e : Fin T'.numVertices → Fin T.numVertices)
    (he : ∀ y a, (T.toHomeomorph.symm (j y)).1 (e a) = (T'.toHomeomorph.symm y).1 a)
    (hj : ∀ x, x ∈ range j ↔ ∀ v ∉ range e, (T.toHomeomorph.symm x).1 v = 0) :
    Refines j T T' := by
  classical
  refine ⟨fun v a => if e a = v then 1 else 0, fun s hs => ?_⟩
  by_cases hc : ∃ v ∈ s, v ∉ range e
  · obtain ⟨v, hv, hve⟩ := hc
    exact Or.inl fun x hx hxj => (hx.2.1 _ hv).ne' ((hj x).1 hxj v hve)
  · push Not at hc
    have hsj {x : X} (hx : (T.toHomeomorph.symm x).1 ∈ openSimplex s) : x ∈ range j :=
      (hj x).2 fun v hv => hx.1 v fun hvs => hv (hc v hvs)
    obtain ⟨z, hz⟩ := T.exists_mem_openSimplex hs
    obtain ⟨y, rfl⟩ := hsj hz
    obtain ⟨t, ht, hyt⟩ := Canon.exists_mem_openSimplex (K := T'.complex) (T'.toHomeomorph.symm y).2
    refine Or.inr ⟨t, ht, fun x hx => ?_⟩
    obtain ⟨y', rfl⟩ := hsj hx
    refine ⟨y', rfl, T'.mem_openSimplex_iff.2 fun a => (T'.mem_openSimplex_iff.1 hyt a).trans ?_,
      funext fun a => ?_⟩
    · rw [← he, ← he, ← T.mem_openSimplex_iff.1 hx, ← T.mem_openSimplex_iff.1 hz]
    · rw [Fintype.linearCombination_apply, Finset.sum_apply]
      simp [he]

section DisjointUnion

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (T₁ : TriangulationB X)
  (T₂ : TriangulationB Y)

/-- The coordinates of a point of the first part of a disjoint union. -/
theorem sum_symm_inl (x : X) : ((T₁.sum T₂).toHomeomorph.symm (.inl x)).1 =
    Fin.append (T₁.toHomeomorph.symm x).1 0 := by
  have h := T₁.sum_toHomeomorph_inl T₂ (T₁.toHomeomorph.symm x)
  rw [T₁.toHomeomorph.apply_symm_apply] at h
  rw [← h]
  exact congrArg Subtype.val ((T₁.sum T₂).toHomeomorph.symm_apply_apply _)

/-- The coordinates of a point of the second part of a disjoint union. -/
theorem sum_symm_inr (y : Y) : ((T₁.sum T₂).toHomeomorph.symm (.inr y)).1 =
    Fin.append 0 (T₂.toHomeomorph.symm y).1 := by
  have h := T₁.sum_toHomeomorph_inr T₂ (T₂.toHomeomorph.symm y)
  rw [T₂.toHomeomorph.apply_symm_apply] at h
  rw [← h]
  exact congrArg Subtype.val ((T₁.sum T₂).toHomeomorph.symm_apply_apply _)

variable {T₁ T₂}

/-- A disjoint union refines its first part. -/
theorem refines_inl : Refines Sum.inl (T₁.sum T₂) T₁ := by
  refine refines_of_symm_apply (Fin.castAdd T₂.numVertices) (fun x a => ?_) fun x =>
    ⟨?_, fun h => ?_⟩
  · rw [sum_symm_inl]
    exact Fin.append_left _ _ a
  · rintro ⟨x, rfl⟩ v hv
    induction v using Fin.addCases with
    | left a => exact (hv ⟨a, rfl⟩).elim
    | right b =>
      rw [sum_symm_inl]
      exact Fin.append_right _ _ b
  · rcases x with x | y
    · exact ⟨x, rfl⟩
    · obtain ⟨b, hb⟩ := T₂.exists_symm_apply_ne_zero y
      refine (hb ?_).elim
      have := h (Fin.natAdd _ b) fun ⟨a, ha⟩ =>
        (a.2.trans_le (Nat.le_add_right _ b)).ne (congrArg Fin.val ha)
      rw [sum_symm_inr] at this
      exact (Fin.append_right _ _ b).symm.trans this

/-- A disjoint union refines its second part. -/
theorem refines_inr : Refines Sum.inr (T₁.sum T₂) T₂ := by
  refine refines_of_symm_apply (Fin.natAdd T₁.numVertices) (fun x a => ?_) fun x =>
    ⟨?_, fun h => ?_⟩
  · rw [sum_symm_inr]
    exact Fin.append_right _ _ a
  · rintro ⟨x, rfl⟩ v hv
    induction v using Fin.addCases with
    | left a =>
      rw [sum_symm_inr]
      exact Fin.append_left _ _ a
    | right b => exact (hv ⟨b, rfl⟩).elim
  · rcases x with x | y
    · obtain ⟨a, ha⟩ := T₁.exists_symm_apply_ne_zero x
      refine (ha ?_).elim
      have := h (Fin.castAdd _ a) fun ⟨b, hb⟩ =>
        (a.2.trans_le (Nat.le_add_right _ b)).ne' (congrArg Fin.val hb)
      rw [sum_symm_inl] at this
      exact (Fin.append_left _ _ a).symm.trans this
    · exact ⟨y, rfl⟩

/-- The open simplices of a disjoint union are those of its parts. -/
theorem InStrata.sum {σ : Type*} {S : σ → Set (X ⊕ Y)} (h₁ : T₁.InStrata fun i => Sum.inl ⁻¹' S i)
    (h₂ : T₂.InStrata fun i => Sum.inr ⁻¹' S i) : (T₁.sum T₂).InStrata S := fun s hs => by
  obtain ⟨_, hl⟩ := refines_inl (T₁ := T₁) (T₂ := T₂)
  obtain ⟨_, hr⟩ := refines_inr (T₁ := T₁) (T₂ := T₂)
  rcases hl s hs with hl | ⟨t, ht, hl⟩
  · rcases hr s hs with hr | ⟨t, ht, hr⟩
    · obtain ⟨x | y, hz⟩ := (T₁.sum T₂).exists_mem_openSimplex hs
      exacts [(hl _ hz ⟨x, rfl⟩).elim, (hr _ hz ⟨y, rfl⟩).elim]
    · refine (h₂ t ht).imp fun i hi x hx => ?_
      obtain ⟨y, rfl, hy, -⟩ := hr x hx
      exact hi y hy
  · refine (h₁ t ht).imp fun i hi x hx => ?_
    obtain ⟨y, rfl, hy, -⟩ := hl x hx
    exact hi y hy

end DisjointUnion

section Cones

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  {g : Fin m → V → X} {Y : Set X} {T₀ : TriangulationB Y} {T : TriangulationB X}
  {e : Fin T₀.numVertices ↪ Fin T.numVertices} {c : Fin m ↪ Fin T.numVertices}

namespace IsConing

variable (h : IsConing g T₀ T e c)
include h

/-- Off the balls the coordinates at the centres vanish. -/
theorem symm_coe_centre (y : Y) (i : Fin m) : (T.toHomeomorph.symm y).1 (c i) = 0 := by
  rw [h.symm_coe]
  exact extend_apply' _ _ _ fun ⟨a, ha⟩ => h.ne a i ha

/-- Off the balls the other coordinates are the old ones. -/
theorem symm_coe_apply (y : Y) (a : Fin T₀.numVertices) :
    (T.toHomeomorph.symm y).1 (e a) = (T₀.toHomeomorph.symm y).1 a := by
  rw [h.symm_coe]
  exact e.injective.extend_apply _ _ _

variable (hS : ∀ i x, ‖x‖ = 1 → g i x ∈ Y)
include hS

/-- The coordinates at the centres in a ball. -/
theorem symm_ball_centre (i j : Fin m) {x : V} (hx : ‖x‖ ≤ 1) :
    (T.toHomeomorph.symm (g i x)).1 (c j) = (Pi.single i (1 - ‖x‖) : Fin m → ℝ) j := by
  have h0 : ‖x‖ * (T.toHomeomorph.symm (g i (‖x‖⁻¹ • x))).1 (c j) = 0 := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [h.symm_coe_centre ⟨_, hS i _ (norm_inv_norm_smul hx0)⟩, mul_zero]
  rw [h.symm_ball i hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0]
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [hji]

variable (hY : Yᶜ = ⋃ i, g i '' ball 0 1)
include hY

/-- The points off the balls are those without coordinates at the centres. -/
theorem mem_iff (x : X) : x ∈ Y ↔ ∀ i, (T.toHomeomorph.symm x).1 (c i) = 0 := by
  refine ⟨fun hx => h.symm_coe_centre ⟨x, hx⟩, fun hx => by_contra fun hxY => ?_⟩
  obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 (hY.subset hxY)
  have hv1 := mem_ball_zero_iff.1 hv
  have := hx i
  rw [h.symm_ball_centre hS i i hv1.le, Pi.single_eq_same] at this
  linarith

/-- The triangulation refines the given one. -/
theorem refines : T.Refines Subtype.val T₀ := by
  refine refines_of_symm_apply e h.symm_coe_apply fun x => ⟨?_, fun hx => ⟨⟨x, ?_⟩, rfl⟩⟩
  · rintro ⟨y, rfl⟩ v hv
    rw [h.symm_coe]
    exact extend_apply' _ _ _ hv
  · exact (h.mem_iff hS hY x).2 fun i => hx _ fun ⟨a, ha⟩ => h.ne a i ha

/-- Each point that is not the centre of a ball lies on a radius that ends in an open simplex of the
given triangulation with the same old vertices. -/
theorem exists_radius (x : X) : (∃ i, x = g i 0) ∨
    ∃ y : Y, (∀ a, (T₀.toHomeomorph.symm y).1 a ≠ 0 ↔ (T.toHomeomorph.symm x).1 (e a) ≠ 0) ∧
      (x = y ∨ ∃ i, ∃ v : V, v ≠ 0 ∧ ‖v‖ ≤ 1 ∧ g i v = x ∧ g i (‖v‖⁻¹ • v) = y) := by
  by_cases hx : x ∈ Y
  · exact Or.inr ⟨⟨x, hx⟩, fun a => by rw [← h.symm_coe_apply], Or.inl rfl⟩
  obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 (hY.subset hx)
  rcases eq_or_ne v 0 with rfl | hv0
  · exact Or.inl ⟨i, rfl⟩
  have hv := (mem_ball_zero_iff.1 hv).le
  refine Or.inr ⟨⟨_, hS i _ (norm_inv_norm_smul hv0)⟩, fun a => ?_,
    Or.inr ⟨i, v, hv0, hv, rfl, rfl⟩⟩
  rw [h.symm_ball i hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.smul_apply,
    Pi.single_eq_of_ne (h.ne a i), smul_zero, add_zero, mul_ne_zero_iff,
    and_iff_right (norm_ne_zero_iff.2 hv0), ← h.symm_coe_apply]

/-- The open simplices lie in strata if those of the given triangulation do and the strata contain
the radii of the balls. -/
theorem inStrata {σ : Type*} {S : σ → Set X} (h₀ : T₀.InStrata fun j => (↑) ⁻¹' S j)
    (hc : ∀ i, ∃ j, g i 0 ∈ S j)
    (hr : ∀ i j, ∀ v : V, v ≠ 0 → ‖v‖ ≤ 1 → g i (‖v‖⁻¹ • v) ∈ S j → g i v ∈ S j) :
    T.InStrata S := by
  intro s hs
  obtain ⟨z, hz⟩ := T.exists_mem_openSimplex hs
  have hxz {x : X} (hx : (T.toHomeomorph.symm x).1 ∈ openSimplex s) (v) :
      (T.toHomeomorph.symm x).1 v ≠ 0 ↔ (T.toHomeomorph.symm z).1 v ≠ 0 :=
    (T.mem_openSimplex_iff.1 hx v).symm.trans (T.mem_openSimplex_iff.1 hz v)
  have hcentre (i : Fin m) (v) (hv : v ≠ c i) : (T.toHomeomorph.symm (g i 0)).1 v = 0 := by
    rw [h.symm_ball i (norm_zero.trans_le zero_le_one)]
    simp [hv]
  rcases h.exists_radius hS hY z with ⟨i, rfl⟩ | ⟨y, hy, hyz⟩
  · refine (hc i).imp fun j hj x hx => ?_
    have hx0 (v) (hv : v ≠ c i) : (T.toHomeomorph.symm x).1 v = 0 :=
      not_not.1 ((hxz hx v).not.2 (not_not.2 (hcentre i v hv)))
    have hsum {x : X} (hx0 : ∀ v, v ≠ c i → (T.toHomeomorph.symm x).1 v = 0) :
        (T.toHomeomorph.symm x).1 = Pi.single (c i) 1 := funext fun v => by
      have h1 := (T.complex.realization_subset_stdSimplex (T.toHomeomorph.symm x).2).2
      rw [Finset.sum_eq_single_of_mem (c i) (Finset.mem_univ _) fun v _ => hx0 v] at h1
      rcases eq_or_ne v (c i) with rfl | hv
      · rw [h1, Pi.single_eq_same]
      · rw [hx0 v hv, Pi.single_eq_of_ne hv]
    rwa [T.toHomeomorph.symm.injective (Subtype.ext ((hsum hx0).trans (hsum (hcentre i)).symm))]
  · obtain ⟨t, ht, hyt⟩ := Canon.exists_mem_openSimplex (K := T₀.complex) (T₀.toHomeomorph.symm y).2
    refine (h₀ t ht).imp fun j hj x hx => ?_
    rcases h.exists_radius hS hY x with ⟨i, rfl⟩ | ⟨y', hy', hyx⟩
    · obtain ⟨a, ha⟩ := T₀.nonempty_of_mem t ht
      exact absurd (hcentre i _ (h.ne a i))
        ((hxz hx _).2 ((hy a).1 ((T₀.mem_openSimplex_iff.1 hyt a).1 ha)))
    · have hyj : (y' : X) ∈ S j := hj y' (T₀.mem_openSimplex_iff.2 fun a =>
        (T₀.mem_openSimplex_iff.1 hyt a).trans ((hy a).trans ((hxz hx _).symm.trans (hy' a).symm)))
      rcases hyx with rfl | ⟨i, v, hv0, hv, rfl, hvy⟩
      · exact hyj
      · exact hr i j v hv0 hv (hvy ▸ hyj)

end IsConing

end Cones

end TriangulationB
