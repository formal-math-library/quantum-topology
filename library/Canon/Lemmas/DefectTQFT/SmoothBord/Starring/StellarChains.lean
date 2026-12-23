/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.ConvexSubdivision
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.OneStar
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.SubdivisionClass

/-!
# Chains of starrings join the coordinates of triangulations

When the complexes of two linear subdivisions of a `C¹` triangulation are joined by starrings, their
barycentric coordinates are joined by deformations and exchanges.  The coordinates of the points of
the simplices that are not starred stay the same.

* `TriangulationB.IsDividedInto.coordinatesIn_eq`: the points of the simplices of `B` keep their
  coordinates.
* `TriangulationB.IsOfClass.exists_areLinked`: the coordinates are joined.
-/

open Set Module Manifold
open DefectTQFT (coordinates)
open scoped ContDiff

noncomputable section

namespace DefectTQFT.Linear

/-- Complexes that are joined by starrings cover the same set. -/
theorem Stellar.image_eq {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {Z : Set E}
    {T T' : Chain E} (h : Stellar Z T T') : point '' weights T' = point '' weights T := by
  induction h with
  | rel _ _ h => exact h.image_eq
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h'.trans h

variable {V : Type*} [Fintype V] {B : Finset (Finset V)} {A A' : Chain (V → ℝ)}
  {y y' : (V → ℝ) →₀ ℝ}

/-- A starring outside `B` keeps the weights of the points of `B`. -/
theorem IsStarring.eq_of_mem_polyhedron (h : IsStarring (polyhedron B) A A')
    (hi : InjOn point (weights A)) (hA : point '' weights A ⊆ stdSimplex ℝ V) (hy : y ∈ weights A)
    (hy' : y' ∈ weights A') (h' : point y' = point y) (hB : point y ∈ polyhedron B) : y' = y := by
  obtain ⟨r, w, ⟨a, ha, ha₁, haw⟩, hwB, ⟨F, hF, hrF⟩, hw, -, rfl⟩ := h
  have hr : (weigh r a).support = r := (support_weigh r a).antisymm fun v hv =>
    Finsupp.mem_support_iff.2 ((weigh_apply_of_mem a hv).trans_ne (ha v hv).ne')
  obtain ⟨hmax, heq⟩ := eq_of_mem_weights_starAt hi hw (weigh_mem_weights_of_subset hF hrF
    (fun v hv => (ha v hv).le) ha₁) ((point_weigh r a).trans haw) hy (hr.symm ▸ hy') h'
  suffices h₀ : y' w = 0 by
    rw [heq, h₀]
    simp
  by_contra hne
  have hyr : ∀ v ∈ r, 0 < y v := fun v hv => (mul_pos ((hy'.1 w).lt_of_ne' hne)
    (ha v hv)).trans_le (weigh_apply_of_mem a hv ▸ hmax.1 v)
  have hv {F v} (hF : F ∈ A.support) (hv : v ∈ F) : v ∈ stdSimplex ℝ V := hA ⟨Finsupp.single v 1,
    ⟨fun u => Finsupp.single_nonneg.2 zero_le_one u, by simp [mass], F, hF,
      Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hv)⟩, by simp [point]⟩
  -- all vertices of the starred simplex lie in the simplex of `B` with the point
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hB
  refine hwB (mem_iUnion₂.2 ⟨c, hc, mem_closedFace_of_isInner ⟨a, ha, ha₁, haw⟩ fun v hvr =>
    ⟨(hv hF (hrF hvr)).1, (hv hF (hrF hvr)).2, fun u hu => ?_⟩⟩)
  obtain ⟨hy₀, -, F', hF', hyF'⟩ := hy
  have := hyc.2.2 u hu
  rw [point_eq_sum Finset.Subset.rfl, Finset.sum_apply] at this
  have := (Finset.sum_eq_zero_iff_of_nonneg fun v hvy => mul_nonneg (hy₀ v)
    ((hv hF' (hyF' hvy)).1 u)).1 this v (Finsupp.mem_support_iff.2 (hyr v hvr).ne')
  exact (mul_eq_zero.1 this).resolve_left (hyr v hvr).ne'

/-- Starrings outside `B` keep the weights of the points of `B`. -/
theorem Stellar.eq_of_mem_polyhedron (h : Stellar (polyhedron B) A A')
    (hi : InjOn point (weights A)) (hA : point '' weights A ⊆ stdSimplex ℝ V) (hy : y ∈ weights A)
    (hy' : y' ∈ weights A') (h' : point y' = point y) (hB : point y ∈ polyhedron B) : y' = y := by
  induction h generalizing y y' with
  | rel _ _ h => exact h.eq_of_mem_polyhedron hi hA hy hy' h' hB
  | refl _ => exact hi hy' hy h'
  | symm _ _ h ih =>
    exact (ih ((Stellar.injOn_iff h).1 hi) (Stellar.image_eq h ▸ hA) hy' hy h'.symm (h' ▸ hB)).symm
  | trans _ _ _ h _ ih ih' =>
    obtain ⟨z, hz, hzy⟩ := Stellar.image_eq h ▸ mem_image_of_mem point hy
    exact (ih' ((Stellar.injOn_iff h).2 hi) (Stellar.image_eq h ▸ hA) hz hy' (h'.trans hzy.symm)
      (hzy ▸ hB)).trans (ih hi hA hy hz hzy hB)

end DefectTQFT.Linear

namespace TriangulationB

open DefectTQFT.Linear FieldTheoryResults.Orbifold

section

variable {X : Type*} [TopologicalSpace X] {T S S' : TriangulationB X}
  {p : Fin S.numVertices → Fin T.numVertices → ℝ} {p' : Fin S'.numVertices → Fin T.numVertices → ℝ}
  {A A' : Chain (Fin T.numVertices → ℝ)} {B : Finset (Finset (Fin T.numVertices))} {N : ℕ}
  {q : Fin N → Fin T.numVertices → ℝ} {e : Fin S.numVertices → Fin N}
  {e' : Fin S'.numVertices → Fin N} {y : X}

theorem exists_mem_simplex (hy : coordinates T y ∉ polyhedron B) :
    ∃ c ∈ T.faces, c ∉ B ∧ y ∈ T.simplex c := by
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm y).2
  exact ⟨c, hc, fun h => hy (mem_iUnion₂.2 ⟨c, h, hyc.1.1, hyc.1.2, hyc.2⟩), mem_simplex_iff.2 hyc⟩

/-- Starrings outside `B` keep the coordinates of the points of `B`. -/
theorem IsDividedInto.coordinatesIn_eq (hS : T.IsDividedInto S p A) (hS' : T.IsDividedInto S' p' A')
    (h : Stellar (polyhedron B) A A') (hi : InjOn point (weights A))
    (hA : point '' weights A ⊆ stdSimplex ℝ (Fin T.numVertices)) (hq : Function.Injective q)
    (he : ∀ i, q (e i) = p i) (he' : ∀ i, q (e' i) = p' i) (hy : coordinates T y ∈ polyhedron B) :
    S'.coordinatesIn e' y = S.coordinatesIn e y := by
  obtain ⟨hyA, hyp⟩ := hS.place_mem y
  obtain ⟨hyA', hyp'⟩ := hS'.place_mem y
  funext k
  rw [coordinatesIn_eq_place hS'.isLinearSubdivision.injective hq he',
    coordinatesIn_eq_place hS.isLinearSubdivision.injective hq he,
    h.eq_of_mem_polyhedron hi hA hyA hyA' (hyp'.trans hyp.symm) (hyp.symm ▸ hy)]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {T S S' : TriangulationB M}
  {p : Fin S.numVertices → Fin T.numVertices → ℝ} {p' : Fin S'.numVertices → Fin T.numVertices → ℝ}
  {A A' : Chain (Fin T.numVertices → ℝ)} {B : Finset (Finset (Fin T.numVertices))} {U : Set M}

/-- The coordinates of triangulations are joined when their complexes are related by a starring
outside `B`, if the new vertex `w` has a number. -/
theorem IsOfClass.exists_areLinked_of_isStarring (hT : T.IsOfClass I 1)
    (h : IsStarring (polyhedron B) A A') (hi : InjOn point (weights A))
    (hA : point '' weights A = T.complex.stdRealization) (hS : T.IsDividedInto S p A)
    (hS' : T.IsDividedInto S' p' A') (hU : IsOpen U) (hUI : U ⊆ I.interior M)
    (hBU : ∀ c ∈ T.faces, c ∉ B → T.simplex c ⊆ U) :
    ∃ w : Fin T.numVertices → ℝ, ∀ {N : ℕ} {q : Fin N → Fin T.numVertices → ℝ}
      {e : Fin S.numVertices → Fin N} {e' : Fin S'.numVertices → Fin N} {F : M → Fin N → ℝ},
      Function.Injective q → w ∈ range q → (∀ i, q (e i) = p i) → (∀ i, q (e' i) = p' i) →
      (∀ y ∈ U, F y = S.coordinatesIn e y) →
      AreLinked I U F fun y => F y - S.coordinatesIn e y + S'.coordinatesIn e' y := by
  have hst : Stellar (polyhedron B) A A' := .rel _ _ h
  obtain ⟨r, w, hrw, hwB, hr, hwA, -, rfl⟩ := h
  obtain ⟨x, hx⟩ : ∃ x, coordinates T x = w := by
    obtain ⟨F, hF, hrF⟩ := hr
    obtain ⟨a, ha, ha₁, haw⟩ := hrw
    have hw : w ∈ T.complex.stdRealization := hA ▸ ⟨_, weigh_mem_weights_of_subset hF hrF
      (fun v hv => (ha v hv).le) ha₁, (point_weigh r a).trans haw⟩
    exact ⟨T.toHomeomorph ⟨w, hw⟩, by rw [coordinates, Homeomorph.symm_apply_apply]⟩
  have hBU' : ∀ y, coordinates T y ∉ polyhedron B → y ∈ U := fun y hy => by
    obtain ⟨c, hc, hcB, hyc⟩ := exists_mem_simplex hy
    exact hBU c hc hcB hyc
  refine ⟨w, fun {N q e e' F} hq ⟨j, hj⟩ he he' hF => ?_⟩
  have hco := hS.coordinates_eq hi hS' hrw hr hwA hx hq he he' hj
  have hei : Function.Injective e := fun i i' h =>
    hS.isLinearSubdivision.injective (by rw [← he, ← he, h])
  have hei' : Function.Injective e' := fun i i' h =>
    hS'.isLinearSubdivision.injective (by rw [← he', ← he', h])
  have hje : j ∉ range e := by
    rintro ⟨i, rfl⟩
    obtain ⟨-, F, hF, h⟩ := (hS.mem_faces_iff {i}).1 (S.singleton_mem i)
    exact hwA F hF (h (by simp [← hj, he]))
  have hR : T.complex.stdRealization ⊆ stdSimplex ℝ _ := iUnion₂_subset fun c _ x hx => hx.1
  -- the star of the new vertex lies in simplices outside `B`
  have hcl : closure {y | 0 < S.height x y} ⊆ U := by
    have hK : IsClosed (⋃ c ∈ {c ∈ T.faces | c ∉ B}, T.simplex c) :=
      (toFinite _).isClosed_biUnion fun c _ => by
        have : T.simplex c = coordinates T ⁻¹' AbstractSimplicialComplex.closedFace c :=
          Set.ext fun _ => mem_simplex_iff
        rw [this]
        exact (AbstractSimplicialComplex.isClosed_closedFace c).preimage continuous_coordinates
    refine (hK.closure_subset_iff.2 fun y (hy : 0 < S.height x y) => ?_).trans
      (iUnion₂_subset fun c hc => hBU c hc.1 hc.2)
    obtain ⟨c, hc, hcB, hyc⟩ := exists_mem_simplex (B := B) (y := y) fun hyB => by
      have h₀ (z : M) : S.coordinatesIn e z j = 0 := Function.extend_apply' _ _ _ hje
      have := congrFun (hco y) j
      rw [hS.coordinatesIn_eq hS' hst hi (hA.trans_subset hR) hq he he' hyB] at this
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, h₀, Pi.single_eq_same, smul_eq_mul,
        mul_zero, mul_one, sub_zero, zero_add] at this
      exact hy.ne this
    exact mem_biUnion ⟨hc, hcB⟩ hyc
  have := (hT.of_linear hS.isLinearSubdivision.coordinates_toHomeomorph).areLinked_of_star
    (hT.of_linear hS'.isLinearSubdivision.coordinates_toHomeomorph) (hUI (hBU' x (hx ▸ hwB))) hei
    hei' hje hco hU hUI hcl hF
  convert this using 2 with y
  rw [hco]
  abel

/-- **The coordinates of triangulations are joined** when their complexes are joined by starrings
outside `B`.  The points `W` are the vertices of all complexes between them. -/
theorem IsOfClass.exists_areLinked (hT : T.IsOfClass I 1) (h : Stellar (polyhedron B) A A')
    (hi : InjOn point (weights A)) (hA : point '' weights A = T.complex.stdRealization)
    (hS : T.IsDividedInto S p A) (hS' : T.IsDividedInto S' p' A') (hU : IsOpen U)
    (hUI : U ⊆ I.interior M) (hBU : ∀ c ∈ T.faces, c ∉ B → T.simplex c ⊆ U) :
    ∃ W : Finset (Fin T.numVertices → ℝ), ∀ {N : ℕ} {q : Fin N → Fin T.numVertices → ℝ}
      {e : Fin S.numVertices → Fin N} {e' : Fin S'.numVertices → Fin N} {F : M → Fin N → ℝ},
      Function.Injective q → (W : Set _) ⊆ range q → (∀ i, q (e i) = p i) →
      (∀ i, q (e' i) = p' i) → (∀ y ∈ U, F y = S.coordinatesIn e y) →
      AreLinked I U F fun y => F y - S.coordinatesIn e y + S'.coordinatesIn e' y := by
  induction h generalizing S S' p p' with
  | rel _ _ h =>
    obtain ⟨w, hw⟩ := hT.exists_areLinked_of_isStarring h hi hA hS hS' hU hUI hBU
    exact ⟨{w}, fun hq hW => hw hq (hW (Finset.mem_coe.2 (Finset.mem_singleton_self w)))⟩
  | refl _ =>
    refine ⟨∅, fun {N q e e' F} hq _ he he' _ => ?_⟩
    have (y : M) : S'.coordinatesIn e' y = S.coordinatesIn e y := by
      obtain ⟨hyA, hyp⟩ := hS.place_mem y
      obtain ⟨hyA', hyp'⟩ := hS'.place_mem y
      funext k
      rw [coordinatesIn_eq_place hS'.isLinearSubdivision.injective hq he',
        coordinatesIn_eq_place hS.isLinearSubdivision.injective hq he,
        hi hyA' hyA (hyp'.trans hyp.symm)]
    simp only [this, sub_add_cancel]
    exact .refl F
  | symm A A' h ih =>
    have hi' := (Stellar.injOn_iff h).1 hi
    have hA' := (Stellar.image_eq h).symm.trans hA
    obtain ⟨W, hW⟩ := ih hi' hA' hS' hS
    refine ⟨W, fun {N q e e' F} hq hWq he he' hF => ?_⟩
    have := hW hq hWq he' he (F := fun y => F y - S.coordinatesIn e y + S'.coordinatesIn e' y)
      fun y hy => by rw [hF y hy, sub_self, zero_add]
    simp only [add_sub_cancel_right, sub_add_cancel] at this
    exact this.symm
  | trans A A'' A' h h' ih ih' =>
    have hi' := (Stellar.injOn_iff h).2 hi
    have hA' := (Stellar.image_eq h).trans hA
    obtain ⟨S'', p'', hS''⟩ := exists_isDividedInto hi' hA'
    obtain ⟨W, hW⟩ := ih hi hA hS hS''
    obtain ⟨W', hW'⟩ := ih' hi' hA' hS'' hS'
    refine ⟨W ∪ W' ∪ Finset.univ.image p'', fun {N q e e' F} hq hWq he he' hF => ?_⟩
    simp only [Finset.coe_union, union_subset_iff, Finset.coe_image, Finset.coe_univ,
      image_univ] at hWq
    choose e'' he'' using fun i => hWq.2 (mem_range_self i)
    have := hW' hq hWq.1.2 he'' he'
      (F := fun y => F y - S.coordinatesIn e y + S''.coordinatesIn e'' y)
      fun y hy => by rw [hF y hy, sub_self, zero_add]
    simp only [add_sub_cancel_right] at this
    exact (hW hq hWq.1.1 he he'' hF).trans this

end TriangulationB
