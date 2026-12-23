/-
Families of functions that follow the coordinates of a triangulation and of a linear subdivision.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Relative
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Renumber
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.StellarChains
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.StellarSubdivision
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.VertexNumbers

/-!
# Families on a triangulation and on a linear subdivision

The barycentric coordinates of a triangulation and of a linear subdivision, with numbers for the
vertices that agree where no simplex is divided, are linked. So are families of functions that
follow them.

## Main results

* `TriangulationB.IsOfClass.areLinked_of_isLinearSubdivision`: the coordinates.
* `TriangulationB.IsOfClass.areLinked_subdivision`: functions that follow them.
-/

open Set Filter Topology Function AbstractSimplicialComplex Module
open DefectTQFT (coordinates)
open Manifold (FollowsAt AreLinked)
open FieldTheoryResults.Orbifold (mem_simplex_iff)
open scoped Manifold ContDiff

namespace TriangulationB

/-- The points of a simplex that is not divided keep their coordinates. -/
theorem IsLinearSubdivision.coordinatesIn_eq {M : Type*} [TopologicalSpace M]
    {T S : TriangulationB M} {p : Fin S.numVertices → Fin T.numVertices → ℝ}
    (h : T.IsLinearSubdivision S p) {N : ℕ} {e : Fin T.numVertices → Fin N}
    {f : Fin S.numVertices → Fin N} (he : Injective e) (hf : Injective f)
    {c : Finset (Fin T.numVertices)}
    (hc : ∃ s ∈ S.faces, s.image p = c.image fun v => Pi.single v 1)
    (hef : ∀ i, ∀ v ∈ c, p i = Pi.single v 1 → f i = e v) {y : M} (hy : y ∈ T.simplex c) :
    S.coordinatesIn f y = T.coordinatesIn e y := by
  obtain ⟨q, hq, hyq⟩ := h.exists_coordinates_eq_sum hc hy
  rw [coordinatesIn_eq_sum hf, coordinatesIn_eq_sum he, ← Fintype.linearCombination_apply, hyq,
    map_sum, ← Finset.sum_subset (Finset.subset_univ c) fun v _ hv => by
      rw [(mem_simplex_iff.1 hy).2 v hv, zero_smul]]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [map_smul, Fintype.linearCombination_apply_single, one_smul, hef _ v hv (hq v hv)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {T S : TriangulationB M}
  {p : Fin S.numVertices → Fin T.numVertices → ℝ} {V : Set (Fin T.numVertices)} {N : ℕ}
  {e : Fin T.numVertices → Fin N} {f : Fin S.numVertices → Fin N} {F F' : M → Fin N → ℝ}
  {U : Set M}

/-- **The coordinates of a linear subdivision** are linked to those of the triangulation. -/
theorem IsOfClass.areLinked_of_isLinearSubdivision (hT : T.IsOfClass I 1)
    (h : T.IsLinearSubdivision S p)
    (hV : ∀ c ∈ T.faces, (c : Set (Fin T.numVertices)) ⊆ V →
      ∃ s ∈ S.faces, s.image p = c.image fun v => Pi.single v 1)
    (hU : IsOpen U) (hUI : U ⊆ I.interior M)
    (hVU : ∀ c ∈ T.faces, ¬(c : Set (Fin T.numVertices)) ⊆ V → T.simplex c ⊆ U)
    (he : Injective e) (hf : Injective f) (hef : ∀ i, ∀ v ∈ V, p i = Pi.single v 1 → f i = e v)
    (hF : ∀ y ∈ U, F y = T.coordinatesIn e y) :
    AreLinked I U F fun y => F y - T.coordinatesIn e y + S.coordinatesIn f y := by
  classical
  obtain hM | hM := isEmpty_or_nonempty M
  · rw [Subsingleton.elim (fun y => F y - T.coordinatesIn e y + S.coordinatesIn f y) F]
    exact .refl F
  have hS : S.IsOfClass I 1 := hT.of_linear h.coordinates_toHomeomorph
  have hR := hT.isRelative (V₀ := V) fun c hc hcV => (hVU c hc hcV).trans hUI
  obtain ⟨A, A', hAA, hi, hA, hTA, hSA⟩ := h.exists_stellar hR
    (fun s hs => hS.exists_top_containing hs) fun c hc hc₀ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact hV c (hc.1.resolve_left hc₀.ne_empty) hc.2
  obtain ⟨W, hW⟩ := hT.exists_areLinked hAA hi hA hTA hSA hU hUI fun c hc hcB => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hcB
    exact hVU c hc (hcB (.inr hc))
  have : NeZero T.numVertices := ⟨fun h₀ => by
    obtain ⟨x⟩ := hM
    obtain ⟨c, hc, -⟩ := exists_coordinates_mem (T := T) x
    obtain ⟨v, -⟩ := T.nonempty_of_mem c hc
    exact (h₀ ▸ v).elim0⟩
  obtain ⟨q, hq, hqe, hqW⟩ := exists_numbers he (W ∪ Finset.univ.image p)
  simp only [Finset.coe_union, union_subset_iff, Finset.coe_image, Finset.coe_univ,
    image_univ] at hqW
  choose f₀ hf₀ using fun i => hqW.2 (mem_range_self i)
  have hf₀' : Injective f₀ := fun i j hij => h.injective (by rw [← hf₀, ← hf₀, hij])
  have hcast := Fin.castAdd_injective N (W ∪ Finset.univ.image p).card
  have h1 := hW hq hqW.1 hqe hf₀ (F := fun y => Fin.append (F y) 0) fun y hy => by
    rw [hF y hy]
    exact (coordinatesIn_append he _ y).symm
  have h2 := hS.areLinked_of_renumbering hU hUI hf₀' (hcast.comp hf) (fun i hi =>
    h.closure_star_subset hV hVU fun v hv hiv => hi (hq ?_)) (F := fun y => Fin.append (F y) 0 -
      T.coordinatesIn (Fin.castAdd _ ∘ e) y + S.coordinatesIn f₀ y) fun y hy => ?_
  · refine .of_append (m := (W ∪ Finset.univ.image p).card) ?_
    convert h1.trans h2 using 2 with y
    rw [add_sub_cancel_right, coordinatesIn_append he, coordinatesIn_append hf]
    refine funext (Fin.addCases (fun i => ?_) fun i => ?_) <;> simp
  · rw [hf₀, hiv, comp_apply, hef i v hv hiv, hqe]
  · rw [hF y hy, coordinatesIn_append he, sub_self, zero_add]

/-- **Families that follow the coordinates of a triangulation and of a linear subdivision** are
linked if they agree near the boundary and no simplex is divided there. -/
theorem IsOfClass.areLinked_subdivision (hT : T.IsOfClass I 1) (h : T.IsLinearSubdivision S p)
    {ε : ℝ} (hε : 0 < ε) (hTε : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1)
    (hSε : ∀ s ∈ S.complex.faces, 4 * ε * s.card ≤ 1)
    (hV : ∀ c ∈ T.faces, (c : Set (Fin T.numVertices)) ⊆ V →
      ∃ s ∈ S.faces, s.image p = c.image fun v => Pi.single v 1)
    (hVI : ∀ c ∈ T.faces, ¬(c : Set (Fin T.numVertices)) ⊆ V → T.simplex c ⊆ I.interior M)
    (he : Injective e) (hf : Injective f) (hef : ∀ i, ∀ v ∈ V, p i = Pi.single v 1 → f i = e v)
    (hF : ∀ x ∈ I.interior M, FollowsAt I (coordinates T) e ε F x)
    (hF' : ∀ x ∈ I.interior M, FollowsAt I (coordinates S) f ε F' x)
    (hFF : F' =ᶠ[𝓝ˢ (I.boundary M)] F) : AreLinked I (I.interior M) F F' := by
  have hS : S.IsOfClass I 1 := hT.of_linear h.coordinates_toHomeomorph
  set B := {c ∈ T.faces | ¬(c : Set (Fin T.numVertices)) ⊆ V}
  have hB : ⋃ c ∈ B, T.simplex c ⊆ I.interior M := iUnion₂_subset fun c hc => hVI c hc.1 hc.2
  have hBc := isClosed_biUnion_simplex B
  obtain ⟨F₁, hF₁, hF₁F, hF₁B⟩ := hT.exists_followsAt hε hB hF
  replace hF₁B : F₁ =ᶠ[𝓝ˢ (⋃ c ∈ B, T.simplex c)] T.coordinatesIn e :=
    hF₁B.trans (.of_forall fun y => FunOnFinite.linearMap_eq_extend he _)
  have hoff (x) (hx : x ∉ ⋃ c ∈ B, T.simplex c) : S.coordinatesIn f x = T.coordinatesIn e x := by
    obtain ⟨c, hc, hxc⟩ := exists_coordinates_mem (T := T) x
    have hcV : (c : Set (Fin T.numVertices)) ⊆ V := by
      by_contra hcV
      exact hx (mem_biUnion ⟨hc, hcV⟩ (mem_simplex_iff.2 hxc))
    exact h.coordinatesIn_eq he hf (hV c hc hcV) (fun i v hv => hef i v (hcV hv))
      (mem_simplex_iff.2 hxc)
  have hoff' {x} (hx : x ∉ ⋃ c ∈ B, T.simplex c) : ∀ᶠ y in 𝓝 x,
      T.coordinatesIn e y = S.coordinatesIn f y :=
    (hBc.isOpen_compl.eventually_mem hx).mono fun y hy => (hoff y hy).symm
  set O := interior {y | F₁ y = T.coordinatesIn e y}
  have hBO : ⋃ c ∈ B, T.simplex c ⊆ O := subset_interior_iff_mem_nhdsSet.2 hF₁B
  have hO (y) (hy : y ∈ O) : F₁ y = T.coordinatesIn e y :=
    interior_subset (s := {y | F₁ y = T.coordinatesIn e y}) hy
  refine (hT.areLinked_of_followsAt hTε he.card_filter_le_two hF hF₁ hF₁F).trans
    (((hT.areLinked_of_isLinearSubdivision h hV (isOpen_interior.inter
      (I.isOpen_interior one_ne_zero)) inter_subset_right (fun c hc hcV =>
        (subset_biUnion_of_mem (u := T.simplex) (show c ∈ B from ⟨hc, hcV⟩)).trans
          (subset_inter hBO hB)) he hf hef fun y hy => hO y hy.1).mono inter_subset_right).trans
    (hS.areLinked_of_followsAt hSε hf.card_filter_le_two (fun x hx => ?_) hF' ?_))
  · by_cases hxB : x ∈ ⋃ c ∈ B, T.simplex c
    · exact (hS.followsAt_coordinates hε hx).congr
        ((isOpen_interior.eventually_mem (hBO hxB)).mono fun y hy => by
          dsimp only
          rw [hO y hy, sub_self, zero_add, coordinatesIn, FunOnFinite.linearMap_eq_extend hf])
    · exact ((hF₁ x hx).of_extend_eq hε he hf (hoff' hxB)).congr ((hoff' hxB).mono fun y hy => by
        dsimp only
        rw [hy, sub_add_cancel])
  · filter_upwards [hFF, hF₁F, hBc.isOpen_compl.mem_nhdsSet.2 fun x hx hxB =>
      (ModelWithCorners.disjoint_interior_boundary (I := I)).le_bot ⟨hB hxB, hx⟩] with y h1 h2 h3
    rw [h1, h2, hoff y h3, sub_add_cancel]

end TriangulationB
