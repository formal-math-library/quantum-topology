/-
Triangulations with full ends from systems with rims on the ends.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.RelativeChain
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.EndRim

/-!
# Full ends

A system in a bordism, whose tetrahedra are those of a triangulation and whose free faces are the
triangles of ordered triangulations of the ends, gives full ends to the triangulation: the
triangulations of the ends are full subcomplexes with their orders, disjoint and joined by no
edge, and their vertices carry the boundary.

## Main results

* `FieldTheoryResults.Orbifold.exists_endVertex`: the vertices of one end.
* `FieldTheoryResults.Orbifold.exists_fullEnds`: the ends are full.
-/

open Function Set AbstractSimplicialComplex
open DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {S : TriangulationB W}
  {σ : Fin T.card ≃ S.Simplex 3} (hσ : ∀ t, (σ t).toSingular = T.cell t)

include hσ in
/-- The vertices of a face are the images of those of the triangle. -/
theorem vertex_succAbove_eq (a : Fin T.card × Fin 4) (i : Fin 3) :
    S.vertex ((σ a.1).vertex (a.2.succAbove i)) = faceMapping T a (stdSimplex.vertex i) := by
  rw [faceMapping, stdSimplex.map_vertex, ← hσ, toSingular_vertex]

variable {o : W → ℕ}

include hσ in
/-- **The vertices of one end**: they keep their order and carry the triangles of the end. -/
theorem exists_endVertex {Z : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation Z)
    (incl : Z.carrier → W)
    (hfaces : ∀ r : τ.toTriangulation.Simplex 2,
      ∃ a, T.mate a = none ∧ faceMapping T a = incl ∘ r.toSingular)
    (ho : ∀ v, o (incl (τ.toTriangulation.vertex v)) = v)
    (hord : ∀ a b, T.mate a = none → T.mate b = none → ∀ i j,
      o (faceMapping T a (stdSimplex.vertex i)) < o (faceMapping T b (stdSimplex.vertex j)) →
        (σ a.1).vertex (a.2.succAbove i) < (σ b.1).vertex (b.2.succAbove j)) :
    ∃ ι : Fin τ.toTriangulation.numVertices → Fin S.numVertices,
      StrictMono ι ∧ (∀ v, S.vertex (ι v) = incl (τ.toTriangulation.vertex v)) ∧
      (∀ s ∈ τ.toTriangulation.faces, s.image ι ∈ S.faces) ∧
      ∀ (y : τ.toTriangulation.complex.stdRealization) (y' : S.complex.stdRealization),
        (∀ v, (y' : Fin S.numVertices → ℝ) (ι v) =
          (y : Fin τ.toTriangulation.numVertices → ℝ) v) →
          S.toHomeomorph y' = incl (τ.toTriangulation.toHomeomorph y) := by
  classical
  choose face hface using hfaces
  -- every vertex is on a triangle
  have hex : ∀ v, ∃ (r : τ.toTriangulation.Simplex 2) (i : Fin 3), r.vertex i = v := fun v => by
    obtain ⟨r, q, -, hq⟩ := exists_toSingular_eq τ (τ.toTriangulation.complex.vertex v)
    obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
      by_contra h
      push Not at h
      have hq1 : ∑ i, q i = 1 := q.2.2
      simp [h] at hq1
    refine ⟨r, i, by_contra fun hne => hi ?_⟩
    rw [← hq, AbstractSimplicialComplex.vertex_apply]
    simp [hne]
  choose tri pos htri using hex
  let ι : Fin τ.toTriangulation.numVertices → Fin S.numVertices := fun v =>
    (σ (face (tri v)).1).vertex ((face (tri v)).2.succAbove (pos v))
  have hι : ∀ v, S.vertex (ι v) = incl (τ.toTriangulation.vertex v) := fun v => by
    rw [vertex_succAbove_eq hσ, (hface (tri v)).2, comp_apply, toSingular_vertex, htri]
  have key : ∀ r i, (σ (face r).1).vertex ((face r).2.succAbove i) = ι (r.vertex i) := fun r i =>
    S.vertex_injective (by
      rw [hι, vertex_succAbove_eq hσ, (hface r).2, comp_apply, toSingular_vertex])
  refine ⟨ι, fun v v' h => hord _ _ (hface _).1 (hface _).1 _ _ ?_, hι, fun s hs => ?_,
    fun y y' hy => ?_⟩
  · rw [← vertex_succAbove_eq hσ, ← vertex_succAbove_eq hσ, hι, hι, ho, ho]
    exact h
  · obtain ⟨R, hR, hc, hsub⟩ := τ.isOfClass.exists_top_containing (I := 𝓡 2) hs
    rw [finrank_euclideanSpace_fin] at hc
    obtain ⟨r, hr⟩ : ∃ r : τ.toTriangulation.Simplex 2, r.1 = R := ⟨⟨R, hR, hc⟩, rfl⟩
    refine S.down_closed _ (σ (face r).1).2.1 _ (Finset.image_subset_iff.2 fun v hv => ?_)
      ((τ.toTriangulation.nonempty_of_mem s hs).image _)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1
      ((Finset.image_orderEmbOfFin_univ r.1 r.2.2).symm.subset (hr ▸ hsub hv))
    show ι (r.vertex i) ∈ _
    rw [← key]
    exact Finset.orderEmbOfFin_mem _ _ _
  · obtain ⟨r, q, e, hq⟩ := exists_toSingular_eq τ y
    rw [← e, ← show faceMapping T (face r) q = incl (r.toSingular q) from congrFun (hface r).2 q,
      faceMapping, ← hσ]
    refine congrArg S.toHomeomorph (Subtype.ext (funext fun w => ?_))
    show (y' : Fin S.numVertices → ℝ) w = (stdSimplex.map (σ (face r).1).vertex
      (stdSimplex.map (face r).2.succAbove q) : Fin S.numVertices → ℝ) w
    rw [stdSimplex.map_comp_apply]
    have hinj : Injective ((σ (face r).1).vertex ∘ (face r).2.succAbove) :=
      (σ (face r).1).vertex.injective.comp Fin.succAbove_right_injective
    have hval : ∀ i, (y' : Fin S.numVertices → ℝ)
        ((σ (face r).1).vertex ((face r).2.succAbove i)) = q i := fun i => by
      rw [key, hy, hq]
    by_cases hw : w ∈ range ((σ (face r).1).vertex ∘ (face r).2.succAbove)
    · obtain ⟨i, rfl⟩ := hw
      rw [map_apply_of_injective hinj]
      exact hval i
    · obtain ⟨hnn, hsum⟩ := S.complex.realization_subset_stdSimplex y'.2
      have h0 : (y' : Fin S.numVertices → ℝ) w = 0 := by
        have hle : ∑ u ∈ insert w (Finset.univ.image
            ((σ (face r).1).vertex ∘ (face r).2.succAbove)), (y' : Fin S.numVertices → ℝ) u ≤ 1 :=
          hsum ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hnn u
        rw [Finset.sum_insert fun h => hw (by simpa using h),
          Finset.sum_image fun p _ p' _ e => hinj e] at hle
        have hq1 : ∑ i, (y' : Fin S.numVertices → ℝ)
            (((σ (face r).1).vertex ∘ (face r).2.succAbove) i) = 1 := by
          simp only [comp_apply, hval]
          exact q.2.2
        linarith [hnn w]
      rw [h0]
      by_contra hne
      obtain ⟨i, hi, -⟩ := exists_weight_of_map_ne (Ne.symm hne)
      exact hw ⟨i, hi⟩

end FieldTheoryResults.Orbifold

namespace FieldTheoryResults.Orbifold

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y}

/-- **The ends of the triangulation are full**, and their vertices carry the boundary. -/
theorem exists_fullEnds {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
    {S : TriangulationB W.carrier} {σ : Fin T.card ≃ S.Simplex 3}
    (hσ : ∀ t, (σ t).toSingular = T.cell t) (hcover : ∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1)
    (hF : freeFaces T = endFaces W τ τ')
    (hfull : ∀ t (P : Finset (Fin 4)), P.Nonempty →
      (∀ p ∈ P, ∃ a, T.mate a = none ∧ ∃ l, (σ t).vertex p = (σ a.1).vertex (a.2.succAbove l)) →
      ∃ a, T.mate a = none ∧ ∀ p ∈ P, ∃ l, (σ t).vertex p = (σ a.1).vertex (a.2.succAbove l))
    (hord : ∀ a b, T.mate a = none → T.mate b = none → ∀ i j,
      endOrder W τ τ' (faceMapping T a (stdSimplex.vertex i)) <
          endOrder W τ τ' (faceMapping T b (stdSimplex.vertex j)) →
        (σ a.1).vertex (a.2.succAbove i) < (σ b.1).vertex (b.2.succAbove j)) :
    ∃ (ι₀ : Fin τ.toTriangulation.numVertices → Fin S.numVertices)
      (ι₁ : Fin τ'.toTriangulation.numVertices → Fin S.numVertices),
      StrictMono ι₀ ∧ StrictMono ι₁ ∧
      (∀ s, s.image ι₀ ∈ S.faces ↔ s ∈ τ.toTriangulation.faces) ∧
      (∀ s, s.image ι₁ ∈ S.faces ↔ s ∈ τ'.toTriangulation.faces) ∧
      (∀ a b, ι₀ a ≠ ι₁ b) ∧ (∀ a b, {ι₀ a, ι₁ b} ∉ S.faces) ∧
      (∀ (y : τ.toTriangulation.complex.stdRealization) (y' : S.complex.stdRealization),
        (∀ v, (y' : Fin S.numVertices → ℝ) (ι₀ v) =
          (y : Fin τ.toTriangulation.numVertices → ℝ) v) →
          S.toHomeomorph y' = W.inEnd (τ.toTriangulation.toHomeomorph y)) ∧
      (∀ (y : τ'.toTriangulation.complex.stdRealization) (y' : S.complex.stdRealization),
        (∀ v, (y' : Fin S.numVertices → ℝ) (ι₁ v) =
          (y : Fin τ'.toTriangulation.numVertices → ℝ) v) →
          S.toHomeomorph y' = W.outEnd (τ'.toTriangulation.toHomeomorph y)) ∧
      IsBoundaryVertexSet (m := 2) S (Finset.univ.image ι₀ ∪ Finset.univ.image ι₁) := by
  classical
  have hfree : ∀ f ∈ endFaces W τ τ', ∃ a, T.mate a = none ∧ faceMapping T a = f := by
    rw [← hF]
    exact fun f hf => hf
  obtain ⟨ι₀, hι₀, hv₀, hm₀, ha₀⟩ := exists_endVertex hσ τ W.inEnd
    (fun r => hfree _ (Or.inl ⟨r, rfl⟩)) (endOrder_inl W τ τ') hord
  obtain ⟨ι₁, hι₁, hv₁, hm₁, ha₁⟩ := exists_endVertex hσ τ' W.outEnd
    (fun r => hfree _ (Or.inr ⟨r, rfl⟩)) (endOrder_inr W τ τ') hord
  have hne : ∀ a b, ι₀ a ≠ ι₁ b := fun a b e => by
    have := congrArg S.vertex e
    rw [hv₀, hv₁] at this
    exact Sum.inl_ne_inr (injective_endsMap W (a₁ := Sum.inl _) (a₂ := Sum.inr _) this)
  set V := Finset.univ.image ι₀ ∪ Finset.univ.image ι₁ with hV
  -- a free face has the vertices of one triangle of an end
  have hone : ∀ a, T.mate a = none →
      (∃ r : τ.toTriangulation.Simplex 2,
        ∀ l, (σ a.1).vertex (a.2.succAbove l) = ι₀ (r.vertex l)) ∨
      ∃ r : τ'.toTriangulation.Simplex 2,
        ∀ l, (σ a.1).vertex (a.2.succAbove l) = ι₁ (r.vertex l) := fun a ha => by
    rcases hF.subset (⟨a, ha, rfl⟩ : faceMapping T a ∈ freeFaces T) with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine Or.inl ⟨r, fun l => S.vertex_injective ?_⟩
      rw [hv₀, vertex_succAbove_eq hσ, ← hr]
      simp only [comp_apply, toSingular_vertex]
    · refine Or.inr ⟨r, fun l => S.vertex_injective ?_⟩
      rw [hv₁, vertex_succAbove_eq hσ, ← hr]
      simp only [comp_apply, toSingular_vertex]
  have hon : ∀ w ∈ V, ∃ a, T.mate a = none ∧ ∃ l, w = (σ a.1).vertex (a.2.succAbove l) := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h <;> obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
    · obtain ⟨r, q, -, hq⟩ := exists_toSingular_eq τ (τ.toTriangulation.complex.vertex v)
      obtain ⟨i, hi⟩ : ∃ i, r.vertex i = v := by
        by_contra h
        push Not at h
        have hq1 : ∑ i, q i = 1 := q.2.2
        simp [← hq, AbstractSimplicialComplex.vertex_apply, h] at hq1
      obtain ⟨a, ha, e⟩ := hfree _ (Or.inl ⟨r, rfl⟩)
      refine ⟨a, ha, i, S.vertex_injective ?_⟩
      rw [hv₀, vertex_succAbove_eq hσ, e]
      simp only [comp_apply, toSingular_vertex, hi]
    · obtain ⟨r, q, -, hq⟩ := exists_toSingular_eq τ' (τ'.toTriangulation.complex.vertex v)
      obtain ⟨i, hi⟩ : ∃ i, r.vertex i = v := by
        by_contra h
        push Not at h
        have hq1 : ∑ i, q i = 1 := q.2.2
        simp [← hq, AbstractSimplicialComplex.vertex_apply, h] at hq1
      obtain ⟨a, ha, e⟩ := hfree _ (Or.inr ⟨r, rfl⟩)
      refine ⟨a, ha, i, S.vertex_injective ?_⟩
      rw [hv₁, vertex_succAbove_eq hσ, e]
      simp only [comp_apply, toSingular_vertex, hi]
  -- vertices of the ends in one simplex are on one free face
  have hrim : ∀ s ∈ S.faces, (∀ w ∈ s, w ∈ V) →
      ∃ a, T.mate a = none ∧ ∀ w ∈ s, ∃ l, w = (σ a.1).vertex (a.2.succAbove l) := by
    intro s hs hsV
    obtain ⟨t, ht⟩ := hcover s hs
    have hp : ∀ w ∈ s, ∃ p, (σ t).vertex p = w := fun w hw => by
      have : w ∈ range ((σ t).1.orderEmbOfFin (σ t).2.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact ht hw
      exact this
    obtain ⟨w, hw⟩ := S.nonempty_of_mem s hs
    obtain ⟨p, hpw⟩ := hp w hw
    obtain ⟨a, ha, hl⟩ := hfull t (Finset.univ.filter fun p => (σ t).vertex p ∈ s)
      ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hpw ▸ hw⟩⟩
      fun p hp => hon _ (hsV _ (Finset.mem_filter.1 hp).2)
    refine ⟨a, ha, fun w hw => ?_⟩
    obtain ⟨p, rfl⟩ := hp w hw
    exact hl p (Finset.mem_filter.2 ⟨Finset.mem_univ p, hw⟩)
  refine ⟨ι₀, ι₁, hι₀, hι₁, fun s => ⟨fun hs => ?_, hm₀ s⟩, fun s => ⟨fun hs => ?_, hm₁ s⟩,
    hne, fun a b hab => ?_, ha₀, ha₁, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · obtain ⟨a, ha, hl⟩ := hrim _ hs fun w hw => Finset.mem_union_left _
      (Finset.image_subset_image (Finset.subset_univ s) hw)
    obtain ⟨v₀, hv₀s⟩ := Finset.image_nonempty.1 (S.nonempty_of_mem _ hs)
    rcases hone a ha with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine τ.toTriangulation.down_closed r.1 r.2.1 s (fun v hv => ?_) ⟨v₀, hv₀s⟩
      obtain ⟨l, hl'⟩ := hl _ (Finset.mem_image_of_mem ι₀ hv)
      rw [hι₀.injective (hl'.trans (hr l))]
      exact Finset.orderEmbOfFin_mem _ _ _
    · obtain ⟨l, hl'⟩ := hl _ (Finset.mem_image_of_mem ι₀ hv₀s)
      exact absurd (hl'.trans (hr l)) (hne _ _)
  · obtain ⟨a, ha, hl⟩ := hrim _ hs fun w hw => Finset.mem_union_right _
      (Finset.image_subset_image (Finset.subset_univ s) hw)
    obtain ⟨v₀, hv₀s⟩ := Finset.image_nonempty.1 (S.nonempty_of_mem _ hs)
    rcases hone a ha with ⟨r, hr⟩ | ⟨r, hr⟩
    · obtain ⟨l, hl'⟩ := hl _ (Finset.mem_image_of_mem ι₁ hv₀s)
      exact absurd ((hl'.trans (hr l)).symm) (hne _ _)
    · refine τ'.toTriangulation.down_closed r.1 r.2.1 s (fun v hv => ?_) ⟨v₀, hv₀s⟩
      obtain ⟨l, hl'⟩ := hl _ (Finset.mem_image_of_mem ι₁ hv)
      rw [hι₁.injective (hl'.trans (hr l))]
      exact Finset.orderEmbOfFin_mem _ _ _
  · obtain ⟨f, ha, hl⟩ := hrim _ hab fun w hw => by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      · exact Finset.mem_singleton.1 hw ▸
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
    obtain ⟨l, hl₀⟩ := hl _ (Finset.mem_insert_self _ _)
    obtain ⟨l', hl₁⟩ := hl _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases hone f ha with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact hne (r.vertex l') b ((hl₁.trans (hr l')).symm)
    · exact hne a (r.vertex l) (hl₀.trans (hr l))
  · obtain ⟨f, hf, q, hq⟩ :=
      (exists_mem_endFaces W τ τ').1 (hz : S.toHomeomorph z ∈ (𝓡∂ (2 + 1)).boundary W.carrier)
    obtain ⟨a, ha, rfl⟩ := hfree f hf
    rw [faceMapping, ← hσ] at hq
    intro w hw
    rw [← S.toHomeomorph.injective hq] at hw
    have hw' : (stdSimplex.map (σ a.1).vertex
        (stdSimplex.map a.2.succAbove q) : Fin S.numVertices → ℝ) w ≠ 0 := hw
    rw [stdSimplex.map_comp_apply] at hw'
    obtain ⟨l, hl, -⟩ := exists_weight_of_map_ne hw'
    rw [← hl, comp_apply]
    rcases hone a ha with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [hr l]
    exacts [Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 z.2
    set u := Finset.univ.filter fun w => (z : Fin S.numVertices → ℝ) w ≠ 0 with hu
    obtain ⟨a, ha, hl⟩ := hrim u (S.down_closed s hs u
      (fun w hw => by_contra fun h => (Finset.mem_filter.1 hw).2 (hzs.2 w h))
      (Finset.nonempty_iff_ne_empty.2 fun h0 => by
        have : ∀ w, (z : Fin S.numVertices → ℝ) w = 0 := fun w => by_contra fun hw =>
          Finset.notMem_empty w (h0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩)
        have hz1 : ∑ w, (z : Fin S.numVertices → ℝ) w = 1 := hzs.1.2
        simp [this] at hz1))
      fun w hw => hz w (Finset.mem_filter.1 hw).2
    have hinj : Injective ((σ a.1).vertex ∘ a.2.succAbove) :=
      (σ a.1).vertex.injective.comp Fin.succAbove_right_injective
    have hout : ∀ w ∉ Finset.univ.image ((σ a.1).vertex ∘ a.2.succAbove),
        (z : Fin S.numVertices → ℝ) w = 0 := fun w hw => by_contra fun h => hw (by
      obtain ⟨l, rfl⟩ := hl w (Finset.mem_filter.2 ⟨Finset.mem_univ w, h⟩)
      exact Finset.mem_image_of_mem ((σ a.1).vertex ∘ a.2.succAbove) (Finset.mem_univ l))
    let q : stdSimplex ℝ (Fin 3) :=
      ⟨fun i => (z : Fin S.numVertices → ℝ) ((σ a.1).vertex (a.2.succAbove i)),
        fun i => hzs.1.1 _, by
          rw [← hzs.1.2]
          exact (Finset.sum_image fun p _ p' _ e => hinj e).symm.trans
            (Finset.sum_subset (Finset.subset_univ _) fun w _ hw => hout w hw)⟩
    show S.toHomeomorph z ∈ (𝓡∂ (2 + 1)).boundary W.carrier
    refine (exists_mem_endFaces W τ τ').2
      ⟨_, hF.subset (⟨a, ha, rfl⟩ : faceMapping T a ∈ freeFaces T), q, ?_⟩
    rw [faceMapping, ← hσ]
    refine congrArg S.toHomeomorph (Subtype.ext (funext fun w => ?_))
    show (stdSimplex.map (σ a.1).vertex (stdSimplex.map a.2.succAbove q) :
      Fin S.numVertices → ℝ) w = _
    rw [stdSimplex.map_comp_apply]
    by_cases hw : w ∈ Finset.univ.image ((σ a.1).vertex ∘ a.2.succAbove)
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hw
      rw [map_apply_of_injective hinj]
      rfl
    · rw [hout w hw]
      by_contra hne
      obtain ⟨l, hl, -⟩ := exists_weight_of_map_ne hne
      exact hw (hl ▸ Finset.mem_image_of_mem _ (Finset.mem_univ l))

end FieldTheoryResults.Orbifold

end
