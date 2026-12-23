/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimSum
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Vertices
import Canon.Lemmas.HQFT.StateSum.Existence.GlueValue

/-!
# The state sum with a rim functional on the system of a triangulation

When the tetrahedra of a glued system are those of a triangulation, its sum with a functional is
the sum over the labels of the edges and the states of the triangles of the triangulation, with
the functional evaluated at the middles of the edges and triangles.

## Main definitions

* `FieldTheoryResults.RimSystem.edgePoint`, `FieldTheoryResults.RimSystem.trianglePoint`: the middles of the edges and
  of the triangles of a triangulation.

## Main results

* `FieldTheoryResults.RimSystem.edgePoint_eq_edgeCentre`, `FieldTheoryResults.RimSystem.trianglePoint_eq_faceCentre`:
  they are the middles of the system.
* `FieldTheoryResults.RimSystem.systemSumWith_eq_sum_triangulation`: the state sum.
-/

open Function Set StateSum PreAbstractSimplicialComplex
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

variable {W : Type} [TopologicalSpace W] (S : TriangulationB W)

/-- The middle of an edge of a triangulation. -/
def edgePoint (e : S.complex.toPreAbstractSimplicialComplex.OrdEdge) : W :=
  S.toHomeomorph ⟨stdSimplex.map ![e.1.1, e.1.2] stdSimplex.barycenter,
    S.complex.map_mem_realization _ e.2.2 (fun i => by fin_cases i <;> simp) _⟩

/-- The middle of a triangle of a triangulation. -/
def trianglePoint (f : S.complex.toPreAbstractSimplicialComplex.OrdTriangle) : W :=
  S.toHomeomorph ⟨stdSimplex.map ![f.1.1, f.1.2.1, f.1.2.2] stdSimplex.barycenter,
    S.complex.map_mem_realization _ f.2.2.2 (fun i => by fin_cases i <;> simp) _⟩

theorem injective_edgePoint : Injective (edgePoint S) := fun e e' h => by
  have h₁ : edgeMiddle e.1.1 e.1.2 = edgeMiddle e'.1.1 e'.1.2 :=
    stdSimplex.ext (congrArg Subtype.val (S.toHomeomorph.injective h) :)
  obtain ⟨ha, hb⟩ := edgeMiddle_injective e.2.1 e'.2.1 h₁
  exact Subtype.ext (Prod.ext ha hb)

theorem injective_trianglePoint : Injective (trianglePoint S) := fun f f' h => by
  have h₁ : (stdSimplex.map ![f.1.1, f.1.2.1, f.1.2.2] stdSimplex.barycenter :
      stdSimplex ℝ (Fin S.numVertices)) =
      stdSimplex.map ![f'.1.1, f'.1.2.1, f'.1.2.2] stdSimplex.barycenter :=
    stdSimplex.ext (congrArg Subtype.val (S.toHomeomorph.injective h) :)
  have hrange : ∀ g : Fin 3 → Fin S.numVertices, StrictMono g → ∀ i,
      (stdSimplex.map g stdSimplex.barycenter : Fin S.numVertices → ℝ) i ≠ 0 ↔ i ∈ range g := by
    intro g hg i
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    constructor
    · intro hne
      obtain ⟨l, hl, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact ⟨l, (Finset.mem_filter.1 hl).2⟩
    · rintro ⟨l, rfl⟩
      rw [Finset.sum_eq_single l
        (fun q hq hne => absurd (hg.injective (Finset.mem_filter.1 hq).2) hne) (by simp)]
      exact show (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)).1 l ≠ 0 by simp
  have hmono : ∀ g : S.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      StrictMono ![g.1.1, g.1.2.1, g.1.2.2] := fun g => Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [g.2.1, g.2.2.1]
  have e := ((hmono f).range_inj (hmono f')).1 (Set.ext fun i => by
    rw [← hrange _ (hmono f), h₁, hrange _ (hmono f')])
  exact Subtype.ext (Prod.ext (congrFun e 0) (Prod.ext (congrFun e 1) (congrFun e 2)))

variable {S} {B : Set W} {T : TetraSystem W B} {σ : Fin T.card ≃ S.Simplex 3}
  (hσ : ∀ t, (σ t).toSingular = T.cell t)

include hσ in
/-- The middle of an edge of a tetrahedron of the system is that of the triangulation. -/
theorem edgePoint_eq_edgeCentre {e : S.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {t : Fin T.card} {a b : Fin 4} (he : e.1 = ((σ t).vertex a, (σ t).vertex b)) :
    edgePoint S e = T.edgeCentre t a b := by
  rw [edgeCentre, ← hσ t]
  refine congrArg S.toHomeomorph (Subtype.ext (congrArg
    (fun z : stdSimplex ℝ (Fin S.numVertices) => (z : Fin S.numVertices → ℝ)) ?_))
  rw [map_edgeMiddle, edgeMiddle]
  have h₁ : (e.1 : Fin S.numVertices × Fin S.numVertices).1 = (σ t).vertex a := congrArg Prod.fst he
  have h₂ : (e.1 : Fin S.numVertices × Fin S.numVertices).2 = (σ t).vertex b := congrArg Prod.snd he
  rw [h₁, h₂]

include hσ in
/-- The middle of a face of a tetrahedron of the system is that of the triangulation. -/
theorem trianglePoint_eq_faceCentre {f : S.complex.toPreAbstractSimplicialComplex.OrdTriangle}
    {t : Fin T.card} {j : Fin 4}
    (hf : f.1 = ((σ t).vertex (j.succAbove 0), (σ t).vertex (j.succAbove 1),
      (σ t).vertex (j.succAbove 2))) :
    trianglePoint S f = T.faceCentre t j := by
  rw [TetraSystem.faceCentre, ← hσ t]
  refine congrArg S.toHomeomorph (Subtype.ext (congrArg
    (fun z : stdSimplex ℝ (Fin S.numVertices) => (z : Fin S.numVertices → ℝ)) ?_))
  rw [faceMiddle, stdSimplex.map_comp_apply]
  refine congrArg (fun g => stdSimplex.map g stdSimplex.barycenter) (funext fun i => ?_)
  rw [hf]
  fin_cases i <;> rfl

variable (hcover : ∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1)

include hcover in
/-- An edge of the triangulation is one of a tetrahedron of the system. -/
theorem exists_edge (e : S.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    ∃ t a b, a < b ∧ e.1 = ((σ t).vertex a, (σ t).vertex b) := by
  obtain ⟨t, ht⟩ := hcover _ e.2.2
  have hmem : ∀ {x}, x ∈ (σ t).1 → ∃ a, (σ t).vertex a = x := fun {x} hx => by
    have : x ∈ range ((σ t).1.orderEmbOfFin (σ t).2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact this
  obtain ⟨a, ha⟩ := hmem (ht (Finset.mem_insert_self _ _))
  obtain ⟨b, hb⟩ := hmem (ht (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  exact ⟨t, a, b, (σ t).vertex.lt_iff_lt.1 (ha ▸ hb ▸ e.2.1), Prod.ext ha.symm hb.symm⟩

include hcover in
/-- A triangle of the triangulation is a face of a tetrahedron of the system. -/
theorem exists_face (f : S.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ∃ t, ∃ j : Fin 4, f.1 = ((σ t).vertex (j.succAbove 0), (σ t).vertex (j.succAbove 1),
      (σ t).vertex (j.succAbove 2)) := by
  obtain ⟨t, ht⟩ := hcover _ f.2.2.2
  have hmem : ∀ {x}, x ∈ (σ t).1 → ∃ a, (σ t).vertex a = x := fun {x} hx => by
    have : x ∈ range ((σ t).1.orderEmbOfFin (σ t).2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact this
  obtain ⟨a, ha⟩ := hmem (ht (Finset.mem_insert_self _ _))
  obtain ⟨b, hb⟩ := hmem (ht (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  obtain ⟨c, hc⟩ := hmem (ht (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  obtain ⟨j, h₀, h₁, h₂⟩ := exists_succAbove_eq_of_lt
    ((σ t).vertex.lt_iff_lt.1 (ha ▸ hb ▸ f.2.1)) ((σ t).vertex.lt_iff_lt.1 (hb ▸ hc ▸ f.2.2.1))
  exact ⟨t, j, by rw [h₀, h₁, h₂, ha, hb, hc]⟩

include hσ hcover in
/-- The edges of the triangulation name the middles of the edges of the system. -/
theorem image_edgePoint [Fintype S.complex.toPreAbstractSimplicialComplex.OrdEdge] :
    Finset.univ.image (edgePoint S) = T.edgeCentres := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_edgeCentres]
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨t, a, b, hab, he⟩ := exists_edge hcover e
    exact ⟨t, a, b, hab, (edgePoint_eq_edgeCentre hσ he).symm⟩
  · rintro ⟨t, a, b, hab, rfl⟩
    exact ⟨⟨_, (σ t).vertex.strictMono hab, pair_mem_faces t a b⟩, edgePoint_eq_edgeCentre hσ rfl⟩

include hσ hcover in
/-- The triangles of the triangulation name the middles of the faces of the system. -/
theorem image_trianglePoint [Fintype S.complex.toPreAbstractSimplicialComplex.OrdTriangle] :
    Finset.univ.image (trianglePoint S) = T.faceCentres := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_faceCentres]
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨t, j, hf⟩ := exists_face hcover f
    exact ⟨t, j, (trianglePoint_eq_faceCentre hσ hf).symm⟩
  · rintro ⟨t, j, rfl⟩
    exact ⟨⟨_, (σ t).vertex.strictMono (Fin.strictMono_succAbove j (by decide)),
      (σ t).vertex.strictMono (Fin.strictMono_succAbove j (by decide)),
      S.down_closed _ (σ t).2.1 _ (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
        (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
          (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _))))
        (Finset.insert_nonempty _ _)⟩, trianglePoint_eq_faceCentre hσ rfl⟩

include hσ hcover in
/-- The vertices of the system are those of the triangulation. -/
theorem card_vertexPoints : T.vertexPoints.card = S.numVertices := by
  choose τ hτ using fun v : Fin S.numVertices => hcover _ (S.singleton_mem v)
  have hmem : ∀ v, ∃ a, (σ (τ v)).vertex a = v := fun v => by
    have : v ∈ range ((σ (τ v)).1.orderEmbOfFin (σ (τ v)).2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hτ v (Finset.mem_singleton_self v)
    exact this
  choose A hA using hmem
  rw [← Finset.card_fin S.numVertices]
  refine (Finset.card_bij (fun v _ => T.cell (τ v) (stdSimplex.vertex (A v)))
    (fun v _ => T.mem_vertexPoints.2 ⟨_, _, rfl⟩) (fun v _ w _ e => ?_) fun x hx => ?_).symm
  · rw [cell_eq_iff_map hσ, stdSimplex.map_vertex, stdSimplex.map_vertex, hA, hA] at e
    by_contra hne
    have := DFunLike.congr_fun e v
    simp [stdSimplex.vertex_coe, hne] at this
  · obtain ⟨t, i, rfl⟩ := T.mem_vertexPoints.1 hx
    exact ⟨(σ t).vertex i, Finset.mem_univ _, (cell_eq_iff_map hσ).2
      (by rw [stdSimplex.map_vertex, stdSimplex.map_vertex, hA])⟩

variable {k : Type*} [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀)

include hσ in
/-- The weights of the tetrahedra of the system are those of the triangulation. -/
theorem prod_cellWeight_eq [Fintype S.complex.toPreAbstractSimplicialComplex.OrdTetrahedron]
    (χ : W → J) (r : W → I₀) :
    ∏ t, cellWeight T gp gn t χ r =
      ∏ x : S.complex.toPreAbstractSimplicialComplex.OrdTetrahedron, tetScalar gp gn
        (S.signedOrderings fun s => -(if T.positive (σ.symm s) then -1 else 1))
        (χ ∘ edgePoint S) (r ∘ trianglePoint S) x := by
  let tet : Fin T.card → S.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := fun t =>
    ⟨((σ t).vertex 0, (σ t).vertex 1, (σ t).vertex 2, (σ t).vertex 3),
      (σ t).vertex.strictMono (by decide), (σ t).vertex.strictMono (by decide),
      (σ t).vertex.strictMono (by decide),
      S.down_closed _ (σ t).2.1 _ (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
        (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
          (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
            (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _)))))
        (Finset.insert_nonempty _ _)⟩
  have htoFun : ∀ t, (tet t).toFun = ⇑(σ t).vertex := fun t => by
    funext i
    fin_cases i <;> rfl
  have htet_img : ∀ t, (σ t).1 = Finset.univ.image (tet t).toFun := fun t => by
    rw [htoFun]
    exact (Finset.image_orderEmbOfFin_univ _ _).symm
  have htet : Bijective tet := by
    refine ⟨fun t t' e => σ.injective (Subtype.ext ?_), fun x => ?_⟩
    · rw [htet_img, htet_img, e]
    · obtain ⟨s, hs⟩ := TriangulationB.exists_simplex_toFun x
      obtain ⟨t, rfl⟩ := σ.surjective s
      refine ⟨t, ?_⟩
      have hx : StrictMono x.toFun := Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i
        exacts [x.2.1, x.2.2.1, x.2.2.2.1]
      have hv : x.toFun = ⇑(σ t).vertex :=
        Finset.orderEmbOfFin_unique (σ t).2.2 (fun i => by simp [hs]) hx
      exact Subtype.ext (Prod.ext (congrFun hv 0).symm (Prod.ext (congrFun hv 1).symm
        (Prod.ext (congrFun hv 2).symm (congrFun hv 3).symm)))
  have hpos : ∀ t, (tet t).toFun ∈ S.signedOrderings
      (fun s => -(if T.positive (σ.symm s) then -1 else 1)) ↔ T.positive t = true := fun t => by
    rw [TriangulationB.toFun_mem_signedOrderings_iff _ _ (σ t) (htet_img t),
      Equiv.symm_apply_apply]
    cases T.positive t <;> simp [Units.ext_iff]
  rw [← Equiv.prod_comp (Equiv.ofBijective tet htet)]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [Equiv.ofBijective_apply, cellWeight, tetScalar, hpos, comp_apply]
  rw [edgePoint_eq_edgeCentre hσ (e := (tet t).face3.edge2) (t := t) (a := 0) (b := 1) rfl,
    edgePoint_eq_edgeCentre hσ (e := (tet t).face3.edge1) (t := t) (a := 0) (b := 2) rfl,
    edgePoint_eq_edgeCentre hσ (e := (tet t).face3.edge0) (t := t) (a := 1) (b := 2) rfl,
    edgePoint_eq_edgeCentre hσ (e := (tet t).face0.edge0) (t := t) (a := 2) (b := 3) rfl,
    edgePoint_eq_edgeCentre hσ (e := (tet t).face0.edge1) (t := t) (a := 1) (b := 3) rfl,
    edgePoint_eq_edgeCentre hσ (e := (tet t).face1.edge1) (t := t) (a := 0) (b := 3) rfl,
    trianglePoint_eq_faceCentre hσ (f := (tet t).face0) (t := t) (j := 0) rfl,
    trianglePoint_eq_faceCentre hσ (f := (tet t).face1) (t := t) (j := 1) rfl,
    trianglePoint_eq_faceCentre hσ (f := (tet t).face2) (t := t) (j := 2) rfl,
    trianglePoint_eq_faceCentre hσ (f := (tet t).face3) (t := t) (j := 3) rfl]

variable {G : Type w'} [Group G] (ρ : PathDegree W G) (col : G → Finset J)
  (st : J → J → J → Finset I₀) (d : J → k) (c : k) [Nonempty J] [Nonempty I₀]

include hσ hcover in
/-- **The sum with a functional of the system of a triangulation** runs over the labels of the
edges and the states of the triangles. -/
theorem systemSumWith_eq_sum_triangulation
    [Fintype S.complex.toPreAbstractSimplicialComplex.OrdEdge]
    [Fintype S.complex.toPreAbstractSimplicialComplex.OrdTriangle]
    [Fintype S.complex.toPreAbstractSimplicialComplex.OrdTetrahedron] (hT : T.IsGlued)
    (Φ : (W → J) → (W → I₀) → k) :
    systemSumWith ρ T gp gn col st d c Φ = c⁻¹ ^ S.numVertices *
      ∑ l ∈ Fintype.piFinset fun e : S.complex.toPreAbstractSimplicialComplex.OrdEdge =>
          col (ρ.onEdges S e.1.1 e.1.2),
        (∏ e, d (l e)) *
          ∑ s ∈ Fintype.piFinset fun f : S.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
              st (l f.edge0) (l f.edge1) (l f.edge2),
            Φ (extend (edgePoint S) l fun _ => Classical.arbitrary J)
                (extend (trianglePoint S) s fun _ => Classical.arbitrary I₀) *
              ∏ x : S.complex.toPreAbstractSimplicialComplex.OrdTetrahedron, tetScalar gp gn
                (S.signedOrderings fun s => -(if T.positive (σ.symm s) then -1 else 1)) l s x := by
  have hi := injective_edgePoint S
  have hf := injective_trianglePoint S
  rw [systemSumWith, card_vertexPoints hσ hcover]
  refine congrArg _ ?_
  rw [assignSum_image (W := W) (ι := S.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (e := edgePoint S) (S := Finset.univ) hi.injOn (image_edgePoint hσ hcover)
    (fun e => col (ρ.onEdges S e.1.1 e.1.2)) (fun e _ => ?_) (fun _ => Classical.arbitrary J)
    (H := fun l => (∏ e, d (l e)) *
      ∑ s ∈ Fintype.piFinset fun f : S.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
          st (l f.edge0) (l f.edge1) (l f.edge2),
        Φ (extend (edgePoint S) l fun _ => Classical.arbitrary J)
            (extend (trianglePoint S) s fun _ => Classical.arbitrary I₀) *
          ∏ x : S.complex.toPreAbstractSimplicialComplex.OrdTetrahedron, tetScalar gp gn
            (S.signedOrderings fun s => -(if T.positive (σ.symm s) then -1 else 1)) l s x)
    fun χ _ hχ => ?_]
  · simp only [Finset.mem_univ, if_true]
  · obtain ⟨t, a, b, hab, he⟩ := exists_edge hcover e
    rw [edgePoint_eq_edgeCentre hσ he, colourDeg_edgeCentre ρ T hT hab,
      congrArg Prod.fst he, congrArg Prod.snd he, onEdges_vertex hσ]
  have hχ' : (fun e => if e ∈ (Finset.univ : Finset _) then χ (edgePoint S e)
      else Classical.arbitrary J) = χ ∘ edgePoint S := funext fun e => if_pos (Finset.mem_univ e)
  have hext : extend (edgePoint S) (χ ∘ edgePoint S) (fun _ => Classical.arbitrary J) = χ := by
    funext x
    by_cases hx : ∃ e, edgePoint S e = x
    · obtain ⟨e, rfl⟩ := hx
      rw [hi.extend_apply, comp_apply]
    · rw [extend_apply' _ _ _ hx]
      refine (hχ x fun h => hx ?_).symm
      rw [← image_edgePoint hσ hcover] at h
      exact (Finset.mem_image.1 h).imp fun e he => he.2
  rw [hχ', hext]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← image_edgePoint hσ hcover, Finset.prod_image hi.injOn]
    rfl
  refine (assignSum_image hf.injOn (image_trianglePoint hσ hcover)
    (fun f => st (χ (edgePoint S f.edge0)) (χ (edgePoint S f.edge1)) (χ (edgePoint S f.edge2)))
    (fun f _ => ?_) (fun _ => Classical.arbitrary I₀)
    (H := fun s => Φ χ (extend (trianglePoint S) s fun _ => Classical.arbitrary I₀) *
      ∏ x : S.complex.toPreAbstractSimplicialComplex.OrdTetrahedron, tetScalar gp gn
        (S.signedOrderings fun s => -(if T.positive (σ.symm s) then -1 else 1))
        (χ ∘ edgePoint S) s x)
    fun r _ hr => ?_).trans (by simp only [Finset.mem_univ, if_true, comp_apply])
  · obtain ⟨t, j, hj⟩ := exists_face hcover f
    rw [trianglePoint_eq_faceCentre hσ hj, stateSet_faceCentre,
      edgePoint_eq_edgeCentre hσ (e := f.edge0) (t := t) (a := j.succAbove 1) (b := j.succAbove 2)
        (show (f.1.2.1, f.1.2.2) = _ by rw [hj]),
      edgePoint_eq_edgeCentre hσ (e := f.edge1) (t := t) (a := j.succAbove 0) (b := j.succAbove 2)
        (show (f.1.1, f.1.2.2) = _ by rw [hj]),
      edgePoint_eq_edgeCentre hσ (e := f.edge2) (t := t) (a := j.succAbove 0) (b := j.succAbove 1)
        (show (f.1.1, f.1.2.1) = _ by rw [hj])]
  · have hr' : (fun f => if f ∈ (Finset.univ : Finset _) then r (trianglePoint S f)
        else Classical.arbitrary I₀) = r ∘ trianglePoint S :=
      funext fun f => if_pos (Finset.mem_univ f)
    have hext' : extend (trianglePoint S) (r ∘ trianglePoint S)
        (fun _ => Classical.arbitrary I₀) = r := by
      funext x
      by_cases hx : ∃ f, trianglePoint S f = x
      · obtain ⟨f, rfl⟩ := hx
        rw [hf.extend_apply, comp_apply]
      · rw [extend_apply' _ _ _ hx]
        refine (hr x fun h => hx ?_).symm
        rw [← image_trianglePoint hσ hcover] at h
        exact (Finset.mem_image.1 h).imp fun f hf => hf.2
    rw [hr', hext', prod_cellWeight_eq hσ]

end FieldTheoryResults.RimSystem

end
