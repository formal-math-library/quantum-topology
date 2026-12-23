/-
The coherently ordered complex of a pulled piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Push
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CutPlacing
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SideLoop
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ClassPattern
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetLinks
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.Simplicial
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Vertex

/-!
# The complex of a piece

The tetrahedra of a pulled piece, ordered coherently, form a triangular complex with one vertex
for each label, and its lakes lie over the frontier of the piece.

## Main results

* `LowDimensionalTopology.Tower.injective_vertexLabel_of_manifold`: one vertex for each label.
* `LowDimensionalTopology.Tower.kind_ne_glued_iff_card`: the lakes are the faces of one tetrahedron.
* `LowDimensionalTopology.Tower.IsPulledPiece.exists_pieceComplex`: the complex of a piece.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Knottedness Canon.Chartwise
open NormalSurfaces.Knottedness.Simplicial (apex far edgeDartEquiv)
open Canon (unitVertex topFaces mem_topFaces)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A triangle of labels of a tetrahedron is one of its faces. -/
theorem exists_faceSet_eq_of_subset {β : Type*} [DecidableEq β] {n : ℕ} {v : Fin n → Fin 4 → β}
    {u : Fin n} (hu : Injective (v u)) {w : Finset β} (hw : w.card = 3)
    (hsub : w ⊆ Finset.univ.image (v u)) : ∃ q, Stage.faceSet v (u, q) = w := by
  obtain ⟨z, hz, hzw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := w)
    (t := Finset.univ.image (v u)) (by rw [Finset.card_image_of_injective _ hu, hw]; decide)
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hz
  refine ⟨q, (Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_).symm⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hsub hz)
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.2
      ⟨fun e => hzw (by rwa [show k = q from e] at hz), Finset.mem_univ _⟩)
  · rw [Stage.faceSet, Finset.card_image_of_injective _ hu,
      Finset.card_erase_of_mem (Finset.mem_univ q), hw]
    simp

section Labels

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  (hd : IsTetrahedronList d)
  (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
  (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
include hd hV hman

/-- **The tetrahedra at a vertex are joined through faces at it.** -/
theorem reflTransGen_around_vertex {a : Fin (d.1 + 1)} {t u : Fin (tetraList d).length}
    (hat : a ∈ range (V t)) (hau : a ∈ range (V u)) :
    Relation.ReflTransGen (fun t u => ∃ w : Finset (Fin (d.1 + 1)), w.card = 3 ∧ a ∈ w ∧
      w ⊆ Finset.univ.image (V t) ∧ w ⊆ Finset.univ.image (V u)) t u := by
  classical
  obtain ⟨hinj, hne⟩ := injective_label_and_range hd hV
  have hK := finite_faces_spanComplex (F := {q : Finset (Fin (d.1 + 1)) | ∃ l ∈ d.2,
    q = Finset.univ.filter fun v : Fin (d.1 + 1) => (v : ℕ) ∈ l})
  have hX := hman.toOther.of_homeomorph
    (Homeomorph.setCongr (space_spanComplex_members (d := d))).symm
  have he : ({a} : Finset (Fin (d.1 + 1))).map unitVertex = {unitVertex a} :=
    Finset.map_singleton _ _
  have hmem : ∀ {v}, a ∈ range (V v) →
      unitVertex a ∈ (Finset.univ.image (V v)).map unitVertex := fun {v} ha =>
    Finset.mem_map_of_mem _ (by simpa using ha)
  have hwalk := Canon.reflTransGen_adjAround_vertex hK
    (Canon.isManifoldVertex_of_manifold (v := unitVertex a) hK hX)
    (he ▸ map_mem_faces_spanComplex.2 ⟨Finset.singleton_nonempty a, _,
      (exists_member_iff_image hd hV _).2 ⟨t, rfl⟩, by simpa using hat⟩)
    ((mem_topFaces_iff hd hV hinj hK).2 ⟨t, rfl⟩) (hmem hat)
    ((mem_topFaces_iff hd hV hinj hK).2 ⟨u, rfl⟩) (hmem hau)
  suffices h : ∀ p, Relation.ReflTransGen (Canon.AdjAround (spanComplex {q | ∃ l ∈ d.2,
      q = Finset.univ.filter fun v : Fin (d.1 + 1) => (v : ℕ) ∈ l}) 3 {unitVertex a})
      ((Finset.univ.image (V t)).map unitVertex) p →
      ∀ v, (Finset.univ.image (V v)).map unitVertex = p → Relation.ReflTransGen (fun t u =>
        ∃ w : Finset (Fin (d.1 + 1)), w.card = 3 ∧ a ∈ w ∧
          w ⊆ Finset.univ.image (V t) ∧ w ⊆ Finset.univ.image (V u)) t v from h _ hwalk u rfl
  intro p hp
  induction hp with
  | refl =>
    intro v hv
    rw [injective_image_label hne (Finset.map_injective _ hv)]
  | @tail p q _ hpq ih =>
    obtain ⟨⟨hpK, hp', hpc⟩, ⟨-, hq', -⟩, hcard⟩ := hpq
    obtain ⟨v₀, rfl⟩ := (mem_topFaces_iff hd hV hinj hK).1 ((mem_topFaces hK).2 ⟨hpK, hpc⟩)
    intro v hv
    rw [← hv, ← he, Finset.map_subset_map] at hq'
    rw [← he, Finset.map_subset_map] at hp'
    refine (ih v₀ rfl).tail ⟨Finset.univ.image (V v₀) ∩ Finset.univ.image (V v), ?_,
      Finset.mem_inter.2 ⟨hp' (Finset.mem_singleton_self a), hq' (Finset.mem_singleton_self a)⟩,
      Finset.inter_subset_left, Finset.inter_subset_right⟩
    rw [← hcard, ← hv, ← Finset.map_inter, Finset.card_map]

variable {σ : Fin (tetraList d).length → Equiv.Perm (Fin 4)}
  (h : IsStageData fun t => V t ∘ σ t)

/-- **A label is the label of one vertex of the complex.** -/
theorem injective_vertexLabel_of_manifold : Injective h.vertexLabel := by
  classical
  intro p q hpq
  induction p using Quotient.inductionOn with
  | h e₁ =>
  induction q using Quotient.inductionOn with
  | h e₂ =>
  show h.simplicialComplex.vertexOf e₁ = h.simplicialComplex.vertexOf e₂
  set a := h.vertexLabel (h.simplicialComplex.vertexOf e₁) with ha
  have himg : ∀ r, Finset.univ.image (V r ∘ σ r) = Finset.univ.image (V r) := fun r => by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  have hwalk := reflTransGen_around_vertex hd hV hman
    (a := a) (t := (dartEquiv h e₁).1) (u := (dartEquiv h e₂).1) (mem_range_self _)
    (by rw [ha, show h.vertexLabel (h.simplicialComplex.vertexOf e₁) = _ from hpq]
        exact mem_range_self _)
  suffices ∀ r, Relation.ReflTransGen (fun t u => ∃ w : Finset (Fin (d.1 + 1)), w.card = 3 ∧
      a ∈ w ∧ w ⊆ Finset.univ.image (V t) ∧ w ⊆ Finset.univ.image (V u)) (dartEquiv h e₁).1 r →
      ∀ e, (dartEquiv h e).1 = r → h.vertexLabel (h.simplicialComplex.vertexOf e) = a →
      h.simplicialComplex.vertexOf e₁ = h.simplicialComplex.vertexOf e from
    this _ hwalk e₂ rfl hpq.symm
  intro r hr
  induction hr with
  | refl =>
    intro e het hea
    refine h.vertexOf_eq_of_corner het.symm (h.injective (dartEquiv h e₁).1 ?_)
    exact (h.vertexLabel_vertexOf e₁).symm.trans (hea.symm.trans
      ((h.vertexLabel_vertexOf e).trans
        (congrArg (fun s => V s ((σ s) (dartEquiv h e).2.1)) het)))
  | @tail r r' _ hstep ih =>
    intro e het hea
    obtain ⟨w, hw, haw, hrw, hrw'⟩ := hstep
    obtain ⟨b, hbw, hba⟩ := Finset.exists_mem_ne (by omega : 1 < w.card) a
    rw [← himg] at hrw hrw'
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hrw haw)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hrw hbw)
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 (hrw' haw)
    obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 (hrw' hbw)
    obtain ⟨g, hg⟩ : ∃ g : Fin h.simplicialComplex.size, edgeDartEquiv _ g =
        (r, (i, TruncatedTetrahedron.otherIndex i j)) :=
      ⟨(edgeDartEquiv _).symm _, Equiv.apply_symm_apply _ _⟩
    obtain ⟨g', hg'⟩ : ∃ g' : Fin h.simplicialComplex.size, edgeDartEquiv _ g' =
        (r', (i', TruncatedTetrahedron.otherIndex i' j')) :=
      ⟨(edgeDartEquiv _).symm _, Equiv.apply_symm_apply _ _⟩
    have hfj : far (i, TruncatedTetrahedron.otherIndex i j) = j :=
      Simplicial.ends_otherIndex i j fun e => hba (by rw [← hi, ← hj, e])
    have hfj' : far (i', TruncatedTetrahedron.otherIndex i' j') = j' :=
      Simplicial.ends_otherIndex i' j' fun e => hba (by rw [← hi', ← hj', e])
    have hround := h.eqvGen_of_face (d := g) (e := g') hw (by rw [hg]; exact hi.symm ▸ haw)
      (by rw [hg, hfj]; exact hj.symm ▸ hbw) (by rw [hg]; exact hrw) (by rw [hg']; exact hrw')
      (by rw [hg, hg']; exact hi'.trans hi.symm)
      (by rw [hg, hg', hfj, hfj']; exact hj'.trans hj.symm)
    have hgg' : h.simplicialComplex.vertexOf g = h.simplicialComplex.vertexOf g' := by
      refine Quotient.sound ?_
      clear hg hg'
      induction hround with
      | rel x y hxy =>
        refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (.inr ⟨hxy.1, rfl⟩)) ?_
        rw [hxy.2]
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (.inl rfl))
      | refl x => exact Relation.EqvGen.refl x
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    refine ((ih g (congrArg Prod.fst hg) ?_).trans hgg').trans (h.vertexOf_eq_of_corner ?_ ?_)
    · rw [h.vertexLabel_vertexOf, hg]
      exact hi
    · rw [hg']
      exact het.symm
    · refine h.injective r' ?_
      rw [hg']
      refine hi'.trans (hea.symm.trans ?_)
      rw [h.vertexLabel_vertexOf]
      exact congrArg (fun s => V s ((σ s) (edgeDartEquiv _ e).2.1)) het

omit hd hV hman in
/-- **The lakes are the faces of one tetrahedron.** -/
theorem kind_ne_glued_iff_card (e : Fin h.simplicialComplex.size) :
    h.simplicialComplex.kind e ≠ .glued ↔ (Finset.univ.filter fun t =>
      Stage.faceSet (fun t => V t ∘ σ t) ((dartEquiv h e).1, apex (dartEquiv h e).2) ⊆
        Finset.univ.image (V t)).card = 1 := by
  classical
  set v := fun t => V t ∘ σ t
  set t := (dartEquiv h e).1
  set p := apex (dartEquiv h e).2
  have himg : ∀ r, Finset.univ.image (v r) = Finset.univ.image (V r) := fun r => by
    show Finset.univ.image (V r ∘ σ r) = _
    rw [← Finset.image_image, Finset.image_univ_equiv]
  have hw : (Stage.faceSet v (t, p)).card = 3 := by
    rw [Stage.faceSet, Finset.card_image_of_injective _ (h.injective t),
      Finset.card_erase_of_mem (Finset.mem_univ p)]
    simp
  have hsub : ∀ r q, Stage.faceSet v (r, q) ⊆ Finset.univ.image (V r) := fun r q =>
    himg r ▸ Finset.image_subset_image (Finset.erase_subset _ _)
  constructor
  · intro hk
    refine Finset.card_eq_one.2 ⟨t, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ t, hsub t p⟩, fun u hu => by_contra fun hut => hk ?_⟩⟩
    obtain ⟨q, hq⟩ := exists_faceSet_eq_of_subset (h.injective u) hw
      (himg u ▸ (Finset.mem_filter.1 hu).2)
    show Simplicial.kindOf v (edgeDartEquiv _ e) = .glued
    exact if_pos (Option.isSome_iff_exists.2
      ⟨(u, q), (Stage.partner_eq_some_iff h).2 ⟨hut, hq⟩⟩)
  · intro h1 hk
    obtain ⟨q, hq⟩ := Simplicial.exists_matched_of_kind h hk
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h1
    have hmem : ∀ u, Stage.faceSet v (t, p) ⊆ Finset.univ.image (V u) → u = r := fun u hu =>
      Finset.mem_singleton.1 (hr ▸ Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)
    exact hq.1 ((hmem q.1 (hq.2 ▸ hsub q.1 q.2)).trans (hmem t (hsub t p)).symm)

end Labels

/-- **The complex of a piece**: the coherent order, its triangles, and its lakes over the
frontier. -/
theorem IsPulledPiece.exists_pieceComplex {s : ℕ} {dY d : ℕ × List (List ℕ)}
    {X : Set (EuclideanSpace ℝ (Fin 3))} {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
    {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
    (hp : IsPulledPiece s dY X g d P f π) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (σ : Fin (tetraList d).length → Equiv.Perm (Fin 4)),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) ∧
      (∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), Topology.IsEmbedding e) ∧
      Manifold3.IsIrreducible (tetrahedraSpace d) ∧
      IsEdgeLinked (fun t => V t ∘ σ t) ∧
      ∃ h : IsStageData fun t => V t ∘ σ t, Injective h.vertexLabel ∧
        h.simplicialComplex.IsTriangular ∧
        (∀ e, h.simplicialComplex.kind e ≠ .glued → ∀ z ∈ tetrahedraSpace d,
          (∀ i, z i ≠ 0 → ∃ c, c ≠ apex (dartEquiv h e).2 ∧
            V (dartEquiv h e).1 (σ (dartEquiv h e).1 c) = i) → P z ∈ frontier X) ∧
        ∀ z ∈ tetrahedraSpace d, P z ∈ frontier X →
          ∃ e, h.simplicialComplex.kind e ≠ .glued ∧ ∀ i, z i ≠ 0 → ∃ c,
            c ≠ apex (dartEquiv h e).2 ∧ V (dartEquiv h e).1 (σ (dartEquiv h e).1 c) = i := by
  classical
  have hd := hp.isList
  have := compactSpace_tetrahedraSpace (d := d)
  have hemb : Topology.IsEmbedding ((tetrahedraSpace d).domRestrict P) :=
    ((P.continuous_of_finiteDimensional.comp continuous_subtype_val).isClosedEmbedding
      (injOn_iff_injective.1 hp.injOn)).isEmbedding
  obtain ⟨φ, -⟩ := exists_homeomorph_image hemb
  let e := φ.trans (Homeomorph.setCongr hp.image_eq)
  have hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) :=
    hp.isManifold.of_homeomorph e.symm
  have hedge : P '' edgeSet (tetrahedraSpace d) = frontier X := by
    rw [← edgeSet_image hemb, hp.image_eq]
    exact edgeSet_eq_frontier hp.isPolyhedronWith.isClosed hp.isManifold
  obtain ⟨V, hV, hinj, hne, -, -⟩ := Haken.exists_memberLabels hd
  obtain ⟨W, hW, hσ, -⟩ := exists_orientedLabels hd hman ⟨_, hemb⟩
  choose σ hσ using hσ
  obtain rfl : W = fun t => V t ∘ σ t := funext fun t => funext fun a =>
    Fin.ext ((hσ t a).trans (hV t _))
  have himg : ∀ r, Finset.univ.image (V r ∘ σ r) = Finset.univ.image (V r) := fun r => by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  refine ⟨V, σ, hV, hman, ⟨_, hemb⟩, forall_bicollar_exists_ball_of_homeomorph e.symm
    fun _ hc => hp.isIrreducible _ hc, ?_, hW,
    injective_vertexLabel_of_manifold hd hV hman hW, hW.isTriangular_simplicialComplex ?_,
    fun x hx z hz hzw => ?_, fun z hz hzX => ?_⟩
  · intro t u b c b' c' hbc hb hc
    refine Relation.ReflTransGen.mono (fun w w' hw => ?_) _ _
      (isEdgeLinked_of_manifold hd hV hman t u (σ t b) (σ t c) (σ u b') (σ u c')
        ((σ t).injective.ne hbc) hb hc)
    obtain ⟨a, i, j, hij, hia, hja, hi, hj, hww, hall⟩ := hw
    refine ⟨(σ w).symm a, (σ w).symm i, (σ w).symm j, (σ w).symm.injective.ne hij,
      (σ w).symm.injective.ne hia, (σ w).symm.injective.ne hja, by simpa using hi,
      by simpa using hj, hww, fun k hk => ?_⟩
    rw [EquivLike.range_comp]
    exact hall _ fun e => hk (by simp [← e])
  · intro a b hab t u hat hbt hau hbu
    simp only [EquivLike.range_comp] at hat hbt hau hbu
    simpa only [himg] using reflTransGen_around_edge hd hV hinj hne hman hab hat hbt hau hbu
  · refine hedge.subset ⟨z, ⟨⟨z, hz⟩, mem_boundary_of_card_eq_one hd hV hman ?_
      ((kind_ne_glued_iff_card hW x).1 hx) fun i hi => ?_, rfl⟩, rfl⟩
    · rw [Stage.faceSet, Finset.card_image_of_injective _ (hW.injective _),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    · obtain ⟨c, hc, rfl⟩ := hzw i hi
      exact Finset.mem_image.2 ⟨c, Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩, rfl⟩
  · obtain ⟨z', hz', hzz'⟩ := hedge.superset hzX
    obtain rfl : z' = z := hp.injOn (Subtype.coe_image_subset _ _ hz') hz hzz'
    obtain ⟨w, hw, h1, hzw⟩ := exists_boundary_face hd hV hinj hne hman hz'
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h1
    have htw := (Finset.mem_filter.1 (ht ▸ Finset.mem_singleton_self t :
      t ∈ Finset.univ.filter fun t => w ⊆ Finset.univ.image (V t))).2
    obtain ⟨q, hq⟩ := exists_faceSet_eq_of_subset (v := fun t => V t ∘ σ t) (hW.injective t)
      hw (htw.trans (himg t).ge)
    obtain ⟨y, hy⟩ := (show ∀ q, ∃ y : Simplicial.EdgeDart, apex y = q by decide +kernel) q
    obtain ⟨x, hx⟩ : ∃ x, dartEquiv hW x = (t, y) :=
      ⟨(dartEquiv hW).symm _, Equiv.apply_symm_apply _ _⟩
    refine ⟨x, (kind_ne_glued_iff_card hW x).2 (by rw [hx, hy, hq]; exact h1), fun i hi => ?_⟩
    obtain ⟨c, hc, hci⟩ := Finset.mem_image.1 (hq ▸ hzw i hi)
    exact ⟨c, by rw [hx, hy]; exact (Finset.mem_erase.1 hc).1, by rw [hx]; exact hci⟩

end LowDimensionalTopology.Tower
