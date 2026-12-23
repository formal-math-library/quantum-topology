import Canon.DefectTQFT.Orbifold.Proofs.Decorated.Gluing
import Canon.DefectTQFT.Orbifold.Proofs.Family.IsSum
import Canon.DefectTQFT.TrivialRT
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Gauge
import Canon.Lemmas.DefectTQFT.TrivialRT.DatumPoint
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Existence
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.DualMarkings
import Canon.Lemmas.DefectTQFT.TrivialRT.Functor.Renumber
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.TensorEndParts
import Canon.Lemmas.StateSum.Swap
import Canon.Lemmas.Triangulation.Purity

/-!
# Laws of the comparison of colourings

The comparison of functions on the colourings of the dual of a triangulated surface with functions
on the colourings of the surface is a retraction, sends the function one on the empty surface to
one and turns the products on disjoint unions into products.

* `DefectTQFT.Comparison.toColourings_mul`
-/

open CategoryTheory MonoidalCategory Finset PreAbstractSimplicialComplex
open scoped Manifold

noncomputable section

universe u v₁ u₁

namespace DefectTQFT

namespace DualCells

variable {k : Type u} [Field k] {A : OrbifoldLabels (_root_.trivialRTData k)} {N : ℕ}
  {K : PreAbstractSimplicialComplex (Fin N)} {sgn : Finset (Fin N) → ℤˣ}

/-- A simplex of the dual of a surface is that of a chain of faces with at most three vertices. -/
theorem exists_objectChain {u : Finset ℕ} {x : Σ i, (_root_.trivialRTData k).Label i}
    (hu : (A.dualComplex 1 K sgn).label u = some x) :
    ∃ c, u = chainCell c ∧ c ∈ (barycentricSubdivision K).faces ∧ (∀ s ∈ c, s.card ≤ 3) ∧
      x = A.stratum (dualCell c).card (sgn (dualCell c)) := by
  change A.dualLabel 1 K sgn u = some x at hu
  rw [OrbifoldLabels.dualLabel] at hu
  split_ifs at hu with h
  · refine ⟨chainOf N u, ?_, h.1.2, fun s hs => by have := h.2 s hs; omega,
      (Option.some.inj hu).symm⟩
    rw [chainCell, chainOf, image_image]
    exact ((image_congr fun m hm => h.1.1 m hm).trans image_id).symm

/-- A point of the dual of a surface is the barycentre of a triangle. -/
theorem exists_objectLineChain (p : LineCell (A.dualComplex 1 K sgn)) :
    ∃ T ∈ K.faces, T.card = 3 ∧ p.cell = chainCell {T} ∧ p.label = A.label 0 := by
  obtain ⟨c, hu, hc, hsmall, hx⟩ := exists_objectChain p.label_eq
  obtain ⟨hmem, -⟩ := dualCell_mem_subset K hc
  have hne : (dualCell c).Nonempty := (K.isRelLowerSet_faces (hc.2.1 _ hmem)).1
  have hp : (dualCell c).card = 3 := by
    have := congrArg (fun z => (z.1 : ℕ)) hx
    simp only [stratum_fst A hne.card_pos ((hsmall _ hmem).trans (by omega))] at this
    change (1 : ℕ) = _ at this
    omega
  obtain ⟨a, ha⟩ := card_eq_one.1 (show c.card = 1 by
    have := p.card_eq
    rw [hu, card_chainCell] at this
    omega)
  have hca : dualCell c = a := mem_singleton.1 (ha ▸ hmem)
  refine ⟨a, hca ▸ hc.2.1 _ hmem, hca ▸ hp, by rw [hu, ha], ?_⟩
  rw [hp, show A.stratum 3 (sgn (dualCell c)) = ⟨1, A.label 0⟩ from rfl] at hx
  exact eq_of_heq (Sigma.ext_iff.1 hx).2

/-- An edge of the dual of a surface joins the barycentres of an edge and of a triangle at it. -/
theorem exists_objectSurfaceChain (s : SurfaceCell (A.dualComplex 1 K sgn)) :
    ∃ e T, T ∈ K.faces ∧ e.card = 2 ∧ T.card = 3 ∧ e ⊆ T ∧ s.cell = chainCell {e, T} ∧
      s.label = A.label 1 := by
  obtain ⟨c, hu, hc, hsmall, hx⟩ := exists_objectChain s.label_eq
  obtain ⟨hmem, hle⟩ := dualCell_mem_subset K hc
  have hne : (dualCell c).Nonempty := (K.isRelLowerSet_faces (hc.2.1 _ hmem)).1
  have hp : (dualCell c).card = 2 := by
    have := congrArg (fun z => (z.1 : ℕ)) hx
    simp only [stratum_fst A hne.card_pos ((hsmall _ hmem).trans (by omega))] at this
    change (2 : ℕ) = _ at this
    omega
  obtain ⟨T, hT⟩ := card_eq_one.1 (show (c.erase (dualCell c)).card = 1 by
    have := s.card_eq
    rw [hu, card_chainCell] at this
    rw [card_erase_of_mem hmem]
    omega)
  have hTc : T ∈ c.erase (dualCell c) := hT.symm ▸ mem_singleton_self T
  have h1 := card_lt_card ((hle T (mem_of_mem_erase hTc)).ssubset_of_ne (mem_erase.1 hTc).1.symm)
  have := hsmall T (mem_of_mem_erase hTc)
  refine ⟨dualCell c, T, hc.2.1 T (mem_of_mem_erase hTc), hp, by omega,
    hle T (mem_of_mem_erase hTc), ?_, ?_⟩
  · rw [hu, ← hT, insert_erase hmem]
  · rw [hp, show A.stratum 2 (sgn (dualCell c)) = ⟨2, A.label 1⟩ from rfl] at hx
    exact eq_of_heq (Sigma.ext_iff.1 hx).2

/-- The barycentre of a triangle is a point of the dual of a surface. -/
theorem exists_objectLineCell {T : Finset (Fin N)} (hT : T ∈ K.faces) (h3 : T.card = 3) :
    ∃ p : LineCell (A.dualComplex 1 K sgn), p.cell = chainCell {T} := by
  have hc : ({T} : Finset (Finset (Fin N))) ∈ (barycentricSubdivision K).faces :=
    mem_subdivision hT (singleton_nonempty _) (by simp) (by
      simp only [mem_singleton, forall_eq]
      exact ⟨subset_rfl, card_pos.1 (by omega)⟩)
  have hl : (A.dualComplex 1 K sgn).label (chainCell {T}) = some (A.stratum 3 (sgn T)) := by
    have h : IsNumberedChain K (chainCell {T}) ∧
        ∀ s ∈ chainOf N (chainCell {T}), s.card + 1 ≤ 3 + 1 := by
      refine ⟨⟨fun m hm => ?_, (chainOf_chainCell _).symm ▸ hc⟩, ?_⟩
      · obtain ⟨s, -, rfl⟩ := mem_image.1 hm
        rw [vertexSetOf_barycentreNumber]
      · simp [chainOf_chainCell, h3]
    change A.dualLabel 1 K sgn _ = _
    rw [OrbifoldLabels.dualLabel, if_pos h, chainOf_chainCell,
      dualCell_eq K hc (mem_singleton_self T) (by simp), h3]
  exact ⟨LineCell.mk _ _ hl (by rw [card_chainCell, card_singleton]), rfl⟩

/-- The barycentres of a chain move to those of its image. -/
theorem image_endBarycentre_chainCell {X : BordismB.ClosedOrientedManifold 2}
    {τ : OrderedTriangulation X} {M : ℕ} (f : Fin τ.toTriangulation.numVertices → Fin M)
    (c : Finset (Finset (Fin τ.toTriangulation.numVertices))) :
    (chainCell c).image (OrbifoldLabels.endBarycentre f) =
      chainCell (c.image (Finset.image f)) := by
  simp only [chainCell, image_image]
  exact image_congr fun s _ => by
    simp [OrbifoldLabels.endBarycentre, vertexSetOf_barycentreNumber]

end DualCells

namespace Comparison

open Diagonal DualCells

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin n → kˣ} {φ : kˣ}
  {X Y : BordismB.ClosedOrientedManifold 2} {τ : OrderedTriangulation X}
  {A : OrbifoldLabels (_root_.trivialRTData k)}

/-- Every edge of a triangulated surface lies in a triangle. -/
theorem exists_triangle_superset (τ : OrderedTriangulation X)
    (e : τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    ∃ t : τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      e = t.edge0 ∨ e = t.edge1 ∨ e = t.edge2 := by
  obtain ⟨T, hT, hc, hsub⟩ := τ.isOfClass.exists_top_containing (I := 𝓡 2) e.2.2
  rw [finrank_euclideanSpace_fin] at hc
  obtain ⟨t, rfl⟩ := OrdTriangle.exists_verts_eq
    (K := τ.toTriangulation.complex.toPreAbstractSimplicialComplex) hT hc
  have ha : e.1.1 ∈ t.verts := hsub (mem_insert_self _ _)
  have hb : e.1.2 ∈ t.verts := hsub (mem_insert_of_mem (mem_singleton_self _))
  simp only [OrdTriangle.verts, mem_insert, mem_singleton] at ha hb
  have h01 := t.2.1
  have h12 := t.2.2.1
  have hab := e.2.1
  refine ⟨t, ?_⟩
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab <;>
    first
    | exact absurd hab (lt_irrefl _)
    | exact absurd hab (lt_asymm h01)
    | exact absurd hab (lt_asymm h12)
    | exact absurd hab (lt_asymm (h01.trans h12))
    | exact Or.inl (Subtype.ext (Prod.ext ha hb))
    | exact Or.inr (Or.inl (Subtype.ext (Prod.ext ha hb)))
    | exact Or.inr (Or.inr (Subtype.ext (Prod.ext ha hb)))

/-- A colouring of a triangulated surface is given by the colours of its triangles. -/
theorem eq_of_triangleColour_eq {c c' : τ.Colouring k (simples hS)}
    (h : ∀ t, triangleColour c t = triangleColour c' t) : c = c' := by
  obtain ⟨ℓ, i⟩ := c
  obtain ⟨ℓ', i'⟩ := c'
  obtain rfl : ℓ = ℓ' := funext fun e => by
    obtain ⟨t, he⟩ := exists_triangle_superset τ e
    have h' := congrArg Sigma.fst (h t)
    simp only [triangleColour, Prod.mk.injEq] at h'
    rcases he with rfl | rfl | rfl
    exacts [Subtype.ext h'.1, Subtype.ext h'.2.1, Subtype.ext h'.2.2]
  exact congrArg _ (funext fun t => eq_of_heq (Sigma.mk.inj (h t)).2)

section Cells

variable {O : StratifiedComplex (trivialRTLabel k) 1} (hO : O = A.dualObjectComplex τ)
include hO

/-- An edge of the dual lies in the stratum of one edge of the triangulation. -/
theorem exists_objectEdge (s : SurfaceCell O) :
    ∃ e : τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
      dualCell (chainOf _ s.cell) = {e.1.1, e.1.2} := by
  subst hO
  obtain ⟨a, T, hT, ha, h3, haT, hs, -⟩ := exists_objectSurfaceChain s
  have hne : a.Nonempty := card_pos.1 (by omega)
  obtain ⟨e, rfl⟩ := OrdEdge.exists_verts_eq
    (K := τ.toTriangulation.complex.toPreAbstractSimplicialComplex)
    ((τ.toTriangulation.complex.toPreAbstractSimplicialComplex.isRelLowerSet_faces hT).2 haT hne) ha
  refine ⟨e, ?_⟩
  refine (congrArg (fun u => dualCell (chainOf _ u)) hs).trans ?_
  rw [chainOf_chainCell]
  refine dualCell_eq τ.toTriangulation.complex.toPreAbstractSimplicialComplex
    (mem_subdivision hT (insert_nonempty _ _) ?_ ?_) (mem_insert_self _ _) (by
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨subset_rfl, haT⟩)
  · intro x hx y hy _
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [Or.inl subset_rfl, Or.inl haT, Or.inr haT, Or.inl subset_rfl]
  · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨⟨haT, hne⟩, subset_rfl, card_pos.1 (by omega)⟩

/-- A point of the dual is dual to one triangle. -/
theorem exists_pointTriangle (p : LineCell O) :
    ∃ t : τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      p.cell = chainCell {t.verts} := by
  subst hO
  obtain ⟨T, hT, h3, hp, -⟩ := exists_objectLineChain p
  obtain ⟨t, rfl⟩ := OrdTriangle.exists_verts_eq
    (K := τ.toTriangulation.complex.toPreAbstractSimplicialComplex) hT h3
  exact ⟨t, hp⟩

/-- The edge in whose stratum an edge of the dual lies. -/
def objectEdge (s : SurfaceCell O) :
    τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
  (exists_objectEdge hO s).choose

/-- The triangle to which a point of the dual is dual. -/
def pointTriangle (p : LineCell O) :
    τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
  (exists_pointTriangle hO p).choose

theorem objectEdge_spec (s : SurfaceCell O) :
    dualCell (chainOf _ s.cell) = {(objectEdge hO s).1.1, (objectEdge hO s).1.2} :=
  (exists_objectEdge hO s).choose_spec

theorem pointTriangle_spec (p : LineCell O) :
    p.cell = chainCell {(pointTriangle hO p).verts} :=
  (exists_pointTriangle hO p).choose_spec

theorem objectEdge_eq {s : SurfaceCell O}
    {e : τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (h : dualCell (chainOf _ s.cell) = {e.1.1, e.1.2}) : objectEdge hO s = e :=
  OrdEdge.verts_injective ((objectEdge_spec hO s).symm.trans h)

theorem pointTriangle_eq {p : LineCell O}
    {t : τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle}
    (h : p.cell = chainCell {t.verts}) : pointTriangle hO p = t :=
  OrdTriangle.verts_injective
    (singleton_injective (chainCell_injective ((pointTriangle_spec hO p).symm.trans h)))

/-- Every triangle has a point of the dual. -/
theorem pointTriangle_surjective : Function.Surjective (pointTriangle hO) := fun t => by
  subst hO
  obtain ⟨p, hp⟩ := exists_objectLineCell (A := A) (sgn := extendSign τ.sign)
    (show t.verts ∈ τ.toTriangulation.complex.toPreAbstractSimplicialComplex.faces from t.2.2.2)
    (OrdTriangle.card_verts t)
  exact ⟨p, pointTriangle_eq rfl hp⟩

/-- A product over the edges of the dual. -/
theorem finprod_edgeCell (g : SurfaceCell O →
    τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge → k) :
    ∏ᶠ q : EdgeCell τ O, g q.1.1 q.1.2 = ∏ᶠ s, g s (objectEdge hO s) :=
  (finprod_eq_of_bijective (fun s : SurfaceCell O =>
      (⟨(s, objectEdge hO s), objectEdge_spec hO s⟩ : EdgeCell τ O))
    ⟨fun _ _ h => congrArg (fun q : EdgeCell τ O => q.1.1) h, fun ⟨⟨s, _⟩, h⟩ =>
      ⟨s, Subtype.ext (Prod.ext rfl (objectEdge_eq hO h))⟩⟩ fun _ => rfl).symm

/-- A product over the points of the dual. -/
theorem finprod_pointCell (g : LineCell O →
    τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle → k) :
    ∏ᶠ q : PointCell τ O, g q.1.1 q.1.2 = ∏ᶠ p, g p (pointTriangle hO p) :=
  (finprod_eq_of_bijective (fun p : LineCell O =>
      (⟨(p, pointTriangle hO p), pointTriangle_spec hO p⟩ : PointCell τ O))
    ⟨fun _ _ h => congrArg (fun q : PointCell τ O => q.1.1) h, fun ⟨⟨p, _⟩, h⟩ =>
      ⟨p, Subtype.ext (Prod.ext rfl (pointTriangle_eq hO h))⟩⟩ fun _ => rfl).symm

/-- The incoming kernel as a product over the cells of the dual. -/
theorem inKernel_eq (col : ObjectColouring O) (c : τ.Colouring k (simples hS)) :
    inKernel ψ φ τ col c =
      (∏ᶠ s, flagVec n (col.1 s) (c.1 (objectEdge hO s)).1) *
        ∏ᶠ p, if extendSign τ.sign (pointTriangle hO p).verts = 1 then
            lineVec ψ φ S (col.2 p) (triangleColour c (pointTriangle hO p))
          else lineCoord ψ φ S (col.2 p) (triangleColour c (pointTriangle hO p)) :=
  congrArg₂ (· * ·) (finprod_edgeCell hO fun s e => flagVec n (col.1 s) (c.1 e).1)
    (finprod_pointCell hO fun p t => if extendSign τ.sign t.verts = 1 then
        lineVec ψ φ S (col.2 p) (triangleColour c t)
      else lineCoord ψ φ S (col.2 p) (triangleColour c t))

/-- The outgoing kernel as a product over the cells of the dual. -/
theorem outKernel_eq (col : ObjectColouring O) (c : τ.Colouring k (simples hS)) :
    outKernel ψ φ τ col c =
      (∏ᶠ s, flagCoord n (col.1 s) (c.1 (objectEdge hO s)).1) *
        ∏ᶠ p, if extendSign τ.sign (pointTriangle hO p).verts = 1 then
            lineCoord ψ φ S (col.2 p) (triangleColour c (pointTriangle hO p))
          else lineVec ψ φ S (col.2 p) (triangleColour c (pointTriangle hO p)) :=
  congrArg₂ (· * ·) (finprod_edgeCell hO fun s e => flagCoord n (col.1 s) (c.1 e).1)
    (finprod_pointCell hO fun p t => if extendSign τ.sign t.verts = 1 then
        lineCoord ψ φ S (col.2 p) (triangleColour c t)
      else lineVec ψ φ S (col.2 p) (triangleColour c t))

/-- The kernels are dual. -/
theorem sum_inKernel_mul_outKernel
    (hA1 : (A.label 1 : trivialRTLabel k 2) = sphericalSurface ψ φ)
    (hA0 : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
    [Fintype (SurfaceCell O)] [Fintype (LineCell O)] [DecidableEq (SurfaceCell O)]
    [DecidableEq (LineCell O)] (c c' : τ.Colouring k (simples hS)) :
    open Classical in
    ∑ col : ObjectColouring O, inKernel ψ φ τ col c * outKernel ψ φ τ col c' =
      if c = c' then 1 else 0 := by
  classical
  have hs : ∀ s : SurfaceCell O, s.label = sphericalSurface ψ φ := fun s => by
    subst hO
    obtain ⟨_, _, -, -, -, -, -, hl⟩ := exists_objectSurfaceChain s
    exact hl.trans hA1
  have hp : ∀ p : LineCell O, p.label = sphericalLine S ψ φ := fun p => by
    subst hO
    obtain ⟨_, -, -, -, hl⟩ := exists_objectLineChain p
    exact hl.trans hA0
  calc ∑ col : ObjectColouring O, inKernel ψ φ τ col c * outKernel ψ φ τ col c'
      = ∑ col : ObjectColouring O,
          (∏ s, flagVec n (col.1 s) (c.1 (objectEdge hO s)).1 *
              flagCoord n (col.1 s) (c'.1 (objectEdge hO s)).1) *
            ∏ p, (if extendSign τ.sign (pointTriangle hO p).verts = 1 then
                lineVec ψ φ S (col.2 p) (triangleColour c (pointTriangle hO p)) *
                  lineCoord ψ φ S (col.2 p) (triangleColour c' (pointTriangle hO p))
              else lineVec ψ φ S (col.2 p) (triangleColour c' (pointTriangle hO p)) *
                lineCoord ψ φ S (col.2 p) (triangleColour c (pointTriangle hO p))) := by
        refine sum_congr rfl fun col _ => ?_
        rw [inKernel_eq hO, outKernel_eq hO]
        simp only [finprod_eq_prod_of_fintype]
        rw [mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
        congr 1
        exact prod_congr rfl fun p _ => by split_ifs <;> ring
    _ = (∏ s : SurfaceCell O, ∑ i : Fin s.label.rank,
          flagVec n i (c.1 (objectEdge hO s)).1 * flagCoord n i (c'.1 (objectEdge hO s)).1) *
        ∏ p : LineCell O, ∑ i : Fin p.label.rank,
          (if extendSign τ.sign (pointTriangle hO p).verts = 1 then
              lineVec ψ φ S i (triangleColour c (pointTriangle hO p)) *
                lineCoord ψ φ S i (triangleColour c' (pointTriangle hO p))
            else lineVec ψ φ S i (triangleColour c' (pointTriangle hO p)) *
              lineCoord ψ φ S i (triangleColour c (pointTriangle hO p))) := by
        rw [Fintype.prod_sum, Fintype.prod_sum, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    _ = _ := by
        rw [prod_congr rfl fun s _ => sum_flagVec_mul_flagCoord (Diagonal.rank_eq (hs s)) _ _]
        by_cases h : c = c'
        · subst h
          rw [if_pos rfl, prod_congr rfl fun s _ => if_pos rfl, prod_const_one, one_mul]
          refine prod_eq_one fun p _ => ?_
          split_ifs <;> rw [sum_lineVec_mul_lineCoord (S := S) (hp p), if_pos rfl]
        · obtain ⟨t, ht⟩ := not_forall.1 fun h' => h (eq_of_triangleColour_eq h')
          obtain ⟨p, rfl⟩ := pointTriangle_surjective hO t
          rw [if_neg h, prod_eq_zero (mem_univ p), mul_zero]
          split_ifs <;>
            rw [sum_lineVec_mul_lineCoord (S := S) (hp p),
              if_neg (by first | exact ht | exact Ne.symm ht)]

/-- The comparison is a retraction on the complex of a dual object. -/
theorem toColourings_ofColourings_of_eq
    (hA1 : (A.label 1 : trivialRTLabel k 2) = sphericalSurface ψ φ)
    (hA0 : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
    (h : τ.Colouring k (simples hS) → k) :
    toColourings hS ψ φ τ O (ofColourings hS ψ φ τ O h) = h := by
  classical
  have := Fintype.ofFinite (SurfaceCell O)
  have := Fintype.ofFinite (LineCell O)
  funext c
  change (((surfaceWeight ψ φ τ c)⁻¹ : kˣ) : k) * ∑ᶠ col, inKernel ψ φ τ col c *
    ∑ c', outKernel ψ φ τ col c' * (surfaceWeight ψ φ τ c' : k) * h c' = h c
  rw [finsum_eq_sum_of_fintype]
  simp only [mul_sum]
  rw [sum_comm]
  calc ∑ c', ∑ col : ObjectColouring O, (((surfaceWeight ψ φ τ c)⁻¹ : kˣ) : k) *
        (inKernel ψ φ τ col c *
          (outKernel ψ φ τ col c' * (surfaceWeight ψ φ τ c' : k) * h c'))
      = ∑ c', (((surfaceWeight ψ φ τ c)⁻¹ : kˣ) : k) * (surfaceWeight ψ φ τ c' : k) * h c' *
          if c = c' then 1 else 0 := by
        refine sum_congr rfl fun c' _ => ?_
        rw [← sum_inKernel_mul_outKernel hO hA1 hA0 c c', mul_sum]
        exact sum_congr rfl fun col _ => by ring
    _ = h c := by simp

/-- The comparison takes the function one to one on a dual without vertices. -/
theorem toColourings_empty_of_isEmpty (g : ObjectColouring O → k) (c : τ.Colouring k (simples hS))
    (hτ : τ.toTriangulation.numVertices = 0) (hg : ∀ col, g col = 1) :
    toColourings hS ψ φ τ O g c = 1 := by
  have : IsEmpty (Fin τ.toTriangulation.numVertices) := hτ ▸ Fin.isEmpty
  have : IsEmpty τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    ⟨fun e => isEmptyElim e.1.1⟩
  have : IsEmpty τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    ⟨fun t => isEmptyElim t.1.1⟩
  have : IsEmpty (SurfaceCell O) := ⟨fun s => isEmptyElim (objectEdge hO s)⟩
  have : IsEmpty (LineCell O) := ⟨fun p => isEmptyElim (pointTriangle hO p)⟩
  have hu : Unique (ObjectColouring O) :=
    ⟨⟨(isEmptyElim, isEmptyElim)⟩, fun _ => Prod.ext (funext isEmptyElim) (funext isEmptyElim)⟩
  change (((surfaceWeight ψ φ τ c)⁻¹ : kˣ) : k) * ∑ᶠ col, inKernel ψ φ τ col c * g col = 1
  rw [finsum_unique, inKernel_eq hO, hg, surfaceWeight]
  simp [finprod_of_isEmpty, hτ]

end Cells

/-- A triangulation of the empty surface has no vertices. -/
theorem numVertices_eq_zero_of_unit
    (τ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold 2))) :
    τ.toTriangulation.numVertices = 0 := by
  by_contra h
  have : IsEmpty (𝟙_ (BordismB.ClosedOrientedManifold 2) :
      BordismB.ClosedOrientedManifold 2).carrier :=
    inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier)
  let v : Fin τ.toTriangulation.numVertices := ⟨0, Nat.pos_of_ne_zero h⟩
  exact isEmptyElim (τ.toTriangulation.toHomeomorph ⟨_, Set.mem_iUnion₂.2
    ⟨{v}, τ.toTriangulation.singleton_mem v,
      AbstractSimplicialComplex.single_mem_closedFace (mem_singleton_self v)⟩⟩)

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- Two numberings of the sheets at a point with the line label agree. -/
theorem number_eq_of_label {M : DefectObj (_root_.trivialRTData k)} {p : LineCell M.complex}
    (hp : p.label = sphericalLine S ψ φ) (m m' : Marking p) : m'.number = m.number := by
  obtain ⟨a, ha⟩ := card_eq_one.1 (show p.cell.card = 1 by have := p.card_eq; omega)
  obtain ⟨r, hr, h⟩ := Marking.exists_eq_rotate
    (fun t ht => p.exists_isNextSheet ha (M.equivalent_lineChart p ha) t ht) m m'
  exact Equiv.ext fun t => (h t).trans (DatumSphere.rotation_eq hp hr _)

section Part

variable {τ₁ : OrderedTriangulation Y}
  {f : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  (hf : StrictMono f)
  (hmem : ∀ s ∈ τ₁.toTriangulation.faces, s.image f ∈ τ.toTriangulation.faces)
include hf hmem

/-- An edge of a part as an edge of the whole. -/
def partEdge (e : τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
  ⟨(f e.1.1, f e.1.2), hf e.2.1,
    (by simp [image_insert] : ({e.1.1, e.1.2} : Finset _).image f = {f e.1.1, f e.1.2}) ▸
      hmem _ e.2.2⟩

/-- A triangle of a part as a triangle of the whole. -/
def partTriangle (t : τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
  ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), hf t.2.1, hf t.2.2.1,
    (by simp [image_insert] :
      ({t.1.1, t.1.2.1, t.1.2.2} : Finset _).image f = {f t.1.1, f t.1.2.1, f t.1.2.2}) ▸
      hmem _ t.2.2.2⟩

theorem verts_partTriangle
    (t : τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    (partTriangle hf hmem t).verts = t.verts.image f := by
  simp [OrdTriangle.verts, partTriangle, image_insert]

theorem partEdge_injective : Function.Injective (partEdge hf hmem) := fun _ _ h =>
  Subtype.ext (Prod.ext (hf.injective (congrArg (fun q => q.1.1) h))
    (hf.injective (congrArg (fun q => q.1.2) h)))

/-- A point of the dual of a part is dual to the image of the triangle it has in the part. -/
theorem pointTriangle_part {O O₁ : StratifiedComplex (trivialRTLabel k) 1}
    (hO : O = A.dualObjectComplex τ) (hO₁ : O₁ = A.dualObjectComplex τ₁)
    {l : LineCell O₁ → LineCell O}
    (hl : ∀ p, (l p).cell = p.cell.image (OrbifoldLabels.endBarycentre f)) (p : LineCell O₁) :
    pointTriangle hO (l p) = partTriangle hf hmem (pointTriangle hO₁ p) := by
  refine pointTriangle_eq hO ?_
  rw [hl, pointTriangle_spec hO₁ p, image_endBarycentre_chainCell, image_singleton,
    verts_partTriangle]

variable {cc : τ.Colouring k (simples hS)} {ca : τ₁.Colouring k (simples hS)}
  (hr : Restricts f cc ca)
include hr

theorem colour_partEdge (e : τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    (cc.1 (partEdge hf hmem e)).1 = (ca.1 e).1 :=
  hr.1 e _ rfl

/-- A triangle of a part has the colours it has in the part. -/
theorem triangleColour_partTriangle
    (t : τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    triangleColour cc (partTriangle hf hmem t) = triangleColour ca t := by
  have key : ∀ {x y : TriangleColour k S}, x.1 = y.1 → (x.2 : ℕ) = y.2 → x = y := by
    rintro ⟨a, i⟩ ⟨b, j⟩ rfl h
    exact congrArg (Sigma.mk a) (Fin.ext h)
  refine key (Prod.ext ?_ (Prod.ext ?_ ?_)) (hr.2 t _ rfl)
  · exact hr.1 t.edge0 (partTriangle hf hmem t).edge0 rfl
  · exact hr.1 t.edge1 (partTriangle hf hmem t).edge1 rfl
  · exact hr.1 t.edge2 (partTriangle hf hmem t).edge2 rfl

variable {O O₁ : StratifiedComplex (trivialRTLabel k) 1} (hO : O = A.dualObjectComplex τ)
  (hO₁ : O₁ = A.dualObjectComplex τ₁) {j : SurfaceCell O₁ → SurfaceCell O}
  {l : LineCell O₁ → LineCell O}
  (hj : ∀ s, (j s).cell = s.cell.image (OrbifoldLabels.endBarycentre f))
  (hl : ∀ p, (l p).cell = p.cell.image (OrbifoldLabels.endBarycentre f))
include hO hO₁

include hj in
/-- An edge of the dual of a part has the colour it has in the part. -/
theorem colour_objectEdge (s : SurfaceCell O₁) :
    (cc.1 (objectEdge hO (j s))).1 = (ca.1 (objectEdge hO₁ s)).1 := by
  rw [objectEdge_eq hO (e := partEdge hf hmem (objectEdge hO₁ s)) ?_,
    colour_partEdge hf hmem hr]
  have h := objectEdge_spec hO₁ s
  subst hO₁
  obtain ⟨c, hu, hc, -, -⟩ := exists_objectChain s.label_eq
  rw [hu, chainOf_chainCell] at h
  refine (congrArg (fun u => dualCell (chainOf _ u))
    ((hj s).trans ((congrArg _ hu).trans (image_endBarycentre_chainCell f c)))).trans ?_
  rw [chainOf_chainCell, dualCell_image hc.2.2 hc.1, h]
  simp [partEdge, image_insert]

include hj hl in
/-- The incoming kernel of a part is the product over its cells of the factors in the whole. -/
theorem prod_part_eq_inKernel [Fintype (SurfaceCell O₁)] [Fintype (LineCell O₁)]
    (hsgn : ∀ (s : τ₁.toTriangulation.Simplex 2) (s' : τ.toTriangulation.Simplex 2),
      s'.1 = s.1.image f → τ.sign s' = τ₁.sign s)
    (col : ObjectColouring O) (a : ObjectColouring O₁)
    (has : ∀ s, (col.1 (j s) : ℕ) = a.1 s) (hap : ∀ p, (col.2 (l p) : ℕ) = a.2 p) :
    (∏ s, flagVec n (col.1 (j s)) (cc.1 (objectEdge hO (j s))).1) *
      ∏ p, (if extendSign τ.sign (pointTriangle hO (l p)).verts = 1 then
          lineVec ψ φ S (col.2 (l p)) (triangleColour cc (pointTriangle hO (l p)))
        else lineCoord ψ φ S (col.2 (l p)) (triangleColour cc (pointTriangle hO (l p)))) =
    inKernel ψ φ τ₁ a ca := by
  rw [inKernel_eq hO₁, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  refine congrArg₂ (· * ·) (prod_congr rfl fun s _ => ?_) (prod_congr rfl fun p _ => ?_)
  · rw [has, colour_objectEdge hf hmem hr hO hO₁ hj]
  · rw [hap, pointTriangle_part hf hmem hO hO₁ hl, verts_partTriangle,
      extendSign_eq_of_image (T := τ₁.toTriangulation) hf.injective hmem hsgn
        (show (pointTriangle hO₁ p).verts ∈ τ₁.toTriangulation.faces
          from (pointTriangle hO₁ p).2.2.2) (OrdTriangle.card_verts _),
      triangleColour_partTriangle hf hmem hr]

end Part

section Sum

variable {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {τ : OrderedTriangulation (X ⊗ Y)}
  {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}

/-- The weight of a colouring of a disjoint union is the product of those of the parts. -/
theorem surfaceWeight_eq_mul (hsum : τ.IsSum τ₁ τ₂ f₁ f₂) {cc : τ.Colouring k (simples hS)}
    {ca : τ₁.Colouring k (simples hS)} {cb : τ₂.Colouring k (simples hS)}
    (ha : Restricts f₁ cc ca) (hb : Restricts f₂ cc cb) :
    surfaceWeight ψ φ τ cc = surfaceWeight ψ φ τ₁ ca * surfaceWeight ψ φ τ₂ cb := by
  classical
  have : ∀ {N : ℕ} (K : PreAbstractSimplicialComplex (Fin N)), Finite K.OrdEdge :=
    fun _ => Subtype.finite
  have := Fintype.ofFinite τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge
  have := Fintype.ofFinite τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge
  have := Fintype.ofFinite τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge
  have hN : τ.toTriangulation.numVertices =
      τ₁.toTriangulation.numVertices + τ₂.toTriangulation.numVertices :=
    (Fin.equiv_iff_eq.1 ⟨hsum.equiv⟩).symm
  have hm₁ := hsum.left_mem
  have hm₂ := hsum.right_mem
  have hbij : Function.Bijective (Sum.elim (partEdge hsum.strictMono_left hm₁)
      (partEdge hsum.strictMono_right hm₂)) := by
    refine ⟨Function.Injective.sumElim (partEdge_injective _ _) (partEdge_injective _ _)
      fun a b h => hsum.ne a.1.1 b.1.1 (congrArg (fun e => e.1.1) h), fun e => ?_⟩
    rcases hsum.exists_of_mem (show ({e.1.1, e.1.2} : Finset _) ∈ τ.toTriangulation.faces
      from e.2.2) with ⟨t, ht, hte⟩ | ⟨t, ht, hte⟩
    · obtain ⟨e₀, rfl⟩ := OrdEdge.exists_verts_eq
        (K := τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex) ht (by
          rw [← card_image_of_injective t hsum.strictMono_left.injective, hte]
          exact card_pair e.2.1.ne)
      refine ⟨.inl e₀, OrdEdge.verts_injective (Eq.trans ?_ hte)⟩
      simp [OrdEdge.verts, partEdge, image_insert]
    · obtain ⟨e₀, rfl⟩ := OrdEdge.exists_verts_eq
        (K := τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex) ht (by
          rw [← card_image_of_injective t hsum.strictMono_right.injective, hte]
          exact card_pair e.2.1.ne)
      refine ⟨.inr e₀, OrdEdge.verts_injective (Eq.trans ?_ hte)⟩
      simp [OrdEdge.verts, partEdge, image_insert]
  simp only [surfaceWeight, finprod_eq_prod_of_fintype]
  rw [← (Equiv.ofBijective _ hbij).prod_comp, Fintype.prod_sum_type,
    (congrArg (φ ^ ·) hN).trans (pow_add φ _ _), mul_mul_mul_comm]
  refine congrArg₂ (· * ·) (congrArg _ (prod_congr rfl fun e _ => congrArg ψ ?_))
    (congrArg _ (prod_congr rfl fun e _ => congrArg ψ ?_))
  exacts [colour_partEdge hsum.strictMono_left hm₁ ha e,
    colour_partEdge hsum.strictMono_right hm₂ hb e]

/-- **The comparison turns products on disjoint unions into products.** -/
theorem toColourings_mul (hA0 : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
    (Δ : A.Decoration) (f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices)
    (f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices)
    (hsum : τ.IsSum τ₁ τ₂ f₁ f₂)
    (hf : Set.InjOn (sumBarycentre f₁ f₂) (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.vertices)
    (hN : (Δ.obj τ).complex = (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.map (sumBarycentre f₁ f₂))
    (μ₁ : ObjectMarking (Δ.obj τ₁).complex) (μ₂ : ObjectMarking (Δ.obj τ₂).complex)
    (ν : ObjectMarking (Δ.obj τ).complex) (g : ObjectColouring (Δ.obj τ).complex → k)
    (g₁ : ObjectColouring (Δ.obj τ₁).complex → k) (g₂ : ObjectColouring (Δ.obj τ₂).complex → k)
    (hg : ∀ a b ρ c col', RestrictsToParts (Δ.obj τ₁) (Δ.obj τ₂) μ₁ μ₂ ρ a b c →
      AgreeAlong (sumBarycentre f₁ f₂) ρ c ν col' → g col' = g₁ a * g₂ b)
    (ca cb cc) (ha : Restricts f₁ cc ca) (hb : Restricts f₂ cc cb) :
    toColourings hS ψ φ τ (Δ.obj τ).complex g cc =
      toColourings hS ψ φ τ₁ (Δ.obj τ₁).complex g₁ ca *
        toColourings hS ψ φ τ₂ (Δ.obj τ₂).complex g₂ cb := by
  classical
  have hline : ∀ p : LineCell (Δ.obj τ).complex, p.label = sphericalLine S ψ φ := by
    have key : ∀ {O : StratifiedComplex (trivialRTLabel k) 1}, O = A.dualObjectComplex τ →
        ∀ p : LineCell O, p.label = sphericalLine S ψ φ := by
      rintro _ rfl p
      obtain ⟨_, -, -, -, hl⟩ := exists_objectLineChain p
      exact hl.trans hA0
    exact key (Δ.obj_complex τ)
  have hA := isPartAlong_tensor_left (Δ.obj τ₁) (Δ.obj τ₂)
  have hB := isPartAlong_tensor_right (Δ.obj τ₁) (Δ.obj τ₂)
  have h₀ : IsPartAlong ((Δ.obj τ₁).tensor (Δ.obj τ₂)).complex (Δ.obj τ).complex
      (sumBarycentre f₁ f₂) := hN ▸ isPartAlong_map hf
  obtain ⟨ρ, e, he⟩ := exists_restrictsToParts μ₁ μ₂
  obtain ⟨ν₀, e₀, he₀⟩ := exists_agreeAlong (Y := Δ.obj τ) hf hN ρ
  let E := e.trans e₀
  have hagree : ∀ a b, AgreeAlong (sumBarycentre f₁ f₂) ρ (e (a, b)) ν (E (a, b)) := fun a b => by
    obtain ⟨h1, h2⟩ := (he₀ (e (a, b)) (E (a, b))).2 rfl
    refine ⟨h1, fun p p' hp => ⟨(h2 p p' hp).1, fun t t' ht => ?_⟩⟩
    rw [number_eq_of_label (hline p') (ν₀ p') (ν p')]
    exact (h2 p p' hp).2 t t' ht
  have hS₀ : Function.Bijective fun s : SurfaceCell (Δ.obj τ₁).complex ⊕
      SurfaceCell (Δ.obj τ₂).complex =>
        h₀.surfaceCell (Sum.elim hA.surfaceCell hB.surfaceCell s) := by
    refine Function.Bijective.comp ⟨h₀.surfaceCell_injective, fun t => ?_⟩
      surfaceCell_tensor_bijective
    obtain ⟨s, hs, he'⟩ := StratifiedComplex.exists_of_mem_faces_map
      (show t.cell ∈ (((Δ.obj τ₁).tensor (Δ.obj τ₂)).complex.map (sumBarycentre f₁ f₂)).faces
        from hN ▸ t.mem_faces)
    obtain ⟨v, hv⟩ := StratifiedComplex.nonempty_of_mem_faces hs
    exact h₀.exists_surfaceCell t (StratifiedComplex.mem_vertices_of_mem hs hv)
      (he' ▸ mem_image_of_mem _ hv)
  have hL₀ : Function.Bijective fun s : LineCell (Δ.obj τ₁).complex ⊕
      LineCell (Δ.obj τ₂).complex => h₀.lineCell (Sum.elim hA.lineCell hB.lineCell s) := by
    refine Function.Bijective.comp ⟨h₀.lineCell_injective, fun t => ?_⟩ lineCell_tensor_bijective
    obtain ⟨s, hs, he'⟩ := StratifiedComplex.exists_of_mem_faces_map
      (show t.cell ∈ (((Δ.obj τ₁).tensor (Δ.obj τ₂)).complex.map (sumBarycentre f₁ f₂)).faces
        from hN ▸ t.mem_faces)
    obtain ⟨v, hv⟩ := StratifiedComplex.nonempty_of_mem_faces hs
    exact h₀.exists_lineCell t (StratifiedComplex.mem_vertices_of_mem hs hv)
      (he' ▸ mem_image_of_mem _ hv)
  have hfin : ∀ O : StratifiedComplex (trivialRTLabel k) 1,
      Finite (SurfaceCell O) ∧ Finite (LineCell O) := fun O => ⟨inferInstance, inferInstance⟩
  have := @Fintype.ofFinite _ (hfin (Δ.obj τ).complex).1
  have := @Fintype.ofFinite _ (hfin (Δ.obj τ).complex).2
  have := @Fintype.ofFinite _ (hfin (Δ.obj τ₁).complex).1
  have := @Fintype.ofFinite _ (hfin (Δ.obj τ₁).complex).2
  have := @Fintype.ofFinite _ (hfin (Δ.obj τ₂).complex).1
  have := @Fintype.ofFinite _ (hfin (Δ.obj τ₂).complex).2
  have hev : ∀ u : Finset ℕ, (u.image (2 * ·)).image (sumBarycentre f₁ f₂) =
      u.image (OrbifoldLabels.endBarycentre f₁) := fun u => by
    rw [image_image]
    exact image_congr fun v _ => by simp [sumBarycentre]
  have hod : ∀ u : Finset ℕ, (u.image (2 * · + 1)).image (sumBarycentre f₁ f₂) =
      u.image (OrbifoldLabels.endBarycentre f₂) := fun u => by
    rw [image_image]
    exact image_congr fun v _ => by simp [sumBarycentre, Nat.add_mod,
      show (2 * v + 1) / 2 = v by omega]
  have hK : ∀ a b, inKernel ψ φ τ (E (a, b)) cc =
      inKernel ψ φ τ₁ a ca * inKernel ψ φ τ₂ b cb := fun a b => by
    obtain ⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩ := (he a b (e (a, b))).2 rfl
    obtain ⟨h1, h2⟩ := hagree a b
    have hO := Δ.obj_complex τ
    rw [inKernel_eq hO, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
      ← (Equiv.ofBijective _ hS₀).prod_comp, ← (Equiv.ofBijective _ hL₀).prod_comp,
      Fintype.prod_sum_type, Fintype.prod_sum_type, mul_mul_mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact prod_part_eq_inKernel hsum.strictMono_left hsum.left_mem ha hO (Δ.obj_complex τ₁)
        (j := fun s => h₀.surfaceCell (hA.surfaceCell s))
        (l := fun p => h₀.lineCell (hA.lineCell p)) (fun s => hev s.cell) (fun p => hev p.cell)
        hsum.sign_left (E (a, b)) a (fun s => (h1 _ _ rfl).trans (ha₁ s _ rfl))
        fun p => (h2 _ _ rfl).1.trans (ha₂ p _ rfl).1
    · exact prod_part_eq_inKernel hsum.strictMono_right hsum.right_mem hb hO (Δ.obj_complex τ₂)
        (j := fun s => h₀.surfaceCell (hB.surfaceCell s))
        (l := fun p => h₀.lineCell (hB.lineCell p)) (fun s => hod s.cell) (fun p => hod p.cell)
        hsum.sign_right (E (a, b)) b (fun s => (h1 _ _ rfl).trans (hb₁ s _ rfl))
        fun p => (h2 _ _ rfl).1.trans (hb₂ p _ rfl).1
  change (((surfaceWeight ψ φ τ cc)⁻¹ : kˣ) : k) * ∑ᶠ col, inKernel ψ φ τ col cc * g col =
    (((surfaceWeight ψ φ τ₁ ca)⁻¹ : kˣ) : k) * (∑ᶠ a, inKernel ψ φ τ₁ a ca * g₁ a) *
      ((((surfaceWeight ψ φ τ₂ cb)⁻¹ : kˣ) : k) * ∑ᶠ b, inKernel ψ φ τ₂ b cb * g₂ b)
  rw [surfaceWeight_eq_mul hsum ha hb, mul_inv, Units.val_mul, mul_mul_mul_comm,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_mul_sum, ← E.sum_comp, Fintype.sum_prod_type]
  refine congrArg _ (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
  rw [hK, hg a b ρ (e (a, b)) _ ((he a b _).2 rfl) (hagree a b)]
  ring

end Sum

end Comparison

end DefectTQFT

end
