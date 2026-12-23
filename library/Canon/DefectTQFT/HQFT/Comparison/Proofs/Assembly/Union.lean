/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Parts
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Relation
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SphereWeights
import Canon.Lemmas.DefectTQFT.HQFT.KernelProjection
import Canon.Lemmas.HQFT.StateSum.Existence.UnionCol
import Canon.Lemmas.Triangulation.FundamentalClassMap

/-!
# The related vectors of a disjoint union

Exterior systems of two fillings make one of their disjoint union: the union of the exteriors,
the systems side by side and the union of the marks.  Its vector is the product of the two, so
the tensor product of related vectors is related to the union.

## Main results

* `FurtherProofs.HQFTComparison.ExteriorSystem.vector_eq_mul`: the vector of a system on two
  pieces.
* `FurtherProofs.HQFTComparison.RimRelated.union`: related vectors follow disjoint unions.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT FieldTheoryResults.HQFTUnique HQFTExterior
open PreAbstractSimplicialComplex (OrdEdge OrdTriangle)
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}

section Paths

/-- Paths given at all points agree up to a cast at equal points. -/
theorem path_cast_congr {Y : Type*} {g : Y → X} (η : ∀ p, Path (g p) x) {p q : Y} (h : p = q) :
    ((η q).cast (congrArg g h) rfl).Homotopic (η p) := by
  subst h
  exact Path.Homotopic.refl _

/-- A path that is a path followed by another stays so when both are carried along. -/
theorem homotopic_trans_cast_iff {a a' b b' : X} (e : a = a') (e' : b = b') {γ' : Path a' x}
    {γ : Path a x} {h' : Path a' b'} {h : Path a b} {q' : Path b' x} {q : Path b x}
    (hγ : (γ'.cast e rfl).Homotopic γ) (hh : ∀ t, h' t = h t)
    (hq : (q'.cast e' rfl).Homotopic q) :
    γ'.Homotopic (h'.trans q') ↔ γ.Homotopic (h.trans q) := by
  subst e e'
  obtain rfl : h' = h := Path.ext (funext hh)
  have hq₀ : q'.Homotopic q := hq
  have hγ₀ : γ'.Homotopic γ := hγ
  exact ⟨fun H => hγ₀.symm.trans (H.trans ((Path.Homotopic.refl _).hcomp hq₀)),
    fun H => hγ₀.trans (H.trans ((Path.Homotopic.refl _).hcomp hq₀.symm))⟩

/-- The holonomies of a piece are those of the whole. -/
theorem deg_holonomyDegree_map {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
    (i : C(W, W')) (g : C(W', X)) (g₁ : C(W, X)) (hg : ∀ w, g (i w) = g₁ w)
    (η : ∀ p, Path (g p) x) (η₁ : ∀ w, Path (g₁ w) x)
    (hη : ∀ w, ((η (i w)).cast (hg w).symm rfl).Homotopic (η₁ w)) {a b : W} (p : Path a b) :
    (holonomyDegree φ g₁ η₁).deg p = (holonomyDegree φ g η).deg (p.map i.continuous) := by
  obtain rfl : g₁ = g.comp i := ContinuousMap.ext fun w => (hg w).symm
  exact (holonomy_comp φ i g rfl rfl (η₁ a) (η₁ b) _ _ ⟨rfl, hη a⟩ ⟨rfl, hη b⟩ p _
    fun _ => rfl).symm

end Paths

/-- The middle of an edge of the first piece of a union of marks. -/
theorem edgePoint_unionInl {M N L : XManifold.{0} X x 2} (D : M.DisjointUnion N L) (m : Mark x M)
    (m' : Mark x N) (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    edgePoint (m.union D m').T (OrdEdge.push (m.isOrdEmbedding_unionInl D m') e) =
      D.i (edgePoint m.T e) :=
  unionTriangulation_apply_inl D m m' _ _ fun v =>
    (congrFun (TriangulationB.coe_stdSimplex_map_castAdd ![e.1.1, e.1.2] _
      (fun i => by fin_cases i <;> rfl) _) _).trans (Fin.append_left _ _ v)

/-- The middle of an edge of the second piece of a union of marks. -/
theorem edgePoint_unionInr {M N L : XManifold.{0} X x 2} (D : M.DisjointUnion N L) (m : Mark x M)
    (m' : Mark x N) (e : m'.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    edgePoint (m.union D m').T (OrdEdge.push (m.isOrdEmbedding_unionInr D m') e) =
      D.j (edgePoint m'.T e) :=
  unionTriangulation_apply_inr D m m' _ _ fun v =>
    (congrFun (TriangulationB.coe_stdSimplex_map_natAdd ![e.1.1, e.1.2] _
      (fun i => by fin_cases i <;> rfl) _) _).trans (Fin.append_right _ _ v)

/-- The middle of a triangle of the first piece of a union of marks. -/
theorem trianglePoint_unionInl {M N L : XManifold.{0} X x 2} (D : M.DisjointUnion N L)
    (m : Mark x M) (m' : Mark x N) (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    trianglePoint (m.union D m').T (OrdTriangle.push (m.isOrdEmbedding_unionInl D m') t) =
      D.i (trianglePoint m.T t) :=
  unionTriangulation_apply_inl D m m' _ _ fun v =>
    (congrFun (TriangulationB.coe_stdSimplex_map_castAdd ![t.1.1, t.1.2.1, t.1.2.2] _
      (fun i => by fin_cases i <;> rfl) _) _).trans (Fin.append_left _ _ v)

/-- The middle of a triangle of the second piece of a union of marks. -/
theorem trianglePoint_unionInr {M N L : XManifold.{0} X x 2} (D : M.DisjointUnion N L)
    (m : Mark x M) (m' : Mark x N) (t : m'.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    trianglePoint (m.union D m').T (OrdTriangle.push (m.isOrdEmbedding_unionInr D m') t) =
      D.j (trianglePoint m'.T t) :=
  unionTriangulation_apply_inr D m m' _ _ fun v =>
    (congrFun (TriangulationB.coe_stdSimplex_map_natAdd ![t.1.1, t.1.2.1, t.1.2.2] _
      (fun i => by fin_cases i <;> rfl) _) _).trans (Fin.append_right _ _ v)

namespace ExteriorSystem

variable {P P' Q : Filling S φ}

/-- **The vector of a system on two pieces is the product.** -/
theorem vector_eq_mul [Nonempty R.Label] (hγ : γ.IsGFusion k)
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {r : GraphRim P R} {r' : GraphRim P' R}
    {r'' : GraphRim Q R} (E : ExteriorSystem r) (E' : ExteriorSystem r') (E'' : ExteriorSystem r'')
    (U : E.exterior.cob.DisjointUnion E'.exterior.cob E''.exterior.cob)
    {i : P.bare.W → Q.bare.W} {j : P'.bare.W → Q.bare.W}
    (hplace : ∀ w, E''.exterior.place (U.i w) = i (E.exterior.place w))
    (hplace' : ∀ w, E''.exterior.place (U.j w) = j (E'.exterior.place w))
    (e : Fin E.system.card ⊕ Fin E'.system.card ≃ Fin E''.system.card)
    (h₁ : IsPart E.system E''.system (unionMapLeft U) (e ∘ Sum.inl))
    (h₂ : IsPart E'.system E''.system (unionMapRight U) (e ∘ Sum.inr))
    (hpath : ∀ w, ((E''.path (U.i w)).cast (U.charMap_i w).symm rfl).Homotopic (E.path w))
    (hpath' : ∀ w, ((E''.path (U.j w)).cast (U.charMap_j w).symm rfl).Homotopic (E'.path w))
    (hweight : ∀ χ s, r''.weight χ s = r.weight (χ ∘ i) (s ∘ i) * r'.weight (χ ∘ j) (s ∘ j))
    (c : E.mark.Col φ R) (c' : E'.mark.Col φ R) (c'' : E''.mark.Col φ R)
    (hmark : ∀ χ s, E''.markIndicator c'' χ s =
      E.markIndicator c (χ ∘ U.i) (s ∘ U.i) * E'.markIndicator c' (χ ∘ U.j) (s ∘ U.j)) :
    E''.vector c'' = E.vector c * E'.vector c' := by
  classical
  -- the weight of the rim sees the values of a piece only on its frontier
  have key : ∀ {P₁ : Filling S φ} {r₁ : GraphRim P₁ R} (E₁ : ExteriorSystem r₁)
      (a : E₁.exterior.cob.W → E''.exterior.cob.W) (i₁ : P₁.bare.W → Q.bare.W),
      (∀ w, E''.exterior.place (a w) = i₁ (E₁.exterior.place w)) →
      ∀ (χ : E''.exterior.cob.W → R.Label) (s : E''.exterior.cob.W → ℕ) d d',
        r₁.weight (extend E''.exterior.place χ d ∘ i₁) (extend E''.exterior.place s d' ∘ i₁) =
          r₁.weight (extend E₁.exterior.place (χ ∘ a) fun _ => Classical.arbitrary R.Label)
            (extend E₁.exterior.place (s ∘ a) fun _ => 0) := by
    intro P₁ r₁ E₁ a i₁ ha χ s d d'
    refine r₁.isRimFunctional_weight ?_ ?_ <;>
    · intro q hq
      obtain ⟨w, -, rfl⟩ := E₁.exterior.image_incl₀.ge hq
      rw [comp_apply, ← ha, E''.exterior.isClosedEmbedding.injective.extend_apply,
        E₁.exterior.isClosedEmbedding.injective.extend_apply, comp_apply]
  rw [vector, vector, vector]
  refine Eq.trans ?_ (systemSumWith_mul R.gp R.gn R.labelsOfDegree
    (fun a b e => Finset.range (R.rank a b e)) R.weight
    (PivotalCategoryB.categoryDim k (R.S 1)) e (fun _ => rfl) (fun _ => rfl) h₁ h₂ E''.isGlued
    (fun p => deg_holonomyDegree_map (unionMapLeft U) _ _ U.charMap_i E''.path E.path hpath p)
    (fun p => deg_holonomyDegree_map (unionMapRight U) _ _ U.charMap_j E''.path E'.path hpath' p)
    hdim (fun _ j _ => FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ j) U.isCompl_range.disjoint _ _)
  refine congrArg _ (funext fun χ => funext fun s => ?_)
  rw [hweight, hmark, key E U.i i hplace, key E' U.j j hplace']
  exact mul_mul_mul_comm _ _ _ _

/-- On a union of marks the indicator of a colouring is the product of those of its parts. -/
theorem markIndicator_union {r : GraphRim P R} {r' : GraphRim P' R} {r'' : GraphRim Q R}
    (E : ExteriorSystem r) (E' : ExteriorSystem r') (E'' : ExteriorSystem r'')
    (U : E.exterior.cob.DisjointUnion E'.exterior.cob E''.exterior.cob)
    (he : E''.mark = E.mark.union U.base₁ E'.mark) (c'' : E''.mark.Col φ R)
    (c : E.mark.Col φ R) (c' : E'.mark.Col φ R)
    (hc : (c, c') = E.mark.unionColEquiv U.base₁ E'.mark φ R (he ▸ c'')) (χ s) :
    E''.markIndicator c'' χ s =
      E.markIndicator c (χ ∘ U.i) (s ∘ U.i) * E'.markIndicator c' (χ ∘ U.j) (s ∘ U.j) := by
  classical
  obtain ⟨ext'', m'', T'', g₁, g₂, g₃, g₄, p₁, p₂, p₃⟩ := E''
  dsimp only at he U χ s c''
  subst he
  rw [Mark.unionColEquiv_apply, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  have hl : ∀ e, (E.mark.union U.base₁ E'.mark).label φ R c''.1
      (OrdEdge.push (E.mark.isOrdEmbedding_unionInl U.base₁ E'.mark) e) =
        E.mark.label φ R (E.mark.unionFst U.base₁ E'.mark φ R c'').1 e := fun e =>
    (Mark.restrictCol_label _ _ c'' e).symm
  have hr : ∀ e, (E.mark.union U.base₁ E'.mark).label φ R c''.1
      (OrdEdge.push (E.mark.isOrdEmbedding_unionInr U.base₁ E'.mark) e) =
        E'.mark.label φ R (E.mark.unionSnd U.base₁ E'.mark φ R c'').1 e := fun e =>
    (Mark.restrictCol_label _ _ c'' e).symm
  have he₁ : ∀ e, ext''.cob.incl₁ (edgePoint (E.mark.union U.base₁ E'.mark).T
      (OrdEdge.push (E.mark.isOrdEmbedding_unionInl U.base₁ E'.mark) e)) =
        U.i (E.exterior.cob.incl₁ (edgePoint E.mark.T e)) := fun e =>
    (congrArg ext''.cob.incl₁ (edgePoint_unionInl U.base₁ E.mark E'.mark e)).trans
      (U.incl₁_i _).symm
  have he₂ : ∀ e, ext''.cob.incl₁ (edgePoint (E.mark.union U.base₁ E'.mark).T
      (OrdEdge.push (E.mark.isOrdEmbedding_unionInr U.base₁ E'.mark) e)) =
        U.j (E'.exterior.cob.incl₁ (edgePoint E'.mark.T e)) := fun e =>
    (congrArg ext''.cob.incl₁ (edgePoint_unionInr U.base₁ E.mark E'.mark e)).trans
      (U.incl₁_j _).symm
  have ht₁ : ∀ t, ext''.cob.incl₁ (trianglePoint (E.mark.union U.base₁ E'.mark).T
      (OrdTriangle.push (E.mark.isOrdEmbedding_unionInl U.base₁ E'.mark) t)) =
        U.i (E.exterior.cob.incl₁ (trianglePoint E.mark.T t)) := fun t =>
    (congrArg ext''.cob.incl₁ (trianglePoint_unionInl U.base₁ E.mark E'.mark t)).trans
      (U.incl₁_i _).symm
  have ht₂ : ∀ t, ext''.cob.incl₁ (trianglePoint (E.mark.union U.base₁ E'.mark).T
      (OrdTriangle.push (E.mark.isOrdEmbedding_unionInr U.base₁ E'.mark) t)) =
        U.j (E'.exterior.cob.incl₁ (trianglePoint E'.mark.T t)) := fun t =>
    (congrArg ext''.cob.incl₁ (trianglePoint_unionInr U.base₁ E.mark E'.mark t)).trans
      (U.incl₁_j _).symm
  simp only [markIndicator, comp_apply]
  rw [ite_zero_mul_ite_zero, one_mul]
  refine if_congr ?_ rfl rfl
  rw [(E.mark.bijective_unionEdge U.base₁ E'.mark).2.forall,
    (E.mark.bijective_unionTriangle U.base₁ E'.mark).2.forall]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, he₁, he₂, ht₁, ht₂, hl, hr, Mark.unionFst,
    Mark.unionSnd, Mark.restrictCol_triangle]
  tauto

end ExteriorSystem

/-- **The tensor product of related vectors is related to a disjoint union.** -/
theorem RimRelated.union [Nonempty R.Label] {rim : ∀ P : Filling S φ, GraphRim P R}
    (hrim : IsNaturalRim rim) (hγ : γ.IsGFusion k)
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (L : TransportLaws.{0} φ R)
    (U : UnionLaws.{0} φ R) (P P' Q : Filling S φ)
    (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
    (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
    (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j)
    (hi : ∀ m, D₁.i m = D₀.base₁.i m) (hj : ∀ m, D₁.j m = D₀.base₁.j m)
    (hc : IsCompl (range F.index) (range F'.index))
    (y : (L.kernel U).theory.space P.surface) (y' : (L.kernel U).theory.space P'.surface)
    (hy : RimRelated rim L U P y) (hy' : RimRelated rim L U P' y') :
    RimRelated rim L U Q (((L.kernel U).theory.tensorIso D₁).symm (y ⊗ₜ y')) := by
  classical
  obtain ⟨E, rfl⟩ := hy
  obtain ⟨E', rfl⟩ := hy'
  set H := (L.kernel U).theory
  let E₀ := sumCobordism E.exterior.cob E'.exterior.cob
  let D : E.exterior.cob.DisjointUnion E'.exterior.cob E₀ :=
    sumCobordismUnion E.exterior.cob E'.exterior.cob
  obtain ⟨e'', he, he'⟩ := exists_xHomeomorph_of_unions D.base₁ D₁ E.exterior.toSurface
    E'.exterior.toSurface
  let X₀ := E.exterior.union E'.exterior D₀ D₁ F F' hi hj hc E₀ D e'' he he'
  have hplace : ∀ w, X₀.place (D.i w) = D₀.i (E.exterior.place w) :=
    E.exterior.union_place_i E'.exterior D₀ D₁ F F' hi hj hc E₀ D e'' he he'
  have hplace' : ∀ w, X₀.place (D.j w) = D₀.j (E'.exterior.place w) :=
    E.exterior.union_place_j E'.exterior D₀ D₁ F F' hi hj hc E₀ D e'' he he'
  have hor : ∀ p : E₀.W, p ∈ range D.i ∨ p ∈ range D.j := fun p =>
    (codisjoint_iff.1 D.isCompl_range.codisjoint).ge (mem_univ p)
  have hne : ∀ w w', D.i w ≠ D.j w' := fun w w' h =>
    disjoint_left.1 D.isCompl_range.disjoint (mem_range_self w) ⟨w', h.symm⟩
  have hne₀ : ∀ p p', D₀.i p ≠ D₀.j p' := fun p p' h =>
    disjoint_left.1 D₀.isCompl_range.disjoint (mem_range_self p) ⟨p', h.symm⟩
  obtain ⟨him, him', hsplit, hweight⟩ := hrim.union P P' Q D₀.i D₀.j F F'
    D₀.isLocalDiffeomorph_i.contMDiff.continuous D₀.isLocalDiffeomorph_j.contMDiff.continuous
    D₀.injective_i D₀.injective_j D₀.isCompl_range hc
  -- the systems side by side
  have hno : ∀ a b, ¬IsMatched E.system E'.system (unionMapLeft D) (unionMapRight D) a b :=
    fun a b h => hne _ _ (h.2.2 stdSimplex.barycenter)
  have hseam := isSeam_of_isGlued (T₁ := E.system) (T₂ := E'.system) (i₁ := unionMapLeft D)
    (i₂ := unionMapRight D) D.injective_i D.injective_j hor (fun a b h => (hno a b h).elim)
    (fun p q h => (hne p q h).elim) E.isGlued E'.isGlued
  obtain ⟨T, e, h₁, h₂, hT, -, -, -, hfree⟩ := hseam.exists_join ((𝓡∂ (2 + 1)).boundary E₀.W)
    (fun t y hy => (show D.i (E.system.cell t y) ∈ (𝓡∂ (2 + 1)).boundary E₀.W ↔
        E.system.cell t y ∈ (𝓡∂ (2 + 1)).boundary E.exterior.cob.W from
      ((D.isLocalDiffeomorph_i _).isBoundaryPoint_iff (by simp)).symm).trans
      ((E.system.mem_boundary t y hy).trans (exists_congr fun j => and_congr_right fun _ =>
        ⟨fun h => ⟨h, hno _⟩, And.left⟩)))
    (fun t y hy => (show D.j (E'.system.cell t y) ∈ (𝓡∂ (2 + 1)).boundary E₀.W ↔
        E'.system.cell t y ∈ (𝓡∂ (2 + 1)).boundary E'.exterior.cob.W from
      ((D.isLocalDiffeomorph_j _).isBoundaryPoint_iff (by simp)).symm).trans
      ((E'.system.mem_boundary t y hy).trans (exists_congr fun j => and_congr_right fun _ =>
        ⟨fun h => ⟨h, fun a => hno a _⟩, And.left⟩)))
  let mT := E.mark.union D.base₁ E'.mark
  have hcells : ∀ (t : E.mark.T.Simplex 2) q,
      TriangulationB.Simplex.toSingular (T := mT.T)
        (TriangulationB.Simplex.sumEquiv (T₁ := E.mark.T) (T₂ := E'.mark.T) (d := 2) (Sum.inl t))
          q = D.base₁.i (t.toSingular q) := fun t q =>
    congrArg (unionHomeomorph D.base₁) (TriangulationB.Simplex.sumInl_toSingular t q)
  have hcells' : ∀ (t : E'.mark.T.Simplex 2) q,
      TriangulationB.Simplex.toSingular (T := mT.T)
        (TriangulationB.Simplex.sumEquiv (T₁ := E.mark.T) (T₂ := E'.mark.T) (d := 2) (Sum.inr t))
          q = D.base₁.j (t.toSingular q) := fun t q =>
    congrArg (unionHomeomorph D.base₁) (TriangulationB.Simplex.sumInr_toSingular t q)
  have hfree' : FieldTheoryResults.Orbifold.freeFaces T = {f | ∃ a, ∀ q, X₀.place (f q) = (rim Q).face a q} ∪
      range fun t : mT.T.Simplex 2 => E₀.incl₁ ∘ t.toSingular := by
    rw [hfree]
    refine Set.ext fun f => ⟨?_, ?_⟩
    · rintro (⟨a, ha, -, rfl⟩ | ⟨a, ha, -, rfl⟩)
      · rcases E.freeFaces_eq.le ⟨a, ha, rfl⟩ with ⟨b, hb⟩ | ⟨t, ht⟩
        · obtain ⟨b', hb'⟩ := him.face_eq b
          exact Or.inl ⟨b', fun q => (hplace _).trans ((congrArg D₀.i (hb q)).trans (hb' q).symm)⟩
        · exact Or.inr ⟨TriangulationB.Simplex.sumEquiv (T₁ := E.mark.T) (T₂ := E'.mark.T)
            (d := 2) (Sum.inl t), funext fun q => (congrArg E₀.incl₁ (hcells t q)).trans
            ((D.incl₁_i _).symm.trans (congrArg D.i (congrFun ht q)))⟩
      · rcases E'.freeFaces_eq.le ⟨a, ha, rfl⟩ with ⟨b, hb⟩ | ⟨t, ht⟩
        · obtain ⟨b', hb'⟩ := him'.face_eq b
          exact Or.inl
            ⟨b', fun q => (hplace' _).trans ((congrArg D₀.j (hb q)).trans (hb' q).symm)⟩
        · exact Or.inr ⟨TriangulationB.Simplex.sumEquiv (T₁ := E.mark.T) (T₂ := E'.mark.T)
            (d := 2) (Sum.inr t), funext fun q => (congrArg E₀.incl₁ (hcells' t q)).trans
            ((D.incl₁_j _).symm.trans (congrArg D.j (congrFun ht q)))⟩
    · rintro (⟨a, ha⟩ | ⟨t, rfl⟩)
      · rcases hsplit a with ⟨b, hb⟩ | ⟨b, hb⟩
        · have hpre : ∀ q, ∃ w, D.i w = f q := fun q => by
            rcases hor (f q) with h | ⟨w, hw⟩
            · exact h
            · exact (hne₀ _ _ ((hb q).symm.trans ((ha q).symm.trans
                ((congrArg X₀.place hw.symm).trans (hplace' w))))).elim
          choose g hg using hpre
          obtain ⟨a', ha', hg'⟩ : g ∈ FieldTheoryResults.Orbifold.freeFaces E.system :=
            E.freeFaces_eq.ge (Or.inl ⟨b, fun q => D₀.injective_i
              ((hplace _).symm.trans ((congrArg X₀.place (hg q)).trans ((ha q).trans (hb q))))⟩)
          exact Or.inl ⟨a', ha', hno a', funext fun q =>
            (hg q).symm.trans (congrArg D.i (congrFun hg'.symm q))⟩
        · have hpre : ∀ q, ∃ w, D.j w = f q := fun q => by
            rcases hor (f q) with ⟨w, hw⟩ | h
            · exact (hne₀ _ _ (((hplace w).symm.trans ((congrArg X₀.place hw).trans
                (ha q))).trans (hb q))).elim
            · exact h
          choose g hg using hpre
          obtain ⟨a', ha', hg'⟩ : g ∈ FieldTheoryResults.Orbifold.freeFaces E'.system :=
            E'.freeFaces_eq.ge (Or.inl ⟨b, fun q => D₀.injective_j
              ((hplace' _).symm.trans ((congrArg X₀.place (hg q)).trans ((ha q).trans (hb q))))⟩)
          exact Or.inr ⟨a', ha', fun a => hno a a', funext fun q =>
            (hg q).symm.trans (congrArg D.j (congrFun hg'.symm q))⟩
      · obtain ⟨t | t, rfl⟩ :=
          (TriangulationB.Simplex.sumEquiv (T₁ := E.mark.T) (T₂ := E'.mark.T) (d := 2)).surjective t
        · obtain ⟨a', ha', hg'⟩ := E.freeFaces_eq.ge (Or.inr ⟨t, rfl⟩)
          exact Or.inl ⟨a', ha', hno a', funext fun q => (congrArg E₀.incl₁ (hcells t q)).trans
            ((D.incl₁_i _).symm.trans (congrArg D.i (congrFun hg'.symm q)))⟩
        · obtain ⟨a', ha', hg'⟩ := E'.freeFaces_eq.ge (Or.inr ⟨t, rfl⟩)
          exact Or.inr ⟨a', ha', fun a => hno a a', funext fun q =>
            (congrArg E₀.incl₁ (hcells' t q)).trans
              ((D.incl₁_j _).symm.trans (congrArg D.j (congrFun hg'.symm q)))⟩
  -- the paths
  have hex : ∀ p : E₀.W, ∃ η : Path (X₀.cob.charMap p) x,
      (∀ w (h : D.i w = p), η.Homotopic ((E.path w).cast
        ((congrArg E₀.charMap h).symm.trans (D.charMap_i w)) rfl)) ∧
      ∀ w (h : D.j w = p), η.Homotopic ((E'.path w).cast
        ((congrArg E₀.charMap h).symm.trans (D.charMap_j w)) rfl) := fun p => by
    rcases hor p with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · refine ⟨(E.path w).cast (D.charMap_i w) rfl, fun w' h => ?_,
        fun w' h => (hne w w' h.symm).elim⟩
      obtain rfl := D.injective_i h
      exact Path.Homotopic.refl _
    · refine ⟨(E'.path w).cast (D.charMap_j w) rfl, fun w' h => (hne w' w h).elim, fun w' h => ?_⟩
      obtain rfl := D.injective_j h
      exact Path.Homotopic.refl _
  choose η hη hη' using hex
  have hηi : ∀ w, ((η (D.i w)).cast (D.charMap_i w).symm rfl).Homotopic (E.path w) := fun w =>
    homotopic_cast_symm (h := D.charMap_i w) (hη _ w rfl).symm
  have hηj : ∀ w, ((η (D.j w)).cast (D.charMap_j w).symm rfl).Homotopic (E'.path w) := fun w =>
    homotopic_cast_symm (h := D.charMap_j w) (hη' _ w rfl).symm
  have hsi : D.i ⁻¹' supportFree Q X₀.place = supportFree P E.exterior.place :=
    preimage_supportFree hplace (by
      rw [support_eq_union F F' hc, preimage_union_image_left D₀.injective_i D₀.isCompl_range])
  have hsj : D.j ⁻¹' supportFree Q X₀.place = supportFree P' E'.exterior.place :=
    preimage_supportFree hplace' (by
      rw [support_eq_union F F' hc, preimage_union_image_right D₀.injective_j D₀.isCompl_range])
  let K := unionHomotopy D F F' hc hplace hplace' E.homotopy E'.homotopy
  let E'' : ExteriorSystem (rim Q) :=
    { exterior := X₀
      mark := mT
      system := T
      isGlued := hT
      isOriented := isOriented_union D e h₁ h₂ E.isOriented E'.isOriented
      freeFaces_eq := hfree'
      homotopy := K
      path := η
      path_rim := by
        rintro a l ⟨p, hp⟩ hpa
        change X₀.place p = _ at hpa
        rcases hor p with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · rcases hsplit a with ⟨b, hb⟩ | ⟨b, hb⟩
          · have hw : E.exterior.place w = (rim P).face b (stdSimplex.vertex l) :=
              D₀.injective_i ((hplace w).symm.trans (hpa.trans (hb _)))
            have h' : D₀.i ((rim P).face b (stdSimplex.vertex l)) ∈ Q.graph.supportᶜ :=
              hb (stdSimplex.vertex l) ▸ (rim Q).vertex_mem a l
            obtain ⟨e₁, he₁⟩ := him.path_eq b l h'
            have hq : (⟨X₀.place (D.i w), hp⟩ : ↥Q.graph.supportᶜ) = ⟨_, h'⟩ :=
              Subtype.ext (hpa.trans (hb _))
            refine (homotopic_trans_cast_iff (D.charMap_i w).symm
              ((congrArg P.map (Subtype.ext hw)).trans (e₁.trans (congrArg Q.map hq).symm))
              (hηi w) (fun t => unionHomotopy_apply_i D F F' hc hplace hplace' E.homotopy
                E'.homotopy t ⟨w, hsi.le hp⟩ hp) ?_).2
              (E.path_rim b l ⟨w, hsi.le hp⟩ hw)
            exact homotopic_cast_trans (homotopic_cast_trans
              (path_cast_congr (rim Q).path hq.symm) he₁)
              (path_cast_congr (rim P).path (Subtype.ext hw))
          · exact (hne₀ _ _ ((hplace w).symm.trans (hpa.trans (hb _)))).elim
        · rcases hsplit a with ⟨b, hb⟩ | ⟨b, hb⟩
          · exact (hne₀ _ _ ((hb _).symm.trans (hpa.symm.trans (hplace' w)))).elim
          · have hw : E'.exterior.place w = (rim P').face b (stdSimplex.vertex l) :=
              D₀.injective_j ((hplace' w).symm.trans (hpa.trans (hb _)))
            have h' : D₀.j ((rim P').face b (stdSimplex.vertex l)) ∈ Q.graph.supportᶜ :=
              hb (stdSimplex.vertex l) ▸ (rim Q).vertex_mem a l
            obtain ⟨e₁, he₁⟩ := him'.path_eq b l h'
            have hq : (⟨X₀.place (D.j w), hp⟩ : ↥Q.graph.supportᶜ) = ⟨_, h'⟩ :=
              Subtype.ext (hpa.trans (hb _))
            refine (homotopic_trans_cast_iff (D.charMap_j w).symm
              ((congrArg P'.map (Subtype.ext hw)).trans (e₁.trans (congrArg Q.map hq).symm))
              (hηj w) (fun t => unionHomotopy_apply_j D F F' hc hplace hplace' E.homotopy
                E'.homotopy t ⟨w, hsj.le hp⟩ hp) ?_).2
              (E'.path_rim b l ⟨w, hsj.le hp⟩ hw)
            exact homotopic_cast_trans (homotopic_cast_trans
              (path_cast_congr (rim Q).path hq.symm) he₁)
              (path_cast_congr (rim P').path (Subtype.ext hw))
      path_mark := fun v => by
        rcases E.mark.union_vertex_cases D.base₁ E'.mark v with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · have hp : D.i (E.exterior.cob.incl₁ (E.mark.T.vertex a)) =
              E₀.incl₁ (mT.T.vertex (E.mark.unionInl D.base₁ E'.mark a)) :=
            (D.incl₁_i _).trans (congrArg E₀.incl₁
              (unionTriangulation_vertex_castAdd D.base₁ E.mark E'.mark a).symm)
          obtain ⟨e₁, he₁⟩ := E.mark.union_path_inl D.base₁ E'.mark a
          exact homotopic_cast_trans
            (homotopic_cast_trans (h := rfl)
              (homotopic_cast_trans (path_cast_congr η hp) (hηi _)) (E.path_mark a))
            (homotopic_cast_symm he₁)
        · have hp : D.j (E'.exterior.cob.incl₁ (E'.mark.T.vertex a)) =
              E₀.incl₁ (mT.T.vertex (E.mark.unionInr D.base₁ E'.mark a)) :=
            (D.incl₁_j _).trans (congrArg E₀.incl₁
              (unionTriangulation_vertex_natAdd D.base₁ E.mark E'.mark a).symm)
          obtain ⟨e₁, he₁⟩ := E.mark.union_path_inr D.base₁ E'.mark a
          exact homotopic_cast_trans
            (homotopic_cast_trans (h := rfl)
              (homotopic_cast_trans (path_cast_congr η hp) (hηj _)) (E'.path_mark a))
            (homotopic_cast_symm he₁) }
  refine ⟨E'', ?_⟩
  have hvec : ∀ c, E''.vector c =
      E.vector (E.mark.unionColEquiv D.base₁ E'.mark φ R c).1 *
        E'.vector (E.mark.unionColEquiv D.base₁ E'.mark φ R c).2 := fun c =>
    E.vector_eq_mul hγ hdim E' E'' D hplace hplace' e h₁ h₂ hηi hηj hweight _ _ c
      (E.markIndicator_union E' E'' D rfl c _ _ rfl)
  have hsum : H.tensorIso D.base₁ ((L.kernel U).markProj mT E''.vector) =
      (L.kernel U).markProj E.mark E.vector ⊗ₜ (L.kernel U).markProj E'.mark E'.vector := by
    rw [funext hvec]
    exact (L.kernel U).splitEquiv_markProj D.base₁ E.mark E'.mark E.vector E'.vector
  rw [LinearEquiv.symm_apply_eq]
  refine Eq.trans ?_ (LinearMap.congr_fun (H.tensorIso_natural D.base₁ D₁ E.exterior.toSurface
    E'.exterior.toSurface e'' he he') _).symm
  refine Eq.trans ?_ (congrArg (TensorProduct.map (H.act E.exterior.toSurface).toLinearMap
    (H.act E'.exterior.toSurface).toLinearMap) hsum).symm
  exact (TensorProduct.map_tmul _ _ _ _).symm

end FurtherProofs.HQFTComparison

end
