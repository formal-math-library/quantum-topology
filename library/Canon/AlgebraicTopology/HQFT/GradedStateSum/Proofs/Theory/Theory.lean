/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.LabelledMark
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.ScaledSpace
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.StateSum
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.Union
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.TrivialGroup
import Canon.Lemmas.HQFT.StateSum.Existence.GlueValue

/-!
# The theory of the state sums is the state sum theory

A triangulation with paths from the images of its vertices to the base point is a mark, and its
degrees are the inverses of the labels.  In the bases divided by the weights of the vertices and
edges the state sum of a cobordism is the value of a filling.  As the value depends only on the
marks of the ends, the state sums of all cylinders over a mark have the same image, and the theory
of the marks and fillings is the state sum theory of the category.

## Main statements

* `HQFT.StateSum.Filling.gradedStateSum_eq_value`: the state sum of a filling.
* `HQFT.StateSum.TransportLaws.stateSpace_eq_range`: the space of a labelled surface.
* `HQFT.StateSum.TransportLaws.isStateSumTheory_kernel`: the theory is the state sum theory.
-/

open CategoryTheory MonoidalCategory TensorCat Matrix DefectTQFT PreAbstractSimplicialComplex
open scoped Manifold TensorProduct

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {hγ : γ.IsGFusion k} {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  {hS : ∀ a, γ.IsRepresentativeSimples k a (S a)}

/-- Colourings with the same objects and states, as numbers, are equal. -/
theorem gradedColouring_ext {M : Type u} [TopologicalSpace M] {T : TriangulationB M}
    {α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    {c c' : GradedColouring (gradedSimples hS) T α}
    (he : ∀ e, (c.1 e).1 = (c'.1 e).1) (ht : ∀ t, (c.2 t : ℕ) = c'.2 t) : c = c' := by
  obtain ⟨ℓ, s⟩ := c
  obtain ⟨ℓ', s'⟩ := c'
  obtain rfl : ℓ = ℓ' := funext fun e => Subtype.ext (he e)
  obtain rfl : s = s' := funext fun t => Fin.ext (ht t)
  rfl

/-- An isomorphism of marks keeps the graded colourings, read by the renaming. -/
theorem Mark.Iso.colEquivGraded_apply {M N : XManifold.{u} X x 2} {f : M.XHomeomorph N}
    {m : Mark x M} {m' : Mark x N} (i : Mark.Iso f m m')
    {α : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hα : ∀ e, m.deg φ e.1.1 e.1.2 = (α e)⁻¹)
    {α' : m'.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hα' : ∀ e, m'.deg φ e.1.1 e.1.2 = (α' e)⁻¹) (c : m.Col φ (Reps.ofFamily hγ n S hS)) :
    (∀ (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge),
      ((m'.colEquivGraded hγ hS hα' (i.colEquiv φ _ c)).1
          (OrdEdge.push i.isOrdEmbedding e)).1 = ((m.colEquivGraded hγ hS hα c).1 e).1) ∧
      ∀ (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle),
        ((m'.colEquivGraded hγ hS hα' (i.colEquiv φ _ c)).2
            (OrdTriangle.push i.isOrdEmbedding t) : ℕ) =
          (m.colEquivGraded hγ hS hα c).2 t :=
  ⟨fun e => i.colEquiv_label c e, fun t => i.colEquiv_triangle c t⟩

/-- The weight of the colouring of an empty surface is one. -/
theorem gradedWeight_of_isEmpty {M : Type u} [TopologicalSpace M] [IsEmpty M] (T : TriangulationB M)
    {α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (c : GradedColouring (gradedSimples hS) T α) : gradedWeight hS T c = 1 := by
  have : IsEmpty (Fin T.numVertices) := ⟨fun v => IsEmpty.false (T.vertex v)⟩
  have hN : T.numVertices = 0 := by
    by_contra h
    exact isEmptyElim (⟨0, Nat.pos_of_ne_zero h⟩ : Fin T.numVertices)
  have : IsEmpty T.complex.toPreAbstractSimplicialComplex.OrdEdge := ⟨fun e => isEmptyElim e.1.1⟩
  simp [gradedWeight, hN, finprod_of_isEmpty]

/-- The weights are multiplicative on disjoint unions. -/
theorem gradedWeight_union {M N P : XManifold.{u} X x 2} (D : M.DisjointUnion N P)
    (a : Mark x M) (b : Mark x N) (m : Mark x P)
    (iso : Mark.Iso (XManifold.XHomeomorph.refl P) (a.union D b) m)
    {i : Fin a.T.numVertices → Fin m.T.numVertices} {j : Fin b.T.numVertices → Fin m.T.numVertices}
    (hi : IsSubtriangulation D.i a.T m.T i) (hj : IsSubtriangulation D.j b.T m.T j)
    (hl : ∀ v, iso.e (a.unionInl D b v) = i v) (hr : ∀ v, iso.e (a.unionInr D b v) = j v)
    {α : a.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    {α' : b.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    {β : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    {ca : GradedColouring (gradedSimples hS) a.T α} {cb : GradedColouring (gradedSimples hS) b.T α'}
    {c : GradedColouring (gradedSimples hS) m.T β} (ha : Restricts i c ca) (hb : Restricts j c cb) :
    gradedWeight hS m.T c = gradedWeight hS a.T ca * gradedWeight hS b.T cb := by
  classical
  have ei : IsOrdEmbedding i a.T.complex.toPreAbstractSimplicialComplex
      m.T.complex.toPreAbstractSimplicialComplex := ⟨hi.injective, hi.lt, hi.mem⟩
  have ej : IsOrdEmbedding j b.T.complex.toPreAbstractSimplicialComplex
      m.T.complex.toPreAbstractSimplicialComplex := ⟨hj.injective, hj.lt, hj.mem⟩
  have hbij : Function.Bijective (Sum.elim (OrdEdge.push ei) (OrdEdge.push ej)) := by
    refine ⟨(OrdEdge.push_injective ei).sumElim (OrdEdge.push_injective ej) fun p q h =>
      a.unionInl_ne_unionInr D b _ _ (iso.e.injective (by
        rw [hl, hr]
        exact congrArg (fun e => e.1.1) h)), fun e => ?_⟩
    have hs : (({e.1.1, e.1.2} : Finset _).image iso.e.symm).image iso.e = {e.1.1, e.1.2} := by
      rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
    rcases (a.mem_union_faces D b).1 ((iso.mem_iff _).1 (hs.symm ▸ e.2.2)) with
      ⟨t, ht, hts⟩ | ⟨t, ht, hts⟩
    · obtain ⟨e', he'⟩ := ei.exists_push_edge e ht (by
        rw [← show ⇑iso.e ∘ a.unionInl D b = i from funext hl, ← Finset.image_image, hts, hs])
      exact ⟨Sum.inl e', he'⟩
    · obtain ⟨e', he'⟩ := ej.exists_push_edge e ht (by
        rw [← show ⇑iso.e ∘ a.unionInr D b = j from funext hr, ← Finset.image_image, hts, hs])
      exact ⟨Sum.inr e', he'⟩
  have : Finite a.T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have : Finite b.T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have : Finite m.T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  let := Fintype.ofFinite a.T.complex.toPreAbstractSimplicialComplex.OrdEdge
  let := Fintype.ofFinite b.T.complex.toPreAbstractSimplicialComplex.OrdEdge
  let := Fintype.ofFinite m.T.complex.toPreAbstractSimplicialComplex.OrdEdge
  have hN : m.T.numVertices = a.T.numVertices + b.T.numVertices :=
    (Fin.equiv_iff_eq.1 ⟨iso.e⟩).symm
  unfold gradedWeight
  simp only [finprod_eq_prod_of_fintype]
  rw [← (Equiv.ofBijective _ hbij).prod_comp, Fintype.prod_sum_type,
    show (PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ m.T.numVertices = _ from
      (congrArg ((PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ ·) hN).trans (pow_add _ _ _),
    mul_mul_mul_comm]
  refine congrArg₂ (· * ·) (congrArg _ (Finset.prod_congr rfl fun e _ => ?_))
    (congrArg _ (Finset.prod_congr rfl fun e _ => ?_))
  · exact congrArg (fun l : Σ g, Fin (n g) =>
      _root_.StateSum.sphericalTrace k (S l.1 l.2) (𝟙 _)) (ha.1 e (OrdEdge.push ei e) rfl)
  · exact congrArg (fun l : Σ g, Fin (n g) =>
      _root_.StateSum.sphericalTrace k (S l.1 l.2) (𝟙 _)) (hb.1 e (OrdEdge.push ej e) rfl)

/-- **The state sum with holonomies of a filling is its value**, conjugated by the weights of the
ends. -/
theorem Filling.gradedStateSum_eq_value {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀}
    {m₁ : Mark x W.xBase₁} (F : Filling W m₀ m₁) (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0)
    {α₀ : m₀.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hα₀ : ∀ e, m₀.deg φ e.1.1 e.1.2 = (α₀ e)⁻¹)
    {α₁ : m₁.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hα₁ : ∀ e, m₁.deg φ e.1.1 e.1.2 = (α₁ e)⁻¹)
    (c₁ : m₁.Col φ (Reps.ofFamily hγ n S hS)) (c₀ : m₀.Col φ (Reps.ofFamily hγ n S hS)) :
    F.toCobordismTriangulation.gradedStateSum (gradedSimples hS) φ F.path α₀ α₁
        (m₁.colEquivGraded hγ hS hα₁ c₁) (m₀.colEquivGraded hγ hS hα₀ c₀) =
      (gradedWeight hS m₁.T (m₁.colEquivGraded hγ hS hα₁ c₁))⁻¹ *
          F.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ *
        gradedWeight hS m₀.T (m₀.colEquivGraded hγ hS hα₀ c₀) :=
  (congrFun (congrFun (FurtherTheory.gradedStateSum_eq_orientedGradedStateSum
    F.toCobordismTriangulation (gradedSimples hS) φ F.path α₀ α₁) _) _).trans
    (F.orientedGradedStateSum_eq_value hγ hS hα₀ hα₁ (edgeDegree_eq_inv_edgeLabel _ _ _) hD c₁ c₀)

variable (hγ hS) in
/-- The colourings of a mark are those of its triangulation with its labels. -/
def Mark.colGraded {M : XManifold.{u} X x 2} (m : Mark x M) :
    m.Col φ (Reps.ofFamily hγ n S hS) ≃ GradedColouring (gradedSimples hS) m.T
      (edgeLabel (φ : _ →* G) m.T M.charMap m.path) :=
  m.colEquivGraded hγ hS (edgeDegree_eq_inv_edgeLabel _ _ _)

/-- The weight of a colouring is that of its restriction along an isomorphism of marks. -/
theorem Mark.Iso.gradedWeight_eq {M N : XManifold.{u} X x 2} {f : M.XHomeomorph N} {m : Mark x M}
    {m' : Mark x N} (i : Mark.Iso f m m')
    {α : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    {α' : m'.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    {a : GradedColouring (gradedSimples hS) m.T α} {c : GradedColouring (gradedSimples hS) m'.T α'}
    (h : Restricts i.e c a) : gradedWeight hS m'.T c = gradedWeight hS m.T a := by
  refine congrArg₂ (· * ·) (congrArg _ (Fin.equiv_iff_eq.1 ⟨i.e⟩).symm)
    (finprod_eq_of_bijective (OrdEdge.push i.isOrdEmbedding)
      ⟨OrdEdge.push_injective _, i.exists_push_edge⟩ fun e => ?_).symm
  exact congrArg (fun l : Σ g, Fin (n g) =>
    _root_.StateSum.sphericalTrace k (S l.1 l.2) (𝟙 _)) (h.1 e _ rfl).symm

/-- A colouring is the restriction of its image along an isomorphism of marks. -/
theorem Mark.Iso.restricts_colGraded {M N : XManifold.{u} X x 2} {f : M.XHomeomorph N}
    {m : Mark x M} {m' : Mark x N} (i : Mark.Iso f m m')
    (a : m.Col φ (Reps.ofFamily hγ n S hS)) :
    Restricts i.e (m'.colGraded hγ hS (i.colEquiv φ _ a)) (m.colGraded hγ hS a) := by
  have H := i.colEquivGraded_apply (hγ := hγ) (hS := hS)
    (edgeDegree_eq_inv_edgeLabel _ _ _) (edgeDegree_eq_inv_edgeLabel _ _ _) a
  refine ⟨fun e e' he => ?_, fun t t' ht => ?_⟩
  · obtain rfl : e' = OrdEdge.push i.isOrdEmbedding e := Subtype.ext he
    exact H.1 e
  · obtain rfl : t' = OrdTriangle.push i.isOrdEmbedding t := Subtype.ext ht
    exact H.2 t

/-- Only its image along an isomorphism of marks restricts to a colouring. -/
theorem Mark.Iso.colGraded_colEquiv {M N : XManifold.{u} X x 2} {f : M.XHomeomorph N}
    {m : Mark x M} {m' : Mark x N} (i : Mark.Iso f m m')
    {a : m.Col φ (Reps.ofFamily hγ n S hS)}
    {c : GradedColouring (gradedSimples hS) m'.T (edgeLabel (φ : _ →* G) m'.T N.charMap m'.path)}
    (h : Restricts i.e c (m.colGraded hγ hS a)) :
    m'.colGraded hγ hS (i.colEquiv φ _ a) = c := by
  refine gradedColouring_ext (fun e => ?_) fun t => ?_
  · obtain ⟨e, rfl⟩ := i.exists_push_edge e
    exact ((i.restricts_colGraded a).1 e _ rfl).trans (h.1 e _ rfl).symm
  · obtain ⟨t, rfl⟩ := i.exists_push_triangle t
    exact ((i.restricts_colGraded a).2 t _ rfl).trans (h.2 t _ rfl).symm

/-- The triangulation of a cylinder over a labelled surface is a filling between the images of
its mark. -/
def Filling.ofCylinder {M : XManifold.{u} X x 2} (m : Mark x M) {W : XCobordism.{u} X x 2}
    (Cy : M.Cylinder W)
    (F : CobordismTriangulation W (m.T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (m.T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph))
    (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) (hF : F.T.IsOfClass (𝓡∂ 3) 1)
    (h₀ : PathsExtend F.ι₀ m.path ε) (h₁ : PathsExtend F.ι₁ m.path ε) :
    Filling W (m.push Cy.base₀) (m.push Cy.base₁) :=
  Filling.ofCobordismTriangulation F hF ε
    (h₀ := (m.push Cy.base₀).isOfClass) (h₁ := (m.push Cy.base₁).isOfClass)
    (δ₀ := (m.push Cy.base₀).path) (δ₁ := (m.push Cy.base₁).path)
    (fun v => (h₀ v).elim fun h' h => ⟨(Cy.base₀.charMap_comp _).trans h',
      homotopic_cast_trans (h := Cy.base₀.charMap_comp _) h (Path.Homotopic.refl _)⟩)
    (fun v => (h₁ v).elim fun h' h => ⟨(Cy.base₁.charMap_comp _).trans h',
      homotopic_cast_trans (h := Cy.base₁.charMap_comp _) h (Path.Homotopic.refl _)⟩)

/-- The state sum of a triangulated cylinder is the value of the filling, conjugated by the weights
of the mark. -/
theorem Filling.gradedStateSum_eq_value_ofCylinder {M : XManifold.{u} X x 2} (m : Mark x M)
    {W : XCobordism.{u} X x 2} (Cy : M.Cylinder W)
    (F : CobordismTriangulation W (m.T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (m.T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph))
    (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) (hF : F.T.IsOfClass (𝓡∂ 3) 1)
    (h₀ : PathsExtend F.ι₀ m.path ε) (h₁ : PathsExtend F.ι₁ m.path ε)
    (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0)
    (c₁ c₀ : m.Col φ (Reps.ofFamily hγ n S hS)) :
    F.gradedStateSum (gradedSimples hS) φ ε (edgeLabel (φ : _ →* G) m.T M.charMap m.path)
        (edgeLabel (φ : _ →* G) m.T M.charMap m.path) (m.colGraded hγ hS c₁)
        (m.colGraded hγ hS c₀) =
      (gradedWeight hS m.T (m.colGraded hγ hS c₁))⁻¹ *
          (Filling.ofCylinder m Cy F ε hF h₀ h₁).value φ (Reps.ofFamily hγ n S hS)
            ((Mark.pushIso Cy.base₁ m).colEquiv φ _ c₁)
            ((Mark.pushIso Cy.base₀ m).colEquiv φ _ c₀) *
        gradedWeight hS m.T (m.colGraded hγ hS c₀) := by
  have hd : ∀ {N : XManifold.{u} X x 2} (f : M.XHomeomorph N)
      (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge),
      (m.push f).deg φ e.1.1 e.1.2 = (edgeLabel (φ : _ →* G) m.T M.charMap m.path e)⁻¹ :=
    fun f e => ((Mark.pushIso f m).deg_eq φ e.2.2).trans (edgeDegree_eq_inv_edgeLabel _ _ _ e)
  have hcol : ∀ {N : XManifold.{u} X x 2} (f : M.XHomeomorph N)
      (c : m.Col φ (Reps.ofFamily hγ n S hS)), (m.push f).colEquivGraded hγ hS (hd f)
        ((Mark.pushIso f m).colEquiv φ _ c) = m.colGraded hγ hS c := fun f c =>
    have h := (Mark.pushIso f m).colEquivGraded_apply (edgeDegree_eq_inv_edgeLabel _ _ _) (hd f) c
    gradedColouring_ext (fun e => h.1 e) fun t => h.2 t
  have h := (Filling.ofCylinder m Cy F ε hF h₀ h₁).gradedStateSum_eq_value hD (hd Cy.base₀)
    (hd Cy.base₁) ((Mark.pushIso Cy.base₁ m).colEquiv φ _ c₁)
    ((Mark.pushIso Cy.base₀ m).colEquiv φ _ c₀)
  rwa [hcol, hcol] at h

/-- The image of the state sum of a cylinder lies in the space of the labelled surface. -/
theorem range_gradedStateSum_le {M : XManifold.{u} X x 2} {m : Mark x M} {W : XCobordism.{u} X x 2}
    {Cy : M.Cylinder W}
    {F : CobordismTriangulation W (m.T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (m.T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph)}
    {ε : ∀ v, Path (W.charMap (F.T.vertex v)) x} (hF : F.T.IsOfClass (𝓡∂ 3) 1)
    (h₀ : PathsExtend F.ι₀ m.path ε) (h₁ : PathsExtend F.ι₁ m.path ε) :
    LinearMap.range (F.gradedStateSum (gradedSimples hS) φ ε
      (edgeLabel (φ : _ →* G) m.T M.charMap m.path)
      (edgeLabel (φ : _ →* G) m.T M.charMap m.path)).mulVecLin ≤
      stateSpace (gradedSimples hS) φ M m.T m.path :=
  le_iSup_of_le W <| le_iSup_of_le Cy <| le_iSup_of_le F <| le_iSup_of_le ε <|
    le_iSup_of_le hF <| le_iSup_of_le h₀ <| le_iSup_of_le h₁ le_rfl

/-- The rescaled projection of a mark absorbs a rescaled matrix that the projection absorbs. -/
theorem scaledIdem_mul {R : Reps k γ} {M : XManifold.{u} X x 2} {m : Mark x M} {A Y Z : Type*}
    [Fintype Y] (e : m.Col φ R ≃ Y) (e' : A ≃ Z) {w : Y → k} (hw : ∀ c, w c ≠ 0) {w' : Z → k}
    {P : Matrix (m.Col φ R) A k} (hP : m.idem φ R * P = P) {Q : Matrix Y Z k}
    (hQ : ∀ c c', Q (e c) (e' c') = (w (e c))⁻¹ * P c c' * w' (e' c')) :
    scaledIdem m e w * Q = Q := by
  ext c c'
  obtain ⟨c, rfl⟩ := e.surjective c
  obtain ⟨c', rfl⟩ := e'.surjective c'
  rw [hQ, ← hP, mul_apply, mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine (Fintype.sum_equiv e _ _ fun d => ?_).symm
  rw [hQ, scaledIdem, of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  field_simp [hw (e d)]

namespace TransportLaws

variable (L : TransportLaws.{u} φ (Reps.ofFamily hγ n S hS))
  (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0)
  (hF : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    (F F' : Filling W a b),
    F.value φ (Reps.ofFamily hγ n S hS) = F'.value φ (Reps.ofFamily hγ n S hS))
include L hF

/-- If the value does not depend on the filling, the projection of the outgoing mark absorbs it. -/
theorem idem_mul_value {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    (F : Filling W a b) :
    b.idem φ _ * F.value φ (Reps.ofFamily hγ n S hS) = F.value φ (Reps.ofFamily hγ n S hS) := by
  obtain ⟨F', h⟩ := L.exists_value_eq_pow_mul F 5
  exact h.symm.trans (hF F' F)

include hD

/-- The space of a labelled surface is the image of the rescaled projection of its mark. -/
theorem stateSpace_eq_range {M : XManifold.{u} X x 2} (m : Mark x M) :
    stateSpace (gradedSimples hS) φ M m.T m.path =
      LinearMap.range (scaledIdem m (m.colGraded hγ hS) (gradedWeight hS m.T)).mulVecLin := by
  classical
  have hw : ∀ c, gradedWeight hS m.T (α := edgeLabel (φ : _ →* G) m.T M.charMap m.path) c ≠ 0 :=
    gradedWeight_ne_zero hS hγ hD m.T
  refine le_antisymm (iSup_le fun W => iSup_le fun Cy => iSup_le fun F => iSup_le fun ε =>
    iSup_le fun hF' => iSup_le fun h₀ => iSup_le fun h₁ => ?_) ?_
  · let Z := Filling.ofCylinder m Cy F ε hF' h₀ h₁
    let P := (Z.value φ (Reps.ofFamily hγ n S hS)).submatrix
      ((Mark.pushIso Cy.base₁ m).colEquiv φ _) ((Mark.pushIso Cy.base₀ m).colEquiv φ _)
    have hP : m.idem φ _ * P = P := by
      rw [← L.idem_natural (Mark.pushIso Cy.base₁ m), submatrix_mul_equiv]
      exact congrArg (submatrix · _ _) (L.idem_mul_value hF Z)
    have h := scaledIdem_mul (m.colGraded hγ hS) (m.colGraded hγ hS) hw hP
      (Filling.gradedStateSum_eq_value_ofCylinder m Cy F ε hF' h₀ h₁ hD)
    rintro _ ⟨v, rfl⟩
    exact ⟨_, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) h)⟩
  · obtain ⟨F, hF'⟩ := L.toCollarLaws.exists_cylValue_eq_idem m
    refine le_trans (le_of_eq (congrArg (fun Z => LinearMap.range (mulVecLin Z)) ?_))
      (range_gradedStateSum_le (Cy := M.cylinderData) (F := F.toCobordismTriangulation)
        F.isOfClass F.path₀ F.path₁)
    ext c c'
    obtain ⟨c, rfl⟩ := (m.colGraded hγ hS).surjective c
    obtain ⟨c', rfl⟩ := (m.colGraded hγ hS).surjective c'
    refine Eq.trans ?_ (F.gradedStateSum_eq_value hD (edgeDegree_eq_inv_edgeLabel _ _ _)
      (edgeDegree_eq_inv_edgeLabel _ _ _) c c').symm
    simp only [scaledIdem, of_apply, Equiv.symm_apply_apply]
    exact congrArg (fun z : k => (gradedWeight hS m.T (m.colGraded hγ hS c))⁻¹ * z *
      gradedWeight hS m.T (m.colGraded hγ hS c')) (congrFun (congrFun hF'.symm c) c')

/-- **The theory of the marks and fillings is the state sum theory**, if the value of a filling
depends only on the marks. -/
theorem isStateSumTheory_kernel (U : UnionLaws.{u} φ (Reps.ofFamily hγ n S hS))
    (hX : IsEilenbergMacLaneOneB G X) :
    IsStateSumTheory (gradedSimples hS) γ φ (L.kernel U).theory := by
  classical
  have hw : ∀ {M : XManifold.{u} X x 2} (m : Mark x M)
      (c : GradedColouring (gradedSimples hS) m.T (edgeLabel (φ : _ →* G) m.T M.charMap m.path)),
      gradedWeight hS m.T c ≠ 0 := fun m => gradedWeight_ne_zero hS hγ hD m.T
  refine ⟨hX, hγ, hD, hS, fun M T hT δ => (LinearEquiv.ofInjective
      (L.markEmb U ⟨T, hT, δ⟩ (Mark.colGraded hγ hS ⟨T, hT, δ⟩) (gradedWeight hS T))
      (L.markEmb_injective U _ _ (hw _))).trans (LinearEquiv.ofEq _ _
        ((L.range_markEmb U _ _ (hw _)).trans (L.stateSpace_eq_range hD hF ⟨T, hT, δ⟩).symm)),
    fun M N f T T' h h' δ δ' i hi hδ a c hac y => ?_,
    fun M N P D T T' V h h' hV δ δ' ε i j hi hj hpi hpj a b c ha hb y z => ?_,
    fun M T h δ hM y c => ?_,
    fun W T₀ T₁ h₀ h₁ δ₀ δ₁ F ε hF' he₀ he₁ y => ?_⟩
  · let m : Mark x M := ⟨T, h, δ⟩
    let m' : Mark x N := ⟨T', h', δ'⟩
    let j : Mark.Iso f m m' := m.isoOfIsSubtriangulation m' hi hδ
    obtain ⟨a, rfl⟩ := (m.colGraded hγ hS).surjective a
    refine L.markEmb_actEquiv U j (m.colGraded hγ hS) (m'.colGraded hγ hS) ?_
      (j.gradedWeight_eq hac) y
    rw [Equiv.symm_apply_apply]
    exact (j.colGraded_colEquiv hac).symm
  · let a' : Mark x M := ⟨T, h, δ⟩
    let b' : Mark x N := ⟨T', h', δ'⟩
    let m : Mark x P := ⟨V, hV, ε⟩
    obtain ⟨iso, hl, hr⟩ := Mark.exists_unionIso_of_path D a' b' m hi hj hpi hpj
    let d := (iso.colEquiv φ _).symm ((m.colGraded hγ hS).symm c)
    have hd : m.colGraded hγ hS (iso.colEquiv φ _ d) = c := by simp [d]
    refine L.markEmb_union U D iso (a'.colGraded hγ hS) (b'.colGraded hγ hS) (m.colGraded hγ hS)
      d hd ?_ ?_ (gradedWeight_union D _ _ m iso hi hj hl hr ha hb) y z
    · refine gradedColouring_ext (fun e => ?_) fun t => ?_
      · rw [← ha.1 e (OrdEdge.push iso.isOrdEmbedding
          (OrdEdge.push (a'.isOrdEmbedding_unionInl D b') e)) (Prod.ext (hl _) (hl _)), ← hd]
        exact (Mark.restrictCol_label (a'.isOrdEmbedding_unionInl D b')
          (fun e => a'.union_deg_inl D b' φ _ _ e.2.2) d e).trans (iso.colEquiv_label d _).symm
      · rw [← ha.2 t (OrdTriangle.push iso.isOrdEmbedding
          (OrdTriangle.push (a'.isOrdEmbedding_unionInl D b') t))
          (Prod.ext (hl _) (Prod.ext (hl _) (hl _))), ← hd]
        exact (iso.colEquiv_triangle d _).symm
    · refine gradedColouring_ext (fun e => ?_) fun t => ?_
      · rw [← hb.1 e (OrdEdge.push iso.isOrdEmbedding
          (OrdEdge.push (a'.isOrdEmbedding_unionInr D b') e)) (Prod.ext (hr _) (hr _)), ← hd]
        exact (Mark.restrictCol_label (a'.isOrdEmbedding_unionInr D b')
          (fun e => a'.union_deg_inr D b' φ _ _ e.2.2) d e).trans (iso.colEquiv_label d _).symm
      · rw [← hb.2 t (OrdTriangle.push iso.isOrdEmbedding
          (OrdTriangle.push (a'.isOrdEmbedding_unionInr D b') t))
          (Prod.ext (hr _) (Prod.ext (hr _) (hr _))), ← hd]
        exact (iso.colEquiv_triangle d _).symm
  · exact L.markEmb_empty U hM _ _ (gradedWeight_of_isEmpty T _) y
  · let a : Mark x W.xBase₀ := ⟨T₀, h₀, δ₀⟩
    let b : Mark x W.xBase₁ := ⟨T₁, h₁, δ₁⟩
    let F' : Filling W a b := Filling.ofCobordismTriangulation F hF' ε he₀ he₁
    have hZ := fun c₁ c₀ => F'.gradedStateSum_eq_value (hS := hS) (hγ := hγ) (φ := φ) hD
      (edgeDegree_eq_inv_edgeLabel _ _ _) (edgeDegree_eq_inv_edgeLabel _ _ _) c₁ c₀
    refine (L.markEmb_cobMap U F' (a.colGraded hγ hS) (b.colGraded hγ hS) (hw a) (hw b) _ hZ
      y).trans (congrArg (· *ᵥ _) ?_)
    exact scaledIdem_mul (b.colGraded hγ hS) (a.colGraded hγ hS) (hw b) (L.idem_mul_value hF F') hZ

end TransportLaws


end HQFT.StateSum

end
