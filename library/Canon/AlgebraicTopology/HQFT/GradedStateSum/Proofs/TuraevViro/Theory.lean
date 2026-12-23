/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.FillingValue
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.Theory
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.StateSum
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.Union
import Canon.Lemmas.HQFT.StateSum.Closed.TrivialGroup

/-!
# Over a trivial group the state sum theory is the theory of Turaev and Viro

Once the embeddings of the spaces in the colourings are divided by the weights of the vertices and
edges, which moves these weights to the other end of every cobordism, the theory of the state sum is
the Turaev–Viro theory of the category: as the value of a filling depends only on the marks, every
state sum is absorbed by the projection of the outgoing end, and that of a cylinder is the identity
on the embedded space.

## Main statements

* `HQFT.StateSum.TransportLaws.isTuraevViroTheory_kernel`
-/

open CategoryTheory MonoidalCategory TensorCat Matrix DefectTQFT
open scoped Manifold TensorProduct Kronecker

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Subsingleton G] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {hγ : γ.IsGFusion k} {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  {hS : ∀ a, γ.IsRepresentativeSimples k a (S a)}

omit [Subsingleton G] in
/-- Colourings with the same objects and states, as numbers, are equal. -/
theorem surfaceColouring_ext {M : Type u} [TopologicalSpace M]
    {T : TriangulationB M} {c c' : SurfaceColouring (neutralSimples hS) T}
    (he : ∀ e, (c.1 e).1 = (c'.1 e).1) (ht : ∀ t, (c.2 t : ℕ) = c'.2 t) : c = c' := by
  obtain ⟨ℓ, s⟩ := c
  obtain ⟨ℓ', s'⟩ := c'
  obtain rfl : ℓ = ℓ' := funext fun e => Subtype.ext (he e)
  obtain rfl : s = s' := funext fun t => Fin.ext (ht t)
  rfl

/-- An isomorphism of marks keeps the colourings of the triangulations, read by the renaming. -/
theorem Mark.Iso.colEquivSurface_apply {M N : XManifold.{u} X x 2} {f : M.XHomeomorph N}
    {m : Mark x M} {m' : Mark x N} (i : Mark.Iso f m m')
    (c : m.Col φ (Reps.ofFamily hγ n S hS)) :
    (∀ (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge),
      ((m'.colEquivSurface φ hγ hS (i.colEquiv φ _ c)).1
          (PreAbstractSimplicialComplex.OrdEdge.push i.isOrdEmbedding e)).1 =
        ((m.colEquivSurface φ hγ hS c).1 e).1) ∧
      ∀ (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle),
        ((m'.colEquivSurface φ hγ hS (i.colEquiv φ _ c)).2
            (PreAbstractSimplicialComplex.OrdTriangle.push i.isOrdEmbedding t) : ℕ) =
          (m.colEquivSurface φ hγ hS c).2 t := by
  refine ⟨fun e => Fin.ext ?_, fun t => i.colEquiv_triangle c t⟩
  exact (Mark.col_edge_congr c
    (Prod.ext (i.e.symm_apply_apply _) (i.e.symm_apply_apply _)))

open PreAbstractSimplicialComplex in
/-- The weights are multiplicative on disjoint unions. -/
theorem boundaryWeight_union {M N P : XManifold.{u} X x 2} (D : M.DisjointUnion N P)
    (a : Mark x M) (b : Mark x N) (m : Mark x P) {i : Fin a.T.numVertices → Fin m.T.numVertices}
    {j : Fin b.T.numVertices → Fin m.T.numVertices} (hi : IsSubtriangulation D.i a.T m.T i)
    (hj : IsSubtriangulation D.j b.T m.T j)
    {ca : SurfaceColouring (neutralSimples hS) a.T} {cb : SurfaceColouring (neutralSimples hS) b.T}
    {c : SurfaceColouring (neutralSimples hS) m.T} (ha : Restricts i c ca) (hb : Restricts j c cb)
    (φ : FundamentalGroup.Concat X x ≃* G) :
    boundaryWeight hS m.T c = boundaryWeight hS a.T ca * boundaryWeight hS b.T cb := by
  classical
  obtain ⟨iso, hl, hr⟩ := Mark.exists_unionIso φ D a b m hi hj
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
  unfold boundaryWeight
  simp only [finprod_eq_prod_of_fintype]
  rw [← (Equiv.ofBijective _ hbij).prod_comp, Fintype.prod_sum_type,
    show (PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ m.T.numVertices = _ from
      (congrArg ((PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ ·) hN).trans (pow_add _ _ _),
    mul_mul_mul_comm]
  refine congrArg₂ (· * ·) (congrArg _ (Finset.prod_congr rfl fun e _ => ?_))
    (congrArg _ (Finset.prod_congr rfl fun e _ => ?_))
  · exact congrArg (fun l => _root_.StateSum.sphericalTrace k (S 1 l) (𝟙 _))
      (ha.1 e (OrdEdge.push ei e) rfl)
  · exact congrArg (fun l => _root_.StateSum.sphericalTrace k (S 1 l) (𝟙 _))
      (hb.1 e (OrdEdge.push ej e) rfl)

open PreAbstractSimplicialComplex in
/-- A colouring of a union that restricts to colourings of the pieces splits into them. -/
theorem colEquivSurface_unionColEquiv {M N P : XManifold.{u} X x 2} (D : M.DisjointUnion N P)
    {a : Mark x M} {b : Mark x N} {m : Mark x P}
    (iso : Mark.Iso (XManifold.XHomeomorph.refl P) (a.union D b) m)
    {i : Fin a.T.numVertices → Fin m.T.numVertices} {j : Fin b.T.numVertices → Fin m.T.numVertices}
    (hl : ∀ v, iso.e (a.unionInl D b v) = i v) (hr : ∀ v, iso.e (a.unionInr D b v) = j v)
    {ca : SurfaceColouring (neutralSimples hS) a.T} {cb : SurfaceColouring (neutralSimples hS) b.T}
    (d : (a.union D b).Col φ (Reps.ofFamily hγ n S hS))
    (ha : Restricts i (m.colEquivSurface φ hγ hS (iso.colEquiv φ _ d)) ca)
    (hb : Restricts j (m.colEquivSurface φ hγ hS (iso.colEquiv φ _ d)) cb) :
    a.colEquivSurface φ hγ hS (a.unionColEquiv D b φ _ d).1 = ca ∧
      b.colEquivSurface φ hγ hS (a.unionColEquiv D b φ _ d).2 = cb := by
  refine ⟨surfaceColouring_ext (fun e => ?_) fun t => ?_,
    surfaceColouring_ext (fun e => ?_) fun t => ?_⟩
  · rw [← ha.1 e (OrdEdge.push iso.isOrdEmbedding
        (OrdEdge.push (a.isOrdEmbedding_unionInl D b) e))
      (Prod.ext (hl _) (hl _)), (iso.colEquivSurface_apply d).1]
    rfl
  · rw [← ha.2 t (OrdTriangle.push iso.isOrdEmbedding
        (OrdTriangle.push (a.isOrdEmbedding_unionInl D b) t))
      (Prod.ext (hl _) (Prod.ext (hl _) (hl _))), (iso.colEquivSurface_apply d).2]
    rfl
  · rw [← hb.1 e (OrdEdge.push iso.isOrdEmbedding
        (OrdEdge.push (a.isOrdEmbedding_unionInr D b) e))
      (Prod.ext (hr _) (hr _)), (iso.colEquivSurface_apply d).1]
    rfl
  · rw [← hb.2 t (OrdTriangle.push iso.isOrdEmbedding
        (OrdTriangle.push (a.isOrdEmbedding_unionInr D b) t))
      (Prod.ext (hr _) (Prod.ext (hr _) (hr _))), (iso.colEquivSurface_apply d).2]
    rfl

namespace TransportLaws

variable (L : TransportLaws.{u} φ (Reps.ofFamily hγ n S hS))
  (U : UnionLaws.{u} φ (Reps.ofFamily hγ n S hS))
include L U

open PreAbstractSimplicialComplex in
/-- **Over a trivial group the state sum theory is the theory of Turaev and Viro.** -/
theorem isTuraevViroTheory_kernel [PathConnectedSpace X]
    (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, _root_.StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0) :
    IsTuraevViroTheory (neutralSimples hS) (L.kernel U).theory := by
  classical
  have hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0 :=
    (Reps.ofFamily hγ n S hS).categoryDim_ne_zero hdim
  let mark (M : XManifold.{u} X x 2) (T : TriangulationB M.M) (hT : T.IsOfClass (𝓡 2) 1) :
      Mark x M := Mark.ofTriangulation M T hT
  let col (M : XManifold.{u} X x 2) (T : TriangulationB M.M) (hT : T.IsOfClass (𝓡 2) 1) :
      (mark M T hT).Col φ (Reps.ofFamily hγ n S hS) ≃ SurfaceColouring (neutralSimples hS) T :=
    (mark M T hT).colEquivSurface φ hγ hS
  have hw : ∀ {M : Type u} [TopologicalSpace M] (T : TriangulationB M)
      (c : SurfaceColouring (neutralSimples hS) T), boundaryWeight hS T c ≠ 0 := by
    intro M _ T c
    exact boundaryWeight_ne_zero hS hγ hD T c
  let emb (M : XManifold.{u} X x 2) (T : TriangulationB M.M) (hT : T.IsOfClass (𝓡 2) 1) :=
    L.markEmb U (mark M T hT) (col M T hT) (boundaryWeight hS T)
  -- the state sum of a cobordism is absorbed by the projection of the outgoing end
  have hmap : ∀ (W : XCobordism.{u} X x 2) (T₀ : TriangulationB W.xBase₀.M)
      (T₁ : TriangulationB W.xBase₁.M) (h₀ : T₀.IsOfClass (𝓡 2) 1) (h₁ : T₁.IsOfClass (𝓡 2) 1)
      (F : CobordismTriangulation W T₀ T₁), F.T.IsOfClass (𝓡∂ 3) 1 →
      scaledIdem (mark _ T₁ h₁) (col _ T₁ h₁) (boundaryWeight hS T₁) *
          F.stateSum (neutralSimples hS) = F.stateSum (neutralSimples hS) ∧
      ∀ y, emb _ T₁ h₁ ((L.kernel U).theory.τ W y) =
        F.stateSum (neutralSimples hS) *ᵥ emb _ T₀ h₀ y := by
    intro W T₀ T₁ h₀ h₁ F hF
    let F' := Filling.ofTriangulation (mark W.xBase₀ T₀ h₀) (mark W.xBase₁ T₁ h₁) F.T hF F.sign
      F.isFundamentalCycle F.ι₀ F.ι₁
      F.isSubtriangulation₀.injective F.isSubtriangulation₁.injective F.isSubtriangulation₀.lt
      F.isSubtriangulation₁.lt F.isSubtriangulation₀.mem F.isSubtriangulation₁.mem
      F.isSubtriangulation₀.apply F.isSubtriangulation₁.apply
    have hZ : ∀ c₁ c₀, F.stateSum (neutralSimples hS) (col _ T₁ h₁ c₁) (col _ T₀ h₀ c₀) =
        (boundaryWeight hS T₁ (col _ T₁ h₁ c₁))⁻¹ * F'.value φ (Reps.ofFamily hγ n S hS) c₁ c₀ *
          boundaryWeight hS T₀ (col _ T₀ h₀ c₀) := fun c₁ c₀ => by
      refine (F'.stateSum_eq_value φ hγ hS hD _ _).trans ?_
      exact congrArg (fun z : k => (boundaryWeight hS T₁ (col _ T₁ h₁ c₁))⁻¹ * z *
          boundaryWeight hS T₀ (col _ T₀ h₀ c₀))
        (congrArg₂ (F'.value φ (Reps.ofFamily hγ n S hS)) ((col _ T₁ h₁).symm_apply_apply c₁)
          ((col _ T₀ h₀).symm_apply_apply c₀))
    have habs := scaledIdem_mul (col _ T₁ h₁) (col _ T₀ h₀) (hw T₁)
      (L.idem_mul_value (Supplements.filling_value_eq φ hγ hS hD) F') hZ
    exact ⟨habs, fun y => (L.markEmb_cobMap U F' (col _ T₀ h₀) (col _ T₁ h₁) (hw T₀) (hw T₁) _ hZ
      y).trans (congrArg (· *ᵥ _) habs)⟩
  have hact : ∀ (M N : XManifold.{u} X x 2) (f : M.XHomeomorph N) (T : TriangulationB M.M)
      (h : T.IsOfClass (𝓡 2) 1)
      (h' : (T.mapHomeomorph f.toDiffeomorph.toHomeomorph).IsOfClass (𝓡 2) 1) y,
      emb N _ h' ((L.kernel U).theory.act f y) = emb M T h y := by
    intro M N f T h h' y
    let i : Mark.Iso f (mark M T h) (mark N _ h') :=
      Mark.isoOfTriangulation φ (Equiv.refl _) (fun _ _ h _ => h)
        (fun s => Iff.of_eq (congrArg (fun t => t ∈ T.faces) (Finset.image_id (s := s))))
        fun z z' hz => by
          obtain rfl : z' = z := Subtype.ext (funext hz)
          rfl
    funext c
    obtain ⟨c, rfl⟩ := (col M T h).surjective c
    refine L.markEmb_actEquiv U i (col M T h) (col N _ h') ?_ rfl y
    rw [Equiv.symm_apply_apply]
    exact surfaceColouring_ext (fun e => ((i.colEquivSurface_apply c).1 e).symm)
      fun t => ((i.colEquivSurface_apply c).2 t).symm
  refine ⟨(Reps.ofFamily hγ n S hS).isFiniteSemisimpleSpherical hγ, hD, fun _ hY => ?_, emb,
    fun M T hT => L.markEmb_injective U _ _ (hw T), fun M T hT W Cy F hF => ?_,
    fun W T₀ T₁ h₀ h₁ F hF => (hmap W T₀ T₁ h₀ h₁ F hF).2, hact,
    fun M N P D T T' V h h' hV i j hi hj a b c ha hb y z => ?_,
    fun M T hT hM y c => ?_⟩
  · obtain ⟨i, hi⟩ := (Reps.ofFamily hγ n S hS).exists_iso hY
    exact ⟨i, hi, fun j ⟨e⟩ => (Reps.ofFamily hγ n S hS).eq_of_iso ⟨e.symm ≪≫ hi.some⟩⟩
  -- the state sum of a cylinder is the identity on the embedded space
  · have h₀ := hT.map_diffeomorph Cy.base₀.toDiffeomorph
    have h₁ := hT.map_diffeomorph Cy.base₁.toDiffeomorph
    obtain ⟨habs, hτ⟩ := hmap W _ _ h₀ h₁ F hF
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨emb M T hT y, ?_⟩
      refine (congrArg (F.stateSum (neutralSimples hS) *ᵥ ·)
        (hact M _ Cy.base₀ T hT h₀ y)).symm.trans ((hτ _).symm.trans ?_)
      exact (congrArg (emb _ _ h₁) (LinearMap.congr_fun ((L.kernel U).theory.τ_cylinder Cy) y)).trans
        (hact M _ Cy.base₁ T hT h₁ y)
    · rintro _ ⟨v, rfl⟩
      have hv : F.stateSum (neutralSimples hS) *ᵥ v ∈ LinearMap.range (emb _ _ h₁) := by
        rw [L.range_markEmb U _ _ (hw _)]
        exact ⟨F.stateSum (neutralSimples hS) *ᵥ v,
          (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) habs)⟩
      obtain ⟨y, hy⟩ := hv
      exact ⟨((L.kernel U).theory.act Cy.base₁).symm y, (hact M _ Cy.base₁ T hT h₁ _).symm.trans
        ((congrArg (emb _ _ h₁) (((L.kernel U).theory.act Cy.base₁).apply_symm_apply y)).trans hy)⟩
  · obtain ⟨iso, hl, hr⟩ :=
      Mark.exists_unionIso φ D (mark M T h) (mark N T' h') (mark P V hV) hi hj
    let d := (iso.colEquiv φ _).symm ((col P V hV).symm c)
    have hd : col P V hV (iso.colEquiv φ _ d) = c := by simp [d]
    obtain ⟨hca, hcb⟩ := colEquivSurface_unionColEquiv D iso hl hr d
      (show Restricts i (col P V hV (iso.colEquiv φ _ d)) a from hd.symm ▸ ha)
      (show Restricts j (col P V hV (iso.colEquiv φ _ d)) b from hd.symm ▸ hb)
    exact L.markEmb_union U D iso (col M T h) (col N T' h') (col P V hV) d hd hca hcb
      (boundaryWeight_union (hS := hS) D (mark M T h) (mark N T' h') (mark P V hV) hi hj ha hb φ)
      y z
  · refine L.markEmb_empty U hM _ _ ?_ y
    have : IsEmpty (Fin T.numVertices) := ⟨fun v => hM.false (T.vertex v)⟩
    have hN : T.numVertices = 0 := by
      by_contra h
      exact isEmptyElim (⟨0, Nat.pos_of_ne_zero h⟩ : Fin T.numVertices)
    have : IsEmpty T.complex.toPreAbstractSimplicialComplex.OrdEdge := ⟨fun e => isEmptyElim e.1.1⟩
    simp [boundaryWeight, hN, finprod_of_isEmpty]

end TransportLaws

end HQFT.StateSum

end
