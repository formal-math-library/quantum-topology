import Canon.DefectTQFT.TuraevViroOrbifold
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Colourings
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Composite
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Ends
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Points
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Owners
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.DecoratedFacets
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Sites
import Canon.Lemmas.DefectTQFT.TuraevViro.Uniqueness

/-!
# The state sum of the dual of a triangulated bordism is that of the triangulation

The comparison of colourings carries the state sum of the trivial theory on the decorated dual of
a triangulated bordism to the state sum of Turaev and Viro of the triangulation.

Everything here is a helper for the comparison of the orbifold with the Turaev–Viro theory.

## Main results

* `DefectTQFT.Comparison.stateSumMap_bordism`.
-/

open CategoryTheory MonoidalCategory Finset PreAbstractSimplicialComplex

noncomputable section

universe u v₁ u₁

namespace DefectTQFT.Comparison

open Diagonal DualCells

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin n → kˣ} {φ : kˣ}
  {A : OrbifoldLabels (_root_.trivialRTData k)}
  {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

variable (t : BordismTriangulation W τ₁ τ₂)

/-- The triangles at an edge of the triangulation are joined through the tetrahedra at it. -/
theorem reflTransGen_star (e : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (T T' : Finset (Fin t.toTriangulation.numVertices))
    (hT : T ∈ t.toTriangulation.complex.toPreAbstractSimplicialComplex.faces)
    (hT' : T' ∈ t.toTriangulation.complex.toPreAbstractSimplicialComplex.faces)
    (h3 : T.card = 3) (h3' : T'.card = 3) (h : {e.1.1, e.1.2} ⊆ T) (h' : {e.1.1, e.1.2} ⊆ T') :
    Relation.ReflTransGen (fun U U' : Finset (Fin t.toTriangulation.numVertices) =>
      {e.1.1, e.1.2} ⊆ U ∧ {e.1.1, e.1.2} ⊆ U' ∧ U.card = 3 ∧ U'.card = 3 ∧
      ∃ σ ∈ t.toTriangulation.complex.toPreAbstractSimplicialComplex.faces,
        σ.card = 4 ∧ U ⊆ σ ∧ U' ⊆ σ) T T' :=
  (t.reflTransGen_star_edge e.2.2 (card_pair e.2.1.ne) ⟨T, hT, h3⟩ ⟨T', hT', h3'⟩ h h').lift
    Subtype.val fun U U' ⟨hU, hU', σ, h₁, h₂⟩ =>
      ⟨hU, hU', U.2.2, U'.2.2, σ.1, σ.2.1, σ.2.2, h₁, h₂⟩

/-- Two edges of lines over one triangle meet inside the line. -/
theorem exists_lineVertex
    (l l' : LineCell (A.dualBordismComplex t)) (h : lineTriangle l = lineTriangle l')
    (hne : l ≠ l') :
    ∃ z : GraphChoices.LineVertex (A.dualBordismComplex t) (A.dualObjectComplex τ₁)
        (A.dualObjectComplex τ₂) (OrbifoldLabels.endBarycentre t.inVertex)
        (OrbifoldLabels.endBarycentre t.outVertex), z.1.1 ∈ l.cell ∧ z.1.1 ∈ l'.cell := by
  obtain ⟨T, σ, hσ, hT, h4, hsub, hl, -⟩ := exists_lineChain _ (extendSign t.sign) A l
  obtain ⟨T', σ', hσ', hT', h4', hsub', hl', -⟩ := exists_lineChain _ (extendSign t.sign) A l'
  have hTT : T' = T := by
    rw [← lineTriangle_eq hσ' hT' hsub' hl', ← h, lineTriangle_eq hσ hT hsub hl]
  subst hTT
  have hσσ : σ ≠ σ' := fun e => hne (LineCell.ext_cell (hl.trans (e ▸ hl'.symm)))
  have hTf : T' ∈ t.toTriangulation.faces :=
    t.toTriangulation.down_closed σ hσ T' hsub (card_pos.1 (by omega))
  have hend : T' ∉ t.endFaces := fun hTe => hσσ (by
    obtain ⟨v, -, hall⟩ := t.exists_end_side ⟨T', hTf, hT⟩ hTe
    obtain ⟨w, hw, he, hwf⟩ := t.exists_eq_insert (T := ⟨T', hTf, hT⟩) (σ := ⟨σ, hσ, h4⟩) hsub
    obtain ⟨w', hw', he', hwf'⟩ :=
      t.exists_eq_insert (T := ⟨T', hTf, hT⟩) (σ := ⟨σ', hσ', h4'⟩) hsub'
    change σ = _ at he
    change σ' = _ at he'
    rw [he, he', hall w hw hwf, hall w' hw' hwf'])
  have hchain : ({T'} : Finset (Finset (Fin t.toTriangulation.numVertices))) ∈
      (barycentricSubdivision t.toTriangulation.complex.toPreAbstractSimplicialComplex).faces :=
    mem_subdivision hσ (singleton_nonempty _) (by simp)
      (by simp only [mem_singleton, forall_eq]; exact ⟨hsub, card_pos.1 (by omega)⟩)
  have hlab := label_chainCell _ (extendSign t.sign) A hchain (by simp [hT])
  rw [dualCell_eq _ hchain (mem_singleton_self _) (by simp), hT, chainCell, image_singleton]
    at hlab
  have hnot : ∀ {Z : BordismB.ClosedOrientedManifold 2} {τ : OrderedTriangulation Z}
      (f : Fin τ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices),
      (∀ r ∈ τ.toTriangulation.faces, r.image f ∈ t.endFaces) →
      ({barycentreNumber T'} : Finset ℕ) ∉
        (·.image (OrbifoldLabels.endBarycentre f)) '' (A.dualObjectComplex τ).faces := by
    intro Z τ f hf hmem
    obtain ⟨r, hr, hrT⟩ := BordismTriangulation.exists_face_of_chainCell_mem_image A f
      (c := {T'}) (by simpa [chainCell] using hmem) (mem_singleton_self T')
    exact hend (hrT ▸ hf r hr)
  refine ⟨⟨(barycentreNumber T', A.label 0), hlab,
    hnot t.inVertex fun r hr => Or.inl ⟨r, hr, rfl⟩,
    hnot t.outVertex fun r hr => Or.inr ⟨r, hr, rfl⟩⟩, ?_, ?_⟩
  · exact hl.symm.subset (barycentreNumber_mem_chainCell.2 (mem_insert_self _ _))
  · exact hl'.symm.subset (barycentreNumber_mem_chainCell.2 (mem_insert_self _ _))

open Classical in
/-- The state sum on the dual of a triangulated bordism at given colourings of the ends. -/
theorem stateSum_dualBordism (hA2 : (A.label 2 : trivialRTLabel k 3) = ULift.up φ)
    (hA0 : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
    (hpos : IsSphericalPointLabel S hS ψ φ 1 A.pos)
    (hneg : IsSphericalPointLabel S hS ψ φ (-1) A.neg)
    {μ : ObjectMarking (A.dualObjectComplex τ₁)} {ν : ObjectMarking (A.dualObjectComplex τ₂)}
    (d : DefectTQFT.Decoration (A.dualBordismComplex t)
      (OrbifoldLabels.endBarycentre t.inVertex) (OrbifoldLabels.endBarycentre t.outVertex) μ ν)
    (h : IsDiagonal S ψ φ (A.dualBordismComplex t) d.1 (A.dualObjectComplex τ₁)
      (A.dualObjectComplex τ₂) (OrbifoldLabels.endBarycentre t.inVertex)
      (OrbifoldLabels.endBarycentre t.outVertex))
    (hw : ∀ q : InteriorPair (A.dualBordismComplex t), simplexWeight (A.dualObjectComplex τ₁)
      (A.dualObjectComplex τ₂) (OrbifoldLabels.endBarycentre t.inVertex)
      (OrbifoldLabels.endBarycentre t.outVertex) q.1.2.2 = 2)
    (r₁ : Colouring k (simples hS) t.toTriangulation.complex.toPreAbstractSimplicialComplex
      (fun _ => (univ : Finset (Fin n))) → τ₁.Colouring k (simples hS))
    (r₂ : Colouring k (simples hS) t.toTriangulation.complex.toPreAbstractSimplicialComplex
      (fun _ => (univ : Finset (Fin n))) → τ₂.Colouring k (simples hS))
    (h₁ : ∀ c, Restricts t.inVertex c (r₁ c)) (h₂ : ∀ c, Restricts t.outVertex c (r₂ c))
    (x : ObjectColouring (A.dualObjectComplex τ₁)) (y : ObjectColouring (A.dualObjectComplex τ₂)) :
    d.1.stateSum (OrbifoldLabels.endBarycentre t.inVertex)
        (OrbifoldLabels.endBarycentre t.outVertex) x y =
      ((φ ^ (2 * (t.toTriangulation.numVertices : ℤ) - τ₁.toTriangulation.numVertices -
          τ₂.toTriangulation.numVertices) : kˣ) : k) *
        ∑ c : Colouring k (simples hS) t.toTriangulation.complex.toPreAbstractSimplicialComplex
            (fun _ => (univ : Finset (Fin n))),
          ((∏ᶠ e : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
            ψ (c.1 e).1 ^ (if {e.1.1, e.1.2} ∈ t.endFaces then (1 : ℤ) else 2) : kˣ) : k) *
          (∏ᶠ σ : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
            (StateSum.categoryModel k C).tetrahedronWeight
              (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d))
              (t.toTriangulation.signedOrderings fun s => -t.sign s)
              (fun e => simples hS (c.1 e).1) c.2 σ) *
          (inKernel ψ φ τ₁ x (r₁ c) * outKernel ψ φ τ₂ y (r₂ c)) := by
  have : Finite t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have : Finite t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    Subtype.finite
  have := Fintype.ofFinite t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge
  have := Fintype.ofFinite t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle
  obtain ⟨σ, h4, E, hσ, hz, hE, hsum⟩ :=
    exists_stateSum_eq_sum_colourings
      (K := t.toTriangulation.complex.toPreAbstractSimplicialComplex)
      (sgn := extendSign t.sign) hA0 hpos hneg d h
      (fun s hs => by
        obtain ⟨σ, hσ⟩ := t.exists_tetrahedron hs
        exact ⟨σ.1, σ.2.1, σ.2.2, hσ⟩)
      (reflTransGen_star t) hw (exists_lineVertex t)
  refine (hsum x y).trans ?_
  refine congrArg₂ (· * ·) (t.regionWeight_dual A hA2 d.1) (sum_congr rfl fun c _ => ?_)
  rw [← prod_surfaceVertices t c d.1 fun z => d.anchor_mem z,
    ← prod_pointColours t c E σ h4 hσ hz hE, ← endKernels_in t c _ (h₁ c) x,
    ← endKernels_out t c _ (h₂ c) y]
  rfl

/-- **The comparison carries the state sum of the dual to that of the triangulation.** -/
theorem stateSumMap_bordism (hC : IsSemisimpleSpherical k C)
    (hψ : ∀ i, PivotalCategoryB.dim (S i) = ((ψ i : k) ^ 2) • 𝟙 (𝟙_ C))
    (hφ : (φ : k) ^ 2 * IsAdditiveSpherical.categoryDim k C = 1)
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (hA2 : (A.label 2 : trivialRTLabel k 3) = ULift.up φ)
    (hA1 : (A.label 1 : trivialRTLabel k 2) = sphericalSurface ψ φ)
    (hA0 : (A.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ)
    (hpos : IsSphericalPointLabel S hS ψ φ 1 A.pos)
    (hneg : IsSphericalPointLabel S hS ψ φ (-1) A.neg) (Δ : A.Decoration)
    (μ : ObjectMarking (Δ.obj τ₁).complex) (ν : ObjectMarking (Δ.obj τ₂).complex)
    (d : DefectTQFT.Decoration (Δ.bordism t).complex (Δ.bordism t).inMap (Δ.bordism t).outMap μ ν) :
    d.stateSumMap = ofColourings hS ψ φ τ₂ (Δ.obj τ₂).complex ∘ₗ
      Matrix.mulVecLin (t.stateSum (simples hS)) ∘ₗ
        toColourings hS ψ φ τ₁ (Δ.obj τ₁).complex := by
  have hW := (Δ.bordism t).isDecorated
  suffices key : ∀ {D : StratifiedComplex (trivialRTLabel k) 0}
      {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ},
      D = A.dualBordismComplex t → M = A.dualObjectComplex τ₁ → N = A.dualObjectComplex τ₂ →
      fi = OrbifoldLabels.endBarycentre t.inVertex →
      fo = OrbifoldLabels.endBarycentre t.outVertex →
      D.HasFacets ((·.image fi) '' M.faces ∪ (·.image fo) '' N.faces) →
      (∀ s ∈ M.faces, D.label (s.image fi) = M.label s) →
      (∀ s ∈ N.faces, D.label (s.image fo) = N.label s) →
      Set.InjOn fi M.vertices → Set.InjOn fo N.vertices →
      Disjoint (fi '' M.vertices) (fo '' N.vertices) →
      ∀ {μ : ObjectMarking M} {ν : ObjectMarking N}
        (d : DefectTQFT.Decoration D fi fo μ ν), d.1.IsContractedOnce fi fo M N →
        d.stateSumMap = ofColourings hS ψ φ τ₂ N ∘ₗ
          Matrix.mulVecLin (t.stateSum (simples hS)) ∘ₗ toColourings hS ψ φ τ₁ M from
    key (Δ.bordism_complex t) (Δ.obj_complex τ₁) (Δ.obj_complex τ₂) (Δ.bordism_inMap t)
      (Δ.bordism_outMap t) hW.hasFacets hW.label_in hW.label_out hW.injOn_in hW.injOn_out
      hW.disjoint_ends d (Prebordism.IsDecorated.isContractedOnce hW d.1)
  rintro D M N fi fo rfl rfl rfl rfl rfl hfac hin hout hfi hfo hdisj μ ν d hone
  have h := isDiagonal_of_hasFacets (S := S) (ψ := ψ) (φ := φ) hfac hin hout hfi hfo hdisj d.1
    (fun s => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hs⟩ := exists_surfaceChain _ _ A s
      exact hs.trans hA1)
    (fun l => by
      obtain ⟨-, -, -, -, -, -, -, hl⟩ := exists_lineChain _ _ A l
      exact hl.trans hA0)
    (fun p => by
      obtain ⟨-, -, -, -, hp⟩ := exists_objectLineChain p
      exact hp.trans hA0)
    (fun p => by
      obtain ⟨-, -, -, -, hp⟩ := exists_objectLineChain p
      exact hp.trans hA0)
    (fun e v hv => d.turn_isSymmetry e v hv) hone
  choose r₁ h₁ using fun c : Colouring k (simples hS)
      t.toTriangulation.complex.toPreAbstractSimplicialComplex
      (fun _ => (univ : Finset (Fin n))) =>
    exists_restricts (L := τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex)
      t.strictMono_inVertex t.inVertex_mem c
  choose r₂ h₂ using fun c : Colouring k (simples hS)
      t.toTriangulation.complex.toPreAbstractSimplicialComplex
      (fun _ => (univ : Finset (Fin n))) =>
    exists_restricts (L := τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex)
      t.strictMono_outVertex t.outVertex_mem c
  refine LinearMap.ext fun g => funext fun y => ?_
  refine Eq.trans (finsum_congr fun x => ?_)
    (ofColourings_stateSum_toColourings hC hψ hφ hS_ne hS_all t (A.dualObjectComplex τ₁)
      (A.dualObjectComplex τ₂) r₁ r₂ h₁ h₂ g y).symm
  rw [stateSum_dualBordism t hA2 hA0 hpos hneg d h (simplexWeight_interiorPair hfac) r₁ r₂
    h₁ h₂ x y]

end DefectTQFT.Comparison
