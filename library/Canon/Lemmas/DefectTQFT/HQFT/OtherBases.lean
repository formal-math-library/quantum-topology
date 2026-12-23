/-
The state sum of a triangulated cobordism in other bases of the state spaces.
-/
import Canon.Lemmas.FurtherTheory.DefectTQFT.ColourSystem
import Canon.Lemmas.FurtherTheory.DefectTQFT.GradedColours
import Canon.Lemmas.FurtherTheory.TuraevViro.Oriented
import Canon.Lemmas.HQFT.StateSum.Renumber
import Canon.Lemmas.HQFT.UnderlyingBordism

/-!
# The state sum of a triangulated cobordism in other bases

The state sum of a triangulated cobordism is a matrix in Mathlib's bases of the state spaces of the
triangles.  In other bases it is multiplied at each end by an invertible matrix that depends on the
triangulated end only, so the choice of the bases changes nothing but the coordinates.

## Main results

* `DefectTQFT.CobordismTriangulation.isOrientedWithEnds`: the triangles of a triangulated cobordism.
* `DefectTQFT.CobordismTriangulation.stateSumIn_eq_mul_labelledStateSum`: the change of the state
  sum.
-/

open CategoryTheory HQFT PreAbstractSimplicialComplex
open FurtherTheory FurtherTheory.StateSumBases DefectTQFT.SurgeryHQFT
open scoped Manifold Matrix

universe u w w' v' v₁ u₁

noncomputable section

namespace DefectTQFT

/-- The numbering of the vertices of a subcomplex in the order of the complex. -/
def endOrder {n m : ℕ} (ι : Fin n → Fin m) : Equiv.Perm (Fin n) :=
  (Tuple.sort ι).symm

theorem strictMono_comp_endOrder_symm {n m : ℕ} {ι : Fin n → Fin m} (h : Function.Injective ι) :
    StrictMono (ι ∘ (endOrder ι).symm) :=
  (Tuple.monotone_sort ι).strictMono_of_injective (h.comp (Tuple.sort ι).injective)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A triangulated surface with its vertices in another order that is the given one on every
edge. -/
def reorderedSurface {M : XManifold.{0} X x 2} {T : TriangulationB M.M}
    (hT : T.IsOfClass (𝓡 2) 1) {ε : T.Simplex 2 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle M.orientation.toOrientation (T.signedChain ε))
    {σ : Equiv.Perm (Fin T.numVertices)} (hσ : ∀ u v, u < v → {u, v} ∈ T.faces → σ u < σ v) :
    OrderedTriangulation (toClosedSurface M) where
  toTriangulation := T.reindex σ
  isOfClass := hT.reindex σ
  sign s := ε (TriangulationB.reindexSimplexEquiv σ 2 s)
  isFundamentalCycle := (TriangulationB.signedChain_reindex hσ ε).symm ▸ hε

section Triangles

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {T₀ : TriangulationB Y}
  {T : TriangulationB Z} {ι : Fin T₀.numVertices → Fin T.numVertices}
  {σ : Equiv.Perm (Fin T₀.numVertices)}
  (h : Lines.IsEnd ι T.complex.toPreAbstractSimplicialComplex
    T₀.complex.toPreAbstractSimplicialComplex)
  (h' : Lines.IsEnd (ι ∘ σ.symm) T.complex.toPreAbstractSimplicialComplex
    (T₀.reindex σ).complex.toPreAbstractSimplicialComplex)

/-- The triangles of an end do not depend on the order of its vertices. -/
theorem triangle_eq_triangle {s : T₀.complex.toPreAbstractSimplicialComplex.OrdTriangle}
    {s' : (T₀.reindex σ).complex.toPreAbstractSimplicialComplex.OrdTriangle}
    (hs : TriangulationB.reindexSimplexEquiv σ 2 (triangleSimplex s') = triangleSimplex s) :
    h'.triangle s' = h.triangle s := by
  have key (a b c : Fin T₀.numVertices) : ({ι a, ι b, ι c} : Finset (Fin T.numVertices)) =
      ({a, b, c} : Finset (Fin T₀.numVertices)).image ι := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have e (a b c : Fin T₀.numVertices) : ({σ.symm a, σ.symm b, σ.symm c} : Finset _) =
      ({a, b, c} : Finset (Fin T₀.numVertices)).map σ.symm.toEmbedding := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton]
    rfl
  exact OrdTriangle.verts_injective ((key _ _ _).trans ((congrArg _ ((e s'.1.1 s'.1.2.1
    s'.1.2.2).trans (congrArg Subtype.val hs))).trans (key _ _ _).symm))

theorem exists_triangle_reindex (s : T₀.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ∃ s', h'.triangle s' = h.triangle s ∧
      TriangulationB.reindexSimplexEquiv σ 2 (triangleSimplex s') = triangleSimplex s := by
  obtain ⟨s', hs'⟩ := triangleSimplex_surjective
    ((TriangulationB.reindexSimplexEquiv σ 2).symm (triangleSimplex s))
  have e := (congrArg _ hs').trans (Equiv.apply_symm_apply _ (triangleSimplex s))
  exact ⟨s', triangle_eq_triangle h h' e, e⟩

theorem exists_triangle_eq_reindex
    (s' : (T₀.reindex σ).complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ∃ s, h.triangle s = h'.triangle s' := by
  obtain ⟨s, hs⟩ := triangleSimplex_surjective
    (TriangulationB.reindexSimplexEquiv σ 2 (triangleSimplex s'))
  exact ⟨s, (triangle_eq_triangle h h' hs.symm).symm⟩

end Triangles

section Order

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
  {T₀ : TriangulationB Y} {T : TriangulationB Z} {ι : Fin T₀.numVertices → Fin T.numVertices}
  (h : IsSubtriangulation f T₀ T ι)
include h

theorem IsSubtriangulation.endOrder_lt (u v : Fin T₀.numVertices) (huv : u < v)
    (hs : {u, v} ∈ T₀.faces) : endOrder ι u < endOrder ι v :=
  (strictMono_comp_endOrder_symm h.injective).lt_iff_lt.1 (by simpa using h.lt u v huv hs)

theorem IsSubtriangulation.image_mem_endOrder {s : Finset (Fin T₀.numVertices)}
    (hs : s ∈ (T₀.reindex (endOrder ι)).faces) : s.image (ι ∘ (endOrder ι).symm) ∈ T.faces := by
  have h' := h.mem (s.map (endOrder ι).symm.toEmbedding) hs
  rwa [Finset.map_eq_image, Finset.image_image] at h'

theorem IsSubtriangulation.apply_endOrder (y : (T₀.reindex (endOrder ι)).complex.stdRealization)
    (y' : T.complex.stdRealization)
    (hy : ∀ v : Fin T₀.numVertices, (y' : Fin T.numVertices → ℝ) (ι ((endOrder ι).symm v)) =
      y.1 v) :
    T.toHomeomorph y' = f ((T₀.reindex (endOrder ι)).toHomeomorph y) :=
  h.apply (TriangulationB.reindexHomeomorph T₀.faces (endOrder ι) y) y' fun v =>
    (congrArg (fun v => y'.1 (ι v)) ((endOrder ι).symm_apply_apply v)).symm.trans
      (hy (endOrder ι v))

end Order

namespace CobordismTriangulation

variable {W : XCobordism.{0} X x 2} {T₀ : TriangulationB W.xBase₀.M}
  {T₁ : TriangulationB W.xBase₁.M} (F : CobordismTriangulation W T₀ T₁)
  {ε₀ : T₀.Simplex 2 → ℤˣ} {ε₁ : T₁.Simplex 2 → ℤˣ}

theorem isEnd₀ : Lines.IsEnd F.ι₀ F.T.complex.toPreAbstractSimplicialComplex
    T₀.complex.toPreAbstractSimplicialComplex :=
  ⟨F.isSubtriangulation₀.1, F.isSubtriangulation₀.2.1, F.isSubtriangulation₀.2.2.1⟩

theorem isEnd₁ : Lines.IsEnd F.ι₁ F.T.complex.toPreAbstractSimplicialComplex
    T₁.complex.toPreAbstractSimplicialComplex :=
  ⟨F.isSubtriangulation₁.1, F.isSubtriangulation₁.2.1, F.isSubtriangulation₁.2.2.1⟩

variable (hF : F.T.IsOfClass (𝓡∂ 3) 1) (h₀ : T₀.IsOfClass (𝓡 2) 1) (h₁ : T₁.IsOfClass (𝓡 2) 1)
  (hε₀ : Manifold.IsFundamentalCycle W.xBase₀.orientation.toOrientation (T₀.signedChain ε₀))
  (hε₁ : Manifold.IsFundamentalCycle W.xBase₁.orientation.toOrientation (T₁.signedChain ε₁))

/-- The triangulated bordism under a triangulated cobordism. -/
def toBordismTriangulation : BordismTriangulation (cobordismBordism W)
    (reorderedSurface h₀ hε₀ F.isSubtriangulation₀.endOrder_lt)
    (reorderedSurface h₁ hε₁ F.isSubtriangulation₁.endOrder_lt) where
  toTriangulation := F.T
  isOfClass := hF
  sign := F.sign
  isFundamentalCycle := F.isFundamentalCycle
  inVertex := F.ι₀ ∘ (endOrder F.ι₀).symm
  outVertex := F.ι₁ ∘ (endOrder F.ι₁).symm
  strictMono_inVertex := strictMono_comp_endOrder_symm F.isSubtriangulation₀.injective
  strictMono_outVertex := strictMono_comp_endOrder_symm F.isSubtriangulation₁.injective
  inVertex_mem _ := F.isSubtriangulation₀.image_mem_endOrder
  outVertex_mem _ := F.isSubtriangulation₁.image_mem_endOrder
  inVertex_apply y y' t ht h := by
    obtain rfl : t = Manifold.halfLineMk 0 := by
      rw [← Manifold.halfLineMk_coord t, show Manifold.halfLineCoord t = 0 from ht]
    exact (F.isSubtriangulation₀.apply_endOrder y y' h).trans (cobordismBordism_inCollar W _).symm
  outVertex_apply y y' t ht h := by
    obtain rfl : t = Manifold.halfLineMk 0 := by
      rw [← Manifold.halfLineMk_coord t, show Manifold.halfLineCoord t = 0 from ht]
    exact (F.isSubtriangulation₁.apply_endOrder y y' h).trans (cobordismBordism_outCollar W _).symm

include hF h₀ h₁ hε₀ hε₁

/-- The negative triangles of the incoming base are inputs. -/
theorem exists_isInput₀ (s : T₀.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    (∃ σ, IsInput (F.T.signedOrderings fun s => -F.sign s) σ (F.isEnd₀.triangle s)) ↔
      ¬ ε₀ (triangleSimplex s) = 1 := by
  let t := F.toBordismTriangulation hF h₀ h₁ hε₀ hε₁
  obtain ⟨s', hs', e⟩ := exists_triangle_reindex F.isEnd₀ (isSubtriangulation_in t).isEnd s
  rw [← hs', ← e]
  exact exists_isInput_in (t := t) s'

/-- The positive triangles of the outgoing base are inputs. -/
theorem exists_isInput₁ (s : T₁.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    (∃ σ, IsInput (F.T.signedOrderings fun s => -F.sign s) σ (F.isEnd₁.triangle s)) ↔
      ε₁ (triangleSimplex s) = 1 := by
  let t := F.toBordismTriangulation hF h₀ h₁ hε₀ hε₁
  obtain ⟨s', hs', e⟩ := exists_triangle_reindex F.isEnd₁ (isSubtriangulation_out t).isEnd s
  rw [← hs', ← e]
  exact exists_isInput_out (t := t) s'

/-- **A triangulated cobordism is an oriented complex with two ends.** -/
theorem isOrientedWithEnds :
    IsOrientedWithEnds (F.T.signedOrderings fun s => -F.sign s) F.isEnd₀ F.isEnd₁ := by
  let t := F.toBordismTriangulation hF h₀ h₁ hε₀ hε₁
  have h := FurtherTheory.isOrientedWithEnds (t := t)
  refine ⟨fun a b hab => h.disjoint (endOrder F.ι₀ a) (endOrder F.ι₁ b) ?_, h.input_unique,
    h.output_unique, fun r hr₀ hr₁ => h.inner r (fun s' e => ?_) fun s' e => ?_, fun s => ?_,
    fun s => ?_⟩
  · change F.ι₀ ((endOrder F.ι₀).symm _) = F.ι₁ ((endOrder F.ι₁).symm _)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hab]
  · obtain ⟨s, hs⟩ := exists_triangle_eq_reindex F.isEnd₀ (isSubtriangulation_in t).isEnd s'
    exact hr₀ s (hs.trans e)
  · obtain ⟨s, hs⟩ := exists_triangle_eq_reindex F.isEnd₁ (isSubtriangulation_out t).isEnd s'
    exact hr₁ s (hs.trans e)
  · obtain ⟨s', hs', -⟩ := exists_triangle_reindex F.isEnd₀ (isSubtriangulation_in t).isEnd s
    exact hs' ▸ h.incoming s'
  · obtain ⟨s', hs', -⟩ := exists_triangle_reindex F.isEnd₁ (isSubtriangulation_out t).isEnd s
    exact hs' ▸ h.outgoing s'

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {G : Type w'} [Group G] {J : Type*}
  {S : J → {Y : C // IsSimpleObject k Y}} {I : G → Finset J}

open Classical in
/-- **In other bases** `b` of the state spaces the state sum of a triangulated cobordism is
multiplied at each end by the change of bases of the colourings of that end.  These matrices are
invertible (`FurtherTheory.StateSumBases.baseChange_mul_baseChange`) and depend on the triangles of
the end and their signs only. -/
theorem stateSumIn_eq_mul_labelledStateSum (hI : IsGradedColours k S I) (b : TriangleBases k C)
    (φ : FundamentalGroup.Concat X x →* G) (δ : ∀ v, Path (W.charMap (F.T.vertex v)) x) :
    stateSumIn S b (I 1) F.T.complex.toPreAbstractSimplicialComplex
        (fun e => I (edgeLabel φ F.T W.charMap δ e)⁻¹) (F.T.signedOrderings fun s => -F.sign s)
        T₀.complex.toPreAbstractSimplicialComplex
        (fun e => I (edgeLabel φ F.T W.charMap δ (F.isSubtriangulation₀.edge e))⁻¹) F.ι₀
        T₁.complex.toPreAbstractSimplicialComplex
        (fun e => I (edgeLabel φ F.T W.charMap δ (F.isSubtriangulation₁.edge e))⁻¹) F.ι₁ =
      (baseChange (fun _ _ _ => Module.finBasis k _) b fun t => ε₁ (triangleSimplex t) = 1 :
          Matrix (Colouring k S T₁.complex.toPreAbstractSimplicialComplex fun e =>
            I (edgeLabel φ F.T W.charMap δ (F.isSubtriangulation₁.edge e))⁻¹) _ k) *
        F.labelledStateSum φ δ S I *
        (baseChange (fun _ _ _ => Module.finBasis k _) b fun t => ¬ ε₀ (triangleSimplex t) = 1 :
          Matrix (Colouring k S T₀.complex.toPreAbstractSimplicialComplex fun e =>
            I (edgeLabel φ F.T W.charMap δ (F.isSubtriangulation₀.edge e))⁻¹) _ k)ᵀ := by
  simp only [← F.exists_isInput₀ hF h₀ h₁ hε₀ hε₁, ← F.exists_isInput₁ hF h₀ h₁ hε₀ hε₁]
  rw [labelledStateSum_eq_fusionStateSum, fusionStateSum_eq hI, relativeStateSum_eq_stateSumIn]
  exact stateSumIn_eq_mul _ b _ (F.isOrientedWithEnds hF h₀ h₁ hε₀ hε₁)

end CobordismTriangulation

end DefectTQFT

end
