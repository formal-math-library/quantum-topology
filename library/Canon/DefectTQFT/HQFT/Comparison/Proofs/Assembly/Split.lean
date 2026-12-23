/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.Mark
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Union
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.Part

/-!
# The related vectors of a disjoint union of closed pieces split

An exterior system of a disjoint union of fillings with empty surfaces is the union of its parts
over the two pieces, which are exterior systems of these.  Its value is the product of theirs, so
a related vector is the tensor product of related vectors of the pieces.

## Main definitions

* `FurtherProofs.HQFTComparison.ExteriorSystem.ofPiece`: the system over a closed piece.

## Main results

* `FurtherProofs.HQFTComparison.RimRelated.split`: related vectors split on closed pieces.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT FieldTheoryResults.HQFTUnique HQFTExterior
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

/-- **The system of an open and closed piece**: the tetrahedra in it, glued as before, with the
free faces of the whole that lie in it. -/
theorem exists_partSystem {E E'' : XCobordism.{0} X x 2} {a : C(E.W, E''.W)}
    (hal : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ a) (hai : Injective a)
    (hclopen : IsClopen (range a)) {T : TetraSystem E''.W ((𝓡∂ (2 + 1)).boundary E''.W)}
    (hT : T.IsGlued) :
    ∃ (T₁ : TetraSystem E.W ((𝓡∂ (2 + 1)).boundary E.W))
      (f : Fin T₁.card ≃ {t // T.cell t TetraSystem.centre ∈ range a}),
      IsPart T₁ T a (fun t => (f t).1) ∧ T₁.IsGlued ∧
      ∀ g, g ∈ FieldTheoryResults.Orbifold.freeFaces T₁ ↔ a ∘ g ∈ FieldTheoryResults.Orbifold.freeFaces T := by
  classical
  have : PreconnectedSpace (stdSimplex ℝ (Fin 4)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 4)).isPreconnected
  have hsame : ∀ t y, T.cell t y ∈ range a → T.cell t TetraSystem.centre ∈ range a := fun t y h =>
    (isPreconnected_range (T.cell t).continuous).subset_isClopen hclopen ⟨_, mem_range_self y, h⟩
      (mem_range_self _)
  have hB : ∀ p, a p ∈ (𝓡∂ (2 + 1)).boundary E''.W ↔ p ∈ (𝓡∂ (2 + 1)).boundary E.W := fun p =>
    ((hal p).isBoundaryPoint_iff (by simp)).symm
  have hd : Dense ((𝓡∂ (2 + 1)).boundary E.W)ᶜ := by
    rw [ModelWithCorners.compl_boundary]
    exact ModelWithCorners.dense_interior (I := 𝓡∂ (2 + 1)) (M := E.W)
  obtain ⟨T₁, f, hcell, hpos⟩ := FieldTheoryResults.Orbifold.exists_part (T := T) hai hd
    (fun t => T.cell t TetraSystem.centre ∈ range a)
    (fun t ht y => (isPreconnected_range (T.cell t).continuous).subset_isClopen hclopen
      ⟨_, mem_range_self _, ht⟩ (mem_range_self y))
    (fun t ht y p hp => (ht (hsame t y ⟨p, hp.symm⟩)).elim) (fun p hp => (hB p).1 hp)
    fun p hp => Or.inl ((hB p).2 hp)
  have hpart : IsPart T₁ T a (fun t => (f t).1) :=
    ⟨hai, fun t y => congrArg (· y) (hcell t), hpos⟩
  have hsat : ∀ t, (∃ y, T.cell t y ∈ range a) → t ∈ range fun s => (f s).1 := fun t ⟨y, hy⟩ =>
    ⟨f.symm ⟨t, hsame t y hy⟩, congrArg Subtype.val (f.apply_symm_apply _)⟩
  refine ⟨T₁, f, hpart,
    isGlued_part hpart (Subtype.val_injective.comp f.injective) hT hsat, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨((f c.1).1, c.2), (mate_part_eq_none_iff hpart hB c).2 hc,
      funext fun q => hpart.cell_eq c.1 _⟩
  · rintro ⟨⟨t, j⟩, ht, hg⟩
    obtain ⟨s, rfl⟩ := hsat t ⟨stdSimplex.map j.succAbove stdSimplex.barycenter,
      g stdSimplex.barycenter, (congrFun hg stdSimplex.barycenter).symm⟩
    exact ⟨(s, j), (mate_part_eq_none_iff hpart hB (s, j)).1 ht,
      funext fun q => hai ((hpart.cell_eq s _).symm.trans (congrFun hg q))⟩

namespace ExteriorSystem

variable {P Q : Filling S φ} {r : GraphRim P R} {r'' : GraphRim Q R}

/-- The triangles of a mark of a surface without points are none. -/
theorem isEmpty_simplex {M : XManifold.{0} X x 2} (m : Mark x M) (h : IsEmpty M.M) :
    IsEmpty (m.T.Simplex 2) :=
  ⟨fun t => h.false (m.T.vertex (t.vertex 0))⟩

/-- **The exterior system over a closed piece** of a system of the piece with the free faces of
the whole that lie in it. -/
def ofPiece (E'' : ExteriorSystem r'') (D : ExteriorData P) (m : Mark x D.cob.xBase₁)
    (hD : IsEmpty D.cob.xBase₁.M) (hE : IsEmpty E''.exterior.cob.xBase₁.M)
    {a : C(D.cob.W, E''.exterior.cob.W)}
    (hcm : ∀ w, E''.exterior.cob.charMap (a w) = D.cob.charMap w)
    {i : P.bare.W → Q.bare.W} (hii : Injective i) (F : P.GraphImage Q i)
    (hs : i ⁻¹' Q.graph.support = P.graph.support)
    (hplace : ∀ w, E''.exterior.place (a w) = i (D.place w))
    (h₁ : a ⁻¹' range E''.exterior.cob.incl₁ = range D.cob.incl₁) (him : RimImage r r'' i)
    (hsplit : ∀ b, (∃ c, ∀ q, r''.face b q = i (r.face c q)) ∨ ∀ q, r''.face b q ∉ range i)
    (T : TetraSystem D.cob.W ((𝓡∂ (2 + 1)).boundary D.cob.W)) (hT : T.IsGlued)
    (hor : T.IsOriented D.cob.orientation.toOrientation)
    (hfree : ∀ g, g ∈ FieldTheoryResults.Orbifold.freeFaces T ↔
      a ∘ g ∈ FieldTheoryResults.Orbifold.freeFaces E''.system) :
    ExteriorSystem r where
  exterior := D
  mark := m
  system := T
  isGlued := hT
  isOriented := hor
  freeFaces_eq := by
    have := isEmpty_simplex m hD
    refine Set.ext fun g => ⟨fun hg => Or.inl ?_, ?_⟩
    · rcases E''.freeFaces_eq.le ((hfree g).1 hg) with ⟨b, hb⟩ | ⟨t, -⟩
      · rcases hsplit b with ⟨c, hc⟩ | hc
        · exact ⟨c, fun q => hii ((hplace _).symm.trans ((hb q).trans (hc q)))⟩
        · exact (hc stdSimplex.barycenter
            ⟨_, (hplace _).symm.trans (hb stdSimplex.barycenter)⟩).elim
      · exact ((isEmpty_simplex E''.mark hE).false t).elim
    · rintro (⟨c, hc⟩ | ⟨t, -⟩)
      · obtain ⟨b, hb⟩ := him.face_eq c
        exact (hfree g).2 (E''.freeFaces_eq.ge
          (Or.inl ⟨b, fun q => (hplace _).trans ((congrArg i (hc q)).trans (hb q).symm)⟩))
      · exact isEmptyElim t
  homotopy := pieceHomotopy F hcm hplace hs h₁ E''.homotopy
  path w := (E''.path (a w)).cast (hcm w).symm rfl
  path_rim c l := by
    rintro ⟨w, hw⟩ hwc
    change D.place w = _ at hwc
    obtain ⟨b, hb⟩ := him.face_eq c
    have h' : i (r.face c (stdSimplex.vertex l)) ∈ Q.graph.supportᶜ :=
      hb (stdSimplex.vertex l) ▸ r''.vertex_mem b l
    have hp : a w ∈ supportFree Q E''.exterior.place := (preimage_supportFree hplace hs).ge hw
    have hq : (⟨E''.exterior.place (a w), hp⟩ : ↥Q.graph.supportᶜ) = ⟨_, h'⟩ :=
      Subtype.ext ((hplace w).trans (congrArg i hwc))
    obtain ⟨e₁, he₁⟩ := him.path_eq c l h'
    refine (homotopic_trans_cast_iff (hcm w).symm
      ((congrArg P.map (Subtype.ext hwc)).trans (e₁.trans (congrArg Q.map hq).symm))
      (γ := (E''.path (a w)).cast (hcm w).symm rfl) (Path.Homotopic.refl _) (fun _ => rfl) ?_).1
      (E''.path_rim b l ⟨a w, hp⟩ (((hplace w).trans (congrArg i hwc)).trans (hb _).symm))
    exact homotopic_cast_trans (homotopic_cast_trans (path_cast_congr r''.path hq.symm) he₁)
      (path_cast_congr r.path (Subtype.ext hwc))
  path_mark v := (hD.false (m.T.vertex v)).elim

/-- Without points on the surface the indicator of the colouring is one. -/
theorem markIndicator_of_isEmpty (E : ExteriorSystem r) (h : IsEmpty E.exterior.cob.xBase₁.M)
    (c : E.mark.Col φ R) (χ : E.exterior.cob.W → R.Label) (s : E.exterior.cob.W → ℕ) :
    E.markIndicator c χ s = 1 :=
  if_pos ⟨fun e => (h.false (E.mark.T.vertex e.1.1)).elim,
    fun t => (h.false (E.mark.T.vertex t.1.1)).elim⟩

end ExteriorSystem

/-- **A related vector of a disjoint union of closed pieces splits.** -/
theorem RimRelated.split [Nonempty R.Label] {rim : ∀ P : Filling S φ, GraphRim P R}
    (hrim : IsNaturalRim rim) (hγ : γ.IsGFusion k)
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (L : TransportLaws.{0} φ R)
    (U : UnionLaws.{0} φ R) (P P' Q : Filling S φ)
    (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
    (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
    (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j)
    (hP : IsEmpty P.surface.M) (hP' : IsEmpty P'.surface.M)
    (_ : ∀ m, D₁.i m = D₀.base₁.i m) (_ : ∀ m, D₁.j m = D₀.base₁.j m)
    (hc : IsCompl (range F.index) (range F'.index))
    (y : (L.kernel U).theory.space Q.surface) (hy : RimRelated rim L U Q y) :
    ∃ z z', RimRelated rim L U P z ∧ RimRelated rim L U P' z' ∧
      (L.kernel U).theory.tensorIso D₁ y = z ⊗ₜ z' := by
  classical
  obtain ⟨E'', rfl⟩ := hy
  set H := (L.kernel U).theory
  have hQ : IsEmpty Q.surface.M := ⟨fun m => by
    rcases (codisjoint_iff.1 D₁.isCompl_range.codisjoint).ge (mem_univ m) with ⟨a, -⟩ | ⟨a, -⟩
    exacts [hP.false a, hP'.false a]⟩
  have hE : IsEmpty E''.exterior.cob.xBase₁.M :=
    E''.exterior.toSurface.toDiffeomorph.toEquiv.isEmpty
  obtain ⟨D, D', W, hplace, hplace'⟩ := E''.exterior.exists_split D₀ F F' hP hP' hc
  have hD : IsEmpty D.cob.xBase₁.M := D.toSurface.toDiffeomorph.toEquiv.isEmpty
  have hD' : IsEmpty D'.cob.xBase₁.M := D'.toSurface.toDiffeomorph.toEquiv.isEmpty
  obtain ⟨m⟩ := nonempty_mark D.cob.xBase₁
  obtain ⟨m'⟩ := nonempty_mark D'.cob.xBase₁
  have ha := isOpenEmbedding_of_isLocalDiffeomorph W.isLocalDiffeomorph_i W.injective_i
  have hb := isOpenEmbedding_of_isLocalDiffeomorph W.isLocalDiffeomorph_j W.injective_j
  have hia : IsClopen (range (unionMapLeft W)) :=
    ⟨(ha.continuous.isClosedEmbedding ha.injective).isClosed_range, ha.isOpen_range⟩
  have hib : IsClopen (range (unionMapRight W)) :=
    ⟨(hb.continuous.isClosedEmbedding hb.injective).isClosed_range, hb.isOpen_range⟩
  obtain ⟨T, f, h₁, hT, hfree⟩ := exists_partSystem (a := unionMapLeft W) W.isLocalDiffeomorph_i
    W.injective_i hia E''.isGlued
  obtain ⟨T', f', h₂, hT', hfree'⟩ := exists_partSystem (a := unionMapRight W)
    W.isLocalDiffeomorph_j W.injective_j hib E''.isGlued
  have hcompl : ∀ p, p ∈ range (unionMapRight W) ↔ p ∉ range (unionMapLeft W) := fun p =>
    (Set.ext_iff.1 W.isCompl_range.compl_eq p).symm
  let e : Fin T.card ⊕ Fin T'.card ≃ Fin E''.system.card :=
    (Equiv.sumCongr f (f'.trans (Equiv.subtypeEquivRight fun _ => hcompl _))).trans
      (Equiv.sumCompl fun t => E''.system.cell t TetraSystem.centre ∈ range (unionMapLeft W))
  have hl : IsPart T E''.system (unionMapLeft W) (e ∘ Sum.inl) := ⟨h₁.1, h₁.2, h₁.3⟩
  have hr : IsPart T' E''.system (unionMapRight W) (e ∘ Sum.inr) := ⟨h₂.1, h₂.2, h₂.3⟩
  have hor : T.IsOriented D.cob.orientation.toOrientation :=
    isOriented_part (a := unionMapLeft W) W.isLocalDiffeomorph_i W.injective_i W.isPreserving_i
      (b := unionMapRight W) hb W.isCompl_range e hl hr E''.isOriented
  have hor' : T'.IsOriented D'.cob.orientation.toOrientation :=
    isOriented_part (a := unionMapRight W) W.isLocalDiffeomorph_j W.injective_j W.isPreserving_j
      (b := unionMapLeft W) ha W.isCompl_range.symm ((Equiv.sumComm _ _).trans e) hr hl
      E''.isOriented
  obtain ⟨him, him', hsplit, hweight⟩ := hrim.union P P' Q D₀.i D₀.j F F'
    D₀.isLocalDiffeomorph_i.contMDiff.continuous D₀.isLocalDiffeomorph_j.contMDiff.continuous
    D₀.injective_i D₀.injective_j D₀.isCompl_range hc
  let E := E''.ofPiece D m hD hE (a := unionMapLeft W) W.charMap_i D₀.injective_i F
    (by rw [support_eq_union F F' hc,
      preimage_union_image_left D₀.injective_i D₀.isCompl_range]) hplace
    (by
      show W.i ⁻¹' _ = _
      rw [range_incl₁_union W, preimage_union_image_left W.injective_i W.isCompl_range])
    him (fun b => (hsplit b).imp id fun ⟨c, hc⟩ q hq =>
      disjoint_left.1 D₀.isCompl_range.disjoint hq ⟨_, (hc q).symm⟩) T hT hor hfree
  let E' := E''.ofPiece D' m' hD' hE (a := unionMapRight W) W.charMap_j D₀.injective_j F'
    (by rw [support_eq_union F F' hc,
      preimage_union_image_right D₀.injective_j D₀.isCompl_range]) hplace'
    (by
      show W.j ⁻¹' _ = _
      rw [range_incl₁_union W, preimage_union_image_right W.injective_j W.isCompl_range])
    him' (fun b => (hsplit b).symm.imp id fun ⟨c, hc⟩ q hq =>
      disjoint_right.1 D₀.isCompl_range.disjoint hq ⟨_, (hc q).symm⟩) T' hT' hor' hfree'
  refine ⟨_, _, ⟨E, rfl⟩, ⟨E', rfl⟩, ?_⟩
  have col : ∀ {M : XManifold.{0} X x 2} (m : Mark x M), IsEmpty M.M → Nonempty (m.Col φ R) :=
    fun m h => ⟨⟨fun e => (h.false (m.T.vertex e.1.1)).elim,
      fun t => (h.false (m.T.vertex t.1.1)).elim⟩⟩
  obtain ⟨c⟩ := col E.mark hD
  obtain ⟨c'⟩ := col E'.mark hD'
  obtain ⟨c''⟩ := col E''.mark hE
  have hv : E''.vector c'' = E.vector c * E'.vector c' :=
    E.vector_eq_mul hγ hdim E' E'' W hplace hplace' e hl hr (fun _ => Path.Homotopic.refl _)
      (fun _ => Path.Homotopic.refl _) hweight c c' c'' fun χ s => by
        rw [E''.markIndicator_of_isEmpty hE, E.markIndicator_of_isEmpty hD,
          E'.markIndicator_of_isEmpty hD', one_mul]
  rw [← LinearEquiv.eq_symm_apply]
  refine (H.unitIso Q.surface hQ).injective ((unitIso_act_markProj L U _ hE hQ _ _ c'').trans ?_)
  rw [unitIso_tensorIso_symm H D₁ hP hP' hQ, hv]
  exact (congrArg₂ (· * ·) (unitIso_act_markProj L U _ hD hP _ _ c)
    (unitIso_act_markProj L U _ hD' hP' _ _ c')).symm

end FurtherProofs.HQFTComparison

end
