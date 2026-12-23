/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.Projection
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Union
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Glue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.RimSurjective
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.GluingOriented
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkTransfer
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.SeamSigns
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GluingBoundary

/-!
# The related vectors of a glued filling

A cobordism glued to a filling turns an exterior system of the filling, glued to the system of a
filling of the cobordism, into one of the glued filling.  Its vector is the value of the filling
of the cobordism applied to the vector, so related vectors follow gluings.

## Main results

* `FurtherProofs.HQFTComparison.ExteriorSystem.vector_glue`: the vector of a glued system.
* `FurtherProofs.HQFTComparison.RimRelated.glue`: related vectors follow gluings.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT
  FieldTheoryResults.HQFTUnique HQFTExterior
open scoped Manifold ContDiff Matrix Classical

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) {n : G → ℕ}
  {F₀ : ∀ a, Fin (n a) → C} (hF₀ : ∀ a, γ.IsRepresentativeSimples k a (F₀ a))
  [Nonempty (Reps.ofFamily hγ n F₀ hF₀).Label]
  {P Q : Filling S φ} {r : GraphRim P (Reps.ofFamily hγ n F₀ hF₀)}
  {r' : GraphRim Q (Reps.ofFamily hγ n F₀ hF₀)}

namespace ExteriorSystem

omit [Nonempty (Reps.ofFamily hγ n F₀ hF₀).Label] in
/-- The degrees of paths on the surface of a system are the holonomies of its mark. -/
theorem deg_map_mark (E : ExteriorSystem r) (a b : Fin E.mark.T.numVertices)
    (p : Path (E.mark.T.vertex a) (E.mark.T.vertex b)) :
    (holonomyDegree φ E.exterior.cob.charMap E.path).deg
        (p.map E.exterior.cob.isClosedEmbedding₁.continuous) =
      holonomy φ E.exterior.cob.xBase₁.charMap (E.mark.path a) (E.mark.path b) p :=
  holonomy_comp φ ⟨E.exterior.cob.incl₁, E.exterior.cob.isClosedEmbedding₁.continuous⟩
    E.exterior.cob.charMap rfl rfl (E.mark.path a) (E.mark.path b) _ _ ⟨rfl, E.path_mark a⟩
    ⟨rfl, E.path_mark b⟩ p _ fun _ => rfl

omit [Nonempty (Reps.ofFamily hγ n F₀ hF₀).Label] in
/-- The indicator of the mark of a system is that of the values at its middles. -/
theorem markIndicator_eq (E : ExteriorSystem r) (c : E.mark.Col φ (Reps.ofFamily hγ n F₀ hF₀))
    (χ : E.exterior.cob.W → (Reps.ofFamily hγ n F₀ hF₀).Label) (s : E.exterior.cob.W → ℕ) :
    E.markIndicator c χ s =
      if IsMarkValue φ (Reps.ofFamily hγ n F₀ hF₀) E.mark E.exterior.cob.incl₁ c χ s then 1
        else 0 := by
  by_cases h : IsMarkValue φ (Reps.ofFamily hγ n F₀ hF₀) E.mark E.exterior.cob.incl₁ c χ s
  · exact (if_pos h).trans (if_pos h).symm
  · exact (if_neg h).trans (if_neg h).symm

/-- **The vector of a glued system**: the value of the filling applied to the vector. -/
theorem vector_glue (hdim : PivotalCategoryB.categoryDim k (F₀ 1) ≠ 0) (E : ExteriorSystem r)
    (E' : ExteriorSystem r') {W : XCobordism.{0} X x 2}
    {f : E.exterior.cob.xBase₁.XHomeomorph W.xBase₀}
    (D : XCobordism.Gluing E.exterior.cob W E'.exterior.cob f) {b : Mark x W.xBase₁}
    (Z : HQFT.StateSum.Filling W (E.mark.push f) b) {i : P.bare.W → Q.bare.W}
    (hplace : ∀ w, E'.exterior.place (D.j₀ w) = i (E.exterior.place w))
    (e : Fin E.system.card ⊕ Fin (fillingSystem Z).card ≃ Fin E'.system.card)
    (h₀ : IsPart E.system E'.system ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩ (e ∘ Sum.inl))
    (h₁ : IsPart (fillingSystem Z) E'.system ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩
      (e ∘ Sum.inr))
    {η : ∀ q, Path (W.charMap q) x}
    (hη₀ : ∀ v, ∃ h : W.xBase₀.charMap ((E.mark.push f).T.vertex v) =
        W.charMap (W.incl₀ ((E.mark.push f).T.vertex v)),
      ((η (W.incl₀ ((E.mark.push f).T.vertex v))).cast h rfl).Homotopic ((E.mark.push f).path v))
    (hη₁ : ∀ v, ∃ h : W.xBase₁.charMap (b.T.vertex v) = W.charMap (W.incl₁ (b.T.vertex v)),
      ((η (W.incl₁ (b.T.vertex v))).cast h rfl).Homotopic (b.path v))
    (hpath : ∀ w, ((E'.path (D.j₀ w)).cast (D.charMap₀ w).symm rfl).Homotopic (E.path w))
    (hpath' : ∀ q, ((E'.path (D.j₁ q)).cast (D.charMap₁ q).symm rfl).Homotopic (η q))
    (hweight : ∀ χ s, r'.weight χ s = r.weight (χ ∘ i) (s ∘ i))
    (c₁ : b.Col φ (Reps.ofFamily hγ n F₀ hF₀))
    (c' : E'.mark.Col φ (Reps.ofFamily hγ n F₀ hF₀))
    (hmark : ∀ χ s, E'.markIndicator c' χ s =
      if IsMarkValue φ (Reps.ofFamily hγ n F₀ hF₀) b W.incl₁ c₁ (χ ∘ D.j₁) (s ∘ D.j₁)
        then 1 else 0) :
    E'.vector c' = ∑ c, Z.value φ (Reps.ofFamily hγ n F₀ hF₀) c₁
      ((Mark.pushIso f E.mark).colEquiv φ _ c) * E.vector c := by
  let J := (Reps.ofFamily hγ n F₀ hF₀).Label
  -- the weight of the rim read at the middles of the first part
  let Φ : (E.exterior.cob.W → J) → (E.exterior.cob.W → ℕ) → k := fun χ s =>
    r.weight (extend E.exterior.place
        (E.system.edgeCentres.piecewise χ fun _ => Classical.arbitrary J)
        fun _ => Classical.arbitrary J)
      (extend E.exterior.place
        (E.system.faceCentres.piecewise s fun _ => Classical.arbitrary ℕ) fun _ => 0)
  have hΦ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑E.system.edgeCentres → EqOn s s' ↑E.system.faceCentres →
      Φ χ s = Φ χ' s' := fun χ χ' s s' he hf => by
    simp only [Φ]
    rw [Finset.piecewise_congr _ (fun x hx => he hx) fun _ _ => rfl,
      Finset.piecewise_congr _ (fun x hx => hf hx) fun _ _ => rfl]
  have hmeet : ∀ q z, D.j₀ q = D.j₁ z → ∃ p, E.exterior.cob.incl₁ p = q := fun q z h =>
    let ⟨p, hp⟩ := D.range_inter.subset ⟨⟨q, rfl⟩, ⟨z, h.symm⟩⟩
    ⟨p, D.isClosedEmbedding₀.injective hp⟩
  have hone : ∀ c, E.vector c = systemSumWith (holonomyDegree φ E.exterior.cob.charMap E.path)
      E.system (Reps.ofFamily hγ n F₀ hF₀).gp (Reps.ofFamily hγ n F₀ hF₀).gn
      (Reps.ofFamily hγ n F₀ hF₀).labelsOfDegree
      (fun p q s => Finset.range ((Reps.ofFamily hγ n F₀ hF₀).rank p q s))
      (Reps.ofFamily hγ n F₀ hF₀).weight (PivotalCategoryB.categoryDim k (F₀ 1)) fun χ s => Φ χ s *
        if IsMarkValue φ (Reps.ofFamily hγ n F₀ hF₀) E.mark E.exterior.cob.incl₁ c χ s
          then 1 else 0 := fun c => by
    refine systemSumWith_congr_default _ _ _ _ _ _ _ _ fun χ s hχ hs => ?_
    simp only [Φ, piecewise_eq_left hχ, piecewise_eq_left hs]
    exact congrArg _ (E.markIndicator_eq hγ hF₀ c χ s)
  simp only [hone]
  refine Eq.trans ?_ (systemSumWith_glue_mark φ hγ hF₀
    (i₀ := ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩) (i₁ := ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩)
    D.isClosedEmbedding₁.injective D.glue hmeet D.isClosedEmbedding₀.injective
    (fun t => ?_) hdim Z hη₀ hη₁
    (ρ := holonomyDegree φ E'.exterior.cob.charMap E'.path) E.isGlued (E.deg_map_mark hγ hF₀) e h₀
    h₁ E'.isGlued
    (fun p => deg_holonomyDegree_map ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩ _ _ D.charMap₀ E'.path
      E.path hpath p)
    (fun p => deg_holonomyDegree_map ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩ _ _ D.charMap₁ E'.path
      η hpath' p) Φ hΦ c₁)
  swap
  · obtain ⟨a, -, ha⟩ := E.freeFaces_eq.ge (Or.inr ⟨t, rfl⟩)
    exact ⟨a, ha⟩
  obtain ⟨hE, hF, -⟩ := image_union_eq e (fun _ => rfl) (fun _ => rfl) h₀ h₁
  refine systemSumWith_congr_default _ _ _ _ _ _ _ _ fun χ s hχ hs => ?_
  rw [hmark, hweight]
  refine congrArg (· * _) ?_
  have hoff : ∀ (m : E.exterior.cob.base₀.M) (A : Finset E.exterior.cob.W) (A' : Finset W.W),
      E.exterior.cob.incl₀ m ∉ A →
        D.j₀ (E.exterior.cob.incl₀ m) ∉ A.image D.j₀ ∪ A'.image D.j₁ := fun m A A' hm h => by
    rcases Finset.mem_union.1 h with h | h <;> obtain ⟨y, hy, e'⟩ := Finset.mem_image.1 h
    · exact hm (D.isClosedEmbedding₀.injective e' ▸ hy)
    · obtain ⟨p, hp⟩ := hmeet _ y e'.symm
      exact disjoint_left.1 E.exterior.cob.disjoint_range ⟨m, rfl⟩ ⟨p, hp⟩
  refine r.isRimFunctional_weight ?_ ?_ <;> intro q hq <;>
    obtain ⟨_, ⟨m, rfl⟩, rfl⟩ := E.exterior.image_incl₀.ge hq <;>
    rw [Function.comp_apply, ← hplace, E'.exterior.isClosedEmbedding.injective.extend_apply,
      E.exterior.isClosedEmbedding.injective.extend_apply]
  · by_cases hm : E.exterior.cob.incl₀ m ∈ E.system.edgeCentres
    · exact (if_pos hm).symm
    · exact (hχ _ fun h => hoff m _ _ hm (hE.le h)).trans
        (if_neg hm).symm
  · by_cases hm : E.exterior.cob.incl₀ m ∈ E.system.faceCentres
    · exact (if_pos hm).symm
    · exact (hs _ fun h => hoff m _ _ hm (hF.le h)).trans
        (if_neg hm).symm

end ExteriorSystem

namespace ExteriorData

variable (D : ExteriorData P) {W : XCobordism.{0} X x 2} {f : P.surface.XHomeomorph W.xBase₀}
  (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
    (P.attachIso W f))
  {f' : D.cob.xBase₁.XHomeomorph W.xBase₀}
  (hf' : ∀ m, f'.toDiffeomorph m = f.toDiffeomorph (D.toSurface.toDiffeomorph m))
  {V : XCobordism.{0} X x 2} (G : XCobordism.Gluing D.cob W V f')

omit [Nonempty (Reps.ofFamily hγ n F₀ hF₀).Label] in
/-- The points of an exterior on the thickened graph are off the glued cobordism. -/
theorem j₀_ne_j₁_of_mem_frontier {w : D.cob.W} (hw : D.place w ∈ frontier (graphBody P.graph))
    (z : W.W) : G.j₀ w ≠ G.j₁ z := fun h => by
  obtain ⟨p, hp⟩ := G.range_inter.subset ⟨⟨w, rfl⟩, ⟨z, h.symm⟩⟩
  obtain rfl := G.isClosedEmbedding₀.injective hp
  exact disjoint_left.1 (disjoint_graphBody_incl₁ P)
    ((isCompact_graphBody P.graph).isClosed.frontier_subset hw) ⟨_, (D.apply_incl₁ p).symm⟩

omit [Nonempty (Reps.ofFamily hγ n F₀ hF₀).Label] in
/-- A point of a glued exterior over the thickened graph is a point of the exterior. -/
theorem exists_of_gluePlace_eq {v : V.W} {y : P.bare.W} (hy : y ∈ frontier (graphBody P.graph))
    (hv : D.gluePlace g hf' G v = g.j₀ y) : ∃ w, G.j₀ w = v ∧ D.place w = y := by
  obtain ⟨w, rfl⟩ | ⟨z, rfl⟩ := (G.range_union.ge (mem_univ v) : v ∈ range _ ∪ range _)
  · rw [gluePlace_left] at hv
    exact ⟨w, rfl, g.isClosedEmbedding₀.injective hv⟩
  · rw [gluePlace_right] at hv
    obtain ⟨m, hm⟩ := g.range_inter.subset ⟨⟨_, rfl⟩, ⟨z, hv⟩⟩
    exact (disjoint_left.1 (disjoint_graphBody_incl₁ P)
      ((isCompact_graphBody P.graph).isClosed.frontier_subset hy)
      ⟨m, g.isClosedEmbedding₀.injective hm⟩).elim

end ExteriorData

namespace ExteriorSystem

variable (E : ExteriorSystem r) {W : XCobordism.{0} X x 2} {f : P.surface.XHomeomorph W.xBase₀}
  (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
    (P.attachIso W f))
  {f' : E.exterior.cob.xBase₁.XHomeomorph W.xBase₀}
  (hf' : ∀ m, f'.toDiffeomorph m = f.toDiffeomorph (E.exterior.toSurface.toDiffeomorph m))
  {V : XCobordism.{0} X x 2} (D : XCobordism.Gluing E.exterior.cob W V f') {b : Mark x W.xBase₁}
  (Z : HQFT.StateSum.Filling W (E.mark.push f') b)

omit [Nonempty (Reps.ofFamily hγ n F₀ hF₀).Label] in
/-- **The glued system**: the system and that of the filling joined along the triangles of the
mark, with the rim and the triangles of the other mark left free. -/
theorem exists_glued_system (him : RimImage r r' g.j₀)
    (hback : ∀ l', ∃ l, ∀ q, r'.face l' q = g.j₀ (r.face l q)) :
    ∃ (T : TetraSystem V.W ((𝓡∂ (2 + 1)).boundary V.W))
      (ε : Fin E.system.card ⊕ Fin (fillingSystem Z).card ≃ Fin T.card),
      IsPart E.system T ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩ (ε ∘ Sum.inl) ∧
      IsPart (fillingSystem Z) T ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩ (ε ∘ Sum.inr) ∧
      T.IsGlued ∧ T.IsOriented V.orientation.toOrientation ∧
      FieldTheoryResults.Orbifold.freeFaces T =
        {v | ∃ a, ∀ q, E.exterior.gluePlace g hf' D (v q) = r'.face a q} ∪
          range fun t : (b.push D.base₁).T.Simplex 2 => V.incl₁ ∘ t.toSingular := by
  have hj₀ := D.isClosedEmbedding₀.injective
  have hj₁ := D.isClosedEmbedding₁.injective
  let i₀ : C(E.exterior.cob.W, V.W) := ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩
  let i₁ : C(W.W, V.W) := ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩
  have hshare : ∀ w z, D.j₀ w = D.j₁ z →
      ∃ p, E.exterior.cob.incl₁ p = w ∧ W.incl₀ (f'.toDiffeomorph p) = z := fun w z h => by
    obtain ⟨p, hp⟩ := D.range_inter.subset ⟨⟨w, rfl⟩, ⟨z, h.symm⟩⟩
    obtain rfl := hj₀ hp
    exact ⟨p, rfl, hj₁ ((D.glue p).symm.trans h)⟩
  have hside : ∀ w q, D.j₀ w ≠ D.j₁ (W.incl₁ q) := fun w q h =>
    let ⟨p, _, hp⟩ := hshare w _ h
    disjoint_left.1 W.disjoint_range ⟨_, hp⟩ ⟨q, rfl⟩
  -- the free faces of the two parts
  have hfree₀ : ∀ t : E.mark.T.Simplex 2, ∃ a, E.system.mate a = none ∧
      FieldTheoryResults.Orbifold.faceMapping E.system a = (⟨E.exterior.cob.incl₁,
        E.exterior.cob.isClosedEmbedding₁.continuous⟩ : C(E.exterior.cob.xBase₁.M, _)) ∘
          t.toSingular :=
    fun t => E.freeFaces_eq.ge (Or.inr ⟨t, rfl⟩)
  have hcases₀ : ∀ a, E.system.mate a = none →
      (∃ c, ∀ q, E.exterior.place (FieldTheoryResults.Orbifold.faceMapping E.system a q) = r.face c q) ∨
        ∃ t : E.mark.T.Simplex 2,
          FieldTheoryResults.Orbifold.faceMapping E.system a = E.exterior.cob.incl₁ ∘ t.toSingular :=
    fun a ha => by
    rcases E.freeFaces_eq.le ⟨a, ha, rfl⟩ with h | ⟨t, ht⟩
    exacts [Or.inl h, Or.inr ⟨t, ht.symm⟩]
  have hcases₁ : ∀ a, (fillingSystem Z).mate a = none →
      (∃ t : E.mark.T.Simplex 2, FieldTheoryResults.Orbifold.faceMapping (fillingSystem Z) a =
          W.incl₀ ∘ f'.toDiffeomorph ∘ t.toSingular) ∨
        ∃ t : b.T.Simplex 2,
          FieldTheoryResults.Orbifold.faceMapping (fillingSystem Z) a = W.incl₁ ∘ t.toSingular :=
    fun a ha => by
    rcases (freeFaces_fillingSystem Z).le ⟨a, ha, rfl⟩ with ⟨t, ht⟩ | ⟨t, ht⟩
    exacts [Or.inl ⟨t, ht.symm⟩, Or.inr ⟨t, ht.symm⟩]
  have hmatch₀ : ∀ a (t : E.mark.T.Simplex 2), E.system.mate a = none →
      FieldTheoryResults.Orbifold.faceMapping E.system a = E.exterior.cob.incl₁ ∘ t.toSingular →
      ∃ c, IsMatched E.system (fillingSystem Z) i₀ i₁ a c := fun a t ha hat => by
    obtain ⟨c, hc, hct⟩ := (freeFaces_fillingSystem Z).ge (Or.inl ⟨t, rfl⟩)
    exact ⟨c, ha, hc, fun q => (congrArg D.j₀ (congrFun hat q)).trans
      ((D.glue _).trans (congrArg D.j₁ (congrFun hct q).symm))⟩
  have hmatch₁ : ∀ c (t : E.mark.T.Simplex 2), (fillingSystem Z).mate c = none →
      FieldTheoryResults.Orbifold.faceMapping (fillingSystem Z) c =
        W.incl₀ ∘ f'.toDiffeomorph ∘ t.toSingular →
      ∃ a, IsMatched E.system (fillingSystem Z) i₀ i₁ a c := fun c t hc hct => by
    obtain ⟨a, ha, hat⟩ := hfree₀ t
    exact ⟨a, ha, hc, fun q => (congrArg D.j₀ (congrFun hat q)).trans
      ((D.glue _).trans (congrArg D.j₁ (congrFun hct q).symm))⟩
  -- the system
  have hseam : IsSeam E.system (fillingSystem Z) i₀ i₁ := by
    refine isSeam_of_isGlued hj₀ hj₁ (fun v => D.range_union.ge (mem_univ v)) (fun a c h => ?_)
      (fun w z h => ?_) E.isGlued (isGlued_fillingSystem Z)
    · rcases hcases₀ a h.1 with ⟨l, hl⟩ | ⟨t, ht⟩
      · exact (E.exterior.j₀_ne_j₁_of_mem_frontier D
          ((hl stdSimplex.barycenter).symm ▸ r.face_mem l _) _ (h.2.2 _)).elim
      refine outgoing_eq_not_of_faceMapping f' E.isOriented (isOriented_fillingSystem Z) h.1 h.2.1
        t.toSingular ht (funext fun q => hj₁ ?_)
      exact (h.2.2 q).symm.trans ((congrArg D.j₀ (congrFun ht q)).trans (D.glue _))
    · obtain ⟨p, rfl, -⟩ := hshare w z h
      obtain ⟨-, t, q, -, rfl, -⟩ := exists_free_point hfree₀ p
      obtain ⟨a, ha, hat⟩ := hfree₀ t
      obtain ⟨c, hc⟩ := hmatch₀ a t ha hat
      exact ⟨a, c, q, hc, congrFun hat q⟩
  obtain ⟨T, ε, h₀, h₁, hT, -, -, -, hfree⟩ := hseam.exists_join ((𝓡∂ (2 + 1)).boundary V.W)
    (fun t y hy => by
      constructor
      · intro hb
        obtain ⟨j, hj, hn⟩ := (E.system.mem_boundary t y hy).1 (gluing_mem₀ D hb)
        refine ⟨j, hj, hn, fun c hc => ?_⟩
        obtain ⟨q, rfl⟩ := exists_eq_map_succAbove hj
        exact (gluing_meet D (hc.2.2 q)).2.2 hb
      · rintro ⟨j, hj, hn, hno⟩
        obtain ⟨q, rfl⟩ := exists_eq_map_succAbove hj
        rcases hcases₀ (t, j) hn with ⟨l, hl⟩ | ⟨s, hs⟩
        · obtain ⟨_, ⟨m, rfl⟩, hm⟩ :=
            E.exterior.image_incl₀.ge ((hl q).symm ▸ r.face_mem l q)
          exact V.range_union.subset (Or.inl ⟨_, ((congrArg D.j₀
            (E.exterior.isClosedEmbedding.injective hm).symm).trans (D.incl₀_comp m)).symm⟩)
        · exact absurd (hmatch₀ (t, j) s hn hs) (not_exists.2 hno))
    (fun t y hy => by
      constructor
      · intro hb
        obtain ⟨j, hj, hn⟩ := ((fillingSystem Z).mem_boundary t y hy).1 (gluing_mem₁ D hb)
        refine ⟨j, hj, hn, fun a ha => ?_⟩
        obtain ⟨q, rfl⟩ := exists_eq_map_succAbove hj
        exact (gluing_meet D (ha.2.2 q)).2.2 (mem_of_eq_of_mem (ha.2.2 q) hb)
      · rintro ⟨j, hj, hn, hno⟩
        obtain ⟨q, rfl⟩ := exists_eq_map_succAbove hj
        rcases hcases₁ (t, j) hn with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact absurd (hmatch₁ (t, j) s hn hs) (not_exists.2 hno)
        · exact V.range_union.subset (Or.inr ⟨_, ((congrArg D.j₁ (congrFun hs q)).trans
            (D.incl₁_comp _)).symm⟩))
  refine ⟨T, ε, h₀, h₁, hT,
    isOriented_of_gluing D ε h₀ h₁ E.isOriented (isOriented_fillingSystem Z), ?_⟩
  rw [hfree]
  refine Set.ext fun v => ⟨?_, ?_⟩
  · rintro (⟨a, ha, hno, rfl⟩ | ⟨c, hc, hno, rfl⟩)
    · rcases hcases₀ a ha with ⟨l, hl⟩ | ⟨t, ht⟩
      · obtain ⟨l', hl'⟩ := him.face_eq l
        exact Or.inl ⟨l', fun q => (E.exterior.gluePlace_left g hf' D _).trans
          ((congrArg g.j₀ (hl q)).trans (hl' q).symm)⟩
      · exact absurd (hmatch₀ a t ha ht) (not_exists.2 hno)
    · rcases hcases₁ c hc with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact absurd (hmatch₁ c t hc ht) (not_exists.2 hno)
      · exact Or.inr ⟨t, funext fun q =>
          ((congrArg D.j₁ (congrFun ht q)).trans (D.incl₁_comp _)).symm⟩
  · rintro (⟨a, ha⟩ | ⟨t, rfl⟩)
    · obtain ⟨l, hl⟩ := hback a
      choose u hu hu' using fun q => E.exterior.exists_of_gluePlace_eq g hf' D
        (r.face_mem l q) ((ha q).trans (hl q))
      obtain ⟨a', ha', hua⟩ : u ∈ FieldTheoryResults.Orbifold.freeFaces E.system :=
        E.freeFaces_eq.ge (Or.inl ⟨l, hu'⟩)
      refine Or.inl ⟨a', ha', fun c hc => ?_, funext fun q =>
        (hu q).symm.trans (congrArg D.j₀ (congrFun hua.symm q))⟩
      exact E.exterior.j₀_ne_j₁_of_mem_frontier D
        ((hu' stdSimplex.barycenter).symm ▸ r.face_mem l _) _
        ((congrArg D.j₀ (congrFun hua.symm _)).trans (hc.2.2 _))
    · obtain ⟨c, hc, hct⟩ := (freeFaces_fillingSystem Z).ge (Or.inr ⟨t, rfl⟩)
      refine Or.inr ⟨c, hc, fun a ha => ?_, funext fun q =>
        ((congrArg D.j₁ (congrFun hct q)).trans (D.incl₁_comp _)).symm⟩
      exact hside _ _ ((ha.2.2 stdSimplex.barycenter).trans (congrArg D.j₁ (congrFun hct _)))

omit [Nonempty (Reps.ofFamily hγ n F₀ hF₀).Label] in
/-- **The paths of the glued exterior**: those of the system, continued over the cobordism by
paths that end in those of the marks. -/
theorem exists_glued_paths [PathConnectedSpace X] (D : XCobordism.Gluing E.exterior.cob W V f')
    (b : Mark x W.xBase₁) :
    ∃ η : ∀ v, Path (V.charMap v) x,
      (∀ w, ((η (D.j₀ w)).cast (D.charMap₀ w).symm rfl).Homotopic (E.path w)) ∧
      (∀ v, ∃ h : W.xBase₀.charMap ((E.mark.push f').T.vertex v) =
        W.charMap (W.incl₀ ((E.mark.push f').T.vertex v)),
        (((η (D.j₁ (W.incl₀ ((E.mark.push f').T.vertex v)))).cast (D.charMap₁ _).symm rfl).cast h
          rfl).Homotopic ((E.mark.push f').path v)) ∧
      ∀ v, ∃ h : W.xBase₁.charMap (b.T.vertex v) = W.charMap (W.incl₁ (b.T.vertex v)),
        (((η (D.j₁ (W.incl₁ (b.T.vertex v)))).cast (D.charMap₁ _).symm rfl).cast h rfl).Homotopic
          (b.path v) := by
  have hj₀ := D.isClosedEmbedding₀.injective
  have hj₁ := D.isClosedEmbedding₁.injective
  have hside : ∀ w q, D.j₀ w ≠ D.j₁ (W.incl₁ q) := fun w q h => by
    obtain ⟨p, hp⟩ := D.range_inter.subset ⟨⟨w, rfl⟩, ⟨_, h.symm⟩⟩
    obtain rfl := hj₀ hp
    exact disjoint_left.1 W.disjoint_range ⟨_, hj₁ ((D.glue p).symm.trans h)⟩ ⟨q, rfl⟩
  obtain ⟨θ, -, hθ⟩ := FieldTheoryResults.RimSystem.exists_paths_extending (E.mark.push f') b
  have hex : ∀ v : V.W, ∃ η : Path (V.charMap v) x,
      (∀ w (h : D.j₀ w = v), η.Homotopic ((E.path w).cast
        ((congrArg V.charMap h).symm.trans (D.charMap₀ w)) rfl)) ∧
      ∀ q (h : D.j₁ q = v), v ∉ range D.j₀ → η.Homotopic ((θ q).cast
        ((congrArg V.charMap h).symm.trans (D.charMap₁ q)) rfl) := fun v => by
    by_cases hv : v ∈ range D.j₀
    · obtain ⟨w, rfl⟩ := hv
      refine ⟨(E.path w).cast (D.charMap₀ w) rfl, fun w' h => ?_,
        fun _ _ h => (h ⟨w, rfl⟩).elim⟩
      obtain rfl := hj₀ h
      exact Path.Homotopic.refl _
    · obtain ⟨q, rfl⟩ : v ∈ range D.j₁ :=
        (D.range_union.ge (mem_univ v) : v ∈ range _ ∪ range _).resolve_left hv
      refine ⟨(θ q).cast (D.charMap₁ q) rfl, fun w h => (hv ⟨w, h⟩).elim, fun q' h _ => ?_⟩
      obtain rfl := hj₁ h
      exact Path.Homotopic.refl _
  choose η hη hη' using hex
  have hηi : ∀ w, ((η (D.j₀ w)).cast (D.charMap₀ w).symm rfl).Homotopic (E.path w) := fun w =>
    homotopic_cast_symm (h := D.charMap₀ w) (hη _ w rfl).symm
  refine ⟨η, hηi, fun v => ?_, fun v => ?_⟩
  · have hp : D.j₁ (W.incl₀ ((E.mark.push f').T.vertex v)) =
        D.j₀ (E.exterior.cob.incl₁ (E.mark.T.vertex v)) := (D.glue _).symm
    have H : E.exterior.cob.xBase₁.charMap (E.mark.T.vertex v) =
        V.charMap (D.j₁ (W.incl₀ ((E.mark.push f').T.vertex v))) :=
      ((congrArg V.charMap hp).trans (D.charMap₀ _)).symm
    have h₃ : ((η (D.j₁ (W.incl₀ ((E.mark.push f').T.vertex v)))).cast H rfl).Homotopic
        (E.mark.path v) :=
      homotopic_cast_trans (h := rfl) (homotopic_cast_trans (path_cast_congr η hp.symm) (hηi _))
        (E.path_mark v)
    refine ⟨((f'.charMap_comp (E.mark.T.vertex v)).trans H).trans (D.charMap₁ _), ?_⟩
    exact homotopic_cast_trans (h := f'.charMap_comp (E.mark.T.vertex v)) (h' := H) h₃
      (Path.Homotopic.refl _)
  · obtain ⟨h, hh⟩ := hθ v
    refine ⟨h, homotopic_cast_trans (h' := (D.charMap₁ _).symm) ?_ hh⟩
    exact homotopic_cast_symm (h := D.charMap₁ _) (hη' _ _ rfl fun ⟨w, hw⟩ => hside w _ hw).symm

end ExteriorSystem

variable {rim : ∀ P : Filling S φ, GraphRim P (Reps.ofFamily hγ n F₀ hF₀)}

/-- **An exterior system glued to the system of a filling** is one of the glued filling, and its
vector is the value of the filling applied to the vector. -/
theorem exists_exteriorSystem_glue [PathConnectedSpace X] (hrim : IsNaturalRim rim)
    (hdim : PivotalCategoryB.categoryDim k (F₀ 1) ≠ 0) (E : ExteriorSystem (rim P))
    {W : XCobordism.{0} X x 2} {f : P.surface.XHomeomorph W.xBase₀}
    (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
      (P.attachIso W f))
    (e : W.xBase₁.XHomeomorph Q.surface) (F : P.GraphImage Q g.j₀)
    (he : ∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph m) (hF : Function.Bijective F.index)
    (hmap : ∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.charMap w) {b : Mark x W.xBase₁}
    (Z : HQFT.StateSum.Filling W (E.mark.push (E.exterior.toSurface.trans f)) b) :
    ∃ (E' : ExteriorSystem (rim Q)) (d : W.xBase₁.XHomeomorph E'.exterior.cob.xBase₁)
      (i : Mark.Iso d b E'.mark),
      (∀ m, e.toDiffeomorph m = E'.exterior.toSurface.toDiffeomorph (d.toDiffeomorph m)) ∧
      ∀ c₁, E'.vector (i.colEquiv φ _ c₁) = ∑ c, Z.value φ (Reps.ofFamily hγ n F₀ hF₀) c₁
        ((Mark.pushIso (E.exterior.toSurface.trans f) E.mark).colEquiv φ _ c) * E.vector c := by
  let f' := E.exterior.toSurface.trans f
  obtain ⟨V, ⟨D⟩⟩ := exists_gluing E.exterior.cob W f'
  have hf' : ∀ m, f'.toDiffeomorph m = f.toDiffeomorph (E.exterior.toSurface.toDiffeomorph m) :=
    fun m => rfl
  obtain ⟨him, hback, hweight⟩ := hrim.image P Q g.j₀ F g.isClosedEmbedding₀.continuous
    g.isClosedEmbedding₀.injective hF
  let X₀ := E.exterior.glue g hf' D F hF hmap e he
  obtain ⟨T, ε, h₀, h₁, hT, hor, hfree⟩ :=
    E.exists_glued_system hγ hF₀ g hf' D Z him hback
  obtain ⟨η, hηi, hη₀, hη₁⟩ := E.exists_glued_paths hγ hF₀ D b
  have hrimpath : ∀ (a : Fin (rim Q).card) (l : Fin 3) (v : ↥(supportFree Q X₀.place)),
      X₀.place v = (rim Q).face a (stdSimplex.vertex l) → (η v.1).Homotopic
        (((E.exterior.glueHomotopy g hf' D F hF hmap E.homotopy).toHomotopy.evalAt v).trans
          ((rim Q).path ⟨X₀.place v, v.2⟩)) := by
    rintro a l ⟨v, hv⟩ hva
    obtain ⟨c, hc⟩ := hback a
    obtain ⟨w, rfl, hw⟩ := E.exterior.exists_of_gluePlace_eq g hf' D
      ((rim P).face_mem c (stdSimplex.vertex l)) (hva.trans (hc _))
    have h' : g.j₀ ((rim P).face c (stdSimplex.vertex l)) ∈ Q.graph.supportᶜ :=
      hc (stdSimplex.vertex l) ▸ (rim Q).vertex_mem a l
    obtain ⟨e₁, he₁⟩ := him.path_eq c l h'
    have hq : (⟨X₀.place (D.j₀ w), hv⟩ : ↥Q.graph.supportᶜ) = ⟨_, h'⟩ :=
      Subtype.ext (hva.trans (hc _))
    have hwP : w ∈ supportFree P E.exterior.place :=
      (E.exterior.gluePlace_left_mem g hf' D F hF w).1 hv
    refine (homotopic_trans_cast_iff (D.charMap₀ w).symm
      ((congrArg P.map (Subtype.ext hw)).trans (e₁.trans (congrArg Q.map hq).symm))
      (hηi w) (fun t => E.exterior.glueHomotopy_left g hf' D F hF hmap E.homotopy t ⟨w, hwP⟩) ?_).2
      (E.path_rim c l ⟨w, hwP⟩ hw)
    exact homotopic_cast_trans (homotopic_cast_trans (path_cast_congr (rim Q).path hq.symm) he₁)
      (path_cast_congr (rim P).path (Subtype.ext hw))
  let E' : ExteriorSystem (rim Q) :=
    { exterior := X₀
      mark := b.push D.base₁
      system := T
      isGlued := hT
      isOriented := hor
      freeFaces_eq := hfree
      homotopy := E.exterior.glueHomotopy g hf' D F hF hmap E.homotopy
      path := η
      path_rim := hrimpath
      path_mark := fun v => by
        obtain ⟨h, hh⟩ := hη₁ v
        have H : W.xBase₁.charMap (b.T.vertex v) = V.charMap (D.j₁ (W.incl₁ (b.T.vertex v))) :=
          h.trans (D.charMap₁ _).symm
        have hh' : ((η (D.j₁ (W.incl₁ (b.T.vertex v)))).cast H rfl).Homotopic (b.path v) := hh
        exact homotopic_cast_trans (h := D.base₁.charMap_comp (b.T.vertex v))
          (homotopic_cast_trans (path_cast_congr η (D.incl₁_comp _)) hh')
          (Path.Homotopic.refl _) }
  refine ⟨E', D.base₁, Mark.pushIso D.base₁ b,
    fun m => (E.exterior.glue_toSurface_apply g hf' D F hF hmap e he m).symm, fun c₁ => ?_⟩
  exact E.vector_glue hγ hF₀ hdim E' D Z (E.exterior.gluePlace_left g hf' D) ε h₀ h₁ hη₀ hη₁ hηi
    (fun q => Path.Homotopic.refl _) hweight c₁ _ fun χ s =>
      (E'.markIndicator_eq hγ hF₀ _ χ s).trans
        (if_congr (isMarkValue_push φ _ D.base₁ b D.j₁ (fun p => (D.incl₁_comp p).symm) c₁ χ s)
          rfl rfl)

/-- **Related vectors follow gluings.** -/
theorem RimRelated.glue [PathConnectedSpace X] (hrim : IsNaturalRim rim)
    (hdim : PivotalCategoryB.categoryDim k (F₀ 1) ≠ 0)
    (L : TransportLaws.{0} φ (Reps.ofFamily hγ n F₀ hF₀))
    (U : UnionLaws.{0} φ (Reps.ofFamily hγ n F₀ hF₀)) (P : Filling S φ)
    (W : XCobordism.{0} X x 2) (Q : Filling S φ) (f : P.surface.XHomeomorph W.xBase₀)
    (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
      (P.attachIso W f))
    (e : W.xBase₁.XHomeomorph Q.surface) (F : P.GraphImage Q g.j₀)
    (he : ∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph m) (hF : Function.Bijective F.index)
    (hmap : ∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.charMap w)
    (y : (L.kernel U).theory.space P.surface) (hy : RimRelated rim L U P y) :
    RimRelated rim L U Q
      ((L.kernel U).theory.act e ((L.kernel U).theory.τ W ((L.kernel U).theory.act f y))) := by
  obtain ⟨E, rfl⟩ := hy
  let f' := E.exterior.toSurface.trans f
  let a := E.mark.push f'
  let b := (L.kernel U).mark W.xBase₁
  obtain ⟨Z₀⟩ := L.nonempty W a b
  obtain ⟨Z, hZ⟩ := L.exists_value_eq_mul_pow Z₀ 5
  obtain ⟨E', d, i, hd, hvec⟩ :=
    exists_exteriorSystem_glue hγ hF₀ hrim hdim E g e F he hF hmap Z
  refine ⟨E', ?_⟩
  set H := (L.kernel U).theory
  set j := (Mark.pushIso f' E.mark).colEquiv φ (Reps.ofFamily hγ n F₀ hF₀)
  have h₁ : H.act f (H.act E.exterior.toSurface ((L.kernel U).markProj E.mark E.vector)) =
      (L.kernel U).markProj a (E.vector ∘ j.symm) :=
    ((LinearEquiv.congr_fun (H.act_comp E.exterior.toSurface f f' fun _ => rfl) _).symm).trans
      (L.actEquiv_markProj_iso U (Mark.pushIso f' E.mark) E.vector)
  have h₂ : H.τ W ((L.kernel U).markProj a (E.vector ∘ j.symm)) =
      (L.kernel U).markProj b (Z.value φ _ *ᵥ (E.vector ∘ j.symm)) := by
    refine (congrArg (H.τ W) (L.markProj_idem_mulVec U a _).symm).trans
      ((L.cobMap_markProj_idem U Z₀ (E.vector ∘ j.symm)).trans (congrArg _ ?_))
    exact (Matrix.mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) hZ.symm)
  refine (congrArg (fun z => H.act e (H.τ W z)) h₁).trans ((congrArg (H.act e) h₂).trans ?_)
  refine (LinearEquiv.congr_fun (H.act_comp d E'.exterior.toSurface e hd) _).trans
    (congrArg (H.act E'.exterior.toSurface) ((L.actEquiv_markProj_iso U i _).trans
      (congrArg _ (funext fun c' => ?_))))
  obtain ⟨c₁, rfl⟩ := (i.colEquiv φ (Reps.ofFamily hγ n F₀ hF₀)).surjective c'
  refine (congrArg (Z.value φ (Reps.ofFamily hγ n F₀ hF₀) *ᵥ (E.vector ∘ j.symm))
    (Equiv.symm_apply_apply _ c₁)).trans ?_
  refine ((j.sum_comp _).symm.trans (Finset.sum_congr rfl fun c _ => ?_)).trans (hvec c₁).symm
  exact congrArg (fun z => Z.value φ (Reps.ofFamily hγ n F₀ hF₀) c₁ (j c) * E.vector z)
    (j.symm_apply_apply c)

end FurtherProofs.HQFTComparison

end
