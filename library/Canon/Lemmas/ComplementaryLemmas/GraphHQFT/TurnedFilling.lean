/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CobordismFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingComp
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Elbows

/-!
# Coloured cobordisms into an empty surface, read backwards

An upright coloured `G`-cobordism from a surface to an empty surface fills the surface with the
opposite orientation, and every graph that fills this surface is given in this way.

## Main definitions

* `ComplementaryLemmas.SurgeryQuotient.Turned`: a graph is a coloured cobordism read backwards.

## Main results

* `ComplementaryLemmas.SurgeryQuotient.exists_turned`, `ComplementaryLemmas.SurgeryQuotient.exists_turned_left`:
  every cobordism can be read backwards, and every filling is given in this way.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT FieldTheoryResults.HQFTUnique
open FurtherTheory FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ComplementaryLemmas.SurgeryQuotient

/-- A cobordism read backwards: the ends are exchanged and get the opposite orientations. -/
def turnedSpace (W : HQFT.Cobordism.{0} 2) : HQFT.Cobordism.{0} 2 where
  W := W.W
  orientation := W.orientation
  base₀ := reversePointed W.base₁
  base₁ := reversePointed W.base₀
  incl₀ := W.incl₁
  incl₁ := W.incl₀
  isClosedEmbedding₀ := W.isClosedEmbedding₁
  isClosedEmbedding₁ := W.isClosedEmbedding₀
  contMDiff₀ := W.contMDiff₁
  contMDiff₁ := W.contMDiff₀
  disjoint_range := W.disjoint_range.symm
  range_union := (union_comm _ _).trans W.range_union
  orientation₀ m := by
    change (((W.orientation.sign (W.incl₁ m) * -W.base₁.orientation.sign m : ℤˣ) : ℤ) : ℝ) * _ < 0
    rw [mul_neg, Units.val_neg, Int.cast_neg, neg_mul]
    exact neg_neg_of_pos (W.orientation₁ m)
  orientation₁ m := by
    change 0 < (((W.orientation.sign (W.incl₀ m) * -W.base₀.orientation.sign m : ℤˣ) : ℤ) : ℝ) * _
    rw [mul_neg, Units.val_neg, Int.cast_neg, neg_mul]
    exact neg_pos.2 (W.orientation₀ m)

theorem boundaryPoints_turnedSpace (W : HQFT.Cobordism.{0} 2) :
    boundaryPoints (turnedSpace W) = boundaryPoints W :=
  (union_comm (W.incl₁ '' W.base₁.basepoints) (W.incl₀ '' W.base₀.basepoints) : _)

/-- The same ribbon graph in the cobordism read backwards. -/
def turnedGraph {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) : RibbonGraph (turnedSpace W) where
  arcs := Γ.arcs
  coupons := Γ.coupons
  legs := Γ.legs
  arc := Γ.arc
  coupon := Γ.coupon
  isThick_arc := Γ.isThick_arc
  isThick_coupon := Γ.isThick_coupon
  arc_eq_coupon := Γ.arc_eq_coupon
  coupon_disjoint := Γ.coupon_disjoint
  arc_disjoint := Γ.arc_disjoint
  arc_coupon := Γ.arc_coupon
  end_notMem r e h := by
    rw [boundaryPoints_turnedSpace]
    exact Γ.end_notMem r e h

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The same `G`-graph in the cobordism read backwards. -/
def turnedMapped (P : MappedGraph X x) : MappedGraph X x :=
  .ofMap (turnedGraph P.graph) P.points P.point_mem P.existsUnique_point P.map fun p hp =>
    P.map_basepoint p (hp.imp (fun h => (boundaryPoints_turnedSpace P.space).subset h) id)

/-- The identity carries the one into the other. -/
def turnedEmbedding (P : MappedGraph X x) : (turnedMapped P).Embedding P
    (Diffeomorph.refl (𝓡∂ (2 + 1)) P.space.W ∞) where
  isClosedEmbedding := .id
  contMDiff := contMDiff_id
  isPreserving := P.space.orientation.isPreserving_id
  arc := id
  coupon := id
  legs_eq := (MappedGraph.Embedding.refl P).legs_eq
  arc_eq _ _ _ := rfl
  coupon_eq _ _ _ := rfl
  map_eq _ _ h := congrArg P.map (Subtype.ext h)

/-- A map preserves orientations if it does so for others with the same relative signs. -/
theorem _root_.HQFT.ManifoldOrientation.IsPreserving.congr {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I 1 N] {o p : ManifoldOrientation I M}
    {o' p' : ManifoldOrientation I N} {f : M → N} (h : o.IsPreserving o' f)
    (hs : ∀ m, p.sign m * p'.sign (f m) = o.sign m * o'.sign (f m)) : p.IsPreserving p' f :=
  fun m => by
    rw [hs]
    exact h m

variable {G : Type w'} [Group G] {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {M N : XManifold.{0} X x 2}

/-- The graph `P'`, which fills the surface `M` with the opposite orientation, is the coloured
cobordism `R` from `M` to an empty surface, read backwards. -/
structure Turned (R : ColouredCobordism (.ofXManifold S φ M) (.ofXManifold S φ N))
    (P' : ColouredFilling S φ (reverseManifold M)) where
  /-- The identification of the manifolds. -/
  toDiffeomorph : P'.space.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ R.space.W
  apply_target : ∀ m : M.M,
    toDiffeomorph (P'.space.incl₁ (P'.target.toDiffeomorph m)) = R.source.toFun m
  points_eq : R.points = toDiffeomorph '' P'.points
  /-- The map off `P'`. -/
  map : P'.mapClass.Rep
  /-- The map off `R`. -/
  map' : R.mapClass.Rep
  /-- The coloured graph `P'` is carried to `R`. -/
  embedding : (P'.withMap map).Embedding (R.withMap map') toDiffeomorph
  bijective_arc : Function.Bijective embedding.arc
  bijective_coupon : Function.Bijective embedding.coupon

/-- The graph read backwards is carried to the cobordism for every map off that. -/
theorem Turned.exists_embedding {R : ColouredCobordism (.ofXManifold S φ M) (.ofXManifold S φ N)}
    {P' : ColouredFilling S φ (reverseManifold M)} (T : Turned R P') (g : R.mapClass.Rep) :
    ∃ (g' : P'.mapClass.Rep) (E : (P'.withMap g').Embedding (R.withMap g) T.toDiffeomorph),
      E.arc = T.embedding.arc ∧ E.coupon = T.embedding.coupon := by
  have h₀ := P'.isFilling.1
  obtain ⟨H⟩ : T.map'.1.1.HomotopicRel g.1.1
    (Subtype.val ⁻¹' (boundaryPoints R.space ∪ R.points)) := Quotient.exact (T.map'.2.trans g.2.symm)
  let i : C(↥P'.graph.supportᶜ, ↥R.graph.supportᶜ) :=
    ⟨fun w => ⟨T.toDiffeomorph w, fun hw => w.2 ((T.toDiffeomorph.symm_apply_apply w.1).symm ▸
      (T.embedding.toGraphEmbedding.symm T.bijective_arc T.bijective_coupon).mem_support hw)⟩,
      (T.toDiffeomorph.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hi : ∀ w : P'.space.W, w ∈ boundaryPoints P'.space ∪ P'.points →
      T.toDiffeomorph w ∈ boundaryPoints R.space ∪ R.points := by
    rintro _ ((⟨m, -, -⟩ | ⟨m, hm, rfl⟩) | hw)
    · exact h₀.elim m
    · obtain ⟨m, hm', rfl⟩ := P'.target.image_basepoints.symm.subset hm
      exact .inl (.inl ⟨_, R.source.image_basepoints.subset ⟨m, hm', rfl⟩, (T.apply_target m).symm⟩)
    · exact .inr (T.points_eq.symm.subset ⟨_, hw, rfl⟩)
  let K : T.map.1.1.HomotopyRel (g.1.1.comp i)
      (Subtype.val ⁻¹' (boundaryPoints P'.space ∪ P'.points)) :=
    { toHomotopy := (H.toHomotopy.compContinuousMap i).cast
        (ContinuousMap.ext fun w => T.embedding.map_eq w (i w) rfl) rfl
      prop' := fun t w hw => (H.eq_fst t (x := i w) (hi w hw)).trans
        (T.embedding.map_eq w (i w) rfl) }
  exact ⟨GGraph.movedRep T.map K subset_rfl, T.embedding.moved K H
    fun t w w' h => congrArg (fun w => H (t, w)) (Subtype.ext h), rfl, rfl⟩

/-- **Every coloured cobordism to an empty surface** can be read backwards. -/
theorem exists_turned (R : ColouredCobordism (.ofXManifold S φ M) (.ofXManifold S φ N))
    (hN : IsEmpty N.M) (hR : R.graph.IsUpright) : ∃ P', Nonempty (Turned R P') := by
  obtain ⟨g, h, e⟩ := R.source.mapClass_eq
  obtain ⟨u, E, hE⟩ := MappedGraph.exists_colouring_of_embedding
    (turnedMapped (R.withMap h).toMappedGraph) (R.withMap h) _ (turnedEmbedding _)
  let Q : ColouredMappedGraph S φ :=
    { turnedMapped (R.withMap h).toMappedGraph with colouring := u }
  have hQ : Q.toGGraph.IsFilling := ⟨R.target.toDiffeomorph.symm.toEquiv.isEmpty (β := N.M), hR⟩
  let P' : ColouredFilling S φ (reverseManifold M) :=
    { toColouredXGraph := Q.toColouredXGraph
      isFilling := hQ
      target :=
        { toDiffeomorph := R.source.toDiffeomorph
          isPreserving := R.source.isPreserving.congr fun _ => neg_mul_neg _ _
          image_basepoints := R.source.image_basepoints
          charClass_comp := by
            let i : C(M.M, ↥(∅ : Set M.M)ᶜ) := ⟨fun m => ⟨m, notMem_empty m⟩, by fun_prop⟩
            refine Eq.trans ?_ (congrArg
              (BasedMap.HomotopyClass.comap (S := M.basepoints) i fun _ hp => hp) g.2)
            exact congrArg BasedMap.HomotopyClass.mk
              (Subtype.ext (ContinuousMap.ext fun m => (e (i m) _ rfl).symm)) } }
  exact ⟨P', ⟨{
    toDiffeomorph := Diffeomorph.refl _ _ _
    apply_target := fun _ => rfl
    points_eq := (image_id _).symm
    map := Q.rep
    map' := h
    embedding := E
    bijective_arc := hE ▸ Function.bijective_id
    bijective_coupon := hE ▸ Function.bijective_id }⟩⟩

/-- **Every graph that fills the surface with the opposite orientation** is a coloured cobordism,
read backwards. -/
theorem exists_turned_left (P' : ColouredFilling S φ (reverseManifold M)) (hN : IsEmpty N.M) :
    ∃ R : ColouredCobordism (.ofXManifold S φ M) (.ofXManifold S φ N), R.graph.IsUpright ∧
      Nonempty (Turned R P') := by
  have h₀ := P'.isFilling.1
  obtain ⟨h, hh⟩ := P'.exists_extends
  obtain ⟨u, E, hE⟩ := MappedGraph.exists_colouring_of_embedding
    (turnedMapped (P'.withMap h).toMappedGraph) (P'.withMap h) _ (turnedEmbedding _)
  let Q : ColouredMappedGraph S φ :=
    { turnedMapped (P'.withMap h).toMappedGraph with colouring := u }
  let R : ColouredCobordism (.ofXManifold S φ M) (.ofXManifold S φ N) :=
    { toColouredXGraph := Q.toColouredXGraph
      source :=
        { toDiffeomorph := P'.target.toDiffeomorph
          isPreserving := P'.target.isPreserving.congr fun _ =>
            (mul_neg _ _).trans (neg_mul _ _).symm
          image_basepoints := P'.target.image_basepoints
          mem_marks := fun m => iff_of_false (GGraph.incl₁_mem P'.isFilling.2.support_subset _)
            (notMem_empty m)
          tip := fun a => a.2.elim
          apply_mark := fun a => a.2.elim
          direction_eq := fun a => a.2.elim
          sign_eq := fun a => a.2.elim
          mapClass_eq := ⟨⟨_, rfl⟩, Q.rep, fun m _ hw => (hh m.1).symm.trans
            (congrArg h.1.1 (Subtype.ext hw.symm))⟩
          colourIso := fun {_ _ a} => a.2.elim
          colourIso_comp := fun {_ _ a} => a.2.elim }
      target :=
        { toDiffeomorph :=
            { toEquiv := @Equiv.equivOfIsEmpty N.M P'.space.base₀.M hN h₀
              contMDiff_toFun := fun m => hN.elim m
              contMDiff_invFun := fun m => h₀.elim m }
          isPreserving := fun m => hN.elim m
          image_basepoints := Set.ext fun m => h₀.elim m
          mem_marks := fun m => hN.elim m
          tip := fun a => a.2.elim
          apply_mark := fun a => a.2.elim
          direction_eq := fun a => a.2.elim
          sign_eq := fun a => a.2.elim
          mapClass_eq := ⟨⟨_, rfl⟩, Q.rep, fun m => hN.elim m.1⟩
          colourIso := fun {_ _ a} => a.2.elim
          colourIso_comp := fun {_ _ a} => a.2.elim } }
  have ha : Function.Bijective E.arc := hE ▸ Function.bijective_id
  have hc : Function.Bijective E.coupon := hE ▸ Function.bijective_id
  exact ⟨R, P'.isFilling.2, ⟨{
    toDiffeomorph := Diffeomorph.refl _ _ _
    apply_target := fun _ => rfl
    points_eq := (image_id _).symm
    map := h
    map' := Q.rep
    embedding := E.symm ha hc
    bijective_arc := (Equiv.ofBijective _ ha).symm.bijective
    bijective_coupon := (Equiv.ofBijective _ hc).symm.bijective }⟩⟩

end ComplementaryLemmas.SurgeryQuotient

end
