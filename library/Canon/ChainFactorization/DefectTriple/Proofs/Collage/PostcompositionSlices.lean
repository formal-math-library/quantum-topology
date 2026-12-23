/-
A morphism that is an equivalence on maps out of some objects is cofinal on their slices.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Monoidal
import Canon.ChainFactorization.DefectTriple.Proofs.PairNerve
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedSlices
import Canon.ChainFactorization.DefectTriple.Proofs.SliceCofinal
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.CoherentTransformation

/-!
# Composition with a morphism on slices

Let `u : x₀ ⟶ x₁` be a morphism of a topological category such that composition with it is a weak
equivalence on the spaces of maps out of the objects with a property.  In the coherent nerve the
slice over `x₀` on these objects then maps into the slice over the edge of `u`, cofinally to the
slices at both ends.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.8.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.Below P x₀`: the objects with the property and one over them.
* `FieldTheoryResults.DefectTriple.exists_isCofinal_toSlice_postcomp`: the cofinal maps.
-/

open CategoryTheory Simplicial SimplicialCategory Opposite MonoidalCategory SSet InfinityCat
open InfinityCat.OperadicNerve (Objects)
open Canon.RelativeExtension (overSimplex toSlice rightMap rightFun rightFun_left
  rightFun_right map_op_map_op vertexMap)
open Canon.RelativeJoin
open SSet.overVertex (fullSlice)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {D : Type 1} [Category.{0} D]

/-- The objects with the property and one more object, whose maps from the others are those to
`x₀` and whose only map is its identity. -/
inductive Below (P : D → Prop) (x₀ : D) : Type 1
  /-- An object with the property. -/
  | part (a : D) (h : P a)
  /-- The object over the others. -/
  | top

namespace Below

variable {P : D → Prop} {x₀ : D}

/-- The morphisms. -/
def Hom (X Y : Below P x₀) : Type :=
  match X, Y with
  | part a _, part b _ => a ⟶ b
  | part a _, top => a ⟶ x₀
  | top, part _ _ => PEmpty
  | top, top => PUnit

/-- The identities. -/
def id (X : Below P x₀) : Hom X X :=
  match X with
  | part a _ => 𝟙 a
  | top => PUnit.unit

/-- Composition. -/
def comp {X Y Z : Below P x₀} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  match X, Y, Z, f, g with
  | part _ _, part _ _, part _ _, f, g => f ≫ g
  | part _ _, part _ _, top, f, g => f ≫ g
  | part _ _, top, top, f, _ => f
  | top, top, top, _, _ => PUnit.unit
  | top, part _ _, _, f, _ => f.elim
  | _, top, part _ _, _, g => g.elim

instance instCategory : Category.{0} (Below P x₀) where
  Hom := Hom
  id := id
  comp := comp
  id_comp {X Y} f := by
    rcases X with ⟨a, ha⟩ | _ <;> rcases Y with ⟨b, hb⟩ | _
    exacts [Category.id_comp (f : a ⟶ b), Category.id_comp (f : a ⟶ x₀), f.elim, rfl]
  comp_id {X Y} f := by
    rcases X with ⟨a, ha⟩ | _ <;> rcases Y with ⟨b, hb⟩ | _
    exacts [Category.comp_id (f : a ⟶ b), rfl, f.elim, rfl]
  assoc {W X Y Z} f g h := by
    rcases W with ⟨a, ha⟩ | _ <;> rcases X with ⟨b, hb⟩ | _ <;> rcases Y with ⟨c, hc⟩ | _ <;>
      rcases Z with ⟨e, he⟩ | _
    all_goals first
      | exact (f : PEmpty).elim
      | exact (g : PEmpty).elim
      | exact (h : PEmpty).elim
      | rfl
      | exact Category.assoc _ _ _

variable [∀ X Y : D, TopologicalSpace (X ⟶ Y)]

instance instTopologicalSpaceHom (X Y : Below P x₀) : TopologicalSpace (X ⟶ Y) :=
  match X, Y with
  | part a _, part b _ => inferInstanceAs (TopologicalSpace (a ⟶ b))
  | part a _, top => inferInstanceAs (TopologicalSpace (a ⟶ x₀))
  | top, part _ _ => ⊥
  | top, top => ⊥

/-- Composition is continuous. -/
theorem continuous_comp (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    (X Y Z : Below P x₀) : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  rcases X with ⟨a, ha⟩ | _ <;> rcases Y with ⟨b, hb⟩ | _ <;> rcases Z with ⟨c, hc⟩ | _
  · exact hD a b c
  · exact hD a b x₀
  · exact continuous_of_const fun p _ => p.2.elim
  · exact continuous_fst
  · exact continuous_of_const fun p _ => p.1.elim
  · exact continuous_of_const fun p _ => p.1.elim
  · exact continuous_of_const fun p _ => p.2.elim
  · exact continuous_const

variable (x₁ : D) (u : x₀ ⟶ x₁)

/-- The functor that takes the object over the others to the target of `u`. -/
def toTarget : Below P x₀ ⥤ D where
  obj
    | part a _ => a
    | top => x₁
  map {X Y} f := match X, Y, f with
    | part _ _, part _ _, f => f
    | part _ _, top, f => f ≫ u
    | top, top, _ => 𝟙 x₁
    | top, part _ _, f => f.elim
  map_id X := by rcases X with ⟨a, ha⟩ | _ <;> rfl
  map_comp {X Y Z} f g := by
    rcases X with ⟨a, ha⟩ | _ <;> rcases Y with ⟨b, hb⟩ | _ <;> rcases Z with ⟨c, hc⟩ | _
    all_goals first
      | rfl
      | exact Category.assoc _ _ _
      | exact (Category.comp_id (_ : _ ⟶ x₁)).symm
      | exact (Category.id_comp (𝟙 x₁)).symm
      | exact (f : PEmpty).elim
      | exact (g : PEmpty).elim

/-- The functor is continuous. -/
theorem continuous_toTarget_map
    (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    (X Y : Below P x₀) : Continuous fun f : X ⟶ Y => (toTarget x₁ u).map f := by
  rcases X with ⟨a, ha⟩ | _ <;> rcases Y with ⟨b, hb⟩ | _
  · exact continuous_id
  · exact (hD a x₀ x₁).comp (continuous_id.prodMk continuous_const)
  · exact continuous_of_const fun f => f.elim
  · exact continuous_const

variable (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

/-- The simplicial functor of `toTarget`. -/
abbrev targetFunctor : EnrichedFunctor SSet.{0}
    (Objects (continuous_comp (P := P) (x₀ := x₀) hD)) (Objects hD) :=
  continuousFunctor (toTarget x₁ u) (continuous_toTarget_map x₁ u hD)

/-- The morphisms from the values at `x₀` to those at `x₁`. -/
def targetHom (X : Objects (continuous_comp (P := P) (x₀ := x₀) hD)) :
    (targetFunctor x₀ (𝟙 x₀) hD).obj X ⟶ (targetFunctor x₁ u hD).obj X :=
  match (X : Below P x₀) with
  | part a _ => 𝟙 a
  | top => u

/-- They are natural. -/
theorem isNatural_targetHom :
    CoherentNerve.IsNatural (targetHom (P := P) x₁ u hD) := by
  intro X Y e x
  refine OperadicNerve.Objects.simplexMap_injective (ContinuousMap.ext fun t => ?_)
  rw [OperadicNerve.Objects.simplexMap_sComp, OperadicNerve.Objects.simplexMap_sComp,
    OperadicNerve.Objects.simplexMap_constSimplex, OperadicNerve.Objects.simplexMap_constSimplex]
  let f : (X : Below P x₀) ⟶ Y := OperadicNerve.Objects.simplexMap x t
  show targetHom x₁ u hD X ≫ (toTarget x₁ u).map f =
    (toTarget x₀ (𝟙 x₀)).map f ≫ targetHom x₁ u hD Y
  generalize f = g
  rcases X with ⟨a, ha⟩ | _ <;> rcases Y with ⟨b, hb⟩ | _
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans
      (congrArg (· ≫ u) (Category.comp_id (X := a) (Y := x₀) g)).symm
  · exact g.elim
  · exact (Category.comp_id u).trans (Category.id_comp u).symm

/-- The map of nerves that takes the top to `x₁`, and the transformation to it. -/
abbrev targetNerve : SimplicialNerve (Objects (continuous_comp (P := P) (x₀ := x₀) hD)) ⟶
    SimplicialNerve (Objects hD) :=
  CoherentNerve.mapOfEnriched (targetFunctor x₁ u hD)

/-- The transformation along the last vertices at the top is the second map. -/
theorem transformation_app_eq {m : SimplexCategoryᵒᵖ}
    (σ : (SimplicialNerve (Objects (continuous_comp (P := P) (x₀ := x₀) hD))).obj m)
    (τ : (Δ[1] : SSet.{1}).obj m)
    (hτ : ∀ i : Fin (m.unop.len + 1), stdSimplex.asOrderHom τ i = 0 →
      ∃ a h, σ.obj ⟨⟨i⟩⟩ = part a h) :
    (CoherentNerve.transformation _ (isNatural_targetHom x₁ u hD)).app m (σ, τ) =
      (targetNerve x₁ u hD).app m σ := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j e s => ?_
  let T := stdSimplex.asOrderHom τ
  have key : ∀ (a b : Fin 2) (hab : a ≤ b)
      {X Y : Objects (continuous_comp (P := P) (x₀ := x₀) hD)}
      (_ : a = 0 → ∃ c h, X = part c h) (_ : b = 0 → ∃ c h, Y = part c h)
      (x : (sHom X Y).obj e),
      (⟨_, _, CoherentNerve.endApp (targetHom x₁ u hD) a b hab x⟩ :
          Σ A B : Objects hD, (sHom A B).obj e) =
        ⟨_, _, ((targetFunctor x₁ u hD).map X Y).app e x⟩ := by
    intro a b hab X Y hX hY x
    match a, b, hab with
    | 1, 0, h => exact absurd h (by decide)
    | 1, 1, _ => rfl
    | 0, 0, _ =>
      obtain ⟨c, hc, rfl⟩ := hX rfl
      obtain ⟨c', hc', rfl⟩ := hY rfl
      rfl
    | 0, 1, _ =>
      obtain ⟨c, hc, rfl⟩ := hX rfl
      refine congrArg (fun z => (⟨_, _, z⟩ : Σ A B : Objects hD, (sHom A B).obj e))
        (OperadicNerve.Objects.simplexMap_injective (ContinuousMap.ext fun t => ?_))
      refine (OperadicNerve.Objects.simplexMap_sComp _ _ t).trans ((congrArg (_ ≫ ·)
        (OperadicNerve.Objects.simplexMap_constSimplex _ e t)).trans ?_)
      let f : part c hc ⟶ (Y : Below P x₀) := OperadicNerve.Objects.simplexMap x t
      show (toTarget x₀ (𝟙 x₀)).map f ≫ targetHom x₁ u hD Y = (toTarget x₁ u).map f
      generalize f = g
      rcases Y with ⟨b, hb⟩ | _
      · exact Category.comp_id _
      · exact congrArg (· ≫ u) (Category.comp_id (X := c) (Y := x₀) g)
  exact key (T i.as.down) (T j.as.down)
    (T.monotone (CoherentNerve.Chains.le_of_chain
      (show (CoherentNerve.Chains i.as j.as).obj e from s) : i.as ≤ j.as))
    (hτ _) (hτ _) ((σ.map i j).app e s)

/-- The vertex of the top. -/
abbrev topPoint : (SimplicialNerve (Objects (continuous_comp (P := P) (x₀ := x₀) hD))) _⦋0⦌ :=
  CoherentNerve.vertexOf (show Objects (continuous_comp hD) from (top : Below P x₀))

/-- A vertex is one with the property. -/
abbrev IsPart (v : (SimplicialNerve (Objects (continuous_comp (P := P) (x₀ := x₀) hD))) _⦋0⦌) :
    Prop :=
  ∃ a h, SSet.coneSlice.point v = part a h

/-- The homotopy along the morphism. -/
def postTransformation :
    SimplicialNerve (Objects (continuous_comp (P := P) (x₀ := x₀) hD)) ⊗ Δ[1] ⟶
      SimplicialNerve (Objects hD) :=
  CoherentNerve.transformation _ (isNatural_targetHom (P := P) x₁ u hD)

/-- It starts at the values at the source. -/
theorem ι₀_postTransformation :
    ι₀ ≫ postTransformation (P := P) x₁ u hD = targetNerve x₀ (𝟙 x₀) hD :=
  CoherentNerve.ι₀_comp_transformation _ _

/-- A value at the constant zero is one at the source. -/
theorem postTransformation_app_zero {a : SimplexCategory}
    (σ : (SimplicialNerve (Objects (continuous_comp (P := P) (x₀ := x₀) hD))).obj (op a))
    (τ : a ⟶ ⦋1⦌) (hτ : ∀ i, τ.toOrderHom i = 0) :
    (postTransformation x₁ u hD).app (op a) (σ, stdSimplex.objEquiv.symm τ) =
      (targetNerve x₀ (𝟙 x₀) hD).app (op a) σ := by
  rw [← ι₀_postTransformation x₁ u hD]
  refine congrArg (fun B => (postTransformation x₁ u hD).app (op a) (σ, B)) ?_
  refine stdSimplex.objEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => (hτ i).trans rfl))

/-- The vertices of the target on objects with the property. -/
abbrev HasProp (P : D → Prop) (v : (SimplicialNerve (Objects hD)) _⦋0⦌) : Prop :=
  P (SSet.coneSlice.point v : Objects hD)

/-- The objects with the property go to them. -/
theorem hasProp_targetNerve
    (v : (SimplicialNerve (Objects (continuous_comp (P := P) (x₀ := x₀) hD))) _⦋0⦌)
    (hv : IsPart hD v) : HasProp hD P ((targetNerve x₁ u hD).app _ v) := by
  obtain ⟨a, h, hv⟩ := hv
  have e : SSet.coneSlice.point ((targetNerve x₁ u hD).app _ v) = a :=
    congrArg (fun X : Below P x₀ => (toTarget x₁ u).obj X) hv
  exact (congrArg P e).mpr h

/-- Composition with a morphism that is a weak equivalence out of the part gives weak equivalences
of spaces of maps out of the part. -/
theorem isWeakEquivalence_targetFunctor_map
    (hu : ∀ a, P a → Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom
      (⟨fun f => f ≫ u, (hD a x₀ x₁).comp (continuous_id.prodMk continuous_const)⟩ :
        C(a ⟶ x₀, a ⟶ x₁)))))
    (X Y : Objects (continuous_comp (P := P) (x₀ := x₀) hD)) (hX : ∃ a h, X = part a h) :
    Canon.IsWeakEquivalence ((targetFunctor x₁ u hD).map X Y) := by
  obtain ⟨a, ha, rfl⟩ := hX
  cases (Y : Below P x₀) with
  | part b hb =>
    exact (congrArg Canon.IsWeakEquivalence
      (TopCat.toSSet.map_id (TopCat.of (a ⟶ b)))).mpr (Canon.IsWeakEquivalence.of_isIso (𝟙 _))
  | top => exact hu a ha

/-- The parts of the slices at the top map cofinally to those at the values. -/
theorem isCofinal_partSliceMap_targetNerve
    (hu : ∀ a, P a → Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom
      (⟨fun f => f ≫ u, (hD a x₀ x₁).comp (continuous_id.prodMk continuous_const)⟩ :
        C(a ⟶ x₀, a ⟶ x₁))))) :
    SSet.IsCofinal (partSliceMap (targetNerve x₁ u hD) (hasProp_targetNerve x₁ u hD)
      (topPoint (P := P) (x₀ := x₀) hD)) := by
  let C' := Objects (continuous_comp (P := P) (x₀ := x₀) hD)
  have : ∀ a b : C', KanComplex (sHom a b) := fun a b => inferInstance
  have : ∀ a b : Objects hD, KanComplex (sHom a b) := fun a b => inferInstance
  have : Quasicategory (SimplicialNerve C') := CategoryTheory.SimplicialNerve.quasicategory
  have : Quasicategory (SimplicialNerve (Objects hD)) :=
    CategoryTheory.SimplicialNerve.quasicategory
  have hw : ∀ (v w : (SimplicialNerve C') _⦋0⦌), IsPart hD v →
      Canon.IsWeakEquivalence (fibreMap (targetNerve x₁ u hD) (SSet.yonedaEquiv.symm v) w) :=
    fun v w hv => SSet.isWeakEquivalence_fibreMap_of_enrichedFunctor (targetFunctor x₁ u hD)
      (fun a b => inferInstanceAs (KanComplex (sHom a b)))
      (fun a b => inferInstanceAs (KanComplex (sHom a b))) _ (fun _ _ => rfl) v w
      (isWeakEquivalence_targetFunctor_map x₁ u hD hu _ _ hv)
  refine isCofinal_partSliceMap _ (fun a b ha _ => ?_) (fun a ha => ?_) fun q hq => ?_
  · rw [← SSet.yonedaEquiv.symm_apply_apply a]
    exact hw _ b ha
  · rw [← SSet.yonedaEquiv.symm_apply_apply a]
    exact hw _ _ ha
  · let a : (SimplicialNerve C') _⦋0⦌ := CoherentNerve.vertexOf
      (show C' from (part (SSet.coneSlice.point q : Objects hD) hq : Below P x₀))
    have e : (targetNerve x₁ u hD).app _ a = q := vertex_eq_of_point rfl
    exact ⟨a, Edge.ofEq (Edge.id q) rfl e.symm, ⟨_, _, rfl⟩,
      isEquivalenceEdge_of_edge_eq (e := Edge.id _) rfl
        ⟨{ inv := Edge.id _, homInvId := Edge.CompStruct.idComp _,
           invHomId := Edge.CompStruct.idComp _ }⟩⟩

/-- The last degeneracy of a join with an edge. -/
def lastDegeneracy (a : SimplexCategory) : joinObj 1 a ⟶ ⦋a.len + 1⦌ :=
  SimplexCategory.σ (Fin.last (a.len + 1))

/-- The map of a join with an edge to the edge that is one at the last vertex only. -/
def lastVertexIndicator (a : SimplexCategory) : joinObj 1 a ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun z => if z = Fin.last _ then 1 else 0, fun x y hxy => by
    by_cases hx : x = Fin.last _
    · subst hx
      simp [Fin.last_le_iff.1 hxy]
    · simp [hx]⟩

/-- The degeneracy keeps the left vertices. -/
theorem lastDegeneracy_left {a : SimplexCategory} (i : Fin (a.len + 1)) :
    (lastDegeneracy a).toOrderHom (left (n := 1) i) = i.castSucc := by
  refine Fin.ext ?_
  show ((Fin.last (a.len + 1)).predAbove (left (n := 1) i)).val = i.val
  rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp [left]))]
  rfl

/-- The degeneracy keeps both ends of the edge at the last vertex. -/
theorem lastDegeneracy_right {a : SimplexCategory} (j : Fin 2) :
    (lastDegeneracy a).toOrderHom (right (m := a.len) (n := 1) j) = Fin.last _ := by
  refine Fin.ext ?_
  show ((Fin.last (a.len + 1)).predAbove (right (m := a.len) (n := 1) j)).val = a.len + 1
  fin_cases j
  · rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp [right]))]
    simp [right]
  · rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp [right]))]
    simp [right]

/-- A left vertex is not the last one. -/
theorem lastVertexIndicator_left {a : SimplexCategory} (i : Fin (a.len + 1)) :
    (lastVertexIndicator a).toOrderHom (left (n := 1) i) = 0 :=
  if_neg (Fin.ne_of_lt (Fin.lt_def.2 (by simp [left])))

/-- On the edge it is the identity. -/
theorem lastVertexIndicator_right {a : SimplexCategory} (j : Fin 2) :
    (lastVertexIndicator a).toOrderHom (right (m := a.len) (n := 1) j) = j := by
  fin_cases j
  · exact if_neg (Fin.ne_of_lt (Fin.lt_def.2 (by simp [right])))
  · exact if_pos (Fin.ext (by simp [right]))

/-- The simplices of a homotopy under operators. -/
theorem map_app_objEquiv {X Y : SSet.{1}} (H : X ⊗ Δ[1] ⟶ Y) {a b : SimplexCategory} (g : b ⟶ a)
    (σ : X.obj (op a)) (τ : a ⟶ ⦋1⦌) :
    Y.map g.op (H.app (op a) (σ, stdSimplex.objEquiv.symm τ)) =
      H.app (op b) (X.map g.op σ, stdSimplex.objEquiv.symm (g ≫ τ)) :=
  (NatTrans.naturality_apply H g.op ((σ, stdSimplex.objEquiv.symm τ) : (X ⊗ Δ[1]).obj (op a))).symm

/-- The simplices of the transformation along the last vertex. -/
theorem map_postTransformation_app {a b : SimplexCategory} (g : b ⟶ a)
    (σ : (SimplicialNerve (Objects (continuous_comp (P := P) (x₀ := x₀) hD))).obj (op a))
    (τ : a ⟶ ⦋1⦌) :
    (SimplicialNerve (Objects hD)).map g.op
      ((postTransformation x₁ u hD).app (op a) (σ, stdSimplex.objEquiv.symm τ)) =
      (postTransformation x₁ u hD).app (op b)
        ((SimplicialNerve _).map g.op σ, stdSimplex.objEquiv.symm (g ≫ τ)) :=
  map_app_objEquiv (postTransformation x₁ u hD) g σ τ

/-- The edge of the morphism. -/
abbrev postEdge : (SimplicialNerve (Objects hD)) _⦋1⦌ :=
  (postTransformation (P := P) x₁ u hD).app (op ⦋1⦌)
    ((SimplicialNerve _).σ 0 (topPoint (P := P) (x₀ := x₀) hD), stdSimplex.objMk₁ 1)

/-- The slice at the top into the slice over the edge of the morphism. -/
def postSlice : (fullSlice (topPoint (P := P) (x₀ := x₀) hD) (IsPart hD) : SSet.{1}) ⟶
    overSimplex (HasProp hD P) (postEdge (P := P) x₁ u hD) where
  app m := ↾fun σ => ⟨(postTransformation x₁ u hD).app
      (op (joinObj 1 m.unop))
      ((SimplicialNerve _).map (lastDegeneracy m.unop).op σ.1.1,
        stdSimplex.objEquiv.symm (lastVertexIndicator m.unop)), by
    refine ⟨?_, fun i => ?_⟩
    · refine (map_postTransformation_app x₁ u hD _ _ _).trans ?_
      refine congrArg₂ (fun A B => (postTransformation x₁ u hD).app (op ⦋1⦌) (A, B)) ?_ ?_
      · refine (map_op_map_op _ _ _).trans ?_
        have e : rightIncl 1 m.unop ≫ lastDegeneracy m.unop =
            SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _) :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => lastDegeneracy_right j))
        rw [e, op_comp, Functor.map_comp_apply]
        exact congrArg ((SimplicialNerve _).σ 0) σ.1.2
      · refine stdSimplex.objEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
        refine (lastVertexIndicator_right j).trans ?_
        fin_cases j <;> rfl
    · refine (congrArg (HasProp hD P) ((map_postTransformation_app x₁ u hD _ _ _).trans
        ((postTransformation_app_zero x₁ u hD _ _ fun _ => lastVertexIndicator_left i).trans
          (congrArg ((targetNerve x₀ (𝟙 x₀) hD).app _) ?_)))).mpr
        (hasProp_targetNerve x₀ (𝟙 x₀) hD _ (σ.2 i))
      refine (map_op_map_op _ _ _).trans ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply
        (SSet.overVertex.forget _) (SimplexCategory.const ⦋0⦌ m.unop i).op σ.1).symm
      refine Eq.trans ?_ (map_op_map_op (SimplexCategory.const ⦋0⦌ m.unop i)
        (SSet.overVertex.initialFace m.unop) σ.1.1).symm
      exact congrArg (fun θ => (SimplicialNerve _).map θ σ.1.1) (congrArg Quiver.Hom.op
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => lastDegeneracy_left i))))⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (by
    refine Eq.trans ?_ (map_postTransformation_app x₁ u hD (joinMap 1 g.unop) _ _).symm
    refine congrArg₂ (fun A B => (postTransformation x₁ u hD).app (op (joinObj 1 m'.unop)) (A, B)) ?_ ?_
    · refine Eq.trans ?_ (map_op_map_op _ _ _).symm
      refine (map_op_map_op (lastDegeneracy m'.unop) (SSet.overVertex.extendLast g.unop)
        σ.1.1).trans ?_
      refine congrArg (fun θ => (SimplicialNerve _).map θ σ.1.1) (congrArg Quiver.Hom.op
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun z => ?_))))
      obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := m'.unop.len) (n := 1) z
      · refine (congrArg (SSet.overVertex.extendLast g.unop).toOrderHom
          (lastDegeneracy_left i)).trans ?_
        rw [SSet.overVertex.extendLast_castSucc]
        exact (lastDegeneracy_left _).symm.trans
          (congrArg (lastDegeneracy m.unop).toOrderHom (joinFun_left g.unop i).symm)
      · refine (congrArg (SSet.overVertex.extendLast g.unop).toOrderHom
          (lastDegeneracy_right j)).trans ?_
        rw [SSet.overVertex.extendLast_last]
        exact (lastDegeneracy_right j).symm.trans
          (congrArg (lastDegeneracy m.unop).toOrderHom (joinFun_right g.unop j).symm)
    · refine congrArg stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun z => ?_)))
      obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := m'.unop.len) (n := 1) z
      · exact (lastVertexIndicator_left i).trans ((lastVertexIndicator_left _).symm.trans
          (congrArg (lastVertexIndicator m.unop).toOrderHom (joinFun_left g.unop i).symm))
      · exact (lastVertexIndicator_right j).trans ((lastVertexIndicator_right _).symm.trans
          (congrArg (lastVertexIndicator m.unop).toOrderHom (joinFun_right g.unop j).symm)))

/-- The value of the map into the slice over the edge, restricted to one of its ends. -/
theorem postSlice_toSlice_val (v : Fin 2) {m : SimplexCategoryᵒᵖ}
    (σ : (fullSlice (topPoint (P := P) (x₀ := x₀) hD) (IsPart hD) : SSet.{1}).obj m) :
    ((postSlice x₁ u hD ≫ toSlice (HasProp hD P) (postEdge (P := P) x₁ u hD) v).app m σ).1.1 =
      (postTransformation x₁ u hD).app
        (op ⦋m.unop.len + 1⦌) (σ.1.1, stdSimplex.objEquiv.symm
          (rightMap (vertexMap v) m.unop ≫ lastVertexIndicator m.unop)) := by
  refine (map_postTransformation_app x₁ u hD (rightMap (vertexMap v) m.unop) _ _).trans ?_
  refine congrArg₂ (fun A B => (postTransformation x₁ u hD).app _ (A, B)) ?_ rfl
  refine (map_op_map_op _ _ _).trans ?_
  have e : rightMap (vertexMap v) m.unop ≫ lastDegeneracy m.unop = 𝟙 _ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun z => by
      obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := m.unop.len) (n := 0) z
      · exact (congrArg (lastDegeneracy m.unop).toOrderHom
          (rightFun_left (a := m.unop) (vertexMap v) i)).trans
          ((lastDegeneracy_left i).trans rfl)
      · exact (congrArg (lastDegeneracy m.unop).toOrderHom
          (rightFun_right (a := m.unop) (vertexMap v) j)).trans
          ((lastDegeneracy_right _).trans (Fin.ext (by simp [right])))))
  rw [e]
  exact (SimplicialNerve _).map_id_apply _ σ.1.1

end Below

open Below in
/-- **Cofinal slices along a morphism.**  If composition with `u` is a weak equivalence out of the
objects with the property, a family in the slice over the edge of `u` is cofinal in the slices at
both ends. -/
theorem exists_isCofinal_toSlice_postcomp
    [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
    (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) {P : D → Prop}
    {x₀ x₁ : D} (u : x₀ ⟶ x₁)
    (hu : ∀ a, P a → Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom
      (⟨fun f => f ≫ u, (hD a x₀ x₁).comp (continuous_id.prodMk continuous_const)⟩ :
        C(a ⟶ x₀, a ⟶ x₁))))) :
    ∃ (K : SSet.{1}) (T : K ⟶ overSimplex (HasProp hD P)
        ((CoherentNerve.ofNerve (Objects hD)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (C := Objects hD) (X₀ := x₀) (X₁ := x₁) u))),
      SSet.IsCofinal (T ≫ toSlice _ _ 0) ∧ SSet.IsCofinal (T ≫ toSlice _ _ 1) := by
  rw [show (CoherentNerve.ofNerve (Objects hD)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (C := Objects hD) (X₀ := x₀) (X₁ := x₁) u) =
      postEdge (P := P) x₁ u hD from (CoherentNerve.transformation_app_edge
        (targetHom x₁ u hD) (isNatural_targetHom x₁ u hD) (topPoint (P := P) (x₀ := x₀) hD)).symm]
  refine ⟨_, postSlice x₁ u hD, ?_, ?_⟩
  all_goals
    have key : ∀ {K : SSet.{1}} {y y' : (SimplicialNerve (Objects hD)) _⦋0⦌} (_ : y = y')
        (g : K ⟶ (fullSlice y (HasProp hD P) : SSet.{1}))
        (g' : K ⟶ (fullSlice y' (HasProp hD P) : SSet.{1})),
        (∀ m (σ : K.obj m), (g.app m σ).1.1 = (g'.app m σ).1.1) →
          SSet.IsCofinal g' → SSet.IsCofinal g := by
      rintro K y _ rfl g g' h hg'
      exact (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ =>
        Subtype.ext (Subtype.ext (h m σ))) ▸ hg'
  · refine key ?_ _ (partSliceMap (targetNerve x₀ (𝟙 x₀) hD) (hasProp_targetNerve x₀ (𝟙 x₀) hD)
      (topPoint (P := P) (x₀ := x₀) hD)) (fun m σ => ?_)
      (isCofinal_partSliceMap_targetNerve x₀ (𝟙 x₀) hD fun a _ => ?_)
    · exact vertex_eq_of_point rfl
    · refine (postSlice_toSlice_val x₁ u hD 0 σ).trans
        (postTransformation_app_zero x₁ u hD _ _ fun z => ?_)
      obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := m.unop.len) (n := 0) z
      · exact (congrArg (lastVertexIndicator m.unop).toOrderHom
          (rightFun_left (a := m.unop) (vertexMap (0 : Fin 2)) i)).trans
          (lastVertexIndicator_left i)
      · exact (congrArg (lastVertexIndicator m.unop).toOrderHom
          (rightFun_right (a := m.unop) (vertexMap (0 : Fin 2)) j)).trans
          (lastVertexIndicator_right _)
    · refine (congrArg (fun f => Canon.IsWeakEquivalence (TopCat.toSSet.map f)) ?_).mpr
        ((congrArg Canon.IsWeakEquivalence (TopCat.toSSet.map_id (TopCat.of (a ⟶ x₀)))).mpr
          (Canon.IsWeakEquivalence.of_isIso (𝟙 _)))
      exact TopCat.hom_ext (ContinuousMap.ext fun f => Category.comp_id (f : a ⟶ x₀))
  · refine key ?_ _ (partSliceMap (targetNerve x₁ u hD) (hasProp_targetNerve x₁ u hD)
      (topPoint (P := P) (x₀ := x₀) hD)) (fun m σ => ?_)
      (isCofinal_partSliceMap_targetNerve x₁ u hD hu)
    · exact vertex_eq_of_point rfl
    · refine (postSlice_toSlice_val x₁ u hD 1 σ).trans (transformation_app_eq x₁ u hD _ _ ?_)
      intro i hi
      induction i using Fin.lastCases with
      | last =>
        exfalso
        have h : (lastVertexIndicator m.unop).toOrderHom
            (rightFun (a := m.unop) (vertexMap (1 : Fin 2)) (right (m := m.unop.len) (n := 0) 0)) =
              0 := hi
        rw [rightFun_right, lastVertexIndicator_right] at h
        exact absurd h (by decide)
      | cast i => exact σ.2 i

end FieldTheoryResults.DefectTriple

end
