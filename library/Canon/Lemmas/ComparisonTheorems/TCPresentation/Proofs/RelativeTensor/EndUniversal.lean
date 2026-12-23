/-
The universal property of the cocone of end points.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Fibre.CompositeAlgebras
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.RelativeTensor.EndBalanced
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.RelativeTensor.SmallTargets

/-!
# The universal property of the cocone of end points

The relative tensor product of two bimodule categories is the colimit of their bar construction: the
cocone of end points is universal among the cocones with active 1-cells to a category, because these
are the balanced functors of pairs of cells.

## Main results

* `ComparisonTheorems.TCPresentation.endBalanced`: the balanced functor of the composite of the cocone of
  end points and a 1-cell is the composition of cells, followed by the functor of the 1-cell.
* `ComparisonTheorems.TCPresentation.isUniversalActive_endCocone`: the universal property.
-/

universe w

open CategoryTheory Simplicial SSet Canon Limits
open PrTensor (single single_comp_eval_self)

namespace ComparisonTheorems.TCPresentation

section Exact

variable {k : Type w} [Field k] {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)} (ρ : PointReading B X.as)
  {D : RexCat.{w, w, w + 1} k} (g : X.as.obj (chainVertex ends) ⟶ RexOp.one D)

/-- A 1-cell to a category that forgets no variable sends all of them to the only index. -/
theorem index_eq_some {Y : RexOp.{w} k} {f : Y ⟶ RexOp.one D} (hf : ∀ i, f.index i ≠ none)
    (i : Fin Y.size) : f.index i = some (0 : Fin 1) := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
  exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- The functor of the cells between the ends is right exact and linear. -/
theorem isRightExactLinear_outerFunctor (hg : ∀ i, g.index i ≠ none) :
    IsRightExactLinear k (outerFunctor ρ g) :=
  isRightExactLinear_total ρ g (index_eq_some hg) (cellSpine B) 0
    (isRightExactLinear_id k (B.Cell 0 2 (by decide)))
    ((cellSpine B).obj (⊥_ (B.Cell 0 2 (by decide)))) fun j hj =>
      absurd (Subsingleton.elim (α := Fin 1) _ _) hj

/-- The right exact functor of the cells between the ends that an active 1-cell is. -/
def endRightExact (hg : ∀ i, g.index i ≠ none) :
    RightExactLinearFunctor k (B.Cell 0 2 (by decide)) D :=
  ⟨outerFunctor ρ g, isRightExactLinear_outerFunctor ρ g hg⟩

end Exact

section Balanced

open MonoidalCategory MonoidalLeftAction MonoidalRightAction

/-- A natural isomorphism that commutes with the balancings is an isomorphism of balanced
functors. -/
def balancedIso {k : Type*} [CommRing k] {C : Type*} [Category C] [MonoidalCategory C]
    {M N L : Type*} [Category M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
    [Category N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N] [Category L] [Preadditive L]
    [Linear k L] {S T : Canon.BalancedFunctor k C M N L} (e : S.toFunctor ≅ T.toFunctor)
    (he : ∀ m c n, (S.balance m c n).hom ≫ (e.hom.app m).app (c ⊙ₗ n) =
      (e.hom.app (m ⊙ᵣ c)).app n ≫ (T.balance m c n).hom) : S ≅ T where
  hom := { toNatTrans := e.hom, comm := he }
  inv :=
    { toNatTrans := e.inv
      comm m c n := by
        let i (m : M) (n : N) := (e.app m).app n
        refine (Iso.comp_inv_eq (i m (c ⊙ₗ n))).2 ?_
        rw [Category.assoc]
        exact (Iso.eq_inv_comp (i (m ⊙ᵣ c) n)).2 (he m c n).symm }
  hom_inv_id := Canon.BalancedFunctor.hom_ext e.hom_inv_id
  inv_hom_id := Canon.BalancedFunctor.hom_ext e.inv_hom_id

variable {k : Type w} [Field k] {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)} (ρ : PointReading B X.as)
  {D : RexCat.{w, w, w + 1} k} (g : X.as.obj (chainVertex ends) ⟶ RexOp.one D)

/-- The value of the composite of the cocone of end points and a 1-cell, as a functor of two
variables. -/
noncomputable def endNatIso : legFunctor ρ (endCompose g) ≅
    B.comp (i := 0) (j := 1) (l := 2) (by decide) (by decide) ⋙
      (Functor.whiskeringRight _ _ _).obj (outerFunctor ρ g) :=
  NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => (endPair ρ g).app (m, n))
    fun {n n'} f => ((endPair ρ g).hom.naturality
      (CategoryTheory.Prod.mkHom (𝟙 m) f : (m, n) ⟶ (m, n'))).trans
        (congrArg (fun a => _ ≫ (outerFunctor ρ g).map a) (uncurry_map_right _ m f)))
    fun {m m'} f => NatTrans.ext (funext fun n => ((endPair ρ g).hom.naturality
      (CategoryTheory.Prod.mkHom f (𝟙 n) : (m, n) ⟶ (m', n))).trans
        (congrArg (fun a => _ ≫ (outerFunctor ρ g).map a) (uncurry_map_left _ f n)))

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- **The balanced functor of the cocone of end points** is the composition of cells. -/
noncomputable def endBalanced (hF : IsActiveCocone (endCompose g)) (hg : ∀ i, g.index i ≠ none) :
    balancedLeg ρ (endCompose g) hF ≅
      (B.balanced (i := 0) (j := 1) (l := 2) (by decide) (by decide)).postcompObj
        (endRightExact ρ g hg) :=
  balancedIso (endNatIso ρ g) fun m c n => by
    obtain ⟨e, he⟩ := exists_triple_eq (B := B) (m, c, n)
    obtain rfl : e.cell 0 1 (by decide) = m := congrArg (fun p => p.1) he
    obtain rfl : e.cell 1 2 (by decide) = c := congrArg (fun p => p.2.1) he
    obtain rfl : e.cell 2 3 (by decide) = n := congrArg (fun p => p.2.2) he
    exact legBalancing_endPair ρ g e

end Balanced

section OneCells

/-- The inverse of a right exact linear equivalence is right exact and linear. -/
theorem isRightExactLinear_inverse {k : Type*} [CommRing k] {A A' : Type*} [Category A]
    [Preadditive A] [Linear k A] [Category A'] [Preadditive A'] [Linear k A'] (e : A ≌ A')
    (h : IsRightExactLinear k e.functor) : IsRightExactLinear k e.inverse := by
  obtain ⟨h₁, h₂, -⟩ := h
  exact ⟨e.inverse_additive, e.inverseLinear k, inferInstance⟩

variable {k : Type w} [Field k] {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)} (ρ : PointReading B X.as)
  {D : RexCat.{w, w, w + 1} k}

/-- The cells between the ends are the family at the chain `0, 2`. -/
instance : (endTotal ρ).IsEquivalence := by
  have h₁ : (cellSpine B).IsEquivalence :=
    { faithful := ⟨fun h => congrFun h 0⟩
      full := ⟨fun f => ⟨f 0, funext fun i => match i with
        | 0 => rfl⟩⟩
      essSurj := Functor.essSurj_of_surj fun s => ⟨s 0, funext fun i => match i with
        | 0 => rfl⟩ }
  have h₂ := isEquivalence_total ρ.toCellReading ends
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ (cellSpine B) (ρ.total ends) h₁ h₂

/-- Every right exact linear functor of the cells between the ends is a 1-cell. -/
theorem exists_outerFunctor_iso {G : B.Cell 0 2 (by decide) ⥤ D} (hG : IsRightExactLinear k G) :
    ∃ g : X.as.obj (chainVertex ends) ⟶ RexOp.one D, (∀ i, g.index i ≠ none) ∧
      Nonempty (outerFunctor ρ g ≅ G) := by
  let E := (endTotal ρ).asEquivalence
  refine ⟨RexOp.Hom.ofMulti (E.inverse ⋙ G) fun i x => ?_, fun i => Option.some_ne_none _,
    ⟨Functor.isoWhiskerRight E.unitIso.symm G⟩⟩
  have hi (j : Fin (X.as.obj (chainVertex ends)).size) : i = j :=
    Fin.cast_injective (ρ.size_eq (chainVertex ends)) (Subsingleton.elim (α := Fin 1) _ _)
  obtain ⟨η⟩ := nonempty_iso_comp_single (𝟭 (X.as.obj (chainVertex ends)).total) i x fun j h =>
    absurd (hi j) h
  let E' : B.Cell 0 2 (by decide) ≌ (X.as.obj (chainVertex ends)).cat i :=
    .mk (endTotal ρ ⋙ Pi.eval _ i) (single x i ⋙ E.inverse)
      (E.unitIso ≪≫ Functor.isoWhiskerLeft (endTotal ρ) (Functor.isoWhiskerRight η E.inverse))
      (Functor.isoWhiskerLeft (single x i) (Functor.isoWhiskerRight E.counitIso (Pi.eval _ i)) ≪≫
        eqToIso (single_comp_eval_self x i))
  have h₁ (j : Fin 1) : IsRightExactLinear k (cellSpine B ⋙ Pi.eval _ j) := match j with
    | 0 => isRightExactLinear_id k (B.Cell 0 2 (by decide))
  have h₂ : IsRightExactLinear k E'.functor := (h₁ _).comp
    (ρ.isRightExactLinear_cell (chainVertex ends) i)
  have h₃ := (isRightExactLinear_inverse E' h₂).comp hG
  exact ⟨h₃.1, h₃.2, h₃.3⟩

end OneCells

section Universal

variable {k : Type w} [Field k] {B : Collage k (Fin 3)}
  {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)} (ρ : PointReading B X.as)
  {D : RexCat.{w, w, w + 1} k} {g g' : X.as.obj (chainVertex ends) ⟶ RexOp.one D}

/-- A 2-cell between two active 1-cells as a transformation of right exact functors of the cells
between the ends. -/
def endHom (hg : ∀ i, g.index i ≠ none) (hg' : ∀ i, g'.index i ≠ none) (θ : g ⟶ g') :
    endRightExact ρ g hg ⟶ endRightExact ρ g' hg' :=
  ObjectProperty.homMk (Functor.whiskerLeft (endTotal ρ)
    (Functor.whiskerRight θ.natTrans (Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0)))

/-- The 2-cells between active 1-cells are the transformations of the right exact functors. -/
theorem bijective_endHom (hg : ∀ i, g.index i ≠ none) (hg' : ∀ i, g'.index i ≠ none) :
    Function.Bijective (endHom ρ hg hg') := by
  have h (η : endRightExact ρ g hg ⟶ endRightExact ρ g' hg') : ∃! θ, endHom ρ hg hg' θ = η := by
    obtain ⟨θ, hθ, h⟩ := RexOp.Hom.existsUnique_whiskerLeft_multi_eq (endTotal ρ)
      (funext fun i => (index_eq_some hg i).trans (index_eq_some hg' i).symm) η.hom
    exact ⟨θ, ObjectProperty.hom_ext _ (NatTrans.ext (funext hθ)), fun θ' h' =>
      h θ' fun e => NatTrans.congr_app (congrArg (fun f => f.hom) h') e⟩
  exact Function.bijective_iff_existsUnique _ |>.2 h

/-- The modification of the composites of the cocone of end points that a 2-cell gives. -/
noncomputable def composeHom (θ : g ⟶ g') : endCompose g ⟶ endCompose g' :=
  Bicategory.whiskerLeft (endCocone X) (Diagrams.constHom _ θ)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- The transformation of balanced functors that the modification gives. -/
theorem balancedHom_composeHom (hF : IsActiveCocone (endCompose g))
    (hF' : IsActiveCocone (endCompose g')) (hg : ∀ i, g.index i ≠ none)
    (hg' : ∀ i, g'.index i ≠ none) (θ : g ⟶ g') :
    balancedHom ρ hF hF' (composeHom θ) ≫ (endBalanced ρ g' hF' hg').hom =
      (endBalanced ρ g hF hg).hom ≫ ((B.balanced (i := 0) (j := 1) (l := 2) (by decide)
        (by decide)).postcomp D).map (endHom ρ hg hg' θ) :=
  Canon.BalancedFunctor.hom_ext (NatTrans.ext (funext fun m => NatTrans.ext (funext fun n =>
    congrFun (θ.natTrans.naturality ((endMul ρ isBarChain_id).hom.app ((pairSpine B).obj (m, n))))
      (0 : Fin 1) |>.symm)))

/-- The composites of the cocone of end points with active 1-cells are active. -/
theorem isActiveCocone_endCompose
    (hX : ∀ i, (Diagrams.leg (endCocone X) (barVertex isBarChain_id)).index i ≠ none)
    (hg : ∀ i, g.index i ≠ none) : IsActiveCocone (endCompose g) :=
  index_eq_some fun i => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hX i)
    have h : (Diagrams.leg (endCompose g) (barVertex isBarChain_id)).index i = g.index j :=
      congrArg (fun a : Option _ => a.bind g.index) hj
    exact h ▸ hg j

include ρ in
/-- The modifications of the composites of the cocone of end points are the 2-cells. -/
theorem bijective_composeHom
    (hX : ∀ i, (Diagrams.leg (endCocone X) (barVertex isBarChain_id)).index i ≠ none)
    (hB : ((B.balanced (i := 0) (j := 1) (l := 2) (by decide) (by decide)).postcomp
      D).IsEquivalence)
    (hg : ∀ i, g.index i ≠ none) (hg' : ∀ i, g'.index i ≠ none) :
    Function.Bijective (composeHom : (g ⟶ g') → _) := by
  have hF := isActiveCocone_endCompose hX hg
  have hF' := isActiveCocone_endCompose hX hg'
  refine (Function.Bijective.of_comp_iff' (bijective_balancedHom ρ hF hF') _).1 ?_
  have h : balancedHom ρ hF hF' ∘ (composeHom : (g ⟶ g') → _) =
      (Iso.homCongr (endBalanced ρ g hF hg).symm (endBalanced ρ g' hF' hg').symm) ∘
        ((B.balanced (i := 0) (j := 1) (l := 2) (by decide) (by decide)).postcomp D).map ∘
          endHom ρ hg hg' := funext fun θ =>
    ((Iso.eq_comp_inv (endBalanced ρ g' hF' hg')).2
      (balancedHom_composeHom ρ hF hF' hg hg' θ)).trans (Category.assoc _ _ _)
  rw [h]
  exact (Equiv.bijective _).comp (((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _).comp
    (bijective_endHom ρ hg hg'))

/-- Cocones with isomorphic balanced functors are isomorphic. -/
theorem nonempty_iso_of_balancedLeg
    {F G : Diagrams.restrictObj barInclusion X ⟶ Diagrams.const barShape (RexOp.one D)}
    {hF : IsActiveCocone F} {hG : IsActiveCocone G} (φ : balancedLeg ρ F hF ≅ balancedLeg ρ G hG) :
    Nonempty (F ≅ G) := by
  obtain ⟨α, hα⟩ := (bijective_balancedHom ρ hF hG).2 φ.hom
  obtain ⟨β, hβ⟩ := (bijective_balancedHom ρ hG hF).2 φ.inv
  refine ⟨⟨α, β, (bijective_balancedHom ρ hF hF).1 ?_, (bijective_balancedHom ρ hG hG).1 ?_⟩⟩
  · have h : balancedHom ρ hF hF (α ≫ β) = balancedHom ρ hF hG α ≫ balancedHom ρ hG hF β := rfl
    rw [h, hα, hβ, φ.hom_inv_id]
    rfl
  · have h : balancedHom ρ hG hG (β ≫ α) = balancedHom ρ hG hF β ≫ balancedHom ρ hF hG α := rfl
    rw [h, hα, hβ, φ.inv_hom_id]
    rfl

/-- A functor that is bijective on the morphisms between some objects is bijective on the
isomorphisms between them. -/
theorem bijective_mapIso {C E : Type*} [Category C] [Category E] (F : C ⥤ E) (P : C → Prop)
    (h : ∀ {x y : C}, P x → P y → Function.Bijective (F.map : (x ⟶ y) → _)) {x y : C} (hx : P x)
    (hy : P y) : Function.Bijective (F.mapIso : (x ≅ y) → _) := by
  refine ⟨fun i j hij => Iso.ext ((h hx hy).1 (congrArg Iso.hom hij)), fun i => ?_⟩
  obtain ⟨a, ha⟩ := (h hx hy).2 i.hom
  obtain ⟨b, hb⟩ := (h hy hx).2 i.inv
  refine ⟨⟨a, b, (h hx hx).1 ?_, (h hy hy).1 ?_⟩, Iso.ext ha⟩
  · rw [F.map_comp, ha, hb, i.hom_inv_id, F.map_id]
  · rw [F.map_comp, ha, hb, i.inv_hom_id, F.map_id]

include ρ in
/-- **The relative tensor product is the colimit of the bar construction.**  For a diagram of the
Morita 3-category, the cocone of end points is universal among the cocones with active 1-cells to a
category. -/
theorem isUniversalActive_endCocone (hB : B.IsMoritaDiagram)
    (hX : ∀ i, (Diagrams.leg (endCocone X) (barVertex isBarChain_id)).index i ≠ none) :
    IsUniversalActive (endCocone X) where
  exists_iso {D} G hG := by
    have hG' : IsActiveCocone G := index_eq_some (hG (barVertex isBarChain_id))
    have := isEquivalence_postcomp_balanced hB (i := 0) (j := 1) (l := 2) (by decide) (by decide) D
    let T := (B.balanced (i := 0) (j := 1) (l := 2) (by decide) (by decide)).postcomp D
    obtain ⟨g, hg, ⟨i⟩⟩ := exists_outerFunctor_iso ρ (T.objPreimage (balancedLeg ρ G hG')).property
    let i : endRightExact ρ g hg ≅ T.objPreimage (balancedLeg ρ G hG') := ObjectProperty.isoMk _ i
    exact ⟨g, hg, nonempty_iso_of_balancedLeg ρ (endBalanced ρ g (isActiveCocone_endCompose hX hg)
      hg ≪≫ T.mapIso i ≪≫ T.objObjPreimageIso (balancedLeg ρ G hG'))⟩
  bijective {D g g'} hg hg' :=
    bijective_mapIso ((constPseudofunctor barShape (RexOp.{w} k)).mapFunctor _ (RexOp.one D) ⋙
      Bicategory.precomp _ (endCocone X)) (fun g => ∀ i, g.index i ≠ none)
        (fun hg hg' => bijective_composeHom ρ hX
          (isEquivalence_postcomp_balanced hB (by decide) (by decide) D) hg hg') hg hg'

end Universal

end ComparisonTheorems.TCPresentation
