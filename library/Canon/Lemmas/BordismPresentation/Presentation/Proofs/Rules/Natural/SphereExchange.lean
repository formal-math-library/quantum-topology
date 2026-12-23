/-
The exchange of two spheres which a join joins.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Translation
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.UnitCommutative
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction.Laws
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Motions
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.NormalForms
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.UnitEndomorphisms

/-!
# The exchange of two spheres which a join joins

Two components without handles joined are joined in either order: the multiplication of `u ≫ e`
is commutative.

## Main results

* `BordismPresentation.StandardPiece.braiding_comp_join`: the equation for the data.
* `BordismPresentation.StandardPiece.paragraph_braiding_comp_joinPara`: in a model.
* `BordismPresentation.StandardPiece.exchange_join`: the translation of the join to itself which
  exchanges its two spheres, and its value.
-/

open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

attribute [local instance] Canon.Bridge.symMon unitEndSymmetric

open Generation ParagraphCalculus MappingClass

section Data

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- **Two spheres are joined in either order.** -/
theorem braiding_comp_join (hB : D.BiadjointLaw) :
    (Canon.SymmetricMonoidalBicategory.endUnitBraiding (surface D 0) (surface D 0)).hom ≫
      StandardHandle.join D 0 0 = StandardHandle.join D 0 0 := by
  let e' : D.obj ⟶ N.monoidal.tensorUnit.unit := 𝟙 D.obj ≫ D.counit
  let ν : 𝟙 N.monoidal.tensorUnit.unit ⟶ D.unit ≫ e' := D.nu ≫ D.unit ◁ (λ_ D.counit).inv
  let μ : e' ≫ D.unit ⟶ 𝟙 D.obj := (λ_ D.counit).hom ▷ D.unit ≫ D.mu
  have hz : rightZigzag ν μ = (ρ_ e').hom ≫ (λ_ e').inv := by
    calc _ = (λ_ D.counit).hom ▷ 𝟙 _ ⊗≫ rightZigzag D.nu D.mu ⊗≫
          𝟙 D.obj ◁ (λ_ D.counit).inv := by
          dsimp [ν, μ, e', rightZigzag]; bicategory
      _ = _ := by rw [hB.2.1.2]; dsimp [e']; bicategory
  have key := UnitCommutative.braiding_comp_mul D.mul D.rightUnit D.leftUnit ν μ hz
  have hM : StandardHandle.join D 0 0 = ((α_ D.unit e' (D.unit ≫ e')).hom ≫
      D.unit ◁ ((α_ e' D.unit e').inv ≫ μ ▷ e' ≫ (λ_ e').hom) :
        (D.unit ≫ e') ≫ D.unit ≫ e' ⟶ D.unit ≫ e') := by
    dsimp [StandardHandle.join, StandardHandle.surfaceAdd, StandardHandle.towerAdd, surface,
      tower, μ, e']
    bicategory
  rw [hM]
  exact key

/-- Two spheres of a standard composite are joined in either order. -/
theorem braiding_comp_joinFirst (hB : D.BiadjointLaw) (hs : List ℕ) :
    (α_ _ _ _).inv ≫
      (Canon.SymmetricMonoidalBicategory.endUnitBraiding (surface D 0) (surface D 0)).hom ▷
          StandardHandle.closed D hs ≫ (α_ _ _ _).hom ≫ StandardHandle.joinFirst D 0 0 hs =
      StandardHandle.joinFirst D 0 0 hs :=
  congrArg (CategoryStruct.comp (α_ (surface D 0) (surface D 0) (StandardHandle.closed D hs)).inv)
    ((congrArg (CategoryStruct.comp _) (Iso.hom_inv_id_assoc _ _)).trans
      ((comp_whiskerRight _ _ _).symm.trans
        (congrArg (· ▷ StandardHandle.closed D hs) (braiding_comp_join D hB))))

end Data

section Models

variable {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)

/-- **In every model two spheres are joined in either order.** -/
theorem paragraph_braiding_comp_joinPara (hs : List ℕ) :
    (α_ _ _ _).inv ≫
      (Canon.SymmetricMonoidalBicategory.endUnitBraiding
        (φ.sentence (closedComponentSentence 0)) (φ.sentence (closedComponentSentence 0))).hom ▷
          φ.sentence (closedStandard hs) ≫ (α_ _ _ _).hom ≫ φ.paragraph (joinPara 0 0 hs) =
      φ.paragraph (joinPara 0 0 hs) := by
  have h : ∀ (S S' C C' T T' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit)
      (P : S ≫ S ≫ C ⟶ T) (P' : S' ≫ S' ≫ C' ⟶ T'), S = S' → C = C' → T = T' → HEq P P' →
      (α_ _ _ _).inv ≫ (Canon.SymmetricMonoidalBicategory.endUnitBraiding S' S').hom ▷ C' ≫
          (α_ _ _ _).hom ≫ P' = P' →
        (α_ _ _ _).inv ≫ (Canon.SymmetricMonoidalBicategory.endUnitBraiding S S).hom ▷ C ≫
          (α_ _ _ _).hom ≫ P = P := by
    rintro S _ C _ T _ P P' rfl rfl rfl hP e
    obtain rfl := eq_of_heq hP
    exact e
  let D := dataOfModel φ
  exact h _ _ _ _ _ _ _ _ ((Push.sentence_eq_value _).trans (sentence_closedComponent D 0))
    ((Push.sentence_eq_value _).trans (value_closedStandard D hs))
    ((Push.sentence_eq_value _).trans (value_closedStandard D ((0 + 0) :: hs)))
    ((paragraph_heq_dataValue φ _).trans (dataValue_joinPara_heq D 0 0 hs).1)
    (braiding_comp_joinFirst D (biadjointLaw_of_isRibbon (isAnomalyFree_dataOfModel φ).1.1) hs)

end Models

section Exchange

open StandardAction Componentwise
open TwoBordism (Class)
open scoped Manifold ContDiff

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}

/-- An exchange of the first two factors, read along an isomorphism of the rest. -/
theorem swapHead_between {E : Type*} [Category E] [MonoidalCategory E] [SymmetricCategory E]
    (a b : E) {R S : E} (e : R ≅ S) :
    CategoryStruct.comp (MonoidalCategory.whiskerLeft a (MonoidalCategory.whiskerLeft b e.inv))
        (CategoryStruct.comp
          (CategoryStruct.comp (swapHead a b R) (MonoidalCategory.whiskerLeft b (𝟙 _)))
          (MonoidalCategory.whiskerLeft b (MonoidalCategory.whiskerLeft a e.hom))) =
      swapHead a b S := by
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, swapHead_natural_assoc]
  simp [← MonoidalCategory.whiskerLeft_comp]

/-- The exchange of the first two of the components is a diffeomorphism whose value is the
exchange of the first two factors. -/
theorem exists_map_swapHead (H : IsComponentAction φ₀ φ ρ) (a c : ℕ) (hs : List ℕ) :
    ∃ q : CollarDiffeo (standardBordism φ₀ (a :: c :: hs)) (standardBordism φ₀ (c :: a :: hs)),
      (∀ v, q (glueL (valueBordism φ₀.obj φ₀.hom (closedComponentSentence a))
          (standardBordism φ₀ (c :: hs)) v) =
        glueR (valueBordism φ₀.obj φ₀.hom (closedComponentSentence c))
          (standardBordism φ₀ (a :: hs)) (glueL _ _ v)) ∧
      map H (A := a :: c :: hs) (B := c :: a :: hs) _
          (diffeoClasses.ofDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q)) =
        swapHead (componentValue φ a) (componentValue φ c) (φ.sentence (closedStandard hs)) := by
  let i : Ins a (c :: hs) (c :: a :: hs) := .skip (c := c) .head
  let m : Move (componentMod φ₀) (a :: c :: hs) (c :: a :: hs) := .cons 1 i (Move.id (c :: hs))
  obtain ⟨q, hq, hp⟩ := exists_isLifted_ins φ₀ φ i
  have hval : moveValue φ₀ φ ρ m =
      between φ (A := a :: c :: hs) (i.value (componentValue φ)) := by
    refine (tensor_conj (ρ a 1).hom
      ((Move.id (c :: hs)).value (componentValue φ) fun h g => (ρ h g).hom)
      (i.value (componentValue φ)) (prodIso φ (c :: hs)) (prodIso φ (c :: hs))
      (prodIso φ (c :: a :: hs))).trans ?_
    refine (congrArg₂ (fun (u : componentValue φ a ⟶ componentValue φ a)
      (v : φ.sentence (closedStandard (c :: hs)) ⟶ φ.sentence (closedStandard (c :: hs))) =>
      CategoryStruct.comp (CategoryStruct.comp
        (u ▷ φ.sentence (closedStandard (c :: hs))) (componentValue φ a ◁ v))
        (CategoryStruct.comp (componentValue φ a ◁ (prodIso φ (c :: hs)).inv)
          (CategoryStruct.comp (i.value (componentValue φ)) (prodIso φ (c :: a :: hs)).hom)))
      (congrArg Iso.hom (map_one (ρ a)) :) (moveValue_id (ρ := ρ) (c :: hs))).trans ?_
    refine (congrArg (CategoryStruct.comp · _) ?_).trans (Category.id_comp _)
    exact (congrArg₂ CategoryStruct.comp (id_whiskerRight _ _) (whiskerLeft_id _ _)).trans
      (Category.id_comp _)
  have hc : collarDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q) = q :=
    CollarDiffeo.ext fun z => by
      show (surfaceEquiv _).symm (surfaceDiffeo q (surfaceEquiv _ z)) = q z
      simp [surfaceDiffeo]
  refine ⟨q, hp, ?_⟩
  rw [map_eq_of_isLifted H (A := a :: c :: hs) (B := c :: a :: hs)
    (diffeoClasses.ofDiffeo _ _) (m := m) (hval ▸ hq)
    ((toClass_ofDiffeo _ _).trans (congrArg _ hc)), hval]
  exact swapHead_between (componentValue φ a) (componentValue φ c) (prodIso φ hs)

/-- A diffeomorphism which takes the first component into the rest is not homotopic to the
identity. -/
theorem not_homotopic_id_surfaceDiffeo {h : ℕ} {A : List ℕ}
    (hS : Surface.IsOfType (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier h 0 0)
    {q : CollarDiffeo (standardBordism φ₀ (h :: A)) (standardBordism φ₀ (h :: A))}
    (hq : ∀ v, q (glueL _ _ v) ∈ Set.range
      (glueR (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)) (standardBordism φ₀ A))) :
    ¬((surfaceDiffeo q).toHomeomorph : C((standardSurface φ₀ (h :: A)).carrier,
      (standardSurface φ₀ (h :: A)).carrier)).Homotopic (ContinuousMap.id _) := by
  intro hh
  have := hS.connectedSpace
  obtain ⟨v⟩ := (inferInstance :
    Nonempty (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier)
  obtain ⟨u, hu⟩ := hq v
  have hz : surfaceDiffeo q (surfaceEquiv _ (glueL _ _ v)) ∈
      surfaceEquiv (standardBordism φ₀ (h :: A)) '' Set.range
        (glueR (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)) (standardBordism φ₀ A)) :=
    ⟨_, ⟨u, rfl⟩, (congrArg (surfaceEquiv _) hu).trans (congrArg (fun z => surfaceEquiv _ (q z))
      ((surfaceEquiv _).symm_apply_apply _).symm)⟩
  obtain ⟨_, ⟨u', rfl⟩, hu'⟩ := mem_of_homotopic hh
    ⟨(surfaceEquiv (standardBordism φ₀ (h :: A))).toHomeomorph.isClosed_image.2
      (isClopen_range_glueR _ _).1,
      (surfaceEquiv (standardBordism φ₀ (h :: A))).toHomeomorph.isOpen_image.2
        (isClopen_range_glueR _ _).2⟩ hz
  exact glueL_ne_glueR _ _ v u'
    ((surfaceEquiv (standardBordism φ₀ (h :: A))).injective hu'.symm)

/-- A translation of a handle to itself which moves a component moves a foot. -/
theorem exists_foot_moved {L M : ClosedOrientedManifold 2} {x : L ⟶ M} {W : BordismB L M}
    {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {γ : C(Circle, M.carrier)}
    (hxW : x = Hom.mk W) (hW : Handle.IsBeltAt W d γ)
    {s : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier} {hs : L.orientation.Preserves L.orientation s}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier} {hg : M.orientation.Preserves M.orientation g}
    (h : CategoryStruct.comp x (Hom.ofDiffeo g hg) =
      CategoryStruct.comp (X := L) (Hom.ofDiffeo s hs) x)
    (hgi : (g.toHomeomorph : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id M.carrier))
    (hs' : ¬(s.toHomeomorph : C(L.carrier, L.carrier)).Homotopic (ContinuousMap.id _)) :
    ∃ b, s (d b 0) ∉ connectedComponent (d b 0) := by
  subst hxW
  exact (hW.homotopic_id_or_exchange h hgi).elim (fun h => absurd h hs')
    fun hex => ⟨true, (hex true).2.1⟩

/-- **The exchange of two spheres which a join joins** translates the join to itself with the
identity after it, moves a foot and passes its value. -/
theorem exchange_join (H : IsComponentAction φ₀ φ ρ) {hs : List ℕ}
    {γ : C(Circle, (standardSurface φ₀ (Cell.join 0 0 hs).tgt).carrier)}
    (hp : Surgery.IsBelt (Cell.cls φ₀ (.join 0 0 hs)) γ)
    {W : BordismB (standardSurface φ₀ (Cell.join 0 0 hs).src)
      (standardSurface φ₀ (Cell.join 0 0 hs).tgt)}
    {d : Bool → EuclideanSpace ℝ (Fin 2) → (standardSurface φ₀ (Cell.join 0 0 hs).src).carrier}
    (hxW : Cell.cls φ₀ (.join 0 0 hs) = Hom.mk W) (hW : Handle.IsBeltAt W d γ) :
    ∃ s hs' t ht, (Surgery.Piece.one γ hp).IsTranslate s hs' t ht (Surgery.Piece.one γ hp) ∧
      (t.toHomeomorph : C((standardSurface φ₀ (Cell.join 0 0 hs).tgt).carrier,
        (standardSurface φ₀ (Cell.join 0 0 hs).tgt).carrier)).Homotopic (ContinuousMap.id _) ∧
      (∃ b, s (d b 0) ∉ connectedComponent (d b 0)) ∧
      CategoryStruct.comp (map H (A := 0 :: 0 :: hs) (B := 0 :: 0 :: hs) _
          (diffeoClasses.ofDiffeo s hs')) (φ.paragraph (joinPara 0 0 hs)) =
        φ.paragraph (joinPara 0 0 hs) := by
  obtain ⟨q, hq, hval⟩ := exists_map_swapHead H 0 0 hs
  have hjoin : CategoryStruct.comp (map H (A := 0 :: 0 :: hs) (B := 0 :: 0 :: hs) _
      (diffeoClasses.ofDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q)))
      (φ.paragraph (joinPara 0 0 hs)) = φ.paragraph (joinPara 0 0 hs) := by
    rw [hval]
    refine Eq.trans ?_ (paragraph_braiding_comp_joinPara φ hs)
    exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
  obtain ⟨p, hp₁, hp₂⟩ := isLifted_map_ofDiffeo H (A := 0 :: 0 :: hs) (B := 0 :: 0 :: hs)
    (surfaceDiffeo q) (preserves_surfaceDiffeo q)
  have hcomm : CategoryStruct.comp (Cell.cls φ₀ (.join 0 0 hs))
        (Hom.ofDiffeo (Diffeomorph.refl _ (standardSurface φ₀ (Cell.join 0 0 hs).tgt).carrier ∞)
          (Manifold.Orientation.Preserves.id _)) =
      CategoryStruct.comp (X := standardSurface φ₀ (0 :: 0 :: hs))
        (Hom.ofDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q))
        (Cell.cls φ₀ (.join 0 0 hs)) := by
    refine (congrArg (CategoryStruct.comp _) (Hom.ofDiffeo_refl _)).trans
      ((Category.comp_id _).trans (toClass_injective ?_))
    refine Eq.trans ?_ (toClass_comp _ _).symm
    refine (Cell.toClass_cls φ₀ (.join 0 0 hs)).trans (Eq.trans ?_ (congrArg₂ Class.vcomp
      (hp₂.trans (toClass_ofDiffeo _ _).symm) (Cell.toClass_cls φ₀ (.join 0 0 hs)).symm))
    refine (H.le (seq p (joinPara 0 0 hs)) (joinPara 0 0 hs) ?_).symm.trans
      (evalParagraph_seq _ _ _ _ _ _ _ _)
    exact (evalParagraph_seq _ _ _ _ _ _ _ _).trans
      ((congrArg (CategoryStruct.comp · _) hp₁).trans hjoin)
  exact ⟨surfaceDiffeo q, preserves_surfaceDiffeo q, _, _, ⟨hcomm, rfl, .none, .some (.refl _)⟩,
    .refl _, exists_foot_moved hxW hW hcomm (.refl _)
      (not_homotopic_id_surfaceDiffeo (H.isOfType 0) fun v => ⟨_, (hq v).symm⟩), hjoin⟩

end Exchange

end BordismPresentation.StandardPiece
