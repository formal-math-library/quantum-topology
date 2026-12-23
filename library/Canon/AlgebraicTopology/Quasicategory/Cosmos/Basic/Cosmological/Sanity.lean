import Canon.AlgebraicTopology.Quasicategory.Cosmos.Arrow.Widening.CheckArrowEvFibration
import Canon.AlgebraicTopology.Quasicategory.Cosmos.Basic.Cosmological

namespace CosmosBasicCosmologicalSanity

universe u

open CategoryTheory Limits SimplicialCategory HomotopicalAlgebra
open SimplicialCategory.QuasiPseudofunctor SimplicialCategory.SimplicialCatWithIsofibrations

/-- The empty category, with objects in `Type (u + 1)` and homs in `Type u`. -/
local instance emptyCategory : Category.{u} PEmpty.{u + 2} where
  Hom a _ := a.elim
  id a := a.elim
  comp {a} := a.elim
  id_comp {a} := a.elim
  comp_id {a} := a.elim
  assoc {a} := a.elim

/-- The empty simplicial category. -/
local instance emptySimplicial : SimplicialCategory PEmpty.{u + 2} where
  Hom a _ := a.elim
  id a := a.elim
  comp a := a.elim
  id_comp a := a.elim
  comp_id a := a.elim
  assoc a := a.elim
  homEquiv {a} := a.elim
  homEquiv_id a := a.elim
  homEquiv_comp {a} := a.elim

/-- Every map of the empty category is an isofibration. -/
local instance emptyFibrations : CategoryWithFibrations PEmpty.{u + 2} := ⟨⊤⟩

/-- An ∞-cosmos is nonempty: the empty product is a cone point. -/
theorem nonempty_of_infinityCosmos {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    [CategoryWithFibrations C] (h : InfinityCosmos C) : Nonempty C := by
  obtain ⟨c, -⟩ := h.exists_product PEmpty.{u + 1} (Discrete.functor PEmpty.elim)
  exact ⟨c.pt⟩

/-- The empty simplicial category is not an ∞-cosmos. -/
theorem not_infinityCosmos_empty : ¬ InfinityCosmos PEmpty.{u + 2} :=
  fun h ↦ (nonempty_of_infinityCosmos h).elim fun a ↦ a.elim

/-- Definition 10.4.8 asks that the codomain be an ∞-cosmos: the identity of the empty simplicial
category is a biequivalence of quasi-categorically enriched categories, and not one whose
codomain is an ∞-cosmos. -/
theorem exists_isBiequivalence_not_isCosmosBiequivalence :
    ∃ (C : Type (u + 1)) (_ : Category.{u} C) (_ : SimplicialCategory C)
      (_ : CategoryWithFibrations C) (G : QuasiPseudofunctor C C),
        G.IsBiequivalence ∧ ¬ G.IsCosmosBiequivalence :=
  ⟨PEmpty.{u + 2}, inferInstance, inferInstance, inferInstance,
    ofEnrichedFunctor (EnrichedFunctor.id SSet.{u} PEmpty.{u + 2}),
    ⟨fun b ↦ b.elim, fun x ↦ x.elim⟩, fun h ↦ not_infinityCosmos_empty h.2.1⟩

/-- A biequivalence into an ∞-cosmos is a biequivalence. -/
theorem isBiequivalence_of_isCosmosBiequivalence {C : Type u} [Category.{u} C]
    [SimplicialCategory C] {D : Type u} [Category.{u} D] [SimplicialCategory D]
    [CategoryWithFibrations D] {G : QuasiPseudofunctor C D} (h : G.IsCosmosBiequivalence) :
    G.IsBiequivalence :=
  h.2.2

/-- Biequivalence of ∞-cosmoi is not reflexive off the ∞-cosmoi: the empty simplicial category
is not biequivalent to itself. -/
theorem exists_not_cosmoBiequivalent_self :
    ∃ X : SimplicialCatWithIsofibrations.{u}, ¬ X.CosmoBiequivalent X :=
  ⟨⟨PEmpty.{u + 2}⟩, fun h ↦ not_infinityCosmos_empty h.1⟩

/-- An ∞-cosmos is biequivalent to itself. -/
theorem cosmoBiequivalent_refl (X : SimplicialCatWithIsofibrations.{u})
    (h : InfinityCosmos X.carrier) : X.CosmoBiequivalent X :=
  ⟨h, h, Relation.EqvGen.refl X⟩

/-- Biequivalence of ∞-cosmoi is symmetric. -/
theorem cosmoBiequivalent_symm {X Y : SimplicialCatWithIsofibrations.{u}}
    (h : X.CosmoBiequivalent Y) : Y.CosmoBiequivalent X :=
  ⟨h.2.1, h.1, Relation.EqvGen.symm _ _ h.2.2⟩

/-- The source's class is a class of ∞-cosmoi: `QCat` with no isofibrations has the simplicial
category of quasi-categories as carrier, so it is biequivalent to quasi-categories as a
quasi-categorically enriched category, but it is not an ∞-cosmos of (∞,1)-categories. -/
theorem exists_not_isCosmosOfInfinityOneCategories :
    ∃ X : SimplicialCatWithIsofibrations.{u},
      (∃ _ : IsQuasicategoricallyEnriched X.carrier,
        (⟨X.carrier⟩ : QuasiCategoricallyEnrichedCat.{u}).Biequivalent
          QuasiCategoricallyEnrichedCat.qcat) ∧
      ¬ X.IsCosmosOfInfinityOneCategories := by
  refine ⟨@SimplicialCatWithIsofibrations.mk SSet.QCat.{u} _ _ ⟨⊥⟩,
    ⟨inferInstanceAs (IsQuasicategoricallyEnriched SSet.QCat.{u}), Relation.EqvGen.refl _⟩, ?_⟩
  intro h
  exact (@InfinityCosmos.fibration_of_isIso _ _ _ _ h.1 SSet.QCat.point.{u} SSet.QCat.point.{u}
    (𝟙 _) (IsIso.id _)).mem

/-- An ∞-cosmos of (∞,1)-categories is an ∞-cosmos. -/
theorem infinityCosmos_of_isCosmosOfInfinityOneCategories {X : SimplicialCatWithIsofibrations.{u}}
    (h : X.IsCosmosOfInfinityOneCategories) : InfinityCosmos X.carrier :=
  h.1

/-- An ∞-cosmos of (∞, 1)-categories has a terminal object. So the quasi-categories without the
terminal ones, which are biequivalent to all of them, are no such ∞-cosmos. -/
theorem exists_isTerminal_of_isCosmosOfInfinityOneCategories
    {X : SimplicialCatWithIsofibrations.{u}} (h : X.IsCosmosOfInfinityOneCategories) :
    ∃ t : X.carrier, Nonempty (IsTerminal t) := by
  obtain ⟨c, hc⟩ := h.1.exists_product PEmpty.{u + 1} (Discrete.functor PEmpty.elim)
  have : IsEmpty (Discrete PEmpty.{u + 1}) := ⟨fun j ↦ j.as.elim⟩
  exact ⟨c.pt, ⟨isLimitEquivIsTerminalOfIsEmpty _ c hc.isLimit.some⟩⟩

/-- The underlying simplicial category of `qcatCosmos` is that of `qcat`. -/
theorem qcatCosmos_carrier : qcatCosmos.{u}.carrier = SSet.QCat.{u} := rfl

/-! ### A domain that is no ∞-cosmos

The simplicial set `tuples` has one simplex on every tuple of booleans. Maps extend to it along
monomorphisms, so all maps into it are equivalent, but it has more than one endomorphism. As the
only object of a simplicial category it is equivalent to the terminal objects, which form an
∞-cosmos. -/

section Domain

open MonoidalCategory Opposite Simplicial

/-- The simplicial set with one simplex on every tuple of booleans. -/
def tuples : SSet.{0} where
  obj p := Fin (p.unop.len + 1) → Bool
  map f := TypeCat.ofHom fun s ↦ s ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A map from a simplicial subset to `tuples` extends, as it is given by labels of the vertices. -/
theorem injective_tuples : Injective tuples where
  factors {X Y} g i hi := by
    classical
    let φ (y : Y _⦋0⦌) : Bool :=
      if h : ∃ x, i.app (op ⦋0⦌) x = y then g.app (op ⦋0⦌) h.choose 0 else false
    have hφ x : φ (i.app (op ⦋0⦌) x) = g.app (op ⦋0⦌) x 0 := by
      have h : ∃ x', i.app (op ⦋0⦌) x' = i.app (op ⦋0⦌) x := ⟨x, rfl⟩
      have hi' := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 hi (op ⦋0⦌))
      simp only [φ, dif_pos h]
      rw [hi' h.choose_spec]
    refine ⟨{ app := fun p ↦ TypeCat.ofHom fun y k ↦
                φ (Y.map (SimplexCategory.const ⦋0⦌ p.unop k).op y), naturality := ?_ }, ?_⟩
    · intro p q f
      ext y
      funext k
      change φ (Y.map _ (Y.map f y)) = φ (Y.map _ y)
      rw [← Functor.map_comp_apply]
      rfl
    · ext p x
      funext k
      change φ (Y.map _ (i.app p x)) = g.app p x k
      rw [← NatTrans.naturality_apply, hφ, NatTrans.naturality_apply]
      rfl

/-- Maps extend to the simplicial set of maps into `X`, if they do to `X`. -/
theorem injective_ihom (A X : SSet.{0}) [Injective X] : Injective ((ihom A).obj X) := by
  have : (tensorLeft A).PreservesMonomorphisms := ⟨fun f hf ↦ by
    rw [NatTrans.mono_iff_mono_app] at hf ⊢
    intro n
    rw [mono_iff_injective]
    have h := (mono_iff_injective _).1 (hf n)
    rintro ⟨a, x⟩ ⟨b, y⟩ e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    exact Prod.ext e₁ (h e₂)⟩
  exact Injective.injective_of_adjoint (ihom.adjunction A) X

/-- A simplicial set to which all maps extend is a quasi-category. -/
theorem quasicategory_of_injective (X : SSet.{0}) [Injective X] : SSet.Quasicategory X :=
  ⟨fun _ i σ _ _ ↦ ⟨Injective.factorThru σ Λ[_, i].ι, (Injective.comp_factorThru _ _).symm⟩⟩

/-- The map from two points to `X` that is given by two vertices. -/
def twoPoints (X : SSet.{0}) (v : Bool → X _⦋0⦌) :
    ({ obj := fun _ ↦ Bool, map := fun _ ↦ 𝟙 _ } : SSet.{0}) ⟶ X where
  app p := TypeCat.ofHom fun t ↦ X.map (SimplexCategory.const p.unop ⦋0⦌ 0).op (v t)
  naturality p q f := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    change X.map _ (v t) = X.map f (X.map _ _)
    rw [← Functor.map_comp_apply]
    rfl

/-- The map takes the given values. -/
theorem twoPoints_zero (X : SSet.{0}) (v : Bool → X _⦋0⦌) (t : Bool) :
    (twoPoints X v).app (op ⦋0⦌) t = v t := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (v t) = v t
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    congrArg Quiver.Hom.op (SimplexCategory.isTerminalZero.hom_ext _ _), Functor.map_id_apply]

/-- Any two vertices of a simplicial set to which all maps extend are equivalent. -/
theorem vertexIso_of_injective (X : SSet.{0}) [Injective X] (a b : X _⦋0⦌) :
    SSet.VertexIso X a b := by
  let i := twoPoints SSet.coherentIso.{0} fun t ↦
    bif t then SSet.coherentIso.x₁ else SSet.coherentIso.x₀
  have hi : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro s t h
    have h' := congrArg (fun f : SSet.coherentIso.{0}.obj n ↦
      (Functor.obj f (0 : Fin (n.unop.len + 1))).as.down) h
    cases s <;> cases t
    exacts [rfl, h', h', rfl]
  obtain ⟨h, hh⟩ := Injective.factors (twoPoints X fun t ↦ bif t then b else a) i
  have key (t : Bool) : h.app (op ⦋0⦌)
      (bif t then SSet.coherentIso.x₁ else SSet.coherentIso.x₀) = bif t then b else a := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hh (op ⦋0⦌)) t
    change h.app (op ⦋0⦌) (i.app (op ⦋0⦌) t) = _ at this
    rwa [twoPoints_zero, twoPoints_zero] at this
  have r : SSet.VertexIso X (h.app _ SSet.coherentIso.x₀) (h.app _ SSet.coherentIso.x₁) :=
    ⟨(SSet.hoFunctor.map h).toFunctor.mapIso
      ((SSet.nerveToHomotopyCategory WalkingIso.{0}).mapIso WalkingIso.iso)⟩
  have h₀ := key false
  have h₁ := key true
  simp only [cond_false, cond_true] at h₀ h₁
  rwa [h₀, h₁] at r

/-- The simplicial category with the only object `tuples`. -/
abbrev OneObject := ObjectProperty.FullSubcategory fun X : SSet.{0} ↦ X = tuples

/-- The simplicial category of the terminal simplicial sets. -/
abbrev Terminals := ObjectProperty.FullSubcategory fun X : SSet.{0} ↦ Nonempty (IsTerminal X)

/-- Every map of terminal simplicial sets is an isofibration. -/
local instance terminalsFibrations : CategoryWithFibrations Terminals := ⟨⊤⟩

/-- There is one map between two terminal simplicial sets, in each dimension. -/
noncomputable def isTerminalHom (x y : Terminals) : IsTerminal (sHom x y) :=
  (IsTerminal.ofUniqueHom (fun _ ↦ MonoidalClosed.curry (y.2.some.from _)) fun _ _ ↦
    MonoidalClosed.uncurry_injective (y.2.some.hom_ext _ _) :
      IsTerminal ((ihom x.obj).obj y.obj))

/-- All objects are terminal. -/
noncomputable def isTerminalObject (y : Terminals) : IsTerminal y :=
  IsTerminal.ofUniqueHom (fun _ ↦ ObjectProperty.homMk (y.2.some.from _))
    fun _ _ ↦ ObjectProperty.hom_ext _ (y.2.some.hom_ext _ _)

/-- The point. -/
def point : Terminals := ⟨Δ[0], ⟨SSet.stdSimplex.isTerminalObj₀⟩⟩

/-- A cone of terminal objects is an enriched limit. -/
theorem isEnrichedLimit {I : Type*} [Category I] {F : I ⥤ Terminals} (c : Cone F) :
    IsEnrichedLimit c :=
  have h {E : Type 1} [Category.{0} E] {F : I ⥤ E} (c : Cone F) (h : IsTerminal c.pt)
      (h' : ∀ i, IsTerminal (F.obj i)) : Nonempty (IsLimit c) :=
    ⟨{ lift := fun _ ↦ h.from _
       fac := fun _ i ↦ (h' i).hom_ext _ _
       uniq := fun _ _ _ ↦ h.hom_ext _ _ }⟩
  ⟨h c (isTerminalObject _) fun _ ↦ isTerminalObject _,
    fun x ↦ h _ (isTerminalHom x c.pt) fun i ↦ isTerminalHom x (F.obj i)⟩

/-- The terminal simplicial sets form an ∞-cosmos. -/
theorem infinityCosmos_terminals : InfinityCosmos Terminals :=
  have cone {I : Type} [SmallCategory I] (F : I ⥤ Terminals) : ∃ c : Cone F, IsEnrichedLimit c :=
    ⟨⟨point, { app := fun _ ↦ (isTerminalObject _).from _
               naturality := fun _ _ _ ↦ (isTerminalObject _).hom_ext _ _ }⟩, isEnrichedLimit _⟩
  have fib {A B : Terminals} (p : A ⟶ B) : Fibration p := ⟨trivial⟩
  { quasicategory := fun x y ↦
      ⟨fun _ _ _ _ _ ↦ ⟨(isTerminalHom x y).from _, (isTerminalHom x y).hom_ext _ _⟩⟩
    nonempty_cotensor := fun K T ↦ ⟨ArrowCheck.terminalCotensor (fun X ↦ isTerminalHom X T) K⟩
    exists_product := fun _ F ↦ cone F
    exists_pullback := fun F _ ↦ cone F
    exists_tower := fun F _ ↦ cone F
    fibration_of_isIso := fun f _ ↦ fib f
    fibration_of_isTerminal := fun f _ ↦ fib f
    comp := ⟨fun _ _ _ _ ↦ trivial⟩
    product := fun _ ↦ ⟨by intros; exact True.intro⟩
    baseChange := ⟨fun _ _ ↦ trivial⟩
    tower := fun _ _ _ _ ↦ fib _
    leibniz := by intros; exact fib _
    fun_fibration := fun X A B p _ ↦ by
      have : IsIso (eHomWhiskerLeft SSet X p) :=
        ⟨(isTerminalHom X A).from _, (isTerminalHom X A).hom_ext _ _,
          (isTerminalHom X B).hom_ext _ _⟩
      intro _ _ i _
      infer_instance }

/-- The only map to the point. -/
noncomputable def toPoint : QuasiPseudofunctor OneObject Terminals :=
  ofEnrichedFunctor
    { obj := fun _ ↦ point
      map := fun _ _ ↦ (isTerminalHom point point).from _
      map_id := fun _ ↦ (isTerminalHom point point).hom_ext _ _
      map_comp := fun _ _ _ ↦ (isTerminalHom point point).hom_ext _ _ }

/-- Only the codomain of a biequivalence has to be an ∞-cosmos (Remark 10.4.9): the simplicial
category with the only object `tuples` is biequivalent to the terminal simplicial sets, and it has
no terminal object. -/
theorem isCosmosBiequivalence_toPoint :
    toPoint.IsCosmosBiequivalence ∧ ∀ _ : CategoryWithFibrations OneObject,
      ¬ InfinityCosmos OneObject := by
  have := injective_tuples
  have hJ := injective_ihom tuples tuples
  refine ⟨⟨⟨?_⟩, infinityCosmos_terminals, ?_, ?_⟩, fun _ _ ↦ ?_⟩
  · rintro ⟨x, rfl⟩ ⟨y, rfl⟩
    exact quasicategory_of_injective ((ihom tuples).obj tuples)
  · intro b
    refine ⟨⟨tuples, rfl⟩, (isTerminalObject b).from _, (isTerminalObject _).from _, ?_, ?_⟩
    · rw [(isTerminalObject _).hom_ext (_ ≫ _) (𝟙 _)]
      exact ⟨Iso.refl _⟩
    · rw [(isTerminalObject _).hom_ext (_ ≫ _) (𝟙 _)]
      exact ⟨Iso.refl _⟩
  · rintro ⟨x, rfl⟩ ⟨y, rfl⟩
    have := injective_ihom ((ihom tuples).obj tuples) ((ihom tuples).obj tuples)
    refine ⟨SSet.const (homEquiv' (C := SSet.{0}) tuples tuples (𝟙 tuples)),
      vertexIso_of_injective ((ihom ((ihom tuples).obj tuples)).obj ((ihom tuples).obj tuples)) _ _,
      ⟨eqToIso (congrArg (fun k ↦ (SSet.hoFunctor.obj.equiv _).symm
        (homEquiv' (C := SSet.{0}) _ _ k)) ((isTerminalHom point point).hom_ext _ (𝟙 _)))⟩⟩
  · obtain ⟨⟨T, rfl⟩, hT⟩ := ArrowCheck.exists_enrichedTerminal (C := OneObject)
    have h := (ArrowCheck.isTerminal_of_enriched fun X ↦ (hT X).some).hom_ext
      (ObjectProperty.homMk (𝟙 tuples) : (⟨tuples, rfl⟩ : OneObject) ⟶ ⟨tuples, rfl⟩)
      (ObjectProperty.homMk
        { app := fun _ ↦ TypeCat.ofHom fun s k ↦ !(s k), naturality := fun _ _ _ ↦ rfl })
    have h' := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun f ↦ f.hom) h) (op ⦋0⦌))
        (fun _ ↦ true : Fin 1 → Bool)) 0
    exact Bool.noConfusion (h' : true = false)

end Domain

end CosmosBasicCosmologicalSanity
