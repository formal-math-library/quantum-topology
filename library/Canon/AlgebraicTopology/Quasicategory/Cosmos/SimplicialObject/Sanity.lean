import Canon.AlgebraicTopology.Quasicategory.Cosmos.SimplicialObject
import Canon.Lemmas.ComplementaryLemmas.CatDiagramLimits
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.SingleObj

universe w v u u₁

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace AugmentedSimplexCategory

/-- `Δ⊥` has the extra degeneracy `σ₋₁ : [0] → [-1]`, which `Δ₊` lacks. -/
theorem splitBot_extraDegeneracy :
    Nonempty (toSplitBot.obj (WithInitial.of ⦋0⦌) ⟶ toSplitBot.obj WithInitial.star) ∧
      IsEmpty ((WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ⟶ WithInitial.star) := by
  refine ⟨⟨InducedCategory.homMk (Under.homMk (WithInitial.incl.map (SimplexCategory.σ 0)) ?_)⟩,
    ⟨fun f => (WithInitial.false_of_to_star f).elim⟩⟩
  change @Eq ((⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
  exact Subsingleton.elim _ _

/-- In `Δ⊥` the adjoined point of `[0] ⊕ [1]` is its bottom element `0`. -/
theorem adjoinBot_point :
    (WithInitial.down (adjoinBot.obj (WithInitial.of ⦋1⦌)).hom).toOrderHom 0 = 0 := by
  decide

/-- In `Δ⊤` the adjoined point of `[1] ⊕ [0]` is its top element `2`. -/
theorem adjoinTop_point :
    (WithInitial.down (adjoinTop.obj (WithInitial.of ⦋1⦌)).hom).toOrderHom 0 = Fin.last _ := by
  decide

end AugmentedSimplexCategory

namespace SSet

open AugmentedSimplexCategory

/-- Degenerate case: a diagram in the point `Δ[0]` is unique. -/
theorem Diagram.subsingleton_stdSimplex_zero (J : Type) [SmallCategory J] :
    Subsingleton (Diagram J (Δ[0] : SSet.{u})) :=
  ⟨fun _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- Agreement on nerves: `F ↦ N F` is a bijection from functors `J ⥤ C` to `J`-diagrams in
`N C` (the nerve is fully faithful); for `J = Δ` these are Mathlib's cosimplicial objects. -/
theorem Diagram.bijective_nerveMap (J : Type) [SmallCategory J] (C : Type u) [Category.{u} C] :
    Function.Bijective (fun F : AsSmall.{u} J ⥤ C => (nerveMap F : Diagram J (nerve C))) :=
  ((Cat.Hom.equivFunctor _ _).symm.trans
    (nerveFunctor.fullyfaithful.homEquiv (X := Cat.of (AsSmall.{u} J)) (Y := Cat.of C))).bijective

variable {A : SSet.{u}}

/-- A cosimplicial object admitting a splitting admits a coaugmentation. -/
theorem CosimplicialDiagram.admitsCoaugmentation_of_admitsSplitting (X : CosimplicialDiagram A)
    (h : X.AdmitsSplitting) : X.AdmitsCoaugmentation := by
  obtain ⟨e, he⟩ := h
  exact ⟨Diagram.restrict toSplitBot e, he⟩

/-- A constant cosimplicial object admits a splitting (the constant split diagram). -/
theorem CosimplicialDiagram.admitsSplitting_const (d : Diagram (Discrete PUnit) A) :
    CosimplicialDiagram.AdmitsSplitting
      (Diagram.restrict ((Functor.const SimplexCategory).obj ⟨⟨⟩⟩) d) :=
  ⟨Diagram.restrict ((Functor.const SplitBot).obj ⟨⟨⟩⟩) d, rfl⟩

/-- No map `h : m ⟶ [0]` in `Δ` equalises `δ⁰, δ¹ : [0] ⟶ [1]` (they differ at the vertex `0`),
stated up to the identifications `a = [0]` and `[1] = b`. -/
theorem CosimplicialDiagram.false_of_comp_δ_zero_eq_comp_δ_one {m a b : SimplexCategory}
    (p : a = ⦋0⦌) (q : ⦋1⦌ = b) (h : m ⟶ a)
    (H : h ≫ eqToHom p ≫ SimplexCategory.δ 0 ≫ eqToHom q =
      h ≫ eqToHom p ≫ SimplexCategory.δ 1 ≫ eqToHom q) : False := by
  subst p q
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at H
  have := congrArg (fun f => (SimplexCategory.Hom.toOrderHom f) 0) H
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at this
  revert this
  generalize (SimplexCategory.Hom.toOrderHom h) 0 = x
  fin_cases x
  decide

/-- Non-instance: the nerve of the identity of `Δ` admits no coaugmentation. A lift is `N G` with
`G : Δ₊ ⥤ Δ` restricting to the identity; then `G(!) : G[-1] ⟶ [0]` would equalise `δ⁰` and
`δ¹`. -/
theorem CosimplicialDiagram.not_admitsCoaugmentation_id :
    ¬ CosimplicialDiagram.AdmitsCoaugmentation
      (nerveMap (AsSmall.down : AsSmall.{0} SimplexCategory ⥤ SimplexCategory)) := by
  rintro ⟨e, he⟩
  obtain ⟨G, rfl⟩ := (Diagram.bijective_nerveMap AugmentedSimplexCategory SimplexCategory).2 e
  have hF : (AsSmall.down ⋙ inclusion ⋙ AsSmall.up) ⋙ G = AsSmall.down :=
    (Diagram.bijective_nerveMap SimplexCategory SimplexCategory).1 he
  let x0 : AsSmall.{0} SimplexCategory := AsSmall.up.obj ⦋0⦌
  let x1 : AsSmall.{0} SimplexCategory := AsSmall.up.obj ⦋1⦌
  have hcomm : ∀ i : Fin 2,
      G.map (AsSmall.up.map (WithInitial.homTo ⦋0⦌)) ≫
        ((AsSmall.down ⋙ inclusion ⋙ AsSmall.up) ⋙ G).map (X := x0) (Y := x1)
          (AsSmall.up.map (SimplexCategory.δ i))
      = G.map (AsSmall.up.map (WithInitial.homTo ⦋1⦌)) := fun i =>
    (G.map_comp _ _).symm.trans (congrArg G.map (ULift.ext _ _ rfl))
  have h0 := hcomm 0
  have h1 := hcomm 1
  rw [Functor.congr_hom hF] at h0 h1
  exact false_of_comp_δ_zero_eq_comp_δ_one _ _ _ (h0.trans h1.symm)

/-- For the nerve of an augmented cosimplicial object `Y` in a category, the leg of the canonical
cone at `[n]` is the 1-simplex `Y(! : [-1] → [n])`. -/
theorem CoaugmentedDiagram.canonicalCone_leg_nerve {C : Type u} [Category.{u} C]
    (Y : AsSmall.{u} AugmentedSimplexCategory ⥤ C) (n : SimplexCategory) :
    (CoaugmentedDiagram.canonicalCone (nerveMap Y)).leg n =
      ComposableArrows.mk₁ (Y.map (AsSmall.up.map (WithInitial.homTo n))) :=
  nerveMap_app_mk₁ Y _

/-- Degenerate case: a cone over the empty diagram is determined by its summit. -/
theorem Diagram.Cone.summit_injective_of_isEmpty {J : Type} [SmallCategory J] [IsEmpty J]
    (d : Diagram J A) : Function.Injective (Diagram.Cone.summit (d := d)) := by
  have ho : ∀ x y : AsSmall.{u} (WithInitial J), x = y := by
    rintro ⟨⟨x⟩ | x⟩ ⟨⟨y⟩ | y⟩ <;> first | rfl | exact (IsEmpty.false ‹_›).elim
  have hh : ∀ (a b : AsSmall.{u} (WithInitial J)) (f g : a ⟶ b), f = g := by
    rintro ⟨a | _⟩ ⟨b | _⟩ f g
    · exact (IsEmpty.false a).elim
    · exact (IsEmpty.false a).elim
    · exact (IsEmpty.false b).elim
    · exact ULift.ext _ _ (Subsingleton.elim _ _)
  have hx : ∀ (n : SimplexCategoryᵒᵖ) (x : (nerve (AsSmall.{u} (WithInitial J))).obj n),
      x = (nerve _).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)) := fun n x =>
    CategoryTheory.Functor.ext (fun _ => ho _ _) (fun _ _ _ => hh _ _ _ _)
  intro c c' h
  apply Subtype.ext
  ext n x
  rw [hx n x]
  exact (NatTrans.naturality_apply c.1 _ _).trans
    ((congrArg _ h).trans (NatTrans.naturality_apply c'.1 _ _).symm)

/-- A cone must lie over its base: the constant diagram at `true` on `WithInitial (Discrete PUnit)`
is not a cone over the constant diagram at `false`. -/
theorem Diagram.not_isConeOver_const :
    ¬ Diagram.IsConeOver
      (nerveMap ((Functor.const (AsSmall.{0} (WithInitial (Discrete PUnit)))).obj
        (⟨true⟩ : Discrete Bool)))
      (nerveMap ((Functor.const (AsSmall.{0} (Discrete PUnit))).obj
        (⟨false⟩ : Discrete Bool))) := by
  intro h
  have e := congrArg (fun e : Diagram (Discrete PUnit) (nerve (Discrete Bool)) =>
    (e.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj ⟨⟨⟩⟩))).obj 0) h
  simp only [Diagram.restrict, NatTrans.comp_app, nerveMap_app_mk₀, Functor.const_obj_obj,
    ComposableArrows.mk₀_obj] at e
  exact absurd (congrArg Discrete.as e) (by decide)

/-- For the nerve of an augmented cosimplicial object `Y` in a category, the canonical cone has
summit `Y[-1]`. -/
theorem CoaugmentedDiagram.canonicalCone_summit_nerve {C : Type u} [Category.{u} C]
    (Y : AsSmall.{u} AugmentedSimplexCategory ⥤ C) :
    (CoaugmentedDiagram.canonicalCone (nerveMap Y)).summit =
      ComposableArrows.mk₀ (Y.obj (AsSmall.up.obj WithInitial.star)) :=
  nerveMap_app_mk₀ Y _

/-- Every horn inclusion `Λ[n, i] ⟶ Δ[n]`, `n ≥ 1`, is an anodyne extension. -/
theorem horn_ι_mem_anodyneExtensions (n : ℕ) [NeZero n] (i : Fin (n + 1)) :
    anodyneExtensions.{u} (horn n i).ι :=
  anodyneExtensions.horn_ι i

/-- `∅ ↪ Δ[0]` is not anodyne: it is itself a Kan fibration (every horn `Λ[n, i]`, `n ≥ 1`, is
non-empty), and a lift `Δ[0] ⟶ ∅` against itself cannot exist. -/
theorem not_anodyneExtensions_bot_ι :
    ¬ anodyneExtensions.{u} (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := by
  intro h
  rw [anodyneExtensions_eq_llp_rlp] at h
  have hf : modelCategoryQuillen.J.{u}.rlp (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := by
    intro X Y f hf
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
    obtain ⟨n, ⟨i⟩⟩ := hf
    refine ⟨fun {t b} sq => ?_⟩
    exact absurd (t.app _ (horn.face i (i.succAbove 0) (Fin.succAbove_ne _ _))).2
      (by simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false,
        not_false_eq_true])
  have sq : CommSq (𝟙 _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (𝟙 _) := ⟨rfl⟩
  have := (h _ hf).sq_hasLift sq
  exact absurd (sq.lift.app _ (stdSimplex.obj₀Equiv.symm 0)).2
    (by simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false,
      not_false_eq_true])

end SSet

namespace CategoryTheory

/-- The identity functor is smothering. -/
theorem Functor.isSmothering_id (C : Type u₁) [Category.{v} C] : (𝟭 C).IsSmothering :=
  ⟨fun x => ⟨x, rfl⟩, inferInstance, inferInstance⟩

/-- A full, conservative functor that misses an object is not smothering. -/
theorem Functor.not_isSmothering_of_not_surjective :
    ¬ (Discrete.functor (fun _ : Unit => (⟨true⟩ : Discrete Bool))).IsSmothering := by
  intro h
  obtain ⟨x, hx⟩ := h.surjective_obj ⟨false⟩
  exact absurd (congrArg Discrete.as hx : true = false) (by decide)

/-- A surjective, conservative functor that is not full is not smothering. -/
theorem Functor.not_isSmothering_of_not_full :
    ¬ (Discrete.functor (fun _ : Bool => (⟨()⟩ : Discrete Unit))).IsSmothering := by
  intro h
  have := h.full
  obtain ⟨f, -⟩ := (Discrete.functor (fun _ : Bool => (⟨()⟩ : Discrete Unit))).map_surjective
    (X := ⟨true⟩) (Y := ⟨false⟩) (𝟙 _)
  exact absurd (Discrete.eq_of_hom f) (by decide)

/-- A surjective full functor inverting the non-invertible `2 ∈ ℕ` is not smothering. -/
theorem Functor.not_isSmothering_of_not_conservative :
    ¬ ((Functor.const (SingleObj ℕ)).obj (⟨()⟩ : Discrete Unit)).IsSmothering := by
  intro h
  have := h.reflectsIsomorphisms
  have : IsIso (((Functor.const (SingleObj ℕ)).obj (⟨()⟩ : Discrete Unit)).map
      (SingleObj.toEnd ℕ 2)) := by
    infer_instance
  have hi : IsIso (SingleObj.toEnd ℕ 2) :=
    isIso_of_reflects_iso _ ((Functor.const (SingleObj ℕ)).obj (⟨()⟩ : Discrete Unit))
  have hu : IsUnit (SingleObj.toEnd ℕ 2) := (isUnit_iff_isIso _).mpr hi
  rw [MulEquiv.isUnit_map, Nat.isUnit_iff] at hu
  omega

/-- A 2-functor is smothering iff it is surjective on objects and smothering on hom-categories. -/
theorem TwoFunctor.isSmothering_iff {C : Type u} [EnrichedCategory Cat.{v, w} C] {D : Type u₁}
    [EnrichedCategory Cat.{v, w} D] (F : TwoFunctor C D) :
    F.IsSmothering ↔ Function.Surjective F.obj ∧ ∀ x y, (F.map x y).toFunctor.IsSmothering :=
  ⟨fun h => ⟨h.surjective_obj, fun x y =>
      ⟨h.surjective_map x y, h.full_map x y, h.conservative_map x y⟩⟩,
    fun h => ⟨h.1, fun x y => (h.2 x y).surjective_obj, fun x y => (h.2 x y).full,
      fun x y => (h.2 x y).reflectsIsomorphisms⟩⟩

/-- The identity 2-functor is smothering. -/
theorem TwoFunctor.isSmothering_id (C : Type u) [EnrichedCategory Cat.{v, w} C] :
    TwoFunctor.IsSmothering (EnrichedFunctor.id Cat.{v, w} C) := by
  rw [TwoFunctor.isSmothering_iff]
  refine ⟨fun x => ⟨x, rfl⟩, fun x y => ?_⟩
  exact Functor.isSmothering_id _

namespace Bicategory

/-- The point `Unit` of the locally discrete bicategory of types. -/
abbrev pt : LocallyDiscrete Type := ⟨Unit⟩

lemma hom_pt_eq {b : LocallyDiscrete Type} (u v : b ⟶ pt) : u = v := by
  cases u; cases v; congr 1; exact ConcreteCategory.hom_ext _ _ (fun _ => Subsingleton.elim _ _)

lemma hom_empty_eq {b : LocallyDiscrete Type} (u v : (⟨Empty⟩ : LocallyDiscrete Type) ⟶ b) :
    u = v := by
  cases u; cases v; congr 1; exact ConcreteCategory.hom_ext _ _ (fun x => x.elim)

lemma nonempty_isKan_of_pt {a b : LocallyDiscrete Type} {k : a ⟶ b} {g : a ⟶ pt}
    (t : RightExtension k g) : Nonempty t.IsKan :=
  ⟨Limits.IsTerminal.ofUniqueHom
    (fun _ => RightExtension.homMk (eqToHom (hom_pt_eq _ _)) (Subsingleton.elim _ _))
    (fun _ _ => CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))⟩

lemma isTwoTerminal_pt : IsTwoTerminal pt := fun x =>
  ⟨⟨(↾(fun _ => ()) : x.as ⟶ Unit).toLoc⟩, fun u u' =>
    ⟨{ default := eqToHom (hom_pt_eq u u'), uniq := fun _ => Subsingleton.elim _ _ }⟩⟩

lemma isDiagramLimit_of_pt {a one : LocallyDiscrete Type} {bang : a ⟶ one} {g : a ⟶ pt}
    (t : RightExtension bang g) (h : IsTwoTerminal one) : t.IsDiagramLimit :=
  ⟨h, nonempty_isKan_of_pt t, fun _ _ _ _ _ _ _ => nonempty_isKan_of_pt _⟩

/-- `! : ∅ ⟶ 1`. -/
abbrev bangE : (⟨Empty⟩ : LocallyDiscrete Type) ⟶ pt := (↾(Empty.elim) : Empty ⟶ Unit).toLoc
/-- The empty diagram `∅ ⟶ Bool`. -/
abbrev emptyB : (⟨Empty⟩ : LocallyDiscrete Type) ⟶ ⟨Bool⟩ := (↾(Empty.elim) : Empty ⟶ Bool).toLoc
/-- `Bool ⟶ 1`. -/
abbrev toPt : (⟨Bool⟩ : LocallyDiscrete Type) ⟶ pt := (↾(fun _ => ()) : Bool ⟶ Unit).toLoc
/-- The cone over the empty diagram with summit `b`. -/
abbrev coneB (b : Bool) : RightExtension bangE emptyB :=
  .mk (↾(fun _ => b) : Unit ⟶ Bool).toLoc (eqToHom (hom_empty_eq _ _))

lemma not_nonempty_isKan (t : RightExtension bangE emptyB) : ¬ Nonempty t.IsKan := by
  rintro ⟨h⟩
  obtain ⟨v, hv⟩ : ∃ v, ConcreteCategory.hom t.extension.as () = v := ⟨_, rfl⟩
  have key := congrArg (fun u : pt ⟶ ⟨Bool⟩ => ConcreteCategory.hom u.as ())
    (LocallyDiscrete.eq_of_hom (h.from (coneB (!v))).left)
  simp only at key
  rw [hv] at key
  cases v <;> exact absurd key (by decide)

/-- Every 1-cell out of the point reflects limits (everything into the point is a limit). -/
theorem reflectsDiagramLimits_of_pt {x : LocallyDiscrete Type} (F : pt ⟶ x) :
    ReflectsDiagramLimits F :=
  fun _ _ _ _ t ht => isDiagramLimit_of_pt t ht.1

/-- `Bool ⟶ 1` does not reflect limits: the empty diagram has no limit in `Bool`. -/
theorem not_reflectsDiagramLimits_toPt : ¬ ReflectsDiagramLimits toPt := fun h =>
  not_nonempty_isKan (coneB true)
    (h bangE emptyB (coneB true) (isDiagramLimit_of_pt _ isTwoTerminal_pt)).2.1

/-- Every endo-1-cell of the point creates limits. -/
theorem createsDiagramLimits_of_pt (F : pt ⟶ pt) : CreatesDiagramLimits F := by
  refine ⟨reflectsDiagramLimits_of_pt F, fun a one bang f s hs => ?_⟩
  refine ⟨RightExtension.mk s.extension (eqToHom (hom_pt_eq _ _)),
    isDiagramLimit_of_pt _ hs.1, ?_⟩
  obtain ⟨h₁⟩ := nonempty_isKan_of_pt
    ((RightExtension.mk s.extension (eqToHom (hom_pt_eq _ _)) :
      RightExtension bang f).whisker F)
  obtain ⟨h₂⟩ := nonempty_isKan_of_pt s
  exact ⟨h₁.uniqueUpToIso h₂⟩

/-- `Bool ⟶ 1` does not create limits: the empty diagram has a limit in `1`, none in `Bool`. -/
theorem not_createsDiagramLimits_toPt : ¬ CreatesDiagramLimits toPt := by
  intro h
  obtain ⟨t, ht, -⟩ :=
    h.lift bangE emptyB ((coneB true).whisker toPt) (isDiagramLimit_of_pt _ isTwoTerminal_pt)
  exact not_nonempty_isKan t ht.2.1

end Bicategory

end CategoryTheory

namespace ComplementaryLemmas.CatDiagramLimits

open Bicategory Limits

section

variable {a c one : Cat.{v, u}} {bang : a ⟶ one} {f : a ⟶ c}

/-- The cones given by the image `t.whisker F` are the images under `F` of those given by `t`. -/
noncomputable def coneOfWhisker (h : IsTwoTerminal one) (t : RightExtension bang f) {x : Cat.{v, u}}
    (F : c ⟶ x) (y : one) :
    coneOf h (t.whisker F) y ≅ F.toFunctor.mapCone (coneOf h t y) :=
  Cone.ext (Iso.refl _) fun j => by
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans ?_ (F.toFunctor.map_comp _ _).symm
    exact congrArg _ (Category.id_comp _)

/-- A right extension `s` of `f ≫ F` is the image under `F` of the one given by a cone `l` over `f`
as soon as one of the cones given by `s` is the image of `l`. -/
noncomputable def whiskerExtOf (h : IsTwoTerminal one) {x : Cat.{v, u}} (F : c ⟶ x)
    (l : Cone f.toFunctor) (s : RightExtension bang (f ≫ F)) (y : one)
    (i : F.toFunctor.mapCone l ≅ coneOf h s y) : (extOf bang l).whisker F ≅ s :=
  let i' : F.toFunctor.obj l.pt ≅ s.extension.toFunctor.obj y := (Cone.forget _).mapIso i
  CostructuredArrow.isoMk (Cat.Hom.isoMk (NatIso.ofComponents
    (fun z => i' ≪≫ s.extension.toFunctor.mapIso (isoOf h y z)) fun {z z'} b => by
      have e : homOf h y z ≫ b = homOf h y z' := hom_eq h _ _
      change F.toFunctor.map (𝟙 l.pt) ≫ i'.hom ≫ s.extension.toFunctor.map (homOf h y z') =
        (i'.hom ≫ s.extension.toFunctor.map (homOf h y z)) ≫ s.extension.toFunctor.map b
      rw [← e, CategoryTheory.Functor.map_id, Functor.map_comp, Category.assoc,
        Category.id_comp])) (Cat.Hom₂.ext (NatTrans.ext (funext fun j => by
      change (i'.hom ≫ s.extension.toFunctor.map (homOf h y (bang.toFunctor.obj j))) ≫
        s.counit.toNatTrans.app j = 𝟙 _ ≫ F.toFunctor.map (l.π.app j)
      rw [Category.id_comp, Category.assoc]
      exact i.hom.w j)))

/-- In the 2-category of categories, a functor reflects limits exactly when it does so in the usual
sense (Mathlib's `ReflectsLimitsOfSize`). -/
theorem reflectsDiagramLimits_iff {x : Cat.{v, u}} (F : c ⟶ x) :
    ReflectsDiagramLimits F ↔ ReflectsLimitsOfSize.{v, u} F.toFunctor := by
  constructor
  · intro hF
    refine ⟨fun {J _} => ⟨fun {K} => ⟨fun {s} hs => ?_⟩⟩⟩
    let h := isTwoTerminal_chosenTerminal.{v, u}
    let bang : Cat.of J ⟶ Cat.chosenTerminal.{v, u} := (h (Cat.of J)).1.some
    let t : RightExtension bang (⟨K⟩ : Cat.of J ⟶ c) := extOf bang s
    have e (y) : coneOf h t y ≅ s := coneOfExtOf (f := (⟨K⟩ : Cat.of J ⟶ c)) h s y
    have ht : t.IsDiagramLimit := hF _ _ _ ((isDiagramLimit_iff h _).2 fun y =>
      ⟨hs.ofIsoLimit (coneOfWhisker h t F y ≪≫
        (Cone.functoriality _ F.toFunctor).mapIso (e y)).symm⟩)
    exact ((isDiagramLimit_iff h t).1 ht ⟨⟨⟨⟩⟩⟩).map fun l => l.ofIsoLimit (e _)
  · intro _ a one bang f t ht
    exact (isDiagramLimit_iff ht.1 t).2 fun y =>
      ((isDiagramLimit_iff ht.1 _).1 ht y).map fun l =>
        isLimitOfReflects F.toFunctor (l.ofIsoLimit (coneOfWhisker ht.1 t F y))

/-- In the 2-category of categories, a functor creates limits exactly when it does so in the usual
sense (Mathlib's `CreatesLimitsOfSize`). -/
theorem createsDiagramLimits_iff {x : Cat.{v, u}} (F : c ⟶ x) :
    CreatesDiagramLimits F ↔ Nonempty (CreatesLimitsOfSize.{v, u} F.toFunctor) := by
  constructor
  · intro hF
    have := (reflectsDiagramLimits_iff F).1 hF.reflects
    refine ⟨⟨fun {J _} => ⟨fun {K} => ⟨fun s hs => Nonempty.some ?_⟩⟩⟩⟩
    let h := isTwoTerminal_chosenTerminal.{v, u}
    let bang : Cat.of J ⟶ Cat.chosenTerminal.{v, u} := (h (Cat.of J)).1.some
    let k : Cat.of J ⟶ c := ⟨K⟩
    let t : RightExtension bang (k ≫ F) := extOf bang s
    have e (y) : coneOf h t y ≅ s := coneOfExtOf (f := k ≫ F) h s y
    obtain ⟨t', -, ⟨i⟩⟩ := hF.lift bang k t
      ((isDiagramLimit_iff h t).2 fun y => ⟨hs.ofIsoLimit (e y).symm⟩)
    exact ⟨⟨coneOf h t' ⟨⟨⟨⟩⟩⟩, (coneOfWhisker h t' F _).symm ≪≫ coneOfIso h i _ ≪≫ e _⟩⟩
  · rintro ⟨hF⟩
    refine ⟨(reflectsDiagramLimits_iff F).2 inferInstance, fun a one bang d s hs => ?_⟩
    obtain ⟨y⟩ := nonempty_obj hs.1
    obtain ⟨l⟩ := (isDiagramLimit_iff hs.1 s).1 hs y
    let K := d.toFunctor
    let l' : Cone K := liftLimit (F := F.toFunctor) l
    have hl' : IsLimit l' := liftedLimitIsLimit l
    exact ⟨extOf bang l', (isDiagramLimit_iff hs.1 _).2 fun z =>
      ⟨hl'.ofIsoLimit (coneOfExtOf hs.1 l' z).symm⟩,
      ⟨whiskerExtOf hs.1 F l' s y (liftedLimitMapsToOriginal l)⟩⟩

end

/-- The forgetful functor from the algebras of a monad, such as that from groups to sets, creates
limits. -/
theorem createsDiagramLimits_forget {C : Type (max u v)} [Category.{v} C] (T : Monad C) :
    CreatesDiagramLimits (T.forget.toCatHom : Cat.of T.Algebra ⟶ Cat.of C) :=
  (createsDiagramLimits_iff _).2 ⟨Monad.forgetCreatesLimits⟩

/-- Equivalences of categories create limits (Proposition 2.4.4 of the book). -/
theorem createsDiagramLimits_of_isEquivalence {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) [F.IsEquivalence] : CreatesDiagramLimits F.toCatHom :=
  (createsDiagramLimits_iff _).2 ⟨F.createsLimitsOfIsEquivalence⟩

/-- The functor from the two-element order `false ≤ true` to the point. -/
abbrev boolToPoint : Cat.of Bool ⟶ Cat.chosenTerminal.{0, 0} :=
  ⟨(Functor.const _).obj ⟨⟨⟨⟩⟩⟩⟩

/-- The functor from the two-element order to the point does not create limits: it does not reflect
them, since `false` is not terminal but its image is. -/
theorem not_createsDiagramLimits_boolToPoint : ¬ CreatesDiagramLimits boolToPoint := fun h => by
  let F : Bool ⥤ Cat.chosenTerminal.{0, 0} := (Functor.const _).obj ⟨⟨⟨⟩⟩⟩
  have : ReflectsLimitsOfSize.{0, 0} F := (reflectsDiagramLimits_iff boolToPoint).1 h.reflects
  have hs : IsLimit (F.mapCone (asEmptyCone false)) :=
    ⟨fun t => homOf isTwoTerminal_chosenTerminal _ _, fun t j => j.as.elim,
      fun t m _ => hom_eq isTwoTerminal_chosenTerminal _ _⟩
  have le : true ≤ false := leOfHom ((isLimitOfReflects F hs).lift (asEmptyCone true))
  exact absurd le (by decide)

/-- The functor from the empty category to the point. -/
abbrev emptyToPoint : Cat.of (Discrete PEmpty.{1}) ⟶ Cat.chosenTerminal.{0, 0} :=
  ⟨(Functor.const _).obj ⟨⟨⟨⟩⟩⟩⟩

/-- The functor from the empty category to the point reflects limits, for want of cones, but does
not create them: the empty diagram has a limit in the point and none in the empty category. -/
theorem not_createsDiagramLimits_emptyToPoint :
    ReflectsDiagramLimits emptyToPoint ∧ ¬ CreatesDiagramLimits emptyToPoint := by
  refine ⟨(reflectsDiagramLimits_iff _).2 ⟨fun {J _} => ⟨fun {K} => ⟨fun {s} _ => s.pt.as.elim⟩⟩⟩,
    fun h => ?_⟩
  let F : Discrete PEmpty.{1} ⥤ Cat.chosenTerminal.{0, 0} := (Functor.const _).obj ⟨⟨⟨⟩⟩⟩
  obtain ⟨hF⟩ := (createsDiagramLimits_iff emptyToPoint).1 h
  have : CreatesLimitsOfSize.{0, 0} F := hF
  let s : Cone (Functor.empty.{0} (Discrete PEmpty.{1}) ⋙ F) :=
    ⟨⟨⟨⟨⟩⟩⟩, ⟨fun j => j.as.elim, fun {j} => j.as.elim⟩⟩
  have hs : IsLimit s :=
    ⟨fun t => homOf isTwoTerminal_chosenTerminal _ _, fun t j => j.as.elim,
      fun t m _ => hom_eq isTwoTerminal_chosenTerminal _ _⟩
  exact (liftLimit hs).pt.as.elim

end ComplementaryLemmas.CatDiagramLimits
