import Canon.CategoryTheory.SmallObject.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
import Mathlib.Data.ENat.Lattice
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

namespace CategoryTheory

open Limits Opposite MorphismProperty

universe w v u

attribute [local instance] Cardinal.fact_isRegular_aleph0

noncomputable section

section Small

variable {C : Type u} [Category.{v} C]

/-- A `κ`-presentable object is `κ`-small. -/
theorem IsCardinalSmall.of_isCardinalPresentable (X : C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalPresentable X κ] : IsCardinalSmall X κ := by
  intro μ _ hκμ F _
  have : IsCardinalFiltered μ.ord.ToType κ := IsCardinalFiltered.of_le (κ := μ) _ hκμ
  have := (coyoneda.obj (op X)).preservesColimitsOfShape_of_isCardinalAccessible κ μ.ord.ToType
  infer_instance

/-- A `κ`-small object is `κ'`-small for every regular `κ' ≥ κ`. -/
theorem IsCardinalSmall.of_le {X : C} {κ κ' : Cardinal.{w}} [Fact κ.IsRegular]
    [Fact κ'.IsRegular] (h : IsCardinalSmall X κ) (hκ : κ ≤ κ') : IsCardinalSmall X κ' :=
  fun μ _ hμ F _ ↦ h μ (hκ.trans hμ) F

/-- A finitely presentable object is compact. -/
theorem IsCompactObject.of_isFinitelyPresentable (X : C) [IsFinitelyPresentable.{0} X] :
    IsCompactObject X := by
  intro F
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  have := (coyoneda.obj (op X)).preservesColimitsOfShape_of_isCardinalAccessible
    Cardinal.aleph0.{0} ℕ
  infer_instance

end Small

section WithTopChain

variable (κ : Cardinal.{w}) [hκ : Fact κ.IsRegular]

/-- The chain `κ ⥤ WithTop κ` of the inclusion. -/
abbrev topChain : κ.ord.ToType ⥤ WithTop κ.ord.ToType :=
  (WithTop.coe_mono (α := κ.ord.ToType)).functor

instance : (topChain κ).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨{
    desc s := homOfLE (by
      have hs : ∀ c < m, (c : WithTop κ.ord.ToType) ≤ s.pt := fun c hc ↦ leOfHom (s.ι.app ⟨c, hc⟩)
      generalize s.pt = p at hs ⊢
      induction p using WithTop.recTopCoe with
      | top => exact le_top
      | coe t =>
        refine WithTop.coe_le_coe.2 (not_lt.1 fun htm ↦ ?_)
        obtain ⟨c, htc, hcm⟩ := (not_covBy_iff htm).1 (hm.isSuccPrelimit t)
        exact absurd (WithTop.coe_le_coe.1 (hs c hcm)) (not_le.2 htc))
    fac _ _ := Subsingleton.elim _ _
    uniq _ _ _ := Subsingleton.elim _ _ }⟩

/-- The cocone of `topChain κ` with vertex `⊤`. -/
def topCocone : Cocone (topChain κ) where
  pt := ⊤
  ι := { app _ := homOfLE le_top, naturality _ _ _ := Subsingleton.elim _ _ }

/-- `⊤` is the colimit of `topChain κ`. -/
def isColimitTopCocone : IsColimit (topCocone κ) where
  desc s := homOfLE (by
    have := Cardinal.noMaxOrder hκ.out.aleph0_le
    have hs : ∀ c : κ.ord.ToType, (c : WithTop κ.ord.ToType) ≤ s.pt := fun c ↦ leOfHom (s.ι.app c)
    generalize s.pt = p at hs ⊢
    induction p using WithTop.recTopCoe with
    | top => exact le_top
    | coe t =>
      obtain ⟨c, hc⟩ := exists_gt t
      exact absurd (WithTop.coe_le_coe.1 (hs c)) (not_le.2 hc))
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- The top of `WithTop κ` is not `κ`-small: it is the colimit of the continuous `κ`-chain
`κ ⊆ WithTop κ` but has no map to any stage. -/
theorem not_isCardinalSmall_top : ¬ IsCardinalSmall (⊤ : WithTop κ.ord.ToType) κ := by
  intro h
  have := h κ le_rfl (topChain κ)
  have hc := isColimitOfPreserves (coyoneda.obj (op (⊤ : WithTop κ.ord.ToType)))
    (isColimitTopCocone κ)
  obtain ⟨c, y, -⟩ := Types.jointly_surjective_of_isColimit hc (𝟙 (⊤ : WithTop κ.ord.ToType))
  exact absurd (leOfHom y) (not_le.2 (WithTop.coe_lt_top c))

end WithTopChain

section ENat

/-- The chain `0 ⟶ 1 ⟶ 2 ⟶ ⋯` in `ℕ∞`. -/
abbrev natChain : ℕ ⥤ ℕ∞ := (Nat.mono_cast : Monotone (Nat.cast : ℕ → ℕ∞)).functor

/-- The cocone of `natChain` with vertex `⊤`. -/
def natTopCocone : Cocone natChain where
  pt := ⊤
  ι := { app _ := homOfLE le_top, naturality _ _ _ := Subsingleton.elim _ _ }

/-- `⊤` is the colimit of `0 ⟶ 1 ⟶ 2 ⟶ ⋯` in `ℕ∞`. -/
def isColimitNatTopCocone : IsColimit natTopCocone where
  desc s := homOfLE
    (ENat.forall_natCast_le_iff_le.1 fun a _ ↦ leOfHom (s.ι.app a))
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

/-- `⊤ : ℕ∞` is not compact: `Hom(⊤, -)` does not preserve `colim n = ⊤`. -/
theorem not_isCompactObject_top : ¬ IsCompactObject (⊤ : ℕ∞) := by
  intro h
  have := h natChain
  have hc := isColimitOfPreserves (coyoneda.obj (op (⊤ : ℕ∞))) isColimitNatTopCocone
  obtain ⟨n, y, -⟩ := Types.jointly_surjective_of_isColimit hc (𝟙 (⊤ : ℕ∞))
  exact absurd (leOfHom y) (not_le.2 (WithTop.natCast_lt_top n))

/-- `0 : ℕ∞` is compact. -/
theorem isCompactObject_zero : IsCompactObject (0 : ℕ∞) := by
  intro F
  constructor
  intro c _
  exact ⟨{
    desc s := TypeCat.ofHom fun _ ↦ s.ι.app 0 (homOfLE zero_le)
    fac s n := ConcreteCategory.hom_ext _ _ fun x ↦ by
      have := types_congr_hom (s.w (homOfLE (Nat.zero_le n))) (homOfLE zero_le)
      exact this.symm.trans (congrArg (fun y ↦ s.ι.app n y)
        (Subsingleton.elim (α := (0 : ℕ∞) ⟶ F.obj n) _ _))
    uniq s m hm := ConcreteCategory.hom_ext _ _ fun x ↦ by
      have := types_congr_hom (hm 0) (homOfLE zero_le)
      exact (congrArg (fun y ↦ m y) (Subsingleton.elim (α := (0 : ℕ∞) ⟶ c.pt) _ _)).trans
        this }⟩

end ENat

section Permits

variable {C : Type u} [Category.{v} C]

private theorem isSmall_bot : IsSmall.{v} (⊥ : MorphismProperty C) :=
  ⟨small_of_injective (β := PEmpty.{v + 1})
    (f := fun x : (⊥ : MorphismProperty C).toSet ↦ (show False from x.2).elim)
    fun x ↦ (show False from x.2).elim⟩

/-- For the empty set of maps, permitting the small object argument is cocompleteness. -/
theorem MorphismProperty.permitsSmallObjectArgument_bot_iff :
    (⊥ : MorphismProperty C).PermitsSmallObjectArgument ↔ HasColimits C :=
  ⟨fun h ↦ h.hasColimits, fun h ↦ ⟨h, isSmall_bot, fun _ _ _ hj ↦ (show False from hj).elim⟩⟩

/-- `ℕ∞` permits the small object argument for `{0 ⟶ ⊤}`. -/
theorem permitsSmallObjectArgument_zero_top :
    (ofHoms fun _ : Unit ↦ (homOfLE le_top : (0 : ℕ∞) ⟶ ⊤)).PermitsSmallObjectArgument where
  hasColimits := inferInstance
  isSmall := inferInstance
  isCompactObject_src := by
    rintro _ _ _ ⟨_⟩
    exact isCompactObject_zero

/-- `ℕ∞` does not permit the small object argument for `{𝟙 ⊤}`. -/
theorem not_permitsSmallObjectArgument_top :
    ¬ (ofHoms fun _ : Unit ↦ 𝟙 (⊤ : ℕ∞)).PermitsSmallObjectArgument :=
  fun h ↦ not_isCompactObject_top (h.isCompactObject_src _ (ofHoms.mk ()))

/-- The class of all maps out of empty types. -/
abbrev emptySrc : MorphismProperty (Type v) := fun X _ _ ↦ IsEmpty X

/-- `Type v` does not permit the small object argument for the class of all maps out of empty
types, since that class is not a set. -/
theorem not_permitsSmallObjectArgument_isEmpty : ¬ (emptySrc.{v}).PermitsSmallObjectArgument := by
  intro h
  have := h.isSmall
  let φ : Type v → emptySrc.{v}.toSet :=
    fun Y ↦ ⟨Arrow.mk (TypeCat.ofHom (fun x : PEmpty.{v + 1} ↦ x.elim) : PEmpty.{v + 1} ⟶ Y),
      (inferInstance : IsEmpty PEmpty.{v + 1})⟩
  have hφ : Function.Injective φ := fun Y Y' e ↦ congrArg (fun a ↦ a.1.right) e
  exact not_small_type.{v, v} (small_of_injective hφ)

end Permits

section Construction

open SmallObject

/-- The factorization of the small object argument: `R^ω f ∘ L^ω f = f`. -/
theorem SmallObject.ιOmegaObj_πOmegaObj {C : Type u} [Category.{v} C] {I : Type w} {A B : I → C}
    (j : ∀ a, A a ⟶ B a) [HasPushouts C] [HasCoproducts.{max w v} C] [HasColimitsOfShape ℕ C]
    {X Y : C} (f : X ⟶ Y) : ιOmegaObj j f ≫ πOmegaObj j f = f := by
  exact colimit.ι_desc _ 0

/-- For an empty family `j`, the left factor `L^ω f : X ⟶ x_ω` of the small object argument
is an isomorphism: there are no squares, so each step is a pushout along an isomorphism
between initial objects. -/
theorem SmallObject.isIso_ιOmegaObj_of_isEmpty {C : Type u} [Category.{v} C] {I : Type w}
    [IsEmpty I] {A B : I → C} (j : ∀ a, A a ⟶ B a) [HasPushouts C]
    [HasCoproducts.{max w v} C] [HasColimitsOfShape ℕ C] {X Y : C} (f : X ⟶ Y) :
    IsIso (ιOmegaObj j f) := by
  have hstep : ∀ n : ℕ, IsIso ((omegaChain j f).map (homOfLE n.le_succ)) := fun n ↦ by
    have e : (omegaChain j f).map (homOfLE n.le_succ) = ιFunctorObj j (omegaStage j f n).hom :=
      Functor.ofSequence_map_homOfLE_succ _ n
    rw [e]
    exact (functorObj_isPushout j _).isIso_inl_of_isIso
      ⟨Sigma.desc fun x ↦ isEmptyElim x.i, Sigma.hom_ext _ _ fun x ↦ isEmptyElim x.i,
        Sigma.hom_ext _ _ fun x ↦ isEmptyElim x.i⟩
  have hmap : ∀ n k : ℕ, IsIso ((omegaChain j f).map (homOfLE (Nat.le_add_right n k))) := by
    intro n k
    induction k with
    | zero => exact (congrArg (fun g ↦ IsIso ((omegaChain j f).map g))
        (Subsingleton.elim _ (𝟙 n))).mpr (by rw [Functor.map_id]; infer_instance)
    | succ k ih =>
      have e : homOfLE (Nat.le_add_right n (k + 1)) =
          homOfLE (Nat.le_add_right n k) ≫ homOfLE (n + k).le_succ := Subsingleton.elim _ _
      rw [e, Functor.map_comp]
      have := hstep (n + k)
      infer_instance
  have : ∀ (a b : ℕ) (g : a ⟶ b), IsIso ((omegaChain j f).map g) := fun a b g ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom g)
    rw [Subsingleton.elim g (homOfLE (Nat.le_add_right a k))]
    exact hmap a k
  exact isIso_ι_of_isInitial isInitialBot (omegaChain j f)

/-- Domains `n` of the maps `n ⟶ n + 1` in `ℕ∞`. -/
abbrev natA (n : ℕ) : ℕ∞ := n

/-- Codomains `n + 1` of the maps `n ⟶ n + 1` in `ℕ∞`. -/
abbrev natB (n : ℕ) : ℕ∞ := ((n + 1 : ℕ) : ℕ∞)

/-- The set `J = {n ⟶ n + 1}` in `ℕ∞`. -/
abbrev succMaps (n : ℕ) : natA n ⟶ natB n := homOfLE (Nat.cast_le.2 n.le_succ)

/-- In `ℕ∞` with `J = {n ⟶ n + 1}`, the small object argument for `0 ⟶ ⊤` has
intermediate object `x_ω = ⊤` (each step adds one, `xₙ ≥ n`). A single step gives `1`. -/
theorem omegaObj_succMaps : omegaObj succMaps (homOfLE le_top : (0 : ℕ∞) ⟶ ⊤) = ⊤ := by
  have key : ∀ n : ℕ,
      (n : ℕ∞) ≤ (omegaStage succMaps (homOfLE le_top : (0 : ℕ∞) ⟶ ⊤) n).left := by
    intro n
    induction n with
    | zero => exact Nat.cast_zero.le
    | succ n ih =>
      exact leOfHom (Sigma.ι (functorObjTgtFamily succMaps _)
        ⟨n, homOfLE ih, homOfLE le_top, Subsingleton.elim _ _⟩ ≫ ρFunctorObj succMaps _)
  exact top_le_iff.1 (ENat.forall_natCast_le_iff_le.1 fun n _ ↦
    (key n).trans (leOfHom (colimit.ι (omegaChain succMaps _) n)))

end Construction

section CofibrantlyGenerated

variable {C : Type u} [Category.{v} C]

/-- A cofibrantly generated pair `(W₁, W₂)` is a weak factorization system. -/
theorem MorphismProperty.IsCofibrantlyGenerated.isWeakFactorizationSystem
    (W₁ W₂ : MorphismProperty C) [h : IsCofibrantlyGenerated.{w} W₁ W₂] :
    IsWeakFactorizationSystem W₁ W₂ := by
  obtain ⟨J, hJ, rfl, rfl⟩ := h.exists_generators
  exact { rlp := J.rlp_llp_rlp, llp := rfl }

/-- In a cocomplete category, (isomorphisms, all maps) is cofibrantly generated by `J = ∅`. -/
theorem MorphismProperty.isCofibrantlyGenerated_isomorphisms_top [HasColimits C] :
    IsCofibrantlyGenerated.{v} (isomorphisms C) ⊤ := by
  have hrlp : (⊥ : MorphismProperty C).rlp = ⊤ :=
    MorphismProperty.ext _ _ fun _ _ _ ↦
      ⟨fun _ ↦ trivial, fun _ _ _ _ hg ↦ (show False from hg).elim⟩
  refine ⟨⊥, ?_, ?_, hrlp⟩
  · have := isSmall_bot (C := C)
    let _ : OrderBot Cardinal.aleph0.{v}.ord.ToType := Cardinal.orderBotAleph0OrdToType
    exact ⟨⟨Cardinal.aleph0, inferInstance, inferInstance,
      { preservesColimit := fun _ hi _ _ ↦ (show False from hi).elim }⟩⟩
  · rw [hrlp]
    refine MorphismProperty.ext _ _ fun X Y i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := h i trivial
      have sq : CommSq (𝟙 X) i i (𝟙 Y) := ⟨by simp only [Category.id_comp, Category.comp_id]⟩
      exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩
    · have : IsIso i := h
      exact llp_of_isIso _ i

end CofibrantlyGenerated

section Horns

open _root_.SSet Simplicial

/-- Horns are compact simplicial sets: a horn is a finite simplicial set, hence finitely
presentable. -/
theorem isCompactObject_horn (n : ℕ) (i : Fin (n + 2)) :
    IsCompactObject (Λ[n + 1, i] : SSet.{0}) :=
  IsCompactObject.of_isFinitelyPresentable _

/-- `SSet` permits the small object argument for the set `J` of horn inclusions
`Λ[n + 1, i] ⟶ Δ[n + 1]`, the generating trivial cofibrations of the Kan–Quillen model
structure: `SSet` is cocomplete, `J` is a set, and horns are compact.
Catalogue: ht-def-k-permits-the-small-object-argument-for-j. -/
theorem permits_horns_prepWitness :
    PermitsSmallObjectArgument modelCategoryQuillen.J.{0} where
  hasColimits := inferInstance
  isSmall := inferInstance
  isCompactObject_src := by
    intro A B j hj
    simp only [modelCategoryQuillen.J, iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    exact isCompactObject_horn n i

/-- The weak factorization system (anodyne extensions, Kan fibrations) on `SSet` is
cofibrantly generated by the horn inclusions: Kan fibrations are `Jᴸ` and anodyne extensions
are `ᴸ(Jᴸ)`.
Catalogue: ht-def-cofibrantly-generated-weak-factorization-system. -/
theorem isCofibGen_anodyne_prepWitness :
    IsCofibrantlyGenerated.{0} anodyneExtensions.{0} modelCategoryQuillen.J.{0}.rlp :=
  ⟨⟨modelCategoryQuillen.J, inferInstance, anodyneExtensions_eq_llp_rlp.symm, rfl⟩⟩

end Horns

end

end CategoryTheory

