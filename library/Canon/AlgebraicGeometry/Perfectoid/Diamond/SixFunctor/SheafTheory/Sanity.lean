import Canon.AlgebraicGeometry.Perfectoid.Diamond.ArtinStack.Sanity
import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor.SheafTheory
import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor.Sanity
import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor.StableLift.Sanity
import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Morphism.Sanity
import Canon.CategoryTheory.Monoidal.Picard.Sanity
import Canon.Lemmas.ComplementaryLemmas.HomotopyColimit.Shapes
import Canon.Lemmas.ComplementaryLemmas.StableLifts.PartialSupports
import Canon.Lemmas.ComplementaryLemmas.StableLifts.SupportedImages
import Canon.Models.FurtherTheory.DerivedInfinityCategory.Rectification
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Monoidal.Discrete

universe w u v u₂ v₂

open CategoryTheory Opposite Limits MonoidalCategory

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C) (sm : CohomologicalSmoothness C)

variable {P sm}

/-- If `Rg^!` and `R(f ∘ g)^!` are the identity for a smooth chart `g`, the dualizing complex of `f`
is `Λ`. -/
theorem DualizingComplex.nonempty_obj_iso_unit {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]
    [SymmetricCategory E] {T : P.SheafTheory sm fun _ => E} {Y X : Cᵒᵖ ⥤ Cat.{v, v}} {f : Y ⟶ X}
    {hf : P.IsCohomologicallySmooth sm f} (K : DualizingComplex T f hf) {V : Cᵒᵖ ⥤ Type v}
    {g : V ⋙ typeToCat ⟶ Y} (hg : P.IsSmoothChart sm g) (hgf : P.IsSmoothChart sm (g ≫ f))
    (h : T.shriek g hg = 𝟭 E) (h' : T.shriek (g ≫ f) hgf = 𝟭 E) : Nonempty (K.obj ≅ 𝟙_ E) :=
  ⟨eqToIso (Functor.congr_obj h K.obj).symm ≪≫ K.iso _ hg hgf ≪≫ eqToIso (Functor.congr_obj h' _)⟩

section

attribute [local instance] discreteSymmetric

/-- A non-invertible object (`2` in the additive monoid `ℕ`) is never a dualizing complex. -/
theorem DualizingComplex.obj_ne_two (T : P.SheafTheory sm fun _ => Discrete (Multiplicative ℕ))
    {Y X : Cᵒᵖ ⥤ Cat.{v, v}} (f : Y ⟶ X) (hf : P.IsCohomologicallySmooth sm f)
    (K : DualizingComplex T f hf) : K.obj ≠ ⟨Multiplicative.ofAdd 2⟩ := fun h =>
  not_isInvertible_nat_two (h ▸ K.isInvertible_obj)

end

section Monoidal

variable {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, MonoidalCategory (D X)]

/-- If `f^*Λ ≅ Λ`, then `Rf^!Λ` is the dualizing complex. -/
theorem DualizingComplex.nonempty_exceptionalPullback_unit_iso [∀ X, SymmetricCategory (D X)]
    {T : P.SheafTheory sm D} {Y X : Cᵒᵖ ⥤ Cat.{v, v}} {f : Y ⟶ X}
    {hf : P.IsCohomologicallySmooth sm f} (K : DualizingComplex T f hf)
    (e : (T.pullback f).obj (𝟙_ _) ≅ 𝟙_ _) :
    Nonempty (K.exceptionalPullback.obj (𝟙_ _) ≅ K.obj) :=
  ⟨whiskerLeftIso K.obj e ≪≫ ρ_ K.obj⟩

/-- On the empty site every object is v-locally constant with perfect fibres (empty cover). -/
theorem SheafTheory.locallyConstantPerfect_of_isEmpty [IsEmpty C] (T : P.SheafTheory sm D)
    {Y : Cᵒᵖ ⥤ Cat.{v, v}} (K : D Y) : T.locallyConstantPerfect Y K :=
  ⟨PEmpty, PEmpty.elim, fun i => i.elim, fun i => i.elim, fun S => isEmptyElim S, fun i => i.elim⟩

/-- The pullback of a dualizable `M ∈ D(∗)` is v-locally constant with perfect fibres, when `𝟙_Y`
alone covers `Y`. -/
theorem SheafTheory.pullback_mem_locallyConstantPerfect (T : P.SheafTheory sm D)
    {Y : Cᵒᵖ ⥤ Cat.{v, v}} (M : D (⊤_ (Cᵒᵖ ⥤ Cat.{v, v}))) [HasRightDual M]
    (hY : ∀ (S : C) (t : Y.obj (op S)), Presheaf.IsLocallySurjective P.vTopology
      (Y.fiberProj (Sigma.desc fun _ : PUnit.{v + 1} =>
        Functor.whiskerRight (𝟙 Y) Cat.objects) t)) :
    T.locallyConstantPerfect Y ((T.pullback (terminal.from Y)).obj M) :=
  ⟨PUnit, fun _ => Y, fun _ => 𝟙 Y, fun _ => M, hY,
    fun _ => ⟨⟨inferInstance⟩, ⟨(T.pullbackId Y).app _⟩⟩⟩

end Monoidal

/-- A non-dualizable `M ∈ D(∗)` (`2` in the additive monoid `ℕ`), pulled back to `Y`, is not
v-locally constant with perfect fibres, when every pullback is the identity and some section of
`Y` is not v-covered by the empty sieve. -/
theorem SheafTheory.not_locallyConstantPerfect_two
    (T : P.SheafTheory sm fun _ => Discrete (Multiplicative ℕ))
    (hT : ∀ {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y), T.pullback f = 𝟭 _)
    {Y : Cᵒᵖ ⥤ Cat.{v, v}} {S : C} (t : Y.obj (op S)) (hS : (⊥ : Sieve S) ∉ P.vTopology S) :
    ¬ T.locallyConstantPerfect Y
      ((T.pullback (terminal.from Y)).obj ⟨Multiplicative.ofAdd 2⟩) := by
  rintro ⟨ι, U, u, M, hcov, hM⟩
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    obtain ⟨⟨hd⟩, ⟨e⟩⟩ := hM i
    have h1 := Discrete.eq_of_hom e.hom
    rw [Functor.congr_obj (hT (u i)), Functor.congr_obj (hT (terminal.from (U i))),
      Functor.congr_obj (hT (terminal.from Y))] at h1
    change Multiplicative.ofAdd 2 = (M i).as at h1
    have h2 := Discrete.eq_of_hom (η_ (M i) (M i)ᘁ)
    change 1 = (M i).as * (M i)ᘁ.as at h2
    rw [← h1] at h2
    have h3 := congrArg Multiplicative.toAdd h2
    simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at h3
    omega
  · apply hS
    refine P.vTopology.superset_covering ?_
      (Presheaf.imageSieve_mem P.vTopology (Y.fiberProj (Sigma.desc fun i =>
        Functor.whiskerRight (u i) Cat.objects) t) (U := op S) (𝟙 S))
    rintro V g ⟨z, -⟩
    obtain ⟨⟨j⟩, -, -⟩ := Types.jointly_surjective' (ConcreteCategory.hom
      (colimitObjIsoColimitCompEvaluation (Discrete.functor fun i => U i ⋙ Cat.objects) (op V)).hom
      (ConcreteCategory.hom ((pullback.snd _ _ ≫ prod.fst :
        Y.fiber _ t ⟶ ∐ fun i => U i ⋙ Cat.objects).app (op V)) z))
    exact (hι ⟨j⟩).elim

section Group

attribute [local instance] discreteSymmetric

variable {T : P.SheafTheory sm fun _ => Discrete (Multiplicative ℤ)} {Y X : Cᵒᵖ ⥤ Cat.{v, v}}
  {f : Y ⟶ X} {hf : P.IsCohomologicallySmooth sm f}

/-- For `D = Discrete ℤ` (as a multiplicative group) and `f^* = id`, `Rf^!(x) = Rf^!Λ · x`. -/
theorem DualizingComplex.exceptionalPullback_obj_as (K : DualizingComplex T f hf)
    (hT : T.pullback f = 𝟭 _) (x : Discrete (Multiplicative ℤ)) :
    (K.exceptionalPullback.obj x).as = K.obj.as * x.as := by
  change K.obj.as * ((T.pullback f).obj x).as = _
  rw [Functor.congr_obj hT x]
  rfl

/-- For `D = Discrete ℤ` and `f^* = id`, `Rf_!(y) = (Rf^!Λ)⁻¹ · y`. -/
theorem DualizingComplex.exceptionalPushforward_obj_as (K : DualizingComplex T f hf)
    [K.exceptionalPullback.IsRightAdjoint] (hT : T.pullback f = 𝟭 _)
    (y : Discrete (Multiplicative ℤ)) :
    (K.exceptionalPushforward.obj y).as = K.obj.as⁻¹ * y.as := by
  have h := Discrete.eq_of_hom ((Adjunction.ofIsRightAdjoint K.exceptionalPullback).unit.app y)
  change y.as = K.obj.as * ((T.pullback f).obj (K.exceptionalPushforward.obj y)).as at h
  rw [Functor.congr_obj hT] at h
  exact eq_inv_mul_of_mul_eq h.symm

/-- For `D = Discrete ℤ` and `f^* = id`, `Rf_! Rf^! = id`. -/
theorem DualizingComplex.exceptionalPushforward_exceptionalPullback_obj_as
    (K : DualizingComplex T f hf) [K.exceptionalPullback.IsRightAdjoint]
    (hT : T.pullback f = 𝟭 _) (x : Discrete (Multiplicative ℤ)) :
    (K.exceptionalPushforward.obj (K.exceptionalPullback.obj x)).as = x.as := by
  rw [DualizingComplex.exceptionalPushforward_obj_as K hT,
    DualizingComplex.exceptionalPullback_obj_as K hT, inv_mul_cancel_left]

end Group

end AlgebraicGeometry.Perfectoid.PerfdData

namespace ComplementaryLemmas

universe w'

open AlgebraicGeometry.Perfectoid AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {sm : CohomologicalSmoothness C}
  {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)] (T : P.SheafTheory sm D)
  {F : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} {β : F ⋙ typeToCat ⟶ Y}

variable (P F) in
/-- The open `F ⊆ F`. -/
def wholeOpen : ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F)) :=
  ⟨⊤, fun _ _ => ⟨Set.univ, isOpen_univ, fun _ _ => ⟨fun _ => Set.subset_univ _, fun _ => trivial⟩⟩⟩

/-- The pullback along an isomorphism is an equivalence. -/
theorem isEquivalence_pullback {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (f : X ⟶ Y) [IsIso f] :
    (T.pullback f).IsEquivalence :=
  Functor.IsEquivalence.mk' (T.pullback (inv f))
    ((T.pullbackId Y).symm ≪≫ eqToIso (by rw [IsIso.inv_hom_id]) ≪≫ T.pullbackComp (inv f) f)
    ((T.pullbackComp f (inv f)).symm ≪≫ eqToIso (by rw [IsIso.hom_inv_id]) ≪≫ T.pullbackId X)

/-- Without a condition on the support, `A ↦ Rβ_*(j_!(A|_F))` is `Rβ_*`. -/
theorem nonempty_pushforwardSupported_whole_iso :
    Nonempty ((pushforwardSupported T β).obj (wholeOpen P F) ≅ T.pushforward β) := by
  have : IsIso (wholeOpen P F).obj.ι := inferInstanceAs (IsIso (⊤ : Subfunctor F).ι)
  have := isEquivalence_pullback T (Functor.whiskerRight (wholeOpen P F).obj.ι typeToCat)
  exact ⟨Functor.isoWhiskerRight (T.supportedIso (wholeOpen P F) ≪≫
    asIso (T.extZeroAdj _ (wholeOpen P F).property).counit) _ ≪≫ Functor.leftUnitor _⟩

variable {T} (L : StableLift.{w'} (pushforwardSupported T β)) {J : Type} [SmallCategory J]
  (H : J ⥤ ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F)))

/-- The colimit of `Rβ_*(j_!(A|_V))` over a diagram of opens `V` maps to `Rβ_*A`. -/
theorem nonempty_colimit_hom_pushforward : Nonempty (L.colimit H ⟶ T.pushforward β) := by
  obtain ⟨a⟩ := L.nonempty_colimit_hom H
    { pt := wholeOpen P F
      ι := { app := fun _ => ObjectProperty.homMk (homOfLE le_top) } }
  obtain ⟨b⟩ := nonempty_pushforwardSupported_whole_iso T (β := β)
  exact ⟨a ≫ b.hom⟩

/-- If every `V` is `F`, the colimit is `Rβ_*A`. -/
theorem nonempty_colimit_iso_pushforward [IsFiltered J] (hH : ∀ j, (H.obj j).obj = ⊤) :
    Nonempty (L.colimit H ≅ T.pushforward β) := by
  have h : H = (Functor.const J).obj (wholeOpen P F) :=
    CategoryTheory.Functor.ext (fun j => ObjectProperty.FullSubcategory.ext (hH j)) fun _ _ _ =>
      ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
  subst h
  obtain ⟨a⟩ := L.nonempty_colimit_const_iso (J := J) (wholeOpen P F)
  obtain ⟨b⟩ := nonempty_pushforwardSupported_whole_iso T (β := β)
  exact ⟨a ≪≫ b⟩

end ComplementaryLemmas

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {sm : CohomologicalSmoothness C}

namespace PartialSupportOpens

universe w'

variable {X S : Cᵒᵖ ⥤ Type v} (U : P.PartialSupportOpens X S)

/-- `U_{a,b} ⊆ U_a`. -/
theorem opens_le_uA (a : (Set.Ioi (0 : ℚ))ᵒᵈ) (b : Set.Ioi (0 : ℚ)) :
    U.opens (a, b) ≤ (U.uA.obj a).obj :=
  (le_iSup (fun b => U.opens (a, b)) b).trans (Subfunctor.le_sheafify _ _)

/-- `U_{a,b} ⊆ U_b`. -/
theorem opens_le_uB (a : (Set.Ioi (0 : ℚ))ᵒᵈ) (b : Set.Ioi (0 : ℚ)) :
    U.opens (a, b) ≤ (U.uB.obj b).obj :=
  (le_iSup (fun a => U.opens (a, b)) a).trans (Subfunctor.le_sheafify _ _)

/-- `U_a = ⋃_{b ≥ a} U_{a,b}` (v-sheafified): the `U_{a,b}` with `b < a` are empty. -/
theorem uA_obj_eq (a : Set.Ioi (0 : ℚ)) :
    (U.uA.obj (OrderDual.toDual a)).obj = (⨆ (b : Set.Ioi (0 : ℚ)) (_ : (a : ℚ) ≤ b),
      U.opens (OrderDual.toDual a, b)).sheafify P.vTopology := by
  change (⨆ b, U.opens (OrderDual.toDual a, b)).sheafify P.vTopology = _
  congr 1
  refine le_antisymm (iSup_le fun b => ?_) (iSup₂_le fun b _ => le_iSup
    (fun b => U.opens (OrderDual.toDual a, b)) b)
  by_cases h : (b : ℚ) < a
  · rw [U.eq_bot a b h]
    exact bot_le
  · exact le_iSup₂ (f := fun (b : Set.Ioi (0 : ℚ)) (_ : (a : ℚ) ≤ b) =>
      U.opens (OrderDual.toDual a, b)) b (not_lt.1 h)

/-- `U_b = ⋃_{a ≤ b} U_{a,b}` (v-sheafified): the `U_{a,b}` with `b < a` are empty. -/
theorem uB_obj_eq (b : Set.Ioi (0 : ℚ)) :
    (U.uB.obj b).obj = (⨆ (a : Set.Ioi (0 : ℚ)) (_ : (a : ℚ) ≤ b),
      U.opens (OrderDual.toDual a, b)).sheafify P.vTopology := by
  change (⨆ a, U.opens (a, b)).sheafify P.vTopology = _
  congr 1
  refine le_antisymm (iSup_le fun a => ?_) (iSup₂_le fun a _ => le_iSup
    (fun a => U.opens (a, b)) (OrderDual.toDual a))
  by_cases h : (b : ℚ) < OrderDual.ofDual a
  · rw [show U.opens (a, b) = ⊥ from U.eq_bot (OrderDual.ofDual a) b h]
    exact bot_le
  · exact le_iSup₂ (f := fun (a : Set.Ioi (0 : ℚ)) (_ : (a : ℚ) ≤ b) =>
      U.opens (OrderDual.toDual a, b)) (OrderDual.ofDual a) (not_lt.1 h)

variable {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)] {T : P.SheafTheory sm D}
  (L : ComplementaryLemmas.StableLift.{w'} (ComplementaryLemmas.pushforwardSupported T
    (Functor.whiskerRight (prod.snd : X ⨯ S ⟶ S) typeToCat)))

/-- Partially supported sections are sections: there is a map `Rβ_{!+} → Rβ_*`. -/
theorem nonempty_pushforwardPlus_hom :
    Nonempty (U.pushforwardPlus L ⟶ T.pushforward (Functor.whiskerRight prod.snd typeToCat)) :=
  ComplementaryLemmas.nonempty_colimit_hom_pushforward L U.uA

/-- Partially supported sections are sections: there is a map `Rβ_{!-} → Rβ_*`. -/
theorem nonempty_pushforwardMinus_hom :
    Nonempty (U.pushforwardMinus L ⟶ T.pushforward (Functor.whiskerRight prod.snd typeToCat)) :=
  ComplementaryLemmas.nonempty_colimit_hom_pushforward L U.uB

/-- If every `U_a` is `X × S`, then `Rβ_{!+} = Rβ_*`. -/
theorem nonempty_pushforwardPlus_iso_pushforward (h : ∀ a, (U.uA.obj a).obj = ⊤) :
    Nonempty (U.pushforwardPlus L ≅ T.pushforward (Functor.whiskerRight prod.snd typeToCat)) :=
  ComplementaryLemmas.nonempty_colimit_iso_pushforward L U.uA h

/-- If every `U_b` is `X × S`, then `Rβ_{!-} = Rβ_*`. -/
theorem nonempty_pushforwardMinus_iso_pushforward (h : ∀ b, (U.uB.obj b).obj = ⊤) :
    Nonempty (U.pushforwardMinus L ≅ T.pushforward (Functor.whiskerRight prod.snd typeToCat)) :=
  ComplementaryLemmas.nonempty_colimit_iso_pushforward L U.uB h

open scoped Simplicial in
/-- A map from a compact object of `D(S)` to `Rβ_{!+}C` comes from `Rβ_*(j_{a!}(C|_{U_a}))` for some
`a`: its support is bounded on one side. -/
theorem exists_factor_pushforwardPlus {k : L.target _⦋0⦌}
    (hk : SSet.IsCardinalCompact.{0} Cardinal.aleph0 k) (C)
    (f : L.targetEquiv.functor.obj (SSet.hoObj k) ⟶ (U.pushforwardPlus L).obj C) :
    ∃ (a : (Set.Ioi (0 : ℚ))ᵒᵈ) (g : L.targetEquiv.functor.obj (SSet.hoObj k) ⟶
        (T.pushforward (Functor.whiskerRight prod.snd typeToCat)).obj
          (((T.supported (X ⨯ S)).obj (U.uA.obj a)).obj C))
      (t : (T.supported (X ⨯ S)).obj (U.uA.obj a) ⋙
        T.pushforward (Functor.whiskerRight prod.snd typeToCat) ⟶ U.pushforwardPlus L),
      g ≫ t.app C = f :=
  L.exists_factor U.uA hk C f

end PartialSupportOpens

end AlgebraicGeometry.Perfectoid.PerfdData

namespace AlgebraicGeometry.Perfectoid.PerfdData

namespace EmptySite

/-- The empty site: no perfectoid spaces at all. -/
def sixFunctorEmptyData : PerfdData.{0, 0, 0} (Discrete PEmpty.{1}) where
  space := (Functor.const _).obj (TopCat.of PEmpty)
  ring := (Functor.const _).obj (CommRingCat.of PUnit)
  IsAffinoid _ := True
  openImmersion := ⊤
  isOpenEmbedding {X} := isEmptyElim X.as
  compactSpace {X} := isEmptyElim X.as
  exists_point {X} := isEmptyElim X.as

/-- Cohomological smoothness on the empty site: every map is smooth. -/
def allSmooth : CohomologicalSmoothness (Discrete PEmpty.{1}) where
  IsSmooth _ := True
  isSmooth_of_isIso _ := trivial
  isSmooth_comp _ _ _ _ := trivial
  isSmooth_pullback_snd _ _ _ := trivial

/-- The constant coefficient system `D X = ℤ` (discrete, multiplicative) on the site of the empty
space, with every functor the identity. -/
def constSheafTheory :
    emptyData.SheafTheory isoSmoothness fun _ => Discrete (Multiplicative ℤ) where
  pullback _ := 𝟭 _
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := (Functor.leftUnitor _).symm
  pushforward _ := 𝟭 _
  adj _ := Adjunction.id
  extZero _ _ := 𝟭 _
  extZeroAdj _ _ := Adjunction.id
  supported _ := (Functor.const _).obj (𝟭 _)
  supportedIso _ := (Functor.leftUnitor _).symm
  supported_map _ := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Iso.symm_hom, Adjunction.id_counit,
      Category.comp_id, Category.id_comp]
  shriek _ _ := 𝟭 _
  shriekComp _ _ _ _ _ _ _ := (Functor.leftUnitor _).symm

attribute [local instance] discreteSymmetric in
/-- The dualizing complex `Λ = 1` of the identity of the point stack, over the site of the empty
space. -/
def dualizingComplexId :
    DualizingComplex constSheafTheory (𝟙 pointStack) isCohomologicallySmooth_id_pointStack where
  obj := 𝟙_ _
  isInvertible_obj := isInvertible_unit
  iso _ _ _ := Iso.refl _
  iso_comp _ _ _ _ _ _ _ _ _ := by ext; exact Subsingleton.elim _ _

/-- On the empty site, `U_{a,b} = ⊤` for `a ≤ b` and `⊥` for `b < a`. -/
noncomputable def partialSupportOpens :
    sixFunctorEmptyData.PartialSupportOpens (⊤_ ((Discrete PEmpty.{1})ᵒᵖ ⥤ Type)) (⊤_ _) where
  opens := ⟨fun i => if ((OrderDual.ofDual i.1 : Set.Ioi (0 : ℚ)) : ℚ) ≤ i.2 then ⊤ else ⊥,
    fun i j h => by
      dsimp only
      split_ifs with hi hj
      · exact le_rfl
      · exact absurd ((show ((OrderDual.ofDual j.1 : Set.Ioi (0 : ℚ)) : ℚ) ≤
          (OrderDual.ofDual i.1 : Set.Ioi (0 : ℚ)) from h.1).trans (hi.trans h.2)) hj
      · exact bot_le
      · exact le_rfl⟩
  isOpen := by intros; intro T; exact isEmptyElim T.as
  isQuasiCompact _ _ _ _ _ := ⟨∅, fun T => isEmptyElim T.as⟩
  isQuasiSeparated _ _ _ _ _ _ _ _ _ _ _ _ _ := ⟨∅, fun T => isEmptyElim T.as⟩
  eq_bot a b h := if_neg (not_le.2 h)
  exhaustive := by ext U; exact isEmptyElim U.unop.as
  isOpen_sheafify_iSup _ T := isEmptyElim T.as

end EmptySite

namespace PartialSupportOpens

/-- On a site with one object whose space is empty, with `X = S = ∗`, there is a term, although
`X × S` has a section over that object: `U_{a,b}` need not be open for `b < a`. -/
theorem nonempty_of_isEmpty_space :
    ∃ (P : PerfdData.{0, 0, 0} (Discrete PUnit.{1})) (X S : (Discrete PUnit.{1})ᵒᵖ ⥤ Type)
      (T : Discrete PUnit.{1}), IsEmpty (P.space.obj T) ∧ Nonempty ((X ⨯ S).obj (op T)) ∧
        Nonempty (P.PartialSupportOpens X S) := by
  let P : PerfdData.{0, 0, 0} (Discrete PUnit.{1}) :=
    { space := (Functor.const _).obj (TopCat.of PEmpty)
      ring := (Functor.const _).obj (CommRingCat.of PUnit)
      IsAffinoid := fun _ => True
      openImmersion := ⊤
      isOpenEmbedding := fun _ _ => Topology.IsOpenEmbedding.id
      compactSpace := fun _ => inferInstanceAs (CompactSpace PEmpty)
      exists_point := fun _ _ x => PEmpty.elim x }
  have hall : ∀ (T : Discrete PUnit.{1}) (R : Sieve T), R ∈ P.vTopology T := by
    intro T R
    refine P.vTopology.superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck (J := P.vPrecoverage) (R := ⊥)
        (Or.inl ⟨fun _ _ h => h.elim, fun y => PEmpty.elim y⟩))
    rintro _ _ ⟨_, _, _, h, _⟩
    exact h.elim
  let X : (Discrete PUnit.{1})ᵒᵖ ⥤ Type := (Functor.const _).obj PUnit
  refine ⟨P, X, X, ⟨⟨⟩⟩, inferInstanceAs (IsEmpty PEmpty),
    ⟨(prod.lift (𝟙 X) (𝟙 X)).app _ PUnit.unit⟩, ⟨
    { opens := ⟨fun i => if ((OrderDual.ofDual i.1 : Set.Ioi (0 : ℚ)) : ℚ) ≤ i.2 then ⊤ else ⊥,
        fun i j h => by
          dsimp only
          split_ifs with hi hj
          · exact le_rfl
          · exact absurd ((show ((OrderDual.ofDual j.1 : Set.Ioi (0 : ℚ)) : ℚ) ≤
              (OrderDual.ofDual i.1 : Set.Ioi (0 : ℚ)) from h.1).trans (hi.trans h.2)) hj
          · exact bot_le
          · exact le_rfl⟩
      isOpen := fun a b h _ _ => ⟨Set.univ, isOpen_univ, fun _ _ =>
        ⟨fun _ => Set.subset_univ _, fun _ => by
          change _ ∈ (if (a : ℚ) ≤ b then ⊤ else ⊥ : Subfunctor (X ⨯ X)).obj _
          rw [if_pos h]
          trivial⟩⟩
      isQuasiCompact := fun _ _ _ _ _ => ⟨∅, fun _ _ => hall _ _⟩
      isQuasiSeparated := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨∅, fun _ _ => hall _ _⟩
      eq_bot := fun _ _ h => if_neg (not_le.2 h)
      exhaustive := by
        ext U x
        exact ⟨fun _ => trivial, fun _ => hall _ _⟩
      isOpen_sheafify_iSup := fun _ _ _ => ⟨Set.univ, isOpen_univ, fun _ _ =>
        ⟨fun _ => Set.subset_univ _, fun _ => hall _ _⟩⟩ }⟩⟩

end PartialSupportOpens

end AlgebraicGeometry.Perfectoid.PerfdData

namespace ComplementaryLemmas.PerfectoidShriek

open AlgebraicGeometry.Perfectoid AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C}

/-- Joint coverings correspond under an isomorphism. -/
theorem jointlyCovers_iff_of_iso {F G : Cᵒᵖ ⥤ Type v} (e : F ≅ G) {κ : Type*} {X : κ → C}
    (s : ∀ i, G.obj (op (X i))) :
    P.JointlyCovers G X s ↔ P.JointlyCovers F X fun i => e.inv.app _ (s i) := by
  have hi {T : C} {a b : G.obj (op T)} : e.inv.app _ a = e.inv.app _ b ↔ a = b :=
    ((e.symm.app (op T)).toEquiv.injective).eq_iff
  constructor
  · intro hs T x
    refine P.vTopology.superset_covering (Sieve.generate_mono ?_) (hs T (e.hom.app _ x))
    rintro T' g ⟨i, k, hk⟩
    refine ⟨i, k, ?_⟩
    rw [← NatTrans.naturality_apply, hk, NatTrans.naturality_apply]
    simp
  · intro hs T x
    refine P.vTopology.superset_covering (Sieve.generate_mono ?_) (hs T (e.inv.app _ x))
    rintro T' g ⟨i, k, hk⟩
    refine ⟨i, k, ?_⟩
    rw [← hi, NatTrans.naturality_apply, hk, NatTrans.naturality_apply]

/-- A presheaf isomorphic to a quasicompact one is quasicompact. -/
theorem isQuasiCompact_of_iso {F G : Cᵒᵖ ⥤ Type v} (e : F ≅ G) (h : P.IsQuasiCompact F) :
    P.IsQuasiCompact G := fun ι X s hs => by
  obtain ⟨t, ht⟩ := h ι X _ ((jointlyCovers_iff_of_iso e s).1 hs)
  exact ⟨t, (jointlyCovers_iff_of_iso e fun i : t => s i).2 ht⟩

/-- An isomorphism onto a perfectoid space is proper. -/
theorem isProper_of_isIso {G : Cᵒᵖ ⥤ Type v} {T : C} (f : G ⟶ yoneda.obj T) [IsIso f] :
    P.IsProper f := by
  have hq {A B : Cᵒᵖ ⥤ Type v} (g : A ⟶ B) [IsIso g] : P.IsQuasiCompactMap g := fun X s hX =>
    isQuasiCompact_of_iso (asIso (pullback.snd g s)).symm hX
  refine ⟨hq f, ⟨hq _, fun T => (mono_iff_injective _).1 inferInstance, ?_⟩,
    P.isUniversallyClosed_of_isIso f⟩
  obtain ⟨φ, hφ⟩ := P.exists_homeomorph_of_isIso (pullback.diagonal f)
    (inv f ≫ pullback.diagonal f)
  exact ⟨T, _, T, _, inferInstance, inferInstance, φ, hφ, φ.isClosedEmbedding⟩

/-- For a relation `e : I → O × O` contained in the diagonal and containing it, the pairs over `x`
are the graph of `x`. -/
theorem isIso_pullback_snd_comp_prod_snd {𝒞 : Type u₂} [Category.{v₂} 𝒞] [HasPullbacks 𝒞]
    [HasBinaryProducts 𝒞] {I O Z : 𝒞} (e : I ⟶ O ⨯ O) (h : e ≫ prod.fst = e ≫ prod.snd)
    [Mono (e ≫ prod.snd)] (r : O ⟶ I) (hr : r ≫ e = prod.lift (𝟙 O) (𝟙 O)) (x : Z ⟶ O) :
    IsIso (pullback.snd e (prod.map (𝟙 O) x) ≫ prod.snd) := by
  have hc := pullback.condition (f := e) (g := prod.map (𝟙 O) x)
  have h₂ : pullback.fst e (prod.map (𝟙 O) x) ≫ e ≫ prod.snd =
      (pullback.snd e (prod.map (𝟙 O) x) ≫ prod.snd) ≫ x := by
    rw [reassoc_of% hc, prod.map_snd, Category.assoc]
  have h₁ : pullback.fst e (prod.map (𝟙 O) x) ≫ e ≫ prod.snd =
      pullback.snd e (prod.map (𝟙 O) x) ≫ prod.fst := by
    rw [← h, reassoc_of% hc, prod.map_fst, Category.comp_id]
  have : Mono (pullback.snd e (prod.map (𝟙 O) x) ≫ prod.snd) := by
    refine ⟨fun {Z} a b hab => ?_⟩
    have h' : a ≫ pullback.fst e (prod.map (𝟙 O) x) ≫ e ≫ prod.snd =
        b ≫ pullback.fst e (prod.map (𝟙 O) x) ≫ e ≫ prod.snd := by
      rw [h₂, Category.assoc, reassoc_of% hab]
    refine pullback.hom_ext ?_ (prod.hom_ext ?_ ?_)
    · rw [← cancel_mono (e ≫ prod.snd), Category.assoc, Category.assoc]
      exact h'
    · rw [Category.assoc, Category.assoc, ← h₁]
      exact h'
    · rw [Category.assoc, Category.assoc]
      exact hab
  have : IsSplitEpi (pullback.snd e (prod.map (𝟙 O) x) ≫ prod.snd) :=
    ⟨⟨⟨pullback.lift (x ≫ r) (prod.lift x (𝟙 _)) (by
      rw [Category.assoc, hr, prod.comp_lift, prod.lift_map, Category.comp_id, Category.id_comp]),
      by rw [pullback.lift_snd_assoc, prod.lift_snd]⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- The base changes of the identity of a presheaf of sets are isomorphisms. -/
theorem isIso_fiberProj_id (F : Cᵒᵖ ⥤ Type v) {T : C} (t : (F ⋙ typeToCat).obj (op T)) :
    IsIso ((F ⋙ typeToCat).fiberProj
      (Functor.whiskerRight (𝟙 (F ⋙ typeToCat)) Cat.objects) t) := by
  have h : (F ⋙ typeToCat).isosEnds ≫ prod.fst = (F ⋙ typeToCat).isosEnds ≫ prod.snd := by
    rw [Functor.isosEnds, prod.lift_fst, prod.lift_snd]
    ext T e
    exact Discrete.ext (Discrete.eq_of_hom e.2.2.hom)
  have hs (α : Type v) {a b : Discrete α} (i j : a ≅ b) : i = j := Iso.ext (Subsingleton.elim _ _)
  have hm : Mono ((F ⋙ typeToCat).isosEnds ≫ prod.snd) := by
    rw [Functor.isosEnds, prod.lift_snd]
    have (T : Cᵒᵖ) : Mono ((({ app S := TypeCat.ofHom fun e => e.2.1 } :
        (F ⋙ typeToCat).isos ⟶ (F ⋙ typeToCat) ⋙ Cat.objects)).app T) := by
      refine (mono_iff_injective _).2 ?_
      rintro ⟨a, b, i⟩ ⟨a', b', i'⟩ h
      obtain rfl : b = b' := h
      obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom i.hom)
      obtain rfl : a' = a := Discrete.ext (Discrete.eq_of_hom i'.hom)
      obtain rfl : i = i' := hs (F.obj T) i i'
      rfl
    exact NatTrans.mono_of_mono_app _
  exact isIso_pullback_snd_comp_prod_snd (F ⋙ typeToCat).isosEnds h
    { app S := TypeCat.ofHom fun a : (F ⋙ typeToCat).obj S => ⟨a, a, Iso.refl a⟩ } (by
      rw [Functor.isosEnds, prod.comp_lift]
      rfl) (yonedaEquiv.symm t)

variable {sm : CohomologicalSmoothness C} {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂}
  [∀ X, Category.{v₂} (D X)] (T : P.SheafTheory sm D)

/-- `R𝟙_* ≅ 𝟙`. -/
def pushforwardId (X : Cᵒᵖ ⥤ Cat.{v, v}) : T.pushforward (𝟙 X) ≅ 𝟭 _ :=
  (T.adj (𝟙 X)).rightAdjointUniq (Adjunction.id.ofNatIsoLeft (T.pullbackId X).symm)

/-- `Rj^! ≅ j^*` for an open immersion `j : U ⊆ F`: a constant functor is excluded. -/
theorem nonempty_shriek_iso_pullback {F : Cᵒᵖ ⥤ Type v} (U : Subfunctor F)
    (hU : P.IsOpenSubfunctor U) (hg : P.IsSmoothChart sm (Functor.whiskerRight U.ι typeToCat)) :
    Nonempty (T.shriek _ hg ≅ T.pullback (Functor.whiskerRight U.ι typeToCat)) := by
  have key (g) (e : g = Functor.whiskerRight U.ι typeToCat ≫ 𝟙 _) (hg : P.IsSmoothChart sm g) :
      Nonempty (T.extZero U hU ⋙ T.pushforward (𝟙 _) ⊣ T.shriek g hg) := by
    subst e
    exact T.nonempty_adj_shriek _ U hU hg fun S t =>
      have := isIso_fiberProj_id F t
      isProper_of_isIso _
  obtain ⟨a⟩ := key _ (Category.comp_id _).symm hg
  exact ⟨a.rightAdjointUniq ((T.extZeroAdj U hU).ofNatIsoLeft
    ((Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (pushforwardId T _).symm))⟩

/-- `Rg^!` is determined by `g` for an open part `g` of a proper map `p`: it is the same in two
theories with the same `j_!` and `Rp_*`. -/
theorem nonempty_shriek_iso_shriek (T' : P.SheafTheory sm D) {W : Cᵒᵖ ⥤ Type v}
    {Y : Cᵒᵖ ⥤ Cat.{v, v}} (p : W ⋙ typeToCat ⟶ Y) (O : Subfunctor W) (hO : P.IsOpenSubfunctor O)
    (hg : P.IsSmoothChart sm (Functor.whiskerRight O.ι typeToCat ≫ p))
    (hp : ∀ (S : C) (t : Y.obj (op S)),
      P.IsProper (Y.fiberProj (Functor.whiskerRight p Cat.objects) t))
    (e : T.pushforward p ≅ T'.pushforward p) (e' : T.extZero O hO ≅ T'.extZero O hO) :
    Nonempty (T.shriek _ hg ≅ T'.shriek _ hg) := by
  obtain ⟨a⟩ := T.nonempty_adj_shriek p O hO hg hp
  obtain ⟨a'⟩ := T'.nonempty_adj_shriek p O hO hg hp
  exact ⟨a.rightAdjointUniq (a'.ofNatIsoLeft (Functor.isoWhiskerRight e'.symm _ ≪≫
    Functor.isoWhiskerLeft _ e.symm))⟩

/-- The tensor product with the dualizing complex is an equivalence. -/
theorem isEquivalence_tensorLeft [∀ X, MonoidalCategory (D X)] [∀ X, SymmetricCategory (D X)]
    {Y X : Cᵒᵖ ⥤ Cat.{v, v}} {f : Y ⟶ X} {hf : P.IsCohomologicallySmooth sm f}
    (K : DualizingComplex T f hf) : (tensorLeft K.obj).IsEquivalence := by
  obtain ⟨L, ⟨e⟩⟩ := K.isInvertible_obj
  exact Functor.IsEquivalence.mk' (tensorLeft L)
    ((leftUnitorNatIso (D Y)).symm ≪≫ (curriedTensor (D Y)).mapIso ((β_ L K.obj).trans e).symm ≪≫
      tensorLeftTensor L K.obj)
    ((tensorLeftTensor K.obj L).symm ≪≫ (curriedTensor (D Y)).mapIso e ≪≫ leftUnitorNatIso (D Y))

/-- The dualizing complex of `f` is determined by `f` on an open chart `j : U ⊆ Y`: its restriction
is `R(f ∘ j)^!Λ`. -/
theorem nonempty_dualizingComplex_iso [∀ X, MonoidalCategory (D X)]
    [∀ X, SymmetricCategory (D X)] {F : Cᵒᵖ ⥤ Type v}
    {X : Cᵒᵖ ⥤ Cat.{v, v}} {f : F ⋙ typeToCat ⟶ X} {hf : P.IsCohomologicallySmooth sm f}
    (K : DualizingComplex T f hf) (U : Subfunctor F) (hU : P.IsOpenSubfunctor U)
    (hg : P.IsSmoothChart sm (Functor.whiskerRight U.ι typeToCat))
    (hgf : P.IsSmoothChart sm (Functor.whiskerRight U.ι typeToCat ≫ f)) :
    Nonempty ((T.pullback (Functor.whiskerRight U.ι typeToCat)).obj K.obj ≅
      (T.shriek _ hgf).obj (𝟙_ _)) := by
  obtain ⟨e⟩ := nonempty_shriek_iso_pullback T U hU hg
  exact ⟨(e.app K.obj).symm ≪≫ K.iso _ hg hgf⟩

end ComplementaryLemmas.PerfectoidShriek

namespace ComplementaryLemmas.PartialSupport

open AlgebraicGeometry.Perfectoid AlgebraicGeometry.Perfectoid.PerfdData
open AlgebraicGeometry.Perfectoid.PerfdData.EmptySite

attribute [local instance] HasDerivedCategory.standard

/-- Example: over the empty site, `D(X)` is the derived category of a ring for every `X`. -/
noncomputable def derivedTheory (R : Type) [Ring R] :
    sixFunctorEmptyData.SheafTheory allSmooth fun _ => DerivedCategory (ModuleCat.{0} R) where
  pullback _ := 𝟭 _
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := (Functor.leftUnitor _).symm
  pushforward _ := 𝟭 _
  adj _ := Adjunction.id
  extZero _ _ := 𝟭 _
  extZeroAdj _ _ := Adjunction.id
  supported _ := (Functor.const _).obj (𝟭 _)
  supportedIso _ := (Functor.leftUnitor _).symm
  supported_map _ := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Iso.symm_hom, Adjunction.id_counit,
      Category.comp_id, Category.id_comp]
  shriek _ _ := 𝟭 _
  shriekComp _ _ _ _ _ _ _ := (Functor.leftUnitor _).symm

/-- Its lift to the derived ∞-category. -/
noncomputable def derivedTheoryLift (R : Type) [Ring R] {F : (Discrete PEmpty.{1})ᵒᵖ ⥤ Type}
    {Y : (Discrete PEmpty.{1})ᵒᵖ ⥤ Cat.{0, 0}} (β : F ⋙ typeToCat ⟶ Y) :
    StableLift.{1} (pushforwardSupported (derivedTheory R) β) :=
  StableLift.derivedIdentity R _

/-- There `Rβ_{!+}` is the identity. For `R = k[X]` the ordinary colimits over `a` do not exist. -/
theorem nonempty_pushforwardPlus_iso (R : Type) [Ring R] :
    Nonempty (partialSupportOpens.pushforwardPlus (derivedTheoryLift R _) ≅
      𝟭 (DerivedCategory (ModuleCat.{0} R))) :=
  StableLift.nonempty_derivedIdentity_colimit_iso R _

/-- In the derived category of `k[X]` the ordinary colimits over `a` do not exist. -/
theorem not_hasColimitsOfShape (k : Type) [Field k] :
    ¬ HasColimitsOfShape (Set.Ioi (0 : ℚ))ᵒᵈ (DerivedCategory (ModuleCat.{0} (Polynomial k))) :=
  Telescope.not_hasColimitsOfShape_ratDual k

instance : Nonempty (PointSite.pointData.space.obj PointSite.point) := ⟨PUnit.unit⟩

/-- Example: on the site of one point, `D(X)` is the derived category of representations of the
groupoid `X(pt)`. -/
noncomputable abbrev pointSheaves (k : Type) [Field k] :
    PointSite.pointData.SheafTheory PointSite.isoSmooth fun X =>
      DerivedFunctors.Sheaves k ((DerivedFunctors.points PointSite.point).obj X) :=
  PointSite.theory _ k

/-- There, for the opens `{n | a ≤ 2 ^ n ≤ b}` of the integers, the functors `Rβ_{!+}`, `Rβ_{!-}`
and `Rβ_*` are pairwise different. -/
theorem exists_pushforwardPlus_ne (k : Type) [Field k] [Countable k] :
    ∃ (X S : (Discrete PUnit.{1})ᵒᵖ ⥤ Type) (U : PointSite.pointData.PartialSupportOpens X S)
      (L : StableLift.{1} (pushforwardSupported (pointSheaves k)
        (Functor.whiskerRight (prod.snd : X ⨯ S ⟶ S) typeToCat))),
      IsEmpty (U.pushforwardPlus L ≅ U.pushforwardMinus L) ∧
        IsEmpty (U.pushforwardPlus L ≅
          (pointSheaves k).pushforward (Functor.whiskerRight prod.snd typeToCat)) ∧
        IsEmpty (U.pushforwardMinus L ≅
          (pointSheaves k).pushforward (Functor.whiskerRight prod.snd typeToCat)) := by
  obtain ⟨X, S, U, h⟩ := PointSite.exists_partialSupportOpens (k := k) (P := PointSite.pointData)
  obtain ⟨L⟩ := DerivedFunctors.nonempty_stableLift_pointTheory (sm := PointSite.isoSmooth)
    (P := PointSite.pointData) (k := k) _ _
    (Functor.whiskerRight (prod.snd : X ⨯ S ⟶ S) typeToCat)
    (InfinityCat.isLocalizationAt_derivedOfFibrant _)
  exact ⟨X, S, U, L, h L⟩

end ComplementaryLemmas.PartialSupport
