import Canon.AlgebraicTopology.ModelCategory.Equivariant.Topological
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Data.Sum.Order
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Canon.Models.GSetBicomplete

universe v u v₁ u₁ v₂ u₂

open CategoryTheory
open Limits MonoidalCategory HomotopicalAlgebra Opposite

namespace CategoryTheory.EquivariantTopologicalSanity

/-- Any ordinary category is an ordinary category enriched in `Set`, where a morphism
`X ⟶ Y` corresponds to the map `* ⟶ D(X, Y)` picking it out. -/
abbrev typeEnrichedOrdinary
    (D : Type u) [Category.{v} D] : EnrichedOrdinaryCategory (Type v) D where
  toEnrichedCategory := enrichedCategoryTypeOfCategory D
  homEquiv :=
    { toFun := fun g ↦ ↾fun _ ↦ g
      invFun := fun pt ↦ pt PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by ext; rfl }
  homEquiv_id _ := by ext; rfl
  homEquiv_comp _ _ := by ext; rfl

section Corner

attribute [local instance]
  typeEnrichedOrdinary

/-- For enrichment in `Set`, surjectivity of `D(j*, q*)` says exactly that `j` lifts against `q`
(the case `G = 1` of MM, Lemma III.1.15).
Catalogue: ht-con-the-comparison-map-cg-i-p-for-a-model-category-gc. -/
theorem surjective_eHomCornerMap_iff
    {D : Type u} [Category.{v} D] {K L Y Z : D} (j : K ⟶ L) (q : Y ⟶ Z) :
    Function.Surjective (eHomCornerMap (Type v) j q) ↔
      HasLiftingProperty j q := by
  let S := Functor.PullbackObjObj.ofHasPullback (eHomFunctor (Type v) D) j q
  have fst_π : ∀ l : L ⟶ Y, S.fst (S.π l) = j ≫ l := fun l ↦ congrArg (fun ψ ↦ ψ l) S.π_fst
  have snd_π : ∀ l : L ⟶ Y, S.snd (S.π l) = l ≫ q := fun l ↦ congrArg (fun ψ ↦ ψ l) S.π_snd
  refine ⟨fun hsurj ↦ ⟨fun {f g} sq ↦ ?_⟩, fun hlift z ↦ ?_⟩
  · -- a commutative square is a point of the pullback, and a preimage of it is a lift
    obtain ⟨z, hzf, hzg⟩ := Types.exists_of_isPullback S.isPullback f g sq.w
    obtain ⟨l, rfl⟩ := hsurj z
    exact ⟨⟨⟨l, (fst_π l).symm.trans hzf, (snd_π l).symm.trans hzg⟩⟩⟩
  · -- a point of the pullback is a commutative square, and a lift of it is a preimage
    let f : K ⟶ Y := S.fst z
    let g : L ⟶ Z := S.snd z
    have sq : CommSq f j q g := ⟨congrArg (fun ψ ↦ ψ z) S.isPullback.w⟩
    have := hlift.sq_hasLift sq
    refine ⟨sq.lift, Types.ext_of_isPullback S.isPullback ?_ ?_⟩
    · exact (fst_π _).trans sq.fac_left
    · exact (snd_π _).trans sq.fac_right

variable (W : Type u₁) [Category.{v₁} W]
  [MonoidalCategory W] [HasPullbacks W]
  {D : Type u₂} [Category.{v₂} D]
  [EnrichedOrdinaryCategory W D]

/-- Projecting `D_G(j*, q*)` to its second factor gives postcomposition with `q`, that is
`D_G(id, q) : D_G(L, Y) ⟶ D_G(L, Z)`.
Catalogue: ht-con-the-comparison-map-cg-i-p-for-a-model-category-gc. -/
theorem eHomCornerMap_snd {K L Y Z : D} (j : K ⟶ L) (q : Y ⟶ Z) :
    eHomCornerMap W j q ≫ (Functor.PullbackObjObj.ofHasPullback (eHomFunctor W D) j q).snd =
      eHomWhiskerLeft W L q := by
  let S := Functor.PullbackObjObj.ofHasPullback (eHomFunctor W D) j q
  exact S.π_snd

/-- The degenerate case where `j` is the identity of `K`: one pulls back along `D_G(𝟙, Z) = 𝟙`, so
`D_G(𝟙*, q*)` is invertible.
Catalogue: ht-con-the-comparison-map-cg-i-p-for-a-model-category-gc. -/
theorem isIso_eHomCornerMap_id {K Y Z : D} (q : Y ⟶ Z) :
    IsIso (eHomCornerMap W (𝟙 K) q) := by
  let S := Functor.PullbackObjObj.ofHasPullback (eHomFunctor W D) (𝟙 K) q
  have hZ : IsIso (((eHomFunctor W D).map (𝟙 K).op).app Z) := inferInstance
  have hY : IsIso (((eHomFunctor W D).map (𝟙 K).op).app Y) := inferInstance
  have := S.isPullback.isIso_fst_of_isIso
  have hfac : eHomCornerMap W (𝟙 K) q ≫ S.fst = ((eHomFunctor W D).map (𝟙 K).op).app Y :=
    S.π_fst
  have : IsIso (eHomCornerMap W (𝟙 K) q ≫ S.fst) := by
    rw [hfac]
    exact hY
  exact IsIso.of_isIso_comp_right _ S.fst

end Corner

section GTopological

variable (W : Type u₁) [Category.{v₁} W] [MonoidalCategory W]
  [HasPullbacks W] [CategoryWithFibrations W]
  [CategoryWithWeakEquivalences W]
  {D : Type u₂} [Category.{v₂} D] [EnrichedOrdinaryCategory W D]
  [CategoryWithCofibrations D]
  [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]
  [GTopologicalModelCategory W D]
  {K L Y Z : D} (j : K ⟶ L) (q : Y ⟶ Z) [Cofibration j]

/-- Let `j` be an acyclic cofibration and `q` a fibration in a `G`-topological model category. Then
`D_G(j*, q*)` is an acyclic fibration in `W`.
Catalogue: ht-def-g-topological-model-category. -/
theorem trivialFibration_eHomCornerMap_of_left [WeakEquivalence j] [Fibration q] :
    trivialFibrations W (eHomCornerMap W j q) := by
  have hfib := GTopologicalModelCategory.fibration_eHomCornerMap (V := W) j q
  have hweq := GTopologicalModelCategory.weakEquivalence_eHomCornerMap_of_left (V := W) j q
  exact ⟨hfib.mem, mem_weakEquivalences _⟩

/-- Let `j` be a cofibration and `q` an acyclic fibration in a `G`-topological model category. Then
`D_G(j*, q*)` is an acyclic fibration in `W`.
Catalogue: ht-def-g-topological-model-category. -/
theorem trivialFibration_eHomCornerMap_of_right [Fibration q] [WeakEquivalence q] :
    trivialFibrations W (eHomCornerMap W j q) := by
  have hfib := GTopologicalModelCategory.fibration_eHomCornerMap (V := W) j q
  have hweq := GTopologicalModelCategory.weakEquivalence_eHomCornerMap_of_right (V := W) j q
  exact ⟨hfib.mem, mem_weakEquivalences _⟩

end GTopological

section SetModel

/-- The fibration structure on `Set` given by the surjective maps. -/
abbrev surjectiveFibrations :
    CategoryWithFibrations Type := ⟨fun _ _ g ↦ Function.Surjective g⟩

/-- The cofibration structure on `Set` containing all maps. -/
abbrev allCofibrations :
    CategoryWithCofibrations Type := ⟨⊤⟩

/-- The weak equivalence structure on `Set` containing all maps. -/
abbrev allWeakEquivalences :
    CategoryWithWeakEquivalences Type := ⟨⊤⟩

attribute [local instance] surjectiveFibrations typeEnrichedOrdinary allWeakEquivalences
  allCofibrations

/-- Non-instance: give `Set` the surjections as fibrations, and let every map be both a cofibration
and a weak equivalence. This is not `G`-topological over itself, since `Bool ⟶ *` fails to lift
against itself.
Catalogue: ht-def-g-topological-model-category. -/
theorem not_gTopologicalModelCategory_type :
    ¬ GTopologicalModelCategory Type Type := by
  intro hG
  let q : Bool ⟶ PUnit := ↾fun _ ↦ PUnit.unit
  have : Cofibration q := ⟨trivial⟩
  have : Fibration q := ⟨fun _ ↦ ⟨false, rfl⟩⟩
  have := (surjective_eHomCornerMap_iff q q).1 (hG.fibration_eHomCornerMap q q).mem
  have sq : CommSq (𝟙 Bool) q q (𝟙 PUnit) := ⟨rfl⟩
  -- the single value of the lift would have to equal every boolean
  have hval : ∀ b : Bool, sq.lift PUnit.unit = b :=
    fun b ↦ congrArg (fun ψ : Bool ⟶ Bool ↦ ψ b) sq.fac_left
  exact Bool.false_ne_true ((hval false).symm.trans (hval true))

end SetModel

section SetLifting

attribute [local instance] surjectiveFibrations typeEnrichedOrdinary

/-- Take `Set` with surjections as fibrations for the enriching category, so `G = 1`. If `D` is
`G`-topological, then its cofibrations lift against its fibrations (the case `G = 1` of MM,
Lemma III.1.15).
Catalogue: ht-def-g-topological-model-category. -/
theorem hasLiftingProperty_of_gTopologicalModelCategory
    {D : Type u} [Category.{0} D] [CategoryWithCofibrations D] [CategoryWithFibrations D]
    [CategoryWithWeakEquivalences D] [CategoryWithWeakEquivalences Type]
    [GTopologicalModelCategory Type D] {K L Y Z : D} (j : K ⟶ L) (q : Y ⟶ Z)
    [Cofibration j] [Fibration q] : HasLiftingProperty j q := by
  have hfib := GTopologicalModelCategory.fibration_eHomCornerMap (V := Type) j q
  exact (surjective_eHomCornerMap_iff j q).1 hfib.mem

end SetLifting

section Cube

variable {D : Type u}
  [Category.{v} D] [CategoryWithCofibrations D]
  [(cofibrations D).RespectsIso]

/-- For an `n`-cube the latching object at `∅` is initial, so the latching map there is a
cofibration exactly when the object `Q(∅)` is cofibrant.
Catalogue: ht-def-cofibrant-m-cube. -/
theorem cofibrations_cubeLatchingMap_empty_iff
    [HasInitial D] {n : ℕ} (Q : Finset (Fin n) ⥤ D) [HasColimit (cubeLatchingDiagram Q ∅)] :
    cofibrations D (cubeLatchingMap Q ∅) ↔
      IsCofibrant (Q.obj ∅) := by
  have noIdx : ∀ S : {S : Finset (Fin n) // S < ∅}, False :=
    fun S ↦ Finset.not_ssubset_empty _ S.2
  let hinit : IsInitial (colimit (cubeLatchingDiagram Q ∅)) := IsInitial.ofUniqueHom
    (fun T ↦ colimit.desc (cubeLatchingDiagram Q ∅) {
      pt := T
      ι := { app := fun S ↦ (noIdx S).elim, naturality := fun S ↦ (noIdx S).elim } })
    (fun _ _ ↦ colimit.hom_ext fun S ↦ (noIdx S).elim)
  have hfac : cubeLatchingMap Q ∅ =
      (hinit.uniqueUpToIso initialIsInitial).hom ≫ initial.to _ := hinit.hom_ext _ _
  rw [hfac, MorphismProperty.cancel_left_of_respectsIso (cofibrations D)]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.mem⟩

/-- For a `1`-cube the latching object at `{0}` is `Q(∅)`, so the latching map there is a
cofibration exactly when the edge `Q(∅) ⟶ Q({0})` is one.
Catalogue: ht-def-cofibrant-m-cube. -/
theorem cofibrations_cubeLatchingMap_singleton_iff
    (Q : Finset (Fin 1) ⥤ D) [HasColimit (cubeLatchingDiagram Q {0})] :
    cofibrations D (cubeLatchingMap Q {0}) ↔ cofibrations D
      (Q.map (homOfLE (Finset.empty_subset ({0} : Finset (Fin 1))))) := by
  let bot : {S : Finset (Fin 1) // S < {0}} := ⟨∅, Finset.ssubset_singleton_iff.2 rfl⟩
  have hbot : IsTerminal bot := IsTerminal.ofUniqueHom
    (fun S ↦ homOfLE (Finset.ssubset_singleton_iff.1 S.2).le) (fun _ _ ↦ rfl)
  have := isIso_ι_of_isTerminal hbot (cubeLatchingDiagram Q {0})
  have hcancel := MorphismProperty.cancel_left_of_respectsIso (cofibrations D)
    (colimit.ι (cubeLatchingDiagram Q {0}) bot) (cubeLatchingMap Q {0})
  have hedge : colimit.ι (cubeLatchingDiagram Q {0}) bot ≫ cubeLatchingMap Q {0} = Q.map
      (homOfLE (Finset.empty_subset ({0} : Finset (Fin 1)))) := colimit.ι_desc _ _
  rw [← hedge]
  exact hcancel.symm

/-- The degenerate case `m = 0`: the latching object at `∅` is initial, so a `0`-cube is
cofibrant exactly when its only vertex `Q(∅)` is a cofibrant object.
Catalogue: ht-def-cofibrant-m-cube. -/
theorem isCofibrantCube_zero_iff
    [HasInitial D] (Q : Finset (Fin 0) ⥤ D) [∀ S, HasColimit (cubeLatchingDiagram Q S)] :
    IsCofibrantCube Q ↔
      IsCofibrant (Q.obj ∅) := by
  refine ⟨fun hQ ↦ (cofibrations_cubeLatchingMap_empty_iff Q).1 (hQ ∅), fun h₀ S ↦ ?_⟩
  have hS : S = ∅ := Finset.ext fun k ↦ k.elim0
  subst hS
  exact (cofibrations_cubeLatchingMap_empty_iff Q).2 h₀

/-- The edge of a cofibrant `1`-cube `Q(∅) ⟶ Q({0})` is a cofibration, being the latching map at
`{0}`.
Catalogue: ht-def-cofibrant-m-cube. -/
theorem cofibration_map_of_isCofibrantCube_one
    (Q : Finset (Fin 1) ⥤ D) [∀ S, HasColimit (cubeLatchingDiagram Q S)]
    (hQ : IsCofibrantCube Q) :
    cofibrations D (Q.map (homOfLE
      (show (∅ : Finset (Fin 1)) ≤ {0} from Finset.empty_subset _))) := by
  exact (cofibrations_cubeLatchingMap_singleton_iff Q).1 (hQ {0})

/-- Cofibrant `1`-cubes are the cofibrations between cofibrant objects; explicitly, `Q(∅)`
must be a cofibrant object and the edge `Q(∅) ⟶ Q({0})` a cofibration.
Catalogue: ht-def-cofibrant-m-cube. -/
theorem isCofibrantCube_one_iff
    [HasInitial D] (Q : Finset (Fin 1) ⥤ D) [∀ S, HasColimit (cubeLatchingDiagram Q S)] :
    IsCofibrantCube Q ↔
      IsCofibrant (Q.obj ∅) ∧ cofibrations D
        (Q.map (homOfLE (Finset.empty_subset ({0} : Finset (Fin 1))))) := by
  constructor
  · intro hQ
    exact ⟨(cofibrations_cubeLatchingMap_empty_iff Q).1 (hQ ∅),
      (cofibrations_cubeLatchingMap_singleton_iff Q).1 (hQ {0})⟩
  · rintro ⟨hobj, hedge⟩
    intro S
    have hS : S ⊆ {0} := fun k _ ↦ Finset.mem_singleton.2 (Fin.fin_one_eq_zero k)
    rcases Finset.subset_singleton_iff.1 hS with rfl | rfl
    · exact (cofibrations_cubeLatchingMap_empty_iff Q).2 hobj
    · exact (cofibrations_cubeLatchingMap_singleton_iff Q).2 hedge

end Cube

section Bicomplete

variable {C : Type u}
  [Category.{v} C]

section Helpers

attribute [local instance]
  enrichedCategoryTypeOfCategory

/-- Over `Set`, the tensor of `c` with a set `J` is the coproduct `∐_J c` of copies of
`c`. -/
noncomputable def copowerTensor
    (J : Type v) (c : C) [HasCoproduct fun _ : J ↦ c] : EnrichedTensor (Type v) J c where
  obj := ∐ fun _ : J ↦ c
  unit := ↾fun k ↦ Limits.Sigma.ι (fun _ : J ↦ c) k
  isIso_comparison d := by
    rw [isIso_iff_bijective]
    refine ⟨?_, ?_⟩
    · intro f g h
      refine Limits.Sigma.hom_ext _ _ fun k ↦ ?_
      exact congrArg (fun ψ : J ⟶ (c ⟶ d) ↦ ψ k) h
    · intro φ
      refine ⟨Limits.Sigma.desc fun k ↦ (show J ⟶ (c ⟶ d) from φ) k,
        ConcreteCategory.hom_ext _ _ fun k ↦ ?_⟩
      exact Limits.Sigma.ι_desc _ k

/-- The `A`-fold power `∏_A n`, viewed as a cotensor over `Set`. -/
noncomputable def powerCotensor
    (J : Type v) (d : C) [HasProduct fun _ : J ↦ d] : EnrichedCotensor (Type v) J d where
  obj := ∏ᶜ fun _ : J ↦ d
  counit := ↾fun k ↦ Pi.π (fun _ : J ↦ d) k
  isIso_comparison b := by
    rw [isIso_iff_bijective]
    refine ⟨?_, ?_⟩
    · intro f g h
      refine Pi.hom_ext _ _ fun k ↦ ?_
      exact congrArg (fun ψ : J ⟶ (b ⟶ d) ↦ ψ k) h
    · intro φ
      refine ⟨Pi.lift fun k ↦ (show J ⟶ (b ⟶ d) from φ) k,
        ConcreteCategory.hom_ext _ _ fun k ↦ ?_⟩
      exact Pi.lift_π _ k

end Helpers

attribute [local instance]
  typeEnrichedOrdinary in
/-- Instance (`G = 1`, `V = Set`): any category with all small limits and colimits is bicomplete
as a `Set`-category; copowers serve as tensors and powers as cotensors.
Catalogue: ht-def-bicomplete-g-category. -/
theorem bicomplete_of_hasLimits_of_hasColimits
    [HasLimits C] [HasColimits C] : EnrichedOrdinaryCategory.Bicomplete (Type v) C := by
  refine ⟨⟨fun J c ↦ ⟨copowerTensor J c⟩⟩, ⟨fun J c ↦ ⟨powerCotensor J c⟩⟩, ?_, ?_⟩
  · infer_instance
  · infer_instance

/-- In a bicomplete `G`-category, the category `GC` of `G`-maps admits every small coproduct.
Catalogue: ht-def-bicomplete-g-category. -/
theorem hasCoproducts_of_bicomplete
    (W : Type u₁) [Category.{v} W] [MonoidalCategory W] [MonoidalClosed W] [SymmetricCategory W]
    {E : Type u₂} [Category.{v} E] [EnrichedOrdinaryCategory W E]
    (hE : EnrichedOrdinaryCategory.Bicomplete W E) : HasCoproducts.{v} E := by
  have := hE.hasColimits
  exact fun _ ↦ inferInstance

attribute [local instance]
  typeEnrichedOrdinary in
/-- Degenerate case: a bicomplete `Set`-category has an initial object, so the empty category is
not one.
Catalogue: ht-def-bicomplete-g-category. -/
theorem not_bicomplete_discrete_pempty : ¬ EnrichedOrdinaryCategory.Bicomplete Type
    (Discrete PEmpty.{1}) := by
  intro hbic
  have := hbic.hasColimits
  exact (⊥_ (Discrete PEmpty.{1})).as.elim

end Bicomplete

section RightExact

variable {W : Type u} [Category.{v} W] [MonoidalCategory W]
  [MonoidalClosed W] {A : Type u₁} [EnrichedCategory W A]
  {B : Type u₂} [EnrichedCategory W B] {Φ : EnrichedFunctor W A B}

/-- On `G`-fixed categories, a right exact `G`-functor takes initial objects to initial objects.
Catalogue: ht-def-right-exact-g-functor. -/
theorem IsRightExact.preservesInitial
    (hΦ : Φ.IsRightExact) : PreservesColimitsOfShape (Discrete PEmpty.{1}) Φ.forget := by
  have := hΦ.preservesFiniteColimits
  infer_instance

/-- Pushouts of `G`-maps are preserved by every right exact `G`-functor.
Catalogue: ht-def-right-exact-g-functor. -/
theorem IsRightExact.preservesPushouts
    (hΦ : Φ.IsRightExact) : PreservesColimitsOfShape WalkingSpan Φ.forget := by
  have := hΦ.preservesFiniteColimits
  infer_instance

end RightExact

section RightExactSet

attribute [local instance]
  enrichedCategoryTypeOfCategory

/-- For `V = Set` (`G = 1`), right exact `G`-functors preserve copowers: applying the tensor clause
to the copower tensor shows that the image of the cofan of `∐_A c` exhibits `F(∐_A c)` as the
coproduct of `A` copies of `F(c)`.
Catalogue: ht-def-right-exact-g-functor. -/
theorem IsRightExact.isColimit_cofan_copower
    {A : Type u₁} [Category.{v} A] {B : Type u₂} [Category.{v} B]
    {Φ : EnrichedFunctor (Type v) A B} (hΦ : Φ.IsRightExact) (J : Type v) (a : A)
    [HasCoproduct fun _ : J ↦ a] :
    Nonempty (IsColimit (Cofan.mk (Φ.obj (∐ fun _ : J ↦ a))
      fun k ↦ Φ.map a _ (Sigma.ι (fun _ : J ↦ a) k))) := by
  let e (b : B) : (Φ.obj (∐ fun _ : J ↦ a) ⟶ b) ≃ (J ⟶ (Φ.obj a ⟶ b)) :=
    Equiv.ofBijective (tensorComparison (Type v) ((copowerTensor J a).unit ≫ Φ.map a _) b)
      ((isIso_iff_bijective _).1 (hΦ.preservesTensors J a (copowerTensor J a) b))
  refine ⟨Cofan.IsColimit.mk _ (fun s ↦ (e s.pt).symm (↾s.inj)) (fun s k ↦ ?_)
    fun s m hm ↦ ?_⟩
  · exact congrArg (fun ψ : J ⟶ (Φ.obj a ⟶ s.pt) ↦ ψ k)
      ((e s.pt).apply_symm_apply (↾s.inj))
  · refine (e s.pt).injective ?_
    rw [Equiv.apply_symm_apply]
    exact ConcreteCategory.hom_ext _ _ fun k ↦ hm k

/-- The `Set`-functor with constant value `PUnit`, collapsing each hom-set to `{𝟙}`. -/
def constPUnitEnrichedFunctor
    (A : Type u₁) [Category.{0} A] : EnrichedFunctor Type A Type where
  obj _ := PUnit
  map _ _ := ↾fun _ ↦ 𝟙 PUnit
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Non-instance: right exactness fails for the constant `Set`-functor `Set ⥤ Set` at `PUnit`,
since the empty copower is initial while its image `*` is not.
Catalogue: ht-def-right-exact-g-functor. -/
theorem not_isRightExact_constPUnitEnrichedFunctor : ¬ EnrichedFunctor.IsRightExact Type
    (constPUnitEnrichedFunctor Type) := by
  intro hexact
  rcases IsRightExact.isColimit_cofan_copower hexact PEmpty PUnit with ⟨hcolim⟩
  have hmaps := hcolim.hom_ext (f := (↾fun _ ↦ true : PUnit ⟶ Bool)) (f' := ↾fun _ ↦ false)
    fun j ↦ j.as.elim
  have hbool : true = false := congrArg (fun φ : PUnit ⟶ Bool ↦ φ PUnit.unit) hmaps
  exact Bool.false_ne_true hbool.symm

end RightExactSet

section Induced

variable {A : Type u₁} [Category.{v₁} A]
  {T : Type u₂} [Category.{v₂} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ k : ℤ, (shiftFunctor T k).Additive]
  [Pretriangulated T] (Φ : A ⥤ T)

/-- An object belongs to `Sp^{BG}_ind` exactly when it belongs to each replete triangulated
subcategory in which all induced objects lie.
Catalogue: ht-def-induced-g-spectrum. -/
lemma mem_inducedSpectra_iff (Y : T) :
    Φ.inducedSpectra Y ↔ ∀ P : ObjectProperty T,
      P.IsTriangulated → P.IsClosedUnderIsomorphisms → Φ.essImage ≤ P → P Y := by
  constructor
  · intro hY P htri hiso himg
    exact sInf_le (α := ObjectProperty T) (a := P)
      (s := {R | R.IsTriangulated ∧ R.IsClosedUnderIsomorphisms ∧ Φ.essImage ≤ R})
      ⟨htri, hiso, himg⟩ Y hY
  · intro hY
    exact (le_sInf (a := (fun Z ↦ Z = Y : ObjectProperty T))
      fun P hP Z (hZ : Z = Y) ↦ hZ ▸ hY P hP.1 hP.2.1 hP.2.2) Y rfl

/-- `Sp^{BG}_ind` contains the induced spectrum `⊕_{g ∈ G} X` (the source takes `X = S`).
Catalogue: ht-def-induced-g-spectrum. -/
theorem obj_mem_inducedSpectra (a : A) : Φ.inducedSpectra (Φ.obj a) := by
  refine (mem_inducedSpectra_iff Φ _).2 ?_
  intro P _ _ himg
  exact himg _ (Φ.obj_mem_essImage a)

/-- Degenerate case: for any induction functor at all, `Sp^{BG}_ind` contains the zero objects.
Catalogue: ht-def-induced-g-spectrum. -/
theorem zero_mem_inducedSpectra {O : T} (hO : IsZero O) :
    Φ.inducedSpectra O := by
  refine (mem_inducedSpectra_iff Φ _).2 ?_
  intro P htri hiso _
  obtain ⟨Z, hZ, hPZ⟩ := htri.toContainsZero.exists_zero
  exact P.prop_of_iso (hZ.iso hO) hPZ

/-- Suspending or looping stays inside `Sp^{BG}_ind`: it is stable under `X ↦ X⟦n⟧` for each
`n ∈ ℤ`.
Catalogue: ht-def-induced-g-spectrum. -/
theorem shift_mem_inducedSpectra {Y : T}
    (hY : Φ.inducedSpectra Y) (k : ℤ) : Φ.inducedSpectra ((shiftFunctor T k).obj Y) := by
  refine (mem_inducedSpectra_iff Φ _).2 ?_
  intro P htri hiso himg
  have hPY : P Y := (mem_inducedSpectra_iff Φ Y).1 hY P htri hiso himg
  exact P.le_shift k Y hPY

/-- Minimality: any replete triangulated subcategory that contains the induced objects contains
`Sp^{BG}_ind` (which therefore need not be, for instance, the whole of `Sp^{BG}`).
Catalogue: ht-def-induced-g-spectrum. -/
theorem inducedSpectra_le {P : ObjectProperty T}
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] (himg : Φ.essImage ≤ P) :
    Φ.inducedSpectra ≤ P := by
  intro Y hY
  exact (mem_inducedSpectra_iff Φ Y).1 hY P inferInstance inferInstance himg

end Induced

section ConcreteRows

/-- Non-instance: let `Set` be enriched over itself, with all maps both cofibrations and weak
equivalences, and with a map a fibration when its target is inhabited. This is not
`G`-topological: taking `i = 𝟙_*` and the fibration `p : ∅ ⟶ *`, the map `C(i*, p*)` lands in
`C(*, ∅) ×_{C(*, *)} C(*, *)`, which is empty. Catches a class without the fibration clause, i.e.
with the weak-equivalence clauses alone. Catalogue: ht-def-g-topological-model-category. -/
theorem not_gTopologicalModelCategory_of_nonempty_fibrations : ¬ @GTopologicalModelCategory Type
    _ _ _ ⟨fun _ B _ ↦ Nonempty B⟩ ⟨⊤⟩
    Type _ (MonoidalClosed.enrichedOrdinaryCategorySelf Type)
    ⟨⊤⟩ ⟨fun _ B _ ↦ Nonempty B⟩ ⟨⊤⟩ := by
  intro hG
  let enr := MonoidalClosed.enrichedOrdinaryCategorySelf Type
  let fib : CategoryWithFibrations Type := .mk fun _ B _ ↦ Nonempty B
  let cof : CategoryWithCofibrations Type := .mk ⊤
  let r : (PEmpty : Type) ⟶ PUnit := ↾PEmpty.elim
  have hid : Cofibration (𝟙 (PUnit : Type)) := .mk trivial
  have hr : Fibration r := .mk ⟨PUnit.unit⟩
  obtain ⟨w⟩ := (hG.fibration_eHomCornerMap (𝟙 PUnit) r).mem
  exact PEmpty.elim ((show PUnit ⟶ PEmpty from
    (Functor.PullbackObjObj.ofHasPullback (eHomFunctor Type Type) (𝟙 PUnit) r).fst w)
      PUnit.unit)

/-- Non-instance: enrich `Set` over itself. As `V`, give it all maps as fibrations and no weak
equivalence; as `C`, give it all maps as fibrations, the isomorphisms as weak equivalences and the
non-isomorphisms as cofibrations. The result is not `G`-topological: the right-hand clause, by
which an acyclic fibration yields an acyclic comparison map, fails for the cofibration `∅ ⟶ *` and
the acyclic fibration `𝟙_*`. As no cofibration is a weak equivalence, the left clause holds
vacuously. Catches a class lacking the right-hand acyclicity clause.
Catalogue: ht-def-g-topological-model-category-2. -/
theorem not_gTopologicalModelCategory_of_weakEquivalences_bot : ¬ @GTopologicalModelCategory
    Type _ _ _ (.mk ⊤) (.mk ⊥) Type _ (MonoidalClosed.enrichedOrdinaryCategorySelf Type)
    (.mk fun _ _ k ↦ ¬ IsIso k) (.mk ⊤) (.mk (MorphismProperty.isomorphisms Type)) := by
  intro hG
  let weq : CategoryWithWeakEquivalences Type := .mk (MorphismProperty.isomorphisms Type)
  let fib : CategoryWithFibrations Type := .mk ⊤
  let cof : CategoryWithCofibrations Type := .mk fun _ _ k ↦ ¬ IsIso k
  let e : (PEmpty : Type) ⟶ PUnit := ↾PEmpty.elim
  have he : Cofibration e := ⟨fun hiso ↦ ((CategoryTheory.inv e) PUnit.unit).elim⟩
  have hfib : Fibration (𝟙 (PUnit : Type)) := .mk trivial
  have hweq : WeakEquivalence (𝟙 (PUnit : Type)) :=
    ⟨show IsIso (𝟙 (PUnit : Type)) from inferInstance⟩
  have hbot := hG.weakEquivalence_eHomCornerMap_of_right e (𝟙 PUnit)
  exact hbot.mem

/-- Non-instance (`m = 0`): let the cofibrations of `Set` be the isomorphisms. Then the `0`-cube
with value `*` is not cofibrant, because the source of its latching map at `B = ∅` is an empty
colimit and so has no point. Catches a latching diagram indexed by `A ⊆ B` in place of `A ⊊ B`,
which would turn all latching maps into isomorphisms. Catalogue: ht-def-cofibrant-m-cube. -/
theorem not_isCofibrantCube_const_punit : ¬ @IsCofibrantCube Type _ 0
    ⟨MorphismProperty.isomorphisms Type⟩ ((Functor.const (Finset (Fin 0))).obj PUnit) _ := by
  intro hcube
  -- an invertible latching map at `∅` leaves the vertex there without points
  have key (Q : Finset (Fin 0) ⥤ Type) (hQ : IsIso (cubeLatchingMap Q ∅)) (x : Q.obj ∅) :
      False := by
    have hmaps : ∀ f g : colimit (cubeLatchingDiagram Q ∅) ⟶ Bool, f = g :=
      fun _ _ ↦ colimit.hom_ext fun B ↦ (Finset.not_ssubset_empty _ B.2).elim
    have hbool : true = false := congrArg
      (fun ψ : colimit (cubeLatchingDiagram Q ∅) ⟶ Bool ↦ ψ (inv (cubeLatchingMap Q ∅) x))
      (hmaps (↾fun _ ↦ true) (↾fun _ ↦ false))
    exact Bool.false_ne_true hbool.symm
  exact key ((Functor.const (Finset (Fin 0))).obj PUnit) (hcube ∅) PUnit.unit

attribute [local instance]
  enrichedCategoryTypeOfCategory in
/-- Instance (`V = Set`): the `Set`-functor that sends the point to `∅` in `Set` is right exact.
Tensors are preserved because `C(∅, n)` and `[v, C(∅, n)]` each have one element; finite colimits
are preserved because the vertex of every resulting cocone is initial. Since `∅` is not terminal,
the functor is not left exact. Catches right exactness taken to mean preserving finite limits.
Catalogue: ht-def-right-exact-g-functor. -/
theorem isRightExact_const_pempty : EnrichedFunctor.IsRightExact Type
    (EnrichedFunctor.mk (V := Type) (C := Discrete PUnit.{1}) (D := Type)
      (fun _ ↦ PEmpty) (fun _ _ ↦ ↾fun _ ↦ 𝟙 PEmpty)
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)) := by
  have huniq : ∀ {Y : Type} (f g : PEmpty ⟶ Y), f = g := by
    intro Y f g
    ext x
    exact x.elim
  have hforget : ∀ {Y : ForgetEnrichment Type Type}
      (f g : ForgetEnrichment.of Type (PEmpty : Type) ⟶ Y), f = g := by
    intro Y f g
    refine (ForgetEnrichment.homOf_homTo Type f).symm.trans
      (Eq.trans ?_ (ForgetEnrichment.homOf_homTo Type g))
    congr 1
    ext u
    exact huniq _ _
  let fromEmpty (Y : Type) :
      ForgetEnrichment.of Type (PEmpty : Type) ⟶ ForgetEnrichment.of Type Y :=
    ForgetEnrichment.homOf Type (↾fun _ ↦ ↾PEmpty.elim)
  refine ⟨fun J b S d ↦ ?_, ?_⟩
  · rw [isIso_iff_bijective]
    refine ⟨fun f g _ ↦ huniq f g, fun y ↦ ⟨↾PEmpty.elim, ?_⟩⟩
    exact ConcreteCategory.hom_ext (X := J) (Y := PEmpty ⟶ d) _ _ fun _ ↦ huniq _ _
  · refine ⟨fun I _ _ ↦ ⟨fun {K} ↦ ⟨fun {t} _ ↦ ⟨?_⟩⟩⟩⟩
    exact {
      desc := fun r ↦ fromEmpty r.pt
      fac := fun _ _ ↦ hforget _ _
      uniq := fun _ _ _ ↦ hforget _ _ }

/-- Degenerate case: inducing from the empty diagram already yields all zero objects of `K(ℤ)`.
Although the essential image of a functor out of an empty category is empty, zero objects lie in
any triangulated subcategory, in particular the least one. Catches `Sp^{BG}_ind` taken to be just
the essential image of the induction. Catalogue: ht-def-induced-g-spectrum. -/
theorem zero_mem_inducedSpectra_empty
    (O : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) (hO : IsZero O) :
    (Functor.empty (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))).inducedSpectra O := by
  exact zero_mem_inducedSpectra _ hO

/-- Non-instance (`V = Set`): order `ℕ ⊕ₗ Ordinalᵒᵈ` linearly, with the ordinals reversed and placed
above all natural numbers, and regard it as a thin category with small homs. It is not a bicomplete
`Set`-category: no ordinal above the chain `ℕ` is the largest one, so `ℕ` has no supremum. On the
other hand the order is complete (a small family of ordinals is bounded), finite joins exist, and
it is tensored and cotensored (`v ⊗ m` is `m`, except that it is `⊥` when `v = ∅`). Catches a
bicompleteness that requires only finite colimits of `GC`.
Catalogue: ht-def-bicomplete-g-category. -/
theorem not_bicomplete_lex_nat_ordinal : letI : Category.{0} (Lex (ℕ ⊕ Ordinal.{0}ᵒᵈ)) :=
      { Hom := fun a b ↦ PLift (a ≤ b)
        id := fun _ ↦ ⟨le_rfl⟩
        comp := fun r s ↦ ⟨r.1.trans s.1⟩ }
    letI : EnrichedOrdinaryCategory Type (Lex (ℕ ⊕ Ordinal.{0}ᵒᵈ)) := {
        toEnrichedCategory :=
          enrichedCategoryTypeOfCategory (Lex (ℕ ⊕ Ordinal.{0}ᵒᵈ))
        homEquiv :=
          { toFun := fun r ↦ TypeCat.ofHom fun _ ↦ r
            invFun := fun φ ↦ φ PUnit.unit
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ by ext; rfl }
        homEquiv_id := fun _ ↦ by ext; rfl
        homEquiv_comp _ _ := by ext; rfl }
    ¬ EnrichedOrdinaryCategory.Bicomplete Type
        (Lex (ℕ ⊕ Ordinal.{0}ᵒᵈ)) := by
  intro hbic
  -- The order-theoretic core: the copy of `ℕ` has no least upper bound.
  have key : ¬ ∃ c : Lex (ℕ ⊕ Ordinal.{0}ᵒᵈ), (∀ n : ℕ, toLex (Sum.inl n) ≤ c) ∧
      ∀ d : Lex (ℕ ⊕ Ordinal.{0}ᵒᵈ), (∀ n : ℕ, toLex (Sum.inl n) ≤ d) → c ≤ d := by
    rintro ⟨c, hub, hleast⟩
    rcases hc : ofLex c with k | o
    · have hk := hub (k + 1)
      rw [← toLex_ofLex c, hc, Sum.Lex.inl_le_inl_iff] at hk
      exact Nat.not_succ_le_self k hk
    · have ho := hleast (toLex (Sum.inr (OrderDual.toDual (Order.succ (OrderDual.ofDual o)))))
        fun _ ↦ Sum.Lex.inl_le_inr _ _
      rw [← toLex_ofLex c, hc, Sum.Lex.inr_le_inr_iff, OrderDual.le_toDual] at ho
      exact lt_irrefl _ ((Order.lt_succ (OrderDual.ofDual o)).trans_le ho)
  let thin : Category.{0} (Lex (ℕ ⊕ Ordinal.{0}ᵒᵈ)) :=
    { Hom := fun a b ↦ PLift (a ≤ b)
      id := fun _ ↦ ⟨le_rfl⟩
      comp := fun r s ↦ ⟨r.1.trans s.1⟩ }
  let enr : EnrichedOrdinaryCategory Type (Lex (ℕ ⊕ Ordinal.{0}ᵒᵈ)) :=
    { toEnrichedCategory :=
        enrichedCategoryTypeOfCategory (Lex (ℕ ⊕ Ordinal.{0}ᵒᵈ))
      homEquiv :=
        { toFun := fun r ↦ TypeCat.ofHom fun _ ↦ r
          invFun := fun φ ↦ φ PUnit.unit
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ by ext; rfl }
      homEquiv_id := fun _ ↦ by ext; rfl
      homEquiv_comp _ _ := by ext; rfl }
  have hcolim := hbic.hasColimits
  -- A coproduct of the chain would be such a bound.
  let chain : ℕ → Lex (ℕ ⊕ Ordinal.{0}ᵒᵈ) :=
    fun n ↦ toLex (Sum.inl n : ℕ ⊕ Ordinal.{0}ᵒᵈ)
  have hupper (n : ℕ) : chain n ≤ ∐ chain := PLift.down (Sigma.ι chain n)
  have hlowest (b : Lex (ℕ ⊕ Ordinal.{0}ᵒᵈ)) (hb : ∀ n : ℕ, chain n ≤ b) : ∐ chain ≤ b :=
    PLift.down (Sigma.desc (f := chain) (P := b) fun n ↦ PLift.up (hb n))
  exact key ⟨∐ chain, hupper, hlowest⟩

end ConcreteRows

end EquivariantTopologicalSanity

namespace EquivariantTopologicalSanity

/-- Instance (`G = ℤ/2`): the category of `ℤ/2`-sets, self-enriched through its internal homs, is a
bicomplete `ℤ/2`-category. The source does not contain this example. It is what `T_G` over itself
(which the source does not name) becomes when based spaces are replaced by unbased discrete ones
and `∧` by the cartesian product; since `C = V`, tensors and cotensors come from the closed
structure (`tensored_self`, `cotensored_self`). The definition followed is Mandell–May's
(Equivariant orthogonal spectra and S-modules, Chapter IV, §3, prose before Theorem 3.10, p. 67):
a `G`-category tensored and cotensored over `V` whose `G`-fixed category is complete and
cocomplete.
The example of Chapter I, §2 is a different one: its tensor is levelwise, by spaces (which here
corresponds to `V = Set` and the copowers of `bicomplete_topCat`).
Identification: objects are sets with a `ℤ/2`-action, i.e. functors `SingleObj (ℤ/2) ⥤ Type`. The
hom-object `C_G(X, Y)` consists of all functions `X ⟶ Y`, acted on by conjugation, and the
`ℤ/2`-maps (the category `GC`) are its fixed points. The tensor of `v` and `m` is `m × v` with the
diagonal action; the cotensor of `n` by `v` is the set of functions `[v, n]` with conjugation.
The statement names the closed structure used: Mathlib's pointwise one on functors out of a
groupoid.
Catalogue: ht-def-bicomplete-g-category. -/
theorem bicomplete_zTwoSet : letI : MonoidalClosed ZTwoSet :=
      Functor.monoidalClosed
    letI : EnrichedOrdinaryCategory ZTwoSet ZTwoSet :=
      MonoidalClosed.enrichedOrdinaryCategorySelf ZTwoSet
    EnrichedOrdinaryCategory.Bicomplete ZTwoSet
      ZTwoSet := by
  let closed : MonoidalClosed ZTwoSet := Functor.monoidalClosed
  let enr := MonoidalClosed.enrichedOrdinaryCategorySelf ZTwoSet
  refine ⟨tensored_zTwoSet, ?_, hasLimits_zTwoSet, ?_⟩
  · exact cotensored_zTwoSet
  · exact hasColimits_zTwoSet

/-- The tensor in `bicomplete_zTwoSet`, identified: `v ⊗ m` has underlying set `m × v`. This holds
by `rfl`, and nothing is said here about the action.
Catalogue: ht-def-bicomplete-g-category. -/
theorem bicomplete_zTwoSet_tensor_obj (S M : ZTwoSet)
    (pt : SingleObj (Multiplicative (ZMod 2))) :
    letI : MonoidalClosed ZTwoSet :=
      Functor.monoidalClosed
    letI : EnrichedCategory ZTwoSet ZTwoSet := MonoidalClosed.enrichedCategorySelf ZTwoSet
    (selfTensor S M).obj.obj pt = (M.obj pt × S.obj pt) :=
  selfTensor_obj_obj S M pt

/-- The cotensor in `bicomplete_zTwoSet`, identified: `n^v` has as underlying set all functions
`v ⟶ n`. This holds by `rfl`, and nothing is said here about the action.
Catalogue: ht-def-bicomplete-g-category. -/
theorem bicomplete_zTwoSet_cotensor_obj (S N : ZTwoSet)
    (pt : SingleObj (Multiplicative (ZMod 2))) :
    letI : MonoidalClosed ZTwoSet :=
      Functor.monoidalClosed
    letI : EnrichedCategory ZTwoSet ZTwoSet := MonoidalClosed.enrichedCategorySelf ZTwoSet
    (selfCotensor S N).obj.obj pt = (S.obj pt ⟶ N.obj pt) :=
  selfCotensor_obj_obj S N pt

/-- `ℤ/2`-maps `v ⊗ m ⟶ n` are in bijection with `ℤ/2`-maps `m ⟶ n^v`. This follows formally from
the two clauses, for any tensor and cotensor in any `V`-category; after unfolding `selfTensor` and
`selfCotensor` it is Mathlib's `ihom` adjunction. It is not a theorem of the source, and only the
bijection is stated, not its naturality.
Catalogue: ht-def-bicomplete-g-category. -/
theorem bicomplete_zTwoSet_tensor_hom_equiv (S M N : ZTwoSet) :
    letI : MonoidalClosed ZTwoSet :=
      Functor.monoidalClosed
    letI : EnrichedCategory ZTwoSet ZTwoSet := MonoidalClosed.enrichedCategorySelf ZTwoSet
    Nonempty (((selfTensor S M).obj ⟶ N) ≃ (M ⟶ (selfCotensor S N).obj)) :=
  nonempty_selfTensor_hom_equiv S M N

/-- The tensor clause of `bicomplete_zTwoSet` has real content: tensoring the free orbit `ℤ/2` with
the point gives a `ℤ/2`-set without fixed points.
Catalogue: ht-def-bicomplete-g-category. -/
theorem bicomplete_zTwoSet_tensor_regular_no_fixed_point : letI : MonoidalClosed ZTwoSet :=
      Functor.monoidalClosed
    letI : EnrichedCategory ZTwoSet ZTwoSet := MonoidalClosed.enrichedCategorySelf ZTwoSet
    IsEmpty (𝟙_ ZTwoSet ⟶ (selfTensor zTwoRegular (𝟙_ ZTwoSet)).obj) := by
  exact isEmpty_unit_hom_selfTensor_regular

/-- Distinguishes `bicomplete_zTwoSet` from the degenerate term `bicomplete_topCat`, where `V = Set`
and each tensor is a copower `∐_A m` by a set: here the free orbit tensored with the point is not
isomorphic to any coproduct of points.
Catalogue: ht-def-bicomplete-g-category. -/
theorem bicomplete_zTwoSet_tensor_regular_not_copower (J : Type) :
    letI : MonoidalClosed ZTwoSet :=
      Functor.monoidalClosed
    letI : EnrichedCategory ZTwoSet ZTwoSet := MonoidalClosed.enrichedCategorySelf ZTwoSet
    IsEmpty ((selfTensor zTwoRegular (𝟙_ ZTwoSet)).obj ≅ ∐ fun _ : J ↦ 𝟙_ ZTwoSet) :=
  isEmpty_selfTensor_regular_iso_sigma J

/-- The same distinction from the degenerate term `bicomplete_topCat`, now for an arbitrary tensor
that the clause `tensored` could provide at `bicomplete_zTwoSet`: whichever tensor of the free
orbit with the point is chosen, it is not isomorphic to a coproduct of points.
Catalogue: ht-def-bicomplete-g-category. -/
theorem bicomplete_zTwoSet_enrichedTensor_regular_not_copower : letI : MonoidalClosed ZTwoSet :=
      Functor.monoidalClosed
    letI : EnrichedOrdinaryCategory ZTwoSet ZTwoSet :=
      MonoidalClosed.enrichedOrdinaryCategorySelf ZTwoSet
    letI : EnrichedCategory ZTwoSet ZTwoSet := MonoidalClosed.enrichedCategorySelf ZTwoSet
    ∀ (τ : EnrichedTensor ZTwoSet zTwoRegular (𝟙_ ZTwoSet)) (J : Type),
      IsEmpty (τ.obj ≅ ∐ fun _ : J ↦ 𝟙_ ZTwoSet) := by
  intro τ J
  exact isEmpty_enrichedTensor_regular_iso_sigma τ J

section RightExactZTwo

attribute [local instance]
  MonoidalClosed.enrichedCategorySelf in
/-- For a monoidal closed `V` enriched over itself, `X ⊗ -` is a right exact `V`-functor.
All tensors are preserved, and the underlying functor is `tensorLeft X`, a left adjoint.
Catalogue: ht-def-right-exact-g-functor. -/
theorem isRightExact_tensorLeftEnrichedFunctor
    {E : Type u} [Category.{v} E] [MonoidalCategory E] [MonoidalClosed E] (c : E) :
    (tensorLeftEnrichedFunctor c).IsRightExact := by
  refine ⟨fun _ _ t n ↦ ?_, preservesFiniteColimits_tensorLeftEnrichedFunctor c⟩
  exact isIso_tensorComparison_tensorLeftHomMap c t n

/-- Instance (`G = ℤ/2`): the `ℤ/2`-functor `ℤ/2 ⊗ -` on self-enriched `ℤ/2`-sets, i.e. the product
with the free orbit under the diagonal action, is right exact. The source does not contain this
example, which is the unbased, discrete counterpart of smashing with a free orbit; the kind
appearing in the source is the left adjoint `G`-functor `N` of Theorem 3.10. Right exactness of a
`G`-functor is defined as in Mandell–May (Equivariant orthogonal spectra and S-modules,
Chapter IV, §3, p. 67).
Identification: objects are sets with a `ℤ/2`-action; `a` is sent to `zTwoRegular ⊗ a`, whose
underlying set is `ℤ/2 × a`, and on internal homs the functor is `f ↦ ℤ/2 × f`
(`tensorLeftHomMap`). The tensor clause ranges over all tensors over `ℤ/2`-sets, including ones
that are not copowers (`bicomplete_zTwoSet_enrichedTensor_regular_not_copower`).
Catalogue: ht-def-right-exact-g-functor. -/
theorem isRightExact_tensorLeft_zTwoRegular : letI : MonoidalClosed ZTwoSet :=
      Functor.monoidalClosed
    letI : EnrichedCategory ZTwoSet ZTwoSet := MonoidalClosed.enrichedCategorySelf ZTwoSet
    (tensorLeftEnrichedFunctor zTwoRegular).IsRightExact :=
  letI : MonoidalClosed ZTwoSet :=
    Functor.monoidalClosed
  isRightExact_tensorLeftEnrichedFunctor (E := ZTwoSet) zTwoRegular

/-- The functor of `isRightExact_tensorLeft_zTwoRegular`, identified on objects: `a` goes to a
`ℤ/2`-set with underlying set `ℤ/2 × a`. This holds by `rfl`, and nothing is said here about the
action.
Catalogue: ht-def-right-exact-g-functor. -/
theorem isRightExact_tensorLeft_zTwoRegular_obj_obj (S : ZTwoSet)
    (pt : SingleObj (Multiplicative (ZMod 2))) :
    letI : MonoidalClosed ZTwoSet :=
      Functor.monoidalClosed
    letI : EnrichedCategory ZTwoSet ZTwoSet := MonoidalClosed.enrichedCategorySelf ZTwoSet
    ((tensorLeftEnrichedFunctor zTwoRegular).obj S).obj pt = (zTwoRegular.obj pt × S.obj pt) :=
  tensorLeftEnrichedFunctor_regular_obj_obj S pt

/-- The functor of `isRightExact_tensorLeft_zTwoRegular` takes the point to a `ℤ/2`-set without
fixed points; in particular it is not the identity. Only the object map enters, no clause of
`IsRightExact`, and `∅ × -` over `Set` would pass as well. The degenerate term
`isRightExact_prodBool` does not have this property
(`not_isEmpty_unit_hom_prodEnrichedFunctor_bool`).
Catalogue: ht-def-right-exact-g-functor. -/
theorem isRightExact_tensorLeft_zTwoRegular_no_fixed_point : letI : MonoidalClosed ZTwoSet :=
      Functor.monoidalClosed
    letI : EnrichedCategory ZTwoSet ZTwoSet := MonoidalClosed.enrichedCategorySelf ZTwoSet
    IsEmpty (𝟙_ ZTwoSet ⟶ (tensorLeftEnrichedFunctor zTwoRegular).obj (𝟙_ ZTwoSet)) := by
  exact isEmpty_unit_hom_tensorLeft_regular

end RightExactZTwo

end EquivariantTopologicalSanity

end CategoryTheory

namespace HT.Witnesses

namespace AlgebraicTopology.ModelCategory.Equivariant.Topological

open EquivariantTopologicalSanity

section Truncated

/-- Injections of types lift on the left against surjections. -/
theorem types_hasLiftingProperty {K L M N : Type} (j : K ⟶ L) (q : M ⟶ N)
    (hj : Function.Injective j) (hq : Function.Surjective q) :
    HasLiftingProperty j q := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  -- Choose the value of the lift at each point; on the image of `j` it is forced by `f`.
  have hex : ∀ b : L, ∃ x : M, q x = g b ∧ ∀ a : K, j a = b → f a = x := by
    intro b
    by_cases hb : ∃ a, j a = b
    · obtain ⟨a, rfl⟩ := hb
      exact ⟨f a, ConcreteCategory.congr_hom sq.w a, fun a' ha' ↦ by rw [hj ha']⟩
    · obtain ⟨x, hx⟩ := hq (g b)
      exact ⟨x, hx, fun a ha ↦ (hb ⟨a, ha⟩).elim⟩
  choose l hlq hlj using hex
  refine ⟨⟨⟨TypeCat.ofHom l, ?_, ?_⟩⟩⟩
  · ext a
    exact (hlj (j a) a rfl).symm
  · ext b
    exact hlq b

/-- Any map whose target is the empty type lifts on the left against all maps. -/
theorem types_hasLiftingProperty_of_isEmpty {K L M N : Type}
    (j : K ⟶ L) (q : M ⟶ N) [IsEmpty L] : HasLiftingProperty j q := by
  refine ⟨fun _ ↦ ⟨⟨⟨TypeCat.ofHom fun b ↦ isEmptyElim b, ?_, ?_⟩⟩⟩⟩
  · ext a
    exact isEmptyElim (j a)
  · ext b
    exact isEmptyElim b

/-- If `i` has nonempty source and `p` has empty source, then `i` lifts on the left against
`p`, there being no commutative square to fill. -/
theorem types_hasLiftingProperty_of_nonempty_of_isEmpty {K L M N : Type}
    (j : K ⟶ L) (q : M ⟶ N) [Nonempty K] [IsEmpty M] : HasLiftingProperty j q := by
  obtain ⟨a⟩ := ‹Nonempty K›
  exact ⟨fun {f _} _ ↦ isEmptyElim (f a)⟩

/-- The weak equivalences for the (−1)-truncated model structure on `Type`: a map
`X ⟶ Y` is one when `X` and `Y` are both nonempty or both empty. -/
abbrev truncWeakEquivalences : CategoryWithWeakEquivalences Type := .mk fun P Q _ ↦
  (Nonempty P ↔ Nonempty Q)

/-- The fibrations for the (−1)-truncated model structure: all surjections, together with
all maps whose source is empty. -/
abbrev truncFibrations : CategoryWithFibrations Type := .mk fun P _ g ↦
  IsEmpty P ∨ Function.Surjective g

/-- The cofibrations for the (−1)-truncated model structure: the injective maps. -/
abbrev truncCofibrations : CategoryWithCofibrations Type := .mk
  (MorphismProperty.monomorphisms Type)

attribute [local instance]
  typeEnrichedOrdinary truncWeakEquivalences truncFibrations truncCofibrations

/-- In the truncated structure every surjection is a weak equivalence. -/
theorem weakEquivalence_of_surjective {P Q : Type} (g : P ⟶ Q)
    (hg : Function.Surjective g) : WeakEquivalence g :=
  ⟨⟨fun ⟨a⟩ ↦ ⟨g a⟩, fun ⟨b⟩ ↦ (hg b).elim fun a _ ↦ ⟨a⟩⟩⟩

/-- Every cofibration of the truncated structure is an injection. -/
theorem injective_of_cofibration {K L : Type} (j : K ⟶ L) [hj : Cofibration j] :
    Function.Injective j :=
  (mono_iff_injective j).mp hj.mem

/-- In the truncated structure, acyclic cofibrations have the left lifting property
against fibrations. -/
theorem hasLiftingProperty_of_left {K L M N : Type} (j : K ⟶ L) (q : M ⟶ N)
    [Cofibration j] [hjw : WeakEquivalence j] [hq : Fibration q] :
    HasLiftingProperty j q := by
  rcases hq.mem with hM | hqs
  · rcases isEmpty_or_nonempty L with hL | hL
    · exact types_hasLiftingProperty_of_isEmpty j q
    · have hK : Nonempty K := hjw.mem.2 hL
      exact types_hasLiftingProperty_of_nonempty_of_isEmpty j q
  · exact types_hasLiftingProperty j q (injective_of_cofibration j) hqs

/-- In the truncated structure, cofibrations have the left lifting property against
acyclic fibrations. -/
theorem hasLiftingProperty_of_right {K L M N : Type} (j : K ⟶ L) (q : M ⟶ N)
    [Cofibration j] [hq : Fibration q] [hqw : WeakEquivalence q] :
    HasLiftingProperty j q := by
  refine types_hasLiftingProperty j q (injective_of_cofibration j) ?_
  rcases hq.mem with hM | hqs
  · intro z
    obtain ⟨x⟩ := hqw.mem.2 ⟨z⟩
    exact (hM.false x).elim
  · exact hqs

/-- The (−1)-truncated model structure on `Set` (Riehl–Verity), with `Set` enriched over itself
by hom-sets, is `G`-topological when `G = 1` and `V`
is that same model category. This is the discrete, `G = 1` shadow of Mandell–May's
Theorem III.1.8 (p. 39); since `C_G = GC` here, the equivariant point of Definition 1.14 is not
exercised. Corner maps are surjective wherever lifts exist (`surjective_eHomCornerMap_iff`); when
a cofibration `K ⟶ L` fails to lift against a fibration `M ⟶ N`, the source `C(L, M)` is empty.
Catalogue: ht-def-g-topological-model-category. -/
theorem gTopological_truncType :
    GTopologicalModelCategory Type Type where
  fibration_eHomCornerMap {K L M N} j q _ hq := by
    rcases hq.mem with hM | hqs
    · rcases isEmpty_or_nonempty L with hL | hL
      · refine ⟨Or.inr ((surjective_eHomCornerMap_iff j q).mpr ?_)⟩
        exact types_hasLiftingProperty_of_isEmpty j q
      · refine ⟨Or.inl ⟨fun l ↦ ?_⟩⟩
        have l' : L ⟶ M := l
        exact hM.false (l' hL.some)
    · refine ⟨Or.inr ((surjective_eHomCornerMap_iff j q).mpr ?_)⟩
      exact types_hasLiftingProperty j q (injective_of_cofibration j) hqs
  weakEquivalence_eHomCornerMap_of_left j q _ _ _ := weakEquivalence_of_surjective _ <|
    (surjective_eHomCornerMap_iff j q).mpr (hasLiftingProperty_of_left j q)
  weakEquivalence_eHomCornerMap_of_right j q _ _ _ := weakEquivalence_of_surjective _ <|
    (surjective_eHomCornerMap_iff j q).mpr (hasLiftingProperty_of_right j q)

/-- The same result as `gTopological_truncType`, with every structure named in the statement:
`Set` with the (−1)-truncated classes and its hom-set enrichment, over `Set` with those same
classes.
Catalogue: ht-def-g-topological-model-category. -/
theorem gTopological_truncType_pinned : @GTopologicalModelCategory
    Type _ _ _ truncFibrations truncWeakEquivalences
    Type _ (typeEnrichedOrdinary Type)
    truncCofibrations truncFibrations truncWeakEquivalences := by
  exact gTopological_truncType

end Truncated

section Bicomplete

attribute [local instance]
  typeEnrichedOrdinary

/-- Spaces, with `TopCat` enriched by its hom-sets, form a bicomplete `Set`-category: limits and
colimits exist, the copowers `∐_A Y` are the tensors and the powers `∏_A Y` the cotensors (the
shadow of `T_G` for `G = 1`, `V = Set`).
Catalogue: ht-def-bicomplete-g-category. -/
theorem bicomplete_topCat :
    EnrichedOrdinaryCategory.Bicomplete Type TopCat.{0} := by
  exact bicomplete_of_hasLimits_of_hasColimits

end Bicomplete

section RightExact

attribute [local instance]
  typeEnrichedOrdinary

/-- The product functor `P × - : Set ⟶ Set` as a `Set`-functor, that is `P ⊗ -` for the
cartesian structure, with `g ↦ P ◁ g` on hom-sets. It is the shadow of `P ∧ - : T_G ⟶ T_G` for
`G = 1`, `V = Set`. -/
def prodEnrichedFunctor (P : Type) :
    EnrichedFunctor Type Type Type where
  obj S := P ⊗ S
  map _ _ := TypeCat.ofHom fun g ↦ P ◁ g
  map_id S := by
    ext ⟨⟩
    exact MonoidalCategory.whiskerLeft_id P S
  map_comp _ _ _ := by
    ext ⟨g, h⟩
    exact MonoidalCategory.whiskerLeft_comp P g h

/-- Every tensor of `Set` over itself is preserved by `P × -`. Currying turns maps
`P × (S ⊗ M) ⟶ N` into maps `S ⊗ M ⟶ (P ⟶ N)`, so `P × (S ⊗ M)` is a tensor of `S` and
`P × M`. -/
theorem preservesTensors_prodEnrichedFunctor (P : Type) :
    (prodEnrichedFunctor P).PreservesTensors := by
  intro S M τ N
  refine (isIso_iff_bijective _).2 ?_
  obtain ⟨hinj, hsurj⟩ := (isIso_iff_bijective _).1 (τ.isIso_comparison (P ⟶ N))
  -- Currying in the `P` variable.
  let curryP : (P ⊗ τ.obj ⟶ N) → (τ.obj ⟶ (P ⟶ N)) := fun g ↦
    TypeCat.ofHom fun t ↦ TypeCat.ofHom fun x ↦ g (x, t)
  -- Maps with equal comparisons have curried forms with equal comparisons.
  have hcurry (g₁ g₂ : P ⊗ τ.obj ⟶ N)
      (hg : tensorComparison Type (τ.unit ≫ (prodEnrichedFunctor P).map M τ.obj) N g₁ =
        tensorComparison Type (τ.unit ≫ (prodEnrichedFunctor P).map M τ.obj) N g₂) :
      tensorComparison Type τ.unit (P ⟶ N) (curryP g₁) =
        tensorComparison Type τ.unit (P ⟶ N) (curryP g₂) := by
    refine ConcreteCategory.hom_ext (C := Type) (X := S) (Y := M ⟶ (P ⟶ N)) _ _ fun s ↦ ?_
    refine ConcreteCategory.hom_ext (C := Type) _ _ fun b ↦ ?_
    refine ConcreteCategory.hom_ext (C := Type) _ _ fun c ↦ ?_
    exact congrArg (fun χ : S ⟶ (P ⊗ M ⟶ N) ↦ χ s (c, b)) hg
  refine ⟨fun g₁ g₂ hg ↦ ?_, fun φ ↦ ?_⟩
  · have hcur := hinj (hcurry g₁ g₂ hg)
    refine ConcreteCategory.hom_ext (C := Type) _ _ fun z ↦ ?_
    exact congrArg (fun χ : τ.obj ⟶ (P ⟶ N) ↦ χ z.2 z.1) hcur
  · -- Curry the target, lift it through the tensor `τ`, and uncurry.
    let ψ : S ⟶ (M ⟶ (P ⟶ N)) := TypeCat.ofHom fun s ↦ TypeCat.ofHom fun b ↦
      TypeCat.ofHom fun c ↦ (show S ⟶ (P ⊗ M ⟶ N) from φ) s (c, b)
    obtain ⟨l, hl⟩ := hsurj ψ
    refine ⟨TypeCat.ofHom fun z ↦ (show τ.obj ⟶ (P ⟶ N) from l) z.2 z.1, ?_⟩
    refine ConcreteCategory.hom_ext (C := Type) (X := S) (Y := P ⊗ M ⟶ N) _ _ fun s ↦ ?_
    refine ConcreteCategory.hom_ext (C := Type) _ _ fun z ↦ ?_
    exact congrArg (fun χ : S ⟶ (M ⟶ (P ⟶ N)) ↦ χ s z.2 z.1) hl

/-- The equivalence `ForgetEnrichment Set Set ≌ Set` carries the underlying functor of
`P × -` (its effect on `G`-maps) to `P ⊗ -`. -/
noncomputable def forgetProdEnrichedFunctorIso (P : Type) :
    (prodEnrichedFunctor P).forget ≅
      (ForgetEnrichment.equiv Type).functor ⋙
        tensorLeft P ⋙ (ForgetEnrichment.equiv Type).inverse :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦ by
    apply_fun ForgetEnrichment.homTo Type using fun a b hab ↦ by
      simpa using congrArg (ForgetEnrichment.homOf Type) hab
    ext ⟨⟩
    rfl

/-- Since `P ⊗ -` is a left adjoint, `P × -` preserves finite colimits of `G`-maps. -/
theorem preservesFiniteColimits_prodEnrichedFunctor (P : Type) :
    PreservesFiniteColimits (prodEnrichedFunctor P).forget := by
  exact preservesFiniteColimits_of_natIso (forgetProdEnrichedFunctorIso P).symm

/-- Right exactness of the `Set`-functor `Bool × - : Set ⟶ Set`: tensors are preserved, and so are
finite colimits of `G`-maps (the shadow of `X ∧ -` on `T_G` for `G = 1`, `V = Set`).
Catalogue: ht-def-right-exact-g-functor. -/
theorem isRightExact_prodBool :
    (prodEnrichedFunctor Bool).IsRightExact :=
  ⟨preservesTensors_prodEnrichedFunctor Bool, preservesFiniteColimits_prodEnrichedFunctor Bool⟩

/-- Contrast with `isRightExact_tensorLeft_zTwoRegular`: the degenerate term `Bool × -` (`G = 1`,
`V = Set`) sends the point to a set that has a point, so the analogue of
`isRightExact_tensorLeft_zTwoRegular_no_fixed_point` is false for it.
Catalogue: ht-def-right-exact-g-functor. -/
theorem not_isEmpty_unit_hom_prodEnrichedFunctor_bool : ¬ IsEmpty
    (𝟙_ Type ⟶ (prodEnrichedFunctor Bool).obj (𝟙_ Type)) :=
  not_isEmpty_iff.mpr ⟨TypeCat.ofHom fun _ ↦ (true, PUnit.unit)⟩

end RightExact

end AlgebraicTopology.ModelCategory.Equivariant.Topological

end HT.Witnesses
