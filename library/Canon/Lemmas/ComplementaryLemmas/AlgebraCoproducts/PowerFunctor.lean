import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.DiscreteSpaces
import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.OppositeHomotopy
import Canon.Lemmas.ComplementaryLemmas.AlgebraCoproducts.PowerCoproducts
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ProductCone
import Canon.Lemmas.ComplementaryLemmas.Spectral.FinitePowers
import Canon.Lemmas.ComplementaryLemmas.Spectral.InitialAlgebra
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.InfinityCat.UnitObjects
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.FintypeCat

/-!
# Powers of an algebra as a functor

Let `F` be left adjoint to the functor of maps into an object `A` of an infinity-category `D`, as a
functor from spaces to the opposite of `D`. It takes a discrete space `T` to the power `A^T`. If `A`
is the unit algebra of a stable symmetric monoidal infinity-category, then `A^{S × T}` is the
coproduct of `A^S` and `A^T` for finite sets `S` and `T`.

## Main definitions and results

* `ComplementaryLemmas.AlgebraCoproducts.hoPowers`: the functor `T ↦ A^T` on homotopy categories.
* `ComplementaryLemmas.AlgebraCoproducts.exists_isHomotopyProduct`: its values are powers.
* `ComplementaryLemmas.AlgebraCoproducts.preservesFiniteProducts_hoPowers`: finite sets.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.DiscreteDiagram DerivedGeometry
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- An adjunction of infinity-categories gives an adjunction of homotopy categories. -/
theorem nonempty_adjunction_hoFunctor {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {F : X ⟶ Y} {G : Y ⟶ X} (h : IsLeftAdjoint F G) :
    Nonempty ((hoFunctor.map F).toFunctor ⊣ (hoFunctor.map G).toFunctor) := by
  obtain ⟨a⟩ := IsLeftAdjoint.nonempty_adjunction (C := ⟨X, inferInstance⟩)
    (D := ⟨Y, inferInstance⟩) (F := ObjectProperty.homMk F) (G := ObjectProperty.homMk G) h
  exact ⟨a.homotopyCategoryAdjunction⟩

variable {D : SSet.{u + 1}}

/-- The values of a functor on discrete spaces, in the homotopy category. -/
abbrev hoPowers (F : infinityCategoryOfSpaces.{u} ⟶ D.op) :
    Type u ⥤ ((truncation 2).obj D.op).HomotopyCategory :=
  hoDiscrete ⋙ (hoFunctor.map F).toFunctor

variable [Quasicategory D] {F : infinityCategoryOfSpaces.{u} ⟶ D.op}
  {G : D.op ⟶ infinityCategoryOfSpaces.{u}}

theorem nonempty_isLimit_hoPowers (hF : IsLeftAdjoint F G) (T : Type u) :
    Nonempty (IsLimit (Fan.mk ((hoOp D).inv.obj (op ((hoPowers F).obj T))) fun t : T =>
      (hoOp D).inv.map ((hoPowers F).map (↾fun _ : PUnit.{u + 1} => t)).op)) := by
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  obtain ⟨a⟩ := nonempty_adjunction_hoFunctor hF
  have := a.leftAdjoint_preservesColimits
  obtain ⟨h⟩ := nonempty_isColimit_points T
  have h' := isColimitCofanMkObjOfIsColimit (hoFunctor.map F).toFunctor _ _ h
  exact ⟨isLimitFanMkObjOfIsLimit (hoOp D).inv _ _ (Cofan.IsColimit.op h')⟩

/-- The powers of an object, with the copies numbered in another way. -/
theorem nonempty_isLimit_fan_equiv {B : Type*} [Category* B] {S S' : Type*} (σ : S' ≃ S) {X A : B}
    {x : S → (X ⟶ A)} : Nonempty (IsLimit (Fan.mk X fun s => x (σ s))) ↔
      Nonempty (IsLimit (Fan.mk X x)) := by
  rw [nonempty_isLimit_iff_bijective, nonempty_isLimit_iff_bijective]
  exact forall_congr' fun z => EquivLike.comp_bijective (fun (f : z ⟶ X) (s : S) => f ≫ x s)
    (Equiv.piCongrLeft' (fun _ : S => z ⟶ A) σ.symm)

/-- The powers of an object are the powers of an isomorphic one. -/
theorem nonempty_isLimit_fan_comp {B : Type*} [Category* B] {S : Type*} {X A A' : B}
    {x : S → (X ⟶ A)} (h : IsLimit (Fan.mk X x)) (α : A ≅ A') :
    Nonempty (IsLimit (Fan.mk X fun s => x s ≫ α.hom)) := by
  refine (nonempty_isLimit_iff_bijective _).2 fun z => ?_
  have e : (fun (f : z ⟶ X) (s : S) => f ≫ x s ≫ α.hom) =
      Equiv.piCongrRight (fun _ : S => α.homToEquiv) ∘ fun f s => f ≫ x s :=
    funext fun f => funext fun s => (Category.assoc _ _ _).symm
  exact (congrArg Function.Bijective e).mpr ((Equiv.bijective _).comp
    ((nonempty_isLimit_iff_bijective _).1 ⟨h⟩ z))

/-- The forgetful functor from commutative algebras preserves finite powers. -/
theorem nonempty_isLimit_hoForget {C : SymmetricMonoidalInfinityCategory.{v}}
    (hV : HasSmallLimits.{w} (underlying C.proj : SSet.{v})) {S : Type*} [Finite S]
    {X A : HoAlgebras C} {x : S → (X ⟶ A)} (h : IsLimit (Fan.mk X x)) :
    Nonempty (IsLimit (Fan.mk ((hoForget C).obj X) fun s => (hoForget C).map (x s))) := by
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin S
  let τ : ULift.{v} (Fin n) ≃ S := Equiv.ulift.trans σ.symm
  obtain ⟨X, rfl⟩ := HomotopyCategory.mk_surjective X
  obtain ⟨A, rfl⟩ := HomotopyCategory.mk_surjective A
  choose e he using fun s => TwoCells.exists_homMk_eq (x s)
  obtain rfl : (fun s => HomotopyCategory.homMk (e s).toTruncated) = x := funext he
  have h' := (nonempty_isLimit_iff_bijective _).1 ((nonempty_isLimit_fan_equiv τ).2 ⟨h⟩)
  have H : DiscreteDiagram.IsHomotopyProduct fun s => e (τ s) := fun w => h' (HomotopyCategory.mk w)
  have K := FinitePowers.isHomotopyProduct_forget C.isSymmetricMonoidal hV H
  refine (nonempty_isLimit_fan_equiv τ).1 ((nonempty_isLimit_iff_bijective _).2 fun z => ?_)
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective z
  exact K z

omit [Quasicategory D] in
theorem nonempty_iso_hoPowers [Quasicategory D] {A : D _⦋0⦌}
    (h : VertexIso D.op (F.app _ kanComplexNerve.point.{u}) (opObjEquiv.symm A)) :
    Nonempty ((hoOp D).inv.obj (op ((hoPowers F).obj PUnit.{u + 1})) ≅ HomotopyCategory.mk A) := by
  obtain ⟨i⟩ := nonempty_iso_point.{u}
  obtain ⟨j⟩ := h
  exact ⟨(hoOp D).inv.mapIso ((hoFunctor.map F).toFunctor.mapIso i ≪≫ j).op.symm ≪≫
    (hoOp D).asEquivalence.unitIso.symm.app (HomotopyCategory.mk A)⟩

/-- The value at a discrete space is a power. -/
theorem exists_isHomotopyProduct (hF : IsLeftAdjoint F G) {A : D _⦋0⦌}
    (h : VertexIso D.op (F.app _ kanComplexNerve.point.{u}) (opObjEquiv.symm A)) (T : Type u) :
    ∃ e : ULift.{u + 1} T →
        Edge (opObjEquiv (F.app _ (discreteMap.app _ (nerveEquiv.symm T)))) A,
      DiscreteDiagram.IsHomotopyProduct e := by
  obtain ⟨α⟩ := nonempty_iso_hoPowers h
  obtain ⟨l⟩ := nonempty_isLimit_hoPowers hF T
  obtain ⟨l'⟩ := nonempty_isLimit_fan_comp l α
  let B : D _⦋0⦌ := opObjEquiv (F.app _ (discreteMap.app _ (nerveEquiv.symm T)))
  let β : HomotopyCategory.mk B ≅ (hoOp D).inv.obj (op ((hoPowers F).obj T)) :=
    (hoOp D).asEquivalence.unitIso.app (HomotopyCategory.mk B)
  let x (t : T) : (hoOp D).inv.obj (op ((hoPowers F).obj T)) ⟶ HomotopyCategory.mk A :=
    (hoOp D).inv.map ((hoPowers F).map (↾fun _ : PUnit.{u + 1} => t)).op ≫ α.hom
  choose e he using fun t : ULift.{u + 1} T =>
    TwoCells.exists_homMk_eq (x := B) (y := A) (β.hom ≫ x t.down)
  refine ⟨e, fun w => ?_⟩
  have k := (nonempty_isLimit_iff_bijective _).1 ⟨l'⟩ (HomotopyCategory.mk w)
  have hk : (fun (v : homotopyObj w ⟶ homotopyObj B) (s : ULift.{u + 1} T) =>
      v ≫ homotopyHom (e s)) = Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl _) ∘
        (fun f t => f ≫ x t) ∘ β.homToEquiv := by
    funext v s
    exact (congrArg (v ≫ ·) (he s)).trans (Category.assoc v β.hom (x s.down)).symm
  exact hk ▸ (Equiv.bijective _).comp (k.comp β.homToEquiv.bijective)

variable {C : SymmetricMonoidalInfinityCategory.{u + 1}}
  {F : infinityCategoryOfSpaces.{u} ⟶ SSet.op (commutativeAlgebras C.proj)}
  {G : SSet.op (commutativeAlgebras C.proj) ⟶ infinityCategoryOfSpaces.{u}}

/-- **The powers of an algebra over finite sets take products to coproducts.** -/
theorem nonempty_isLimit_hoPowers_prod
    (hst : IsStableCategory (underlying C.proj : SSet.{u + 1}))
    (hco : SSet.IsCocomplete.{u} (underlying C.proj : SSet.{u + 1}))
    (hlim : HasSmallLimits.{u} (underlying C.proj : SSet.{u + 1}))
    (hC : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{u} T)
    {A : (commutativeAlgebras C.proj : SSet.{u + 1}) _⦋0⦌}
    (hA : ∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj A).app _ e))
    (hF : IsLeftAdjoint F G)
    (hFA : VertexIso _ (F.app _ kanComplexNerve.point.{u}) (opObjEquiv.symm A))
    (S T : Type u) [Finite S] [Finite T] :
    Nonempty (IsLimit (BinaryFan.mk ((hoPowers F).map (↾Prod.fst : S × T ⟶ S))
      ((hoPowers F).map (↾Prod.snd : S × T ⟶ T)))) := by
  obtain ⟨α⟩ := nonempty_iso_hoPowers hFA
  let K := (hoOp (commutativeAlgebras C.proj : SSet.{u + 1})).inv
  let P := hoPowers F
  let x (S : Type u) (s : S) : K.obj (op (P.obj S)) ⟶ HomotopyCategory.mk A :=
    K.map (P.map (↾fun _ : PUnit.{u + 1} => s)).op ≫ α.hom
  have hx (S : Type u) [Finite S] : Nonempty (IsLimit (Fan.mk
      ((hoForget C).obj (K.obj (op (P.obj S)))) fun s => (hoForget C).map (x S s))) := by
    obtain ⟨h⟩ := nonempty_isLimit_hoPowers hF S
    exact nonempty_isLimit_hoForget hlim (nonempty_isLimit_fan_comp h α).some
  have hmap {S T : Type u} (f : S ⟶ T) (s : S) : K.map (P.map f).op ≫ x S s = x T (f s) := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ α.hom) ?_)
    exact (K.map_comp _ _).symm.trans (congrArg (fun g => K.map (Quiver.Hom.op g))
      (P.map_comp (↾fun _ : PUnit.{u + 1} => s) f).symm)
  obtain ⟨h⟩ := nonempty_isColimit_powers hst hco hC hA (hx S).some (hx T).some (hx (S × T)).some
    (K.map (P.map (↾Prod.fst)).op) (K.map (P.map (↾Prod.snd)).op) (fun z => hmap _ z)
    (fun z => hmap _ z)
  exact ⟨BinaryCofan.IsColimit.unop (isColimitOfReflectsOfMapIsColimit K _ _ h)⟩

/-- The power over one point is final in the opposite of the algebras. -/
theorem nonempty_isTerminal_hoPowers {A : (commutativeAlgebras C.proj : SSet.{u + 1}) _⦋0⦌}
    (hA : ∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj A).app _ e))
    (hFA : VertexIso _ (F.app _ kanComplexNerve.point.{u}) (opObjEquiv.symm A)) :
    Nonempty (IsTerminal ((hoPowers F).obj PUnit.{u + 1})) := by
  obtain ⟨α⟩ := nonempty_iso_hoPowers hFA
  have hi := isStronglyInitial_of_isCoCartesianEdge hA
  have key (Z : HoAlgebras C) : Nonempty (Unique (HomotopyCategory.mk A ⟶ Z)) := by
    obtain ⟨B, rfl⟩ := HomotopyCategory.mk_surjective Z
    obtain ⟨e⟩ := hi.nonempty_edge B
    exact ⟨⟨⟨HomotopyCategory.homMk e.toTruncated⟩, fun f => hi.hom_eq f _⟩⟩
  have h : IsInitial (HomotopyCategory.mk A : HoAlgebras C) :=
    IsInitial.ofUniqueHom (fun Z => (key Z).some.default) fun Z f => (key Z).some.uniq f
  exact ⟨terminalUnopOfInitial (IsInitial.isInitialOfObj (hoOp (commutativeAlgebras C.proj)).inv _
    (h.ofIso α.symm))⟩

/-- **The powers of an algebra over finite sets take finite products to coproducts.** -/
theorem preservesFiniteProducts_hoPowers
    (hst : IsStableCategory (underlying C.proj : SSet.{u + 1}))
    (hco : SSet.IsCocomplete.{u} (underlying C.proj : SSet.{u + 1}))
    (hlim : HasSmallLimits.{u} (underlying C.proj : SSet.{u + 1}))
    (hC : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{u} T)
    {A : (commutativeAlgebras C.proj : SSet.{u + 1}) _⦋0⦌}
    (hA : ∀ e, IsCoCartesianEdge C.proj ((algebraSection C.proj A).app _ e))
    (hF : IsLeftAdjoint F G)
    (hFA : VertexIso _ (F.app _ kanComplexNerve.point.{u}) (opObjEquiv.symm A)) :
    Limits.PreservesFiniteProducts (FintypeCat.incl ⋙ hoPowers F) := by
  have key (S T : FintypeCat.{u}) : PreservesLimit (pair S T) (FintypeCat.incl ⋙ hoPowers F) := by
    have t : IsLimit (BinaryFan.mk (FintypeCat.homMk Prod.fst : FintypeCat.of (S × T) ⟶ S)
        (FintypeCat.homMk Prod.snd : FintypeCat.of (S × T) ⟶ T)) :=
      BinaryFan.isLimitMk (fun s => FintypeCat.homMk fun x => (s.fst x, s.snd x)) (fun _ => rfl)
        (fun _ => rfl) fun s m h₁ h₂ => FintypeCat.hom_ext _ _ fun x =>
          Prod.ext (ConcreteCategory.congr_hom h₁ x) (ConcreteCategory.congr_hom h₂ x)
    exact preservesLimit_of_preserves_limit_cone t ((isLimitMapConeBinaryFanEquiv _ _ _).symm
      (nonempty_isLimit_hoPowers_prod hst hco hlim hC hA hF hFA S T).some)
  have : PreservesLimitsOfShape (Discrete WalkingPair) (FintypeCat.incl ⋙ hoPowers F) :=
    ⟨fun {K} => preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm⟩
  have : PreservesLimit (Functor.empty.{0} FintypeCat.{u}) (FintypeCat.incl ⋙ hoPowers F) := by
    have t : IsTerminal (FintypeCat.of PUnit.{u + 1}) :=
      IsTerminal.ofUniqueHom (fun X => FintypeCat.homMk fun _ => PUnit.unit) fun _ _ => rfl
    exact preservesLimit_of_preserves_limit_cone t ((isLimitMapConeEmptyConeEquiv _ _).symm
      (nonempty_isTerminal_hoPowers hA hFA).some)
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (FintypeCat.incl ⋙ hoPowers F)
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

end ComplementaryLemmas.AlgebraCoproducts
