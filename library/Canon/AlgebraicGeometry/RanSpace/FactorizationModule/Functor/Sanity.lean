import Canon.AlgebraicGeometry.RanSpace.FactorizationModule.Functor
import Canon.Lemmas.ComplementaryLemmas.FactorizationModule.UnitLaw
import Canon.Lemmas.ComplementaryLemmas.RanSpace.FunctionHecke
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# Tests for the data of a Hecke functor and for functors to factorization module categories

In every sheaf theory the sheaves on the second factor of a product act on the sheaves on the
product: the unit sheaf acts as the identity, and a product acts as its two factors in turn.

Example. Functions on finite sets, with values in a commutative ring, push forward by summation
over the fibres, pull back by composition and multiply pointwise. A family `e : Z → X → T` of maps
of finite sets gives a symmetric monoidal functor from the functions on `T` to the functions on
`Z × X`. A function `F` on `B` acts on a function `G` on `A × B` by `(a, b) ↦ F(b) G(a, b)`, and the
functor `C_{Ran × Ran} → C_Ran ⊗ Q` is not zero.

The factorization module category of a category `C₀` has the value `C₀` at every finite set. It is
also `C₀ ↦ R ⊗ C₀` for the vacuum module category `R` over the unit factorization category. A
factorization module category is its restriction along the identity. For every module category `R`
with value `Q` at `z`, the value of `R ⊗_Q C` at `z` is `C`.
-/

namespace ComplementaryLemmas.HeckeDataSanity

open CategoryTheory MonoidalCategory Limits Opposite AlgebraicGeometry.Ran

universe v u

/-! ### Every sheaf theory -/

section General

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
  {𝒮 : Type*} [Category 𝒮] [HasFiniteProducts 𝒮] {Shv : 𝒮 ⥤ 𝒮ᵒᵖ ⥤ 𝒞} (E : ShriekOperations Shv)

/-- The unit sheaf acts as the identity: `ω ⊗ G = G`. -/
theorem unitShv_actSnd (A B : 𝒮) : E.unitShv B _ ▷ _ ≫ E.actSnd A B = (λ_ _).hom := by
  rw [ShriekOperations.actSnd, ← comp_whiskerRight_assoc, E.unitShv_upperShriek,
    E.unitShv_tensorShriek]

/-- Acting by a product is acting by its factors in turn: `(F ⊗^! F') ⊗ G = F ⊗ (F' ⊗ G)`. -/
theorem tensorShriek_actSnd (A B : 𝒮) : E.tensorShriek B _ ▷ _ ≫ E.actSnd A B =
    (α_ _ _ _).hom ≫ _ ◁ E.actSnd A B ≫ E.actSnd A B := by
  rw [ShriekOperations.actSnd, ← comp_whiskerRight_assoc, ← E.tensorShriek_upperShriek,
    comp_whiskerRight_assoc, E.tensorShriek_assoc, MonoidalCategory.tensorHom_def,
    comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, associator_naturality_left_assoc, whiskerLeft_comp,
    Category.assoc, whisker_exchange_assoc, whisker_exchange_assoc]

end General

/-! ### Functions on finite sets -/

section Functions

open FunctionSheaves TensorProduct

variable (k : Type) [CommRing k] {Z : Type} {X T : FintypeCat.{0}} (e : Z → X → T)

/-- The functions on `Z`, with pointwise multiplication, as a monoid object. -/
noncomputable local instance functionMonoid (Z : Type) : MonObj (ModuleCat.of k (Z → k)) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of k (Z → k))

/-- Multiplication of functions is commutative. -/
local instance functionMonoid_isCommMonObj (Z : Type) :
    IsCommMonObj (ModuleCat.of k (Z → k)) where
  mul_comm := ModuleCat.MonoidalCategory.tensor_ext fun f g => mul_comm (G := Z → k) g f

/-- The functions on finite sets as a sheaf theory. -/
noncomputable def functions : ShriekOperations (shv k) where
  upperShriek := upperShriek k
  upperShriek_id := upperShriek_id k
  upperShriek_comp := upperShriek_comp k
  upperShriek_natural := upperShriek_natural k
  tensorShriek := tensorShriek k
  tensorShriek_comm S Y := ModuleCat.MonoidalCategory.tensor_ext fun f g =>
    mul_comm (G := S × Y → k) g f
  tensorShriek_assoc S Y := ModuleCat.MonoidalCategory.tensor_ext₃' fun f g h =>
    mul_assoc (G := S × Y → k) f g h
  unitShv S Y := one k (S × Y)
  unitShv_tensorShriek S Y := ModuleCat.MonoidalCategory.tensor_ext fun c f =>
    (Algebra.smul_def (A := S × Y → k) c f).symm
  tensorShriek_natural := tensorShriek_natural k
  unitShv_natural _ _ _ _ := rfl
  tensorShriek_upperShriek := tensorShriek_upperShriek k
  unitShv_upperShriek _ _ := rfl
  tensorShriek_proj := tensorShriek_proj k

/-- The Hecke datum of a family `e : Z → X → T` of maps of finite sets: `F_J` sends a function `V`
on `T^J` to the function `(z, x) ↦ V(e_z(x_1), …, e_z(x_n))` on `Z × X^J`. -/
noncomputable def heckeData : HeckeData (powers k T) X (functions k) (ModuleCat.of k (Z → k)) where
  F := hecke k e
  F_natural := hecke_natural k e
  F_empty := hecke_empty k e
  F_sum := hecke_sum k e

/-- A function `F` on `B` acts on a function `G` on `A × B` by `(a, b) ↦ F(b) G(a, b)`. -/
theorem functions_actSnd_apply (A B : FintypeCat.{0}) (F : B × (⊤_ FintypeCat.{0}) → k)
    (G : (A ⨯ B : FintypeCat.{0}) × (⊤_ FintypeCat.{0}) → k)
    (p : (A ⨯ B : FintypeCat.{0}) × (⊤_ FintypeCat.{0})) :
    ((functions k).actSnd A B).hom (F ⊗ₜ[k] G) p =
      F ((prod.snd : A ⨯ B ⟶ B) p.1, p.2) * G p :=
  rfl

/-- `F_J(1) = 1 ⊠ 1`. -/
theorem hecke_one (J : FintypeCat.{0}) :
    heckeLinear k e J (fun _ => 1) = 1 ⊗ₜ[k] 1 :=
  (boxEquiv k Z _).injective (funext fun p => (boxEquiv_heckeLinear k e J _ p).trans
    ((boxEquiv_tmul k _ _ p).trans (mul_one _)).symm)

/-- Integration over `S` after multiplication by a function on `Z × S`. -/
noncomputable def integrate (Z : Type) (S Y : FintypeCat.{0}) :
    (ModuleCat.of k (Z → k) ⊗ ((shv k).obj S).obj (op (⊤_ FintypeCat.{0}))) ⊗
      ((shv k).obj S).obj (op Y) ⟶ ModuleCat.of k (Z → k) ⊗ ((shv k).obj (⊤_ _)).obj (op Y) :=
  (α_ _ _ _).hom ≫ _ ◁ (((shv k).obj S).map (terminal.from Y).op ▷ _ ≫
    tensorShriek k S Y ≫ ((shv k).map (terminal.from S)).app (op Y))

/-- The functor `F̃^Y` sends `ins(1 ⊗ G)` to `1 ⊗ ∫ G`. -/
theorem fTildeParam_one (Y : FintypeCat.{0}) (a : TwArr FintypeCat.Skeleton.{0})
    (G : (diagonalPowers X).obj (op (FintypeCat.Skeleton.incl.obj a.arr.right)) × Y → k) :
    ((heckeData k e).fTildeParam Y).hom
      ((colimit.ι (twArrDiagram (powers k T) ((shv k).flip.obj (op Y)) X) a).hom
        ((fun _ => 1) ⊗ₜ[k] G)) = (1 : Z → k) ⊗ₜ[k] push k (terminal.from _) Y G := by
  have h : colimit.ι (twArrDiagram (powers k T) ((shv k).flip.obj (op Y)) X) a ≫
    (heckeData k e).fTildeParam Y = (heckeData k e).fTildeParamComponent Y a := colimit.ι_desc _ _
  exact (ConcreteCategory.congr_hom h _).trans
    ((congrArg (fun v => (integrate k Z _ Y).hom (v ⊗ₜ[k] G)) (hecke_one k e _)).trans
      (congrArg (fun H => (1 : Z → k) ⊗ₜ[k] push k (terminal.from _) Y H) (one_mul G)))

/-- Integration over the second factor of `A × B` after the action of a function on `Z × B`. -/
noncomputable def integrateSnd (Z : Type) (A B : FintypeCat.{0}) :
    (ModuleCat.of k (Z → k) ⊗ ((shv k).obj B).obj (op (⊤_ FintypeCat.{0}))) ⊗
      ((shv k).obj (A ⨯ B)).obj (op (⊤_ FintypeCat.{0})) ⟶
        ((shv k).obj A).obj (op (⊤_ FintypeCat.{0})) ⊗ ModuleCat.of k (Z → k) :=
  (α_ _ _ _).hom ≫ _ ◁ ((functions k).actSnd A B ≫ ((shv k).map prod.fst).app _) ≫ (β_ _ _).hom

/-- The function `1` on `Z × B` acts as the identity, so only the integral is left. -/
theorem integrateSnd_one (A B : FintypeCat.{0})
    (G : (A ⨯ B : FintypeCat.{0}) × (⊤_ FintypeCat.{0}) → k) :
    (integrateSnd k Z A B).hom
      (((1 : Z → k) ⊗ₜ[k] (1 : B × (⊤_ FintypeCat.{0}) → k)) ⊗ₜ[k] G) =
      push k (prod.fst : A ⨯ B ⟶ A) (⊤_ _) G ⊗ₜ[k] (1 : Z → k) :=
  congrArg (fun H => push k (prod.fst : A ⨯ B ⟶ A) (⊤_ _) H ⊗ₜ[k] (1 : Z → k)) (one_mul G)

/-- The element `(1 ⊗ 1) ⊗ G` of a term of the diagram of `C_{Ran × Ran}`. -/
noncomputable def ones (a : TwArr FintypeCat.Skeleton.{0} × TwArr FintypeCat.Skeleton.{0})
    (G : ((diagonalPowers X).obj (op (FintypeCat.Skeleton.incl.obj a.1.arr.right)) ⨯
      (diagonalPowers X).obj (op (FintypeCat.Skeleton.incl.obj a.2.arr.right)) : FintypeCat.{0}) ×
        (⊤_ FintypeCat.{0}) → k) : (twArrDiagram₂ (powers k T) (shv k) X).obj a :=
  (show (FintypeCat.Skeleton.incl.obj a.1.arr.left → T) → k from fun _ => 1) ⊗ₜ[k]
    (show (FintypeCat.Skeleton.incl.obj a.2.arr.left → T) → k from fun _ => 1) ⊗ₜ[k] G

/-- The functor `F̃_Ran` sends `ins(1 ⊗ 1 ⊗ G)` to `ins(1 ⊗ ∫ G) ⊗ 1`, the integral taken over the
second factor. -/
theorem fTildeRan_ones (a : TwArr FintypeCat.Skeleton.{0} × TwArr FintypeCat.Skeleton.{0})
    (G : ((diagonalPowers X).obj (op (FintypeCat.Skeleton.incl.obj a.1.arr.right)) ⨯
      (diagonalPowers X).obj (op (FintypeCat.Skeleton.incl.obj a.2.arr.right)) : FintypeCat.{0}) ×
        (⊤_ FintypeCat.{0}) → k) :
    (heckeData k e).fTildeRan.hom
        ((colimit.ι (twArrDiagram₂ (powers k T) (shv k) X) a).hom (ones k a G)) =
      (colimit.ι (twArrDiagram (powers k T) ((shv k).flip.obj (op (⊤_ FintypeCat.{0}))) X) a.1).hom
        ((fun _ => 1) ⊗ₜ[k] push k prod.fst (⊤_ _) G) ⊗ₜ[k] (1 : Z → k) := by
  have h : colimit.ι (twArrDiagram₂ (powers k T) (shv k) X) a ≫ (heckeData k e).fTildeRan =
    (heckeData k e).fTildeRanComponent a := colimit.ι_desc _ _
  exact (ConcreteCategory.congr_hom h (ones k a G)).trans
    (congrArg (fun v => ((α_ _ _ _).inv ≫ colimit.ι (twArrDiagram (powers k T)
      ((shv k).flip.obj (op (⊤_ FintypeCat.{0}))) X) a.1 ▷ ModuleCat.of k (Z → k)).hom
        ((fun _ => 1) ⊗ₜ[k] v)) ((congrArg (fun w => (integrateSnd k Z _ _).hom (w ⊗ₜ[k] G))
          (hecke_one k e _)).trans (integrateSnd_one k _ _ G)))

/-- Pushing the constant function `1` forward along a bijection gives `1`. -/
theorem push_one {S S' : FintypeCat.{0}} (g : S ⟶ S') (hg : Function.Bijective g)
    (Y : FintypeCat.{0}) : push k g Y 1 = 1 := by
  funext p
  obtain ⟨s, hs⟩ := hg.2 p.1
  have h : g ⁻¹' {p.1} = {s} := by
    ext t
    exact ⟨fun ht => hg.1 (ht.trans hs.symm), fun ht => by rw [ht]; exact hs⟩
  rw [push_apply, h]
  exact finsum_mem_singleton

/-- Integrating the constant function `1` over two points in turn gives `1`. -/
theorem push_push_one {A : FintypeCat.{0}} (hA : IsTerminal A) (Y : FintypeCat.{0}) :
    push k (terminal.from A) Y (push k (prod.fst : A ⨯ A ⟶ A) Y 1) = 1 := by
  have i1 : IsIso (terminal.from A) := isIso_of_isTerminal hA terminalIsTerminal _
  have i2 : IsIso (prod.fst : A ⨯ A ⟶ A) := ⟨prod.lift (𝟙 _) (𝟙 _),
    prod.hom_ext (hA.hom_ext _ _) (hA.hom_ext _ _), hA.hom_ext _ _⟩
  rw [push_one k _ (ConcreteCategory.bijective_of_isIso _),
    push_one k _ (ConcreteCategory.bijective_of_isIso _)]

/-- The functor `F̃_Ran` of the family `e` is not zero. -/
theorem fTildeRan_ne_zero [Nontrivial k] [Nonempty Z] [Finite Z] :
    (heckeData k e).fTildeRan ≠ 0 := by
  intro h
  let b : TwArr FintypeCat.Skeleton.{0} := ⟨Arrow.mk (𝟙 (FintypeCat.Skeleton.mk 0))⟩
  have hX : IsTerminal ((diagonalPowers X).obj
      (op (FintypeCat.Skeleton.incl.obj (FintypeCat.Skeleton.mk 0)))) :=
    IsTerminal.ofUniqueHom (fun _ => Pi.lift fun j => Fin.elim0 j.down)
      fun _ _ => Pi.hom_ext _ _ fun j => Fin.elim0 j.down
  have h1 := fTildeRan_ones k e (b, b) 1
  rw [h] at h1
  have h2 := congrArg ((heckeData k e).fTildeParam (⊤_ _) ▷ ModuleCat.of k (Z → k)).hom h1
  have h3 := (h2.trans (congrArg (· ⊗ₜ[k] (1 : Z → k)) (fTildeParam_one k e _ b _))).trans
    (congrArg (fun v => ((1 : Z → k) ⊗ₜ[k] v) ⊗ₜ[k] (1 : Z → k)) (push_push_one k hX (⊤_ _)))
  obtain ⟨z⟩ := ‹Nonempty Z›
  let t : (⊤_ FintypeCat.{0} : FintypeCat.{0}) :=
    (terminal.from (FintypeCat.of PUnit.{1}) : _ ⟶ ⊤_ FintypeCat.{0}) PUnit.unit
  have h4 := congrArg (fun v => boxEquiv k _ Z ((boxEquiv k Z
    ((⊤_ FintypeCat.{0}) × (⊤_ FintypeCat.{0}))).toLinearMap.rTensor (Z → k) v) ((z, t, t), z))
      ((map_zero _).symm.trans h3)
  have h5 := (boxEquiv_tmul k (boxEquiv k Z _ ((1 : Z → k) ⊗ₜ[k] 1)) (1 : Z → k)
    ((z, t, t), z)).trans (congrArg (· * (1 : k)) (boxEquiv_tmul k 1 1 (z, t, t)))
  have h6 := h4.trans h5
  simp only [map_zero] at h6
  exact zero_ne_one (h6.trans (by simp))

end Functions

end ComplementaryLemmas.HeckeDataSanity

namespace ComplementaryLemmas.PlacedModuleSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat Opposite

variable {P : Type u} {V : PresentableBase.{w, u}} {A : UnitalFactorizationCategory P V}
  {z : Finset P}

/-- The marked set `T ⊇ z`. -/
def marked {T : Finset P} (h : z ⊆ T) :
    (SSet.uliftFunctor.{u + 1, u}.obj (nerve (MarkedFamily z))) _⦋0⦌ :=
  ⟨MarkedFamily.pt h⟩

/-- The index of a marked set is the marked point. -/
theorem toMarkedPointed_marked {T : Finset P} (h : z ⊆ T) :
    (MarkedFamily.toMarkedPointed z).app _ (marked h) = MarkedPointed.base := by
  refine nerveEquiv.injective (congrArg Under.mk ?_)
  exact funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- The value of a family of maps at a vertex. -/
theorem curry_evalVertex {O K X : SSet.{u}} (F : O ⊗ K ⟶ X) (a : O _⦋0⦌) :
    MonoidalClosed.curry F ≫ evalVertex X a = lift (SSet.const a) (𝟙 _) ≫ F := by
  rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id]
  nth_rw 2 [← MonoidalClosed.uncurry_curry F]
  rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]

/-- The value at a set `T ⊇ z`, as a functor of the factorization module category. -/
noncomputable def value (A : UnitalFactorizationCategory P V) {T : Finset P} (h : z ⊆ T) :
    (factorizationModuleCategories A z : SSet.{u + 1}) ⟶
      (commutativeModulesOver PrLTensor.proj V : SSet.{u + 1}) :=
  (factorizationModuleCategories A z).ι ≫ evalVertex _ (marked h)

/-- The morphism that takes the empty set as the second of two members. -/
def second (z : Finset P) : PointFamily.single ∅ ⟶ PointFamily.pair z ∅ where
  map _ := some (1 : Fin 2)
  subset _ := Finset.empty_subset _
  disjoint _ _ _ := Finset.disjoint_empty_left _

/-- The morphism that forgets all members. -/
def null (S T : PointFamily P) : S ⟶ T where
  map _ := none
  subset := nofun
  disjoint := nofun

theorem second_fst (z : Finset P) : second z ≫ PointFamily.fst z ∅ = null _ _ := by
  refine PointFamily.Hom.ext (funext fun i => ?_)
  change (if (1 : Fin 2) = 0 then some (0 : Fin 1) else none) = none
  decide

theorem second_snd (z : Finset P) : second z ≫ PointFamily.snd z ∅ = 𝟙 _ := by
  refine PointFamily.Hom.ext (funext fun i => ?_)
  change (if (1 : Fin 2) = 1 then some (0 : Fin 1) else none) = some i
  exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

theorem second_joinEmpty (z : Finset P) :
    second z ≫ PointFamily.joinEmpty z = PointFamily.inclusion (Finset.empty_subset z) := by
  refine PointFamily.Hom.ext (funext fun i => ?_)
  change some (0 : Fin 1) = some i
  exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- The place of `C`, as a place in a family of empty sets. -/
def toSecond (z : Finset P) :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (Under (PointFamily.pair z ∅))) ⟶
      nerve MarkedPointed.{u + 1} :=
  SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Under.map (second z))) ≫
    MarkedFamily.toMarkedPointed ∅

/-- Without a place for `C`. -/
theorem fst_toSecond :
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Under.map (PointFamily.fst z ∅))) ≫ toSecond z =
      (SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.toFamilies z ≫ PointFamily.toNFin P) ≫
        NFin.ofULift) ≫ MarkedPointed.unmarked := by
  have h : Under.map (PointFamily.fst z ∅) ⋙ Under.map (second z) =
      Under.map (null _ _) := (Under.mapComp_eq (second z) (PointFamily.fst z ∅)).symm.trans
        (congrArg Under.map (second_fst z))
  have h' : nerveMap (Under.map (PointFamily.fst z ∅)) ≫ nerveMap (Under.map (second z)) =
      nerveMap (Under.map (null _ _)) := congrArg nerveMap h
  rw [toSecond, ← Category.assoc, ← Functor.map_comp, h']
  rfl

/-- Without a place for `R`. -/
theorem snd_toSecond :
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Under.map (PointFamily.snd z ∅))) ≫ toSecond z =
      MarkedFamily.toMarkedPointed ∅ := by
  have h : Under.map (PointFamily.snd z ∅) ⋙ Under.map (second z) = 𝟭 _ :=
    ((Under.mapComp_eq (second z) (PointFamily.snd z ∅)).symm.trans
      (congrArg Under.map (second_snd z))).trans (Under.mapId_eq _)
  have h' : nerveMap (Under.map (PointFamily.snd z ∅)) ≫ nerveMap (Under.map (second z)) = 𝟙 _ :=
    congrArg nerveMap h
  rw [toSecond, ← Category.assoc, ← Functor.map_comp, h', CategoryTheory.Functor.map_id,
    Category.id_comp]

section UnitFactorizationCategory

variable [IsSymmetricMonoidal PrLTensor.proj.{w, u}]
  (h : IsCoCartesianFibration (commutativeModulesOver.proj PrLTensor.proj V))

/-- **The value of `C` at every set `T ⊇ z` is `C₀`.** -/
theorem crysCatToFactModule_value {T : Finset P} (hT : z ⊆ T) :
    CrysCatToFactModule P h z ≫ value (.vect P h) hT =
      (underlying (commutativeModulesOver.proj PrLTensor.proj V)).ι := by
  rw [value, CrysCatToFactModule, Subcomplex.lift_ι_assoc, curry_evalVertex,
    lift_whiskerRight_assoc, const_comp, toMarkedPointed_marked, base_placedModules]

/-- **Real example**: over the unit factorization category, with `R = Vect^{fact_z}`. -/
noncomputable def vect (z : Finset P) : QCohModFactFunctor (.vect P h) z where
  vac := .vacuum _ z
  vac_obj := by
    have e : (FactorizationModuleCategory.vacuum (.vect P h) z).toMap.app _
        (marked (Finset.Subset.refl z)) = (regularModule PrLTensor.proj V).1 :=
      (congrArg ((regularAlgebra PrLTensor.proj V).app _) (nerveEquiv.injective rfl)).trans
        (MarkedPointed.regularAlgebra_app_pt_one V)
    exact (congrArg (fun x => ∃ e : Edge x (regularModule PrLTensor.proj V).1,
      InfinityCat.IsInvertibleEdge e) e).mpr ⟨Edge.id _, isInvertibleEdge_id _⟩
  toMap := toSecond z ▷ _ ≫ placedModules V
  toMap_proj := by
    rw [Category.assoc, placedModules_proj, whiskerRight_fst_assoc]
    rfl
  toMap_left := by
    rw [← comp_whiskerRight_assoc, fst_toSecond, comp_whiskerRight_assoc, unmarked_placedModules,
      whiskerRight_fst_assoc]
    rfl
  toMap_right := by
    have e : SSet.uliftFunctor.{u + 1, u}.map
        (nerveMap (MarkedFamily.empty P ⋙ Under.map (PointFamily.snd z ∅))) ≫ toSecond z =
          SSet.uliftFunctor.{u + 1, u}.map (nerveMap (MarkedFamily.empty P)) ≫
            MarkedFamily.toMarkedPointed ∅ :=
      congrArg (SSet.uliftFunctor.{u + 1, u}.map (nerveMap (MarkedFamily.empty P)) ≫ ·)
        (snd_toSecond (z := z))
    rw [← comp_whiskerRight_assoc, e]
  isCoCartesianEdge N e _ := isCoCartesianEdge_of_isPlacing h (isPlacing_placedModules N)
    ((toSecond z).app _ ⟨e⟩)

/-- With `R = Vect^{fact_z}` the functor `(G.1)` is the functor `(C.86)`. -/
theorem vect_toFunctor (z : Finset P) : (vect h z).toFunctor = CrysCatToFactModule P h z := by
  have e : SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Under.map (PointFamily.joinEmpty z))) ≫
      toSecond z = MarkedFamily.toMarkedPointed z := by
    have h' : nerveMap (Under.map (PointFamily.joinEmpty z)) ≫ nerveMap (Under.map (second z)) =
        nerveMap (Under.map (PointFamily.inclusion (Finset.empty_subset z))) :=
      congrArg nerveMap ((Under.mapComp_eq (second z) (PointFamily.joinEmpty z)).symm.trans
        (congrArg Under.map (second_joinEmpty z)))
    rw [toSecond, ← Category.assoc, ← Functor.map_comp, h']
    rfl
  refine (cancel_mono (factorizationModuleCategories _ z).ι).1 ?_
  rw [QCohModFactFunctor.toFunctor, CrysCatToFactModule, Subcomplex.lift_ι, Subcomplex.lift_ι, ← e,
    comp_whiskerRight_assoc]
  rfl

end UnitFactorizationCategory

section Restriction

instance quasicategory_unions (C : FactorizationModuleCategory A z) :
    Quasicategory (C.unions : SSet.{u}) := by
  have hC : IsCoCartesianFibration C.proj := isCoCartesianFibration_catElementsProj C.diagram
  have : InnerFibration C.proj := hC.1
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  refine quasicategory_edgeSubcomplex _ fun t h₂ h₀ => ?_
  have h (i) := δ_naturality_apply (C.proj ≫ MarkedFamily.toFamilies z) i t
  exact (congrArg PointFamily.IsUnionEdge (h 1)).mpr (PointFamily.IsUnionEdge.comp _
    ((congrArg PointFamily.IsUnionEdge (h 2)).mp h₂)
    ((congrArg PointFamily.IsUnionEdge (h 0)).mp h₀))

instance quasicategory_functors {A₁ A₂ : UnitalFactorizationCategory P V}
    (Φ : FactorizationFunctor A₁.toLaxFactorizationCategory A₂.toLaxFactorizationCategory)
    (C₁ : FactorizationModuleCategory A₁ z) (C₂ : FactorizationModuleCategory A₂ z) :
    Quasicategory (factorizationModuleFunctors Φ C₁ C₂ : SSet.{u}) :=
  have := innerFibration_of_quasicategory_nerve (C₂.unions.ι ≫ C₂.proj)
  quasicategory_inf_fullSubcomplex _ _

/-- The identity functor of a factorization module category. -/
noncomputable def idFunctor (C : FactorizationModuleCategory A z) :
    FactorizationModuleFunctor (.id A.toLaxFactorizationCategory) C C where
  toMap := 𝟙 _
  toMap_proj := Category.id_comp _
  toMap_unmarked := by
    rw [Category.comp_id]
    exact (Category.id_comp _).symm
  isCoCartesianEdge _ he := he
  preservesSmallColimits {T} h := by
    have e : fibreMap (𝟙 (C.unions : SSet.{u})) (Category.id_comp (C.unions.ι ≫ C.proj))
        (MarkedFamily.pt h) = 𝟙 _ :=
      (cancel_mono (fibre (C.unions.ι ≫ C.proj) (MarkedFamily.pt h)).ι).1 rfl
    rw [e]
    exact fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc

/-- A factorization module category is its restriction along the identity. -/
theorem isRestriction_idFunctor (C : FactorizationModuleCategory A z) :
    (idFunctor C).IsRestriction :=
  fun C₁ => ⟨𝟙 _, by rw [Category.id_comp]; exact (Category.comp_id _).symm,
    isEquivalence_of_isIso _⟩

end Restriction

section Values

variable (G : QCohModFactFunctor A z)
  (N : (underlying (commutativeModulesOver.proj PrLTensor.proj V) : SSet.{u + 1}) _⦋0⦌)

/-- The value at `C` and a family with places for `R` and `C`. -/
noncomputable def pairValue :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (Under (PointFamily.pair z ∅))) ⟶
      (commutativeModulesOver PrLTensor.proj V : SSet.{u + 1}) :=
  lift (𝟙 _) (SSet.const N) ≫ G.toMap

/-- The value at a morphism of such families. -/
noncomputable def pairEdge {X Y : Under (PointFamily.pair z ∅)} (f : X ⟶ Y) :
    Edge ((pairValue G N).app (op ⦋0⦌) ⟨nerveEquiv.symm X⟩)
      ((pairValue G N).app (op ⦋0⦌) ⟨nerveEquiv.symm Y⟩) :=
  Edge.mk ((pairValue G N).app (op ⦋1⦌) ⟨(nerve.edgeMk f).edge⟩)
    ((δ_naturality_apply (pairValue G N) 1 _).symm.trans (congrArg ((pairValue G N).app (op ⦋0⦌))
      (congrArg ULift.up (nerve.edgeMk f).src_eq)))
    ((δ_naturality_apply (pairValue G N) 0 _).symm.trans (congrArg ((pairValue G N).app (op ⦋0⦌))
      (congrArg ULift.up (nerve.edgeMk f).tgt_eq)))

theorem proj_pairEdge {X Y : Under (PointFamily.pair z ∅)} (f : X ⟶ Y) :
    (commutativeModulesOver.proj PrLTensor.proj V).app _ (pairEdge G N f).edge =
      (nerve.edgeMk (FinPtd.changeUniverse.map ((PointFamily.index P).map f.right))).edge := by
  have h : pairValue G N ≫ commutativeModulesOver.proj PrLTensor.proj V =
      SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Under.forget _) ≫ PointFamily.toNFin P) ≫
        NFin.ofULift := by
    rw [pairValue, Category.assoc, G.toMap_proj, lift_fst_assoc, Category.id_comp]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h _) _).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- Insertion of a vertex as the second argument. -/
theorem lift_id_const_app {X Y Z : SSet.{u}} (M : X ⊗ Y ⟶ Z) (b : Y _⦋0⦌) (a : X _⦋0⦌) :
    (lift (𝟙 X) (SSet.const b) ≫ M).app (op ⦋0⦌) a = M.app (op ⦋0⦌) (a, b) :=
  congrArg (fun v => M.app _ (a, v)) (const_app_zero _ _)

/-- Insertion of a vertex as the first argument. -/
theorem lift_const_id_app {X Y Z : SSet.{u}} (M : X ⊗ Y ⟶ Z) (a : X _⦋0⦌) (b : Y _⦋0⦌) :
    (lift (SSet.const a) (𝟙 Y) ≫ M).app (op ⦋0⦌) b = M.app (op ⦋0⦌) (a, b) :=
  congrArg (fun v => M.app _ (v, b)) (const_app_zero _ _)

/-- Without a place for `C` the value is that of `R`. -/
theorem pairValue_left {T : Finset P} (hT : z ⊆ T) : (pairValue G N).app (op ⦋0⦌)
    ⟨nerveEquiv.symm ((Under.map (PointFamily.fst z ∅)).obj (MarkedFamily.single hT))⟩ =
      G.vac.toMap.app _ (marked hT) :=
  (lift_id_const_app _ _ _).trans ((congrArg (fun x => G.toMap.app (op ⦋0⦌) (ULift.up x, N))
    (nerveEquiv.injective rfl)).trans
      (congrArg (fun φ : SSet.uliftFunctor.{u + 1, u}.obj (nerve (MarkedFamily z)) ⊗ _ ⟶ _ =>
        φ.app (op ⦋0⦌) (marked hT, N)) G.toMap_left))

/-- Without a place for `R` the value at the empty set is `C`. -/
theorem pairValue_right : (pairValue G N).app (op ⦋0⦌)
    ⟨nerveEquiv.symm ((MarkedFamily.empty P ⋙ Under.map (PointFamily.snd z ∅)).obj
      (Under.mk (𝟙 (FinPtd.of 1))))⟩ = N.1 := by
  have h := congrArg (fun φ : SSet.uliftFunctor.{u + 1, u}.obj (nerve MarkedPointed.{u}) ⊗ _ ⟶ _ =>
    φ.app (op ⦋0⦌) (⟨MarkedPointed.base⟩, N)) G.toMap_right
  have h' := (lift_const_id_app (placedModules V) MarkedPointed.base N).symm.trans
    (congrArg (fun φ : _ ⟶ (commutativeModulesOver PrLTensor.proj V : SSet.{u + 1}) =>
      φ.app (op ⦋0⦌) N) base_placedModules)
  refine (lift_id_const_app _ _ _).trans ((congrArg (fun x => G.toMap.app (op ⦋0⦌) (ULift.up x, N))
    (nerveEquiv.injective rfl)).trans (h.trans (Eq.trans ?_ h')))
  exact congrArg (fun x => (placedModules V).app (op ⦋0⦌) (x, N)) (nerveEquiv.injective rfl)

/-- With both places at `T` the value is that of `R ⊗_Q C`. -/
theorem pairValue_joinEmpty {T : Finset P} (hT : z ⊆ T) : (pairValue G N).app (op ⦋0⦌)
    ⟨nerveEquiv.symm ((Under.map (PointFamily.joinEmpty z)).obj (MarkedFamily.single hT))⟩ =
      (G.toFunctor ≫ value A hT).app _ N := by
  rw [value, QCohModFactFunctor.toFunctor, Subcomplex.lift_ι_assoc, curry_evalVertex,
    lift_whiskerRight_assoc, const_comp, lift_const_id_app]
  exact (lift_id_const_app _ _ _).trans (congrArg (fun x => G.toMap.app (op ⦋0⦌) (ULift.up x, N))
    (nerveEquiv.injective rfl))

/-- **The value of `R ⊗_Q C` at `z` is `C`**, because that of `R` is `Q`. -/
theorem nonempty_iso_toFunctor [IsSymmetricMonoidal PrLTensor.proj.{w, u}]
    (h : IsCoCartesianFibration (commutativeModulesOver.proj PrLTensor.proj V)) :
    Nonempty (hoObj ((G.toFunctor ≫ value A (Finset.Subset.refl z)).app _ N) ≅ hoObj N.1) := by
  have hz := Finset.Subset.refl z
  let x₀ : Under (PointFamily.pair z ∅) := Under.mk (𝟙 _)
  let a₀ : x₀ ⟶ (Under.map (PointFamily.fst z ∅)).obj (MarkedFamily.single hz) :=
    Under.homMk (PointFamily.fst z ∅) (PointFamily.Hom.ext (funext fun i =>
      (Option.bind_fun_some ((PointFamily.fst z ∅).map i)).symm))
  let a₁ : x₀ ⟶ (MarkedFamily.empty P ⋙ Under.map (PointFamily.snd z ∅)).obj
      (Under.mk (𝟙 (FinPtd.of 1))) :=
    Under.homMk (PointFamily.snd z ∅) (PointFamily.Hom.ext (funext fun i =>
      (Option.bind_fun_some ((PointFamily.snd z ∅).map i)).symm))
  let a : x₀ ⟶ (Under.map (PointFamily.joinEmpty z)).obj (MarkedFamily.single hz) :=
    Under.homMk (PointFamily.joinEmpty z) (PointFamily.Hom.ext (funext fun i =>
      (Option.bind_fun_some ((PointFamily.joinEmpty z).map i)).symm))
  obtain ⟨i, hi⟩ := G.vac_obj
  have key := nonempty_iso_of_regular_member h
    (e₀ := (pairEdge G N a₀).ofEq rfl (pairValue_left G N hz))
    (G.isCoCartesianEdge N _ (PointFamily.isUnion_member _ _)) (proj_pairEdge G N a₀)
    (e₁ := (pairEdge G N a₁).ofEq rfl (pairValue_right G N))
    (G.isCoCartesianEdge N _ (PointFamily.isUnion_member _ _)) (proj_pairEdge G N a₁)
    (e := pairEdge G N a)
    (G.isCoCartesianEdge N _ fun _ _ hp =>
      ⟨(0 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ _), hp⟩)
    (proj_pairEdge G N a) hi
  rwa [pairValue_joinEmpty] at key

end Values

end ComplementaryLemmas.PlacedModuleSanity
