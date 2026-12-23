import Canon.CategoryTheory.Dagger.Basic
import Canon.HigherCat.KTuplyMonoidal
import Canon.HigherCat.NCategory
import Canon.Lemmas.ComplementaryLemmas.ZeroLineTwoCategory
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.EssentiallyConstantComplete
import Canon.Lemmas.HigherCat.DiscreteHomDiscrete
import Canon.Lemmas.HigherCat.LoopingHybrid
import Canon.Lemmas.HigherCat.MonoidNerveKMonoidal
import Canon.Lemmas.HigherCat.MonoidNerveMonoidal
import Canon.Lemmas.HigherCat.MonoidNerveTwoCategory
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.ToConstGamma
import Mathlib.Algebra.Star.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Small k-tuply monoidal n-categories

Examples on which the duals of k-tuply monoidal n-categories are tested.

## Main definitions

* `ComplementaryLemmas.setStructure`, `monoidStructure`: sets and monoids, with `n = 0`.
* `ComplementaryLemmas.loopStructure`: a group as a space, which is no 0-category.
* `ComplementaryLemmas.orderedStructure`: the monoidal category of a partially ordered monoid.
* `ComplementaryLemmas.zeroLineStructure`: the monoidal category of the line and the zero space over the
  field with two elements.
* `ComplementaryLemmas.chaosStructure`: a simplicial space with contractible levels, equivalent to the
  category with one morphism.
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace ComplementaryLemmas

section Adjoints

open Bicategory

/-- An arrow isomorphic to a left adjoint is one, to the same arrow. -/
def leftAdjunctionOfIso {B : Type u} [Bicategory.{w, v} B] {a b : B} {f f' : a ⟶ b} {g : b ⟶ a}
    (e : f ≅ f') (adj : Bicategory.Adjunction f g) : Bicategory.Adjunction f' g where
  unit := adj.unit ≫ e.hom ▷ g
  counit := g ◁ e.inv ≫ adj.counit
  left_triangle := by
    have hz {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
        leftZigzag η ε = η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε := by
      simp [leftZigzag, bicategoricalComp]
    have h := adj.left_triangle
    rw [hz] at h ⊢
    calc _ = 𝟙 a ◁ e.inv ≫ (adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit) ≫
          e.hom ▷ 𝟙 b := by
          simp only [comp_whiskerRight, Category.assoc, Bicategory.whiskerLeft_comp]
          rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange,
            ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
      _ = _ := by
          rw [h]
          simp
  right_triangle := by
    have hz {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
        rightZigzag η ε = g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g := by
      simp [rightZigzag, bicategoricalComp]
    have h := adj.right_triangle
    rw [hz] at h ⊢
    rw [← h]
    simp only [Bicategory.whiskerLeft_comp, comp_whiskerRight, whisker_assoc, Category.assoc]
    simp [← Bicategory.whiskerLeft_comp_assoc]

end Adjoints

/-- The category of objects and arrows of the nerve of `C` is equivalent to `C`. -/
theorem exists_isEquivalence_nerve (C : Type u) [Category.{v} C] :
    ∃ F : ComponentCat (n := 0) (discreteSpace.obj (nerve C)) ⥤ C, F.IsEquivalence := by
  let F : ComponentCat (n := 0) (discreteSpace.obj (nerve C)) ⥤
      hoCat (discreteSpace.obj (nerve C)) :=
    inducedFunctor fun f : (discreteSpace.obj (nerve C)).Obj =>
      hoCat.mk (X := discreteSpace.obj (nerve C)) (objZero (n := 0) _ f)
  have := (hoCat.ofNerve_isEquivalence C).1.full
  have := (hoCat.ofNerve_isEquivalence C).1.faithful
  have : F.Full := InducedCategory.full _
  have : F.Faithful := InducedCategory.faithful _
  exact ⟨F ⋙ hoCat.ofNerve C, { essSurj := ⟨fun c => ⟨nerveEquiv.symm c, ⟨eqToIso (congrArg
    (fun p => (hoCat.ofNerve C).obj (hoCat.mk p)) (ofSimplicial_objZero _ _))⟩⟩⟩ }⟩

/-- The category of objects and arrows of the nerve of `C` has a dagger exactly when `C` has. -/
theorem nonempty_dagger_nerve_iff (C : Type u) [Category.{v} C] :
    Nonempty (DaggerCategory (ComponentCat (n := 0) (discreteSpace.obj (nerve C)))) ↔
      Nonempty (DaggerCategory C) := by
  obtain ⟨F, _⟩ := exists_isEquivalence_nerve C
  exact ⟨fun ⟨_⟩ => ⟨daggerOfFunctor F.inv⟩, fun ⟨_⟩ => ⟨daggerOfFunctor F⟩⟩

/-- Every object is equivalent to itself. -/
theorem isEquivalentObj_refl : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (x : X.Obj),
    IsEquivalentObj X x x
  | 0, _, _ => rfl
  | _ + 1, X, x =>
    have h : ∃ t : (X.compSpace x x x).Obj,
        Quot.mk (IsEquivalentObj (X.homSpace x x)) (objMap (X.compFirst x x x) t) =
            Quot.mk _ (X.idHom x) ∧
          Quot.mk (IsEquivalentObj (X.homSpace x x)) (objMap (X.compSecond x x x) t) =
              Quot.mk _ (X.idHom x) ∧
            Quot.mk (IsEquivalentObj (X.homSpace x x)) (objMap (X.compComposite x x x) t) =
              Quot.mk _ (X.idHom x) :=
      ⟨X.idComp x, congrArg _ (compFirst_idComp X x), congrArg _ (compSecond_idComp X x),
        congrArg _ (compComposite_idComp X x)⟩
    ⟨_, _, h, h⟩

/-! ### No direction collapsed -/

/-- A complete n-fold Segal space is 0-monoidal. -/
theorem isKMonoidal_zero {n : ℕ} {X : NUpleSimplicialSpace.{u} n} (h : IsCompleteNFoldSegal X) :
    IsKMonoidal 0 0 X :=
  ⟨⟨h.1, fun _ => h.2.1 _, fun i _ => h.2.2 i, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩,
    fun _ hj => absurd hj (Nat.succ_ne_zero _)⟩

/-! ### Sets -/

section Sets

variable (α : Type u)

/-- A set is a 0-category. -/
theorem isNCategory_set : IsNCategory (NUpleSimplicialSpace.const 0 (discrete.obj α)) :=
  (Iff.of_eq (IsNCategory.eq_1 _)).2
    ⟨⟨⟨fun j => j.elim0, fun j => j.elim0⟩, fun _ => discrete_kanComplex _, fun i => i.elim0⟩,
      isWeakEquivalence_toComponents_discrete _⟩

/-- A set as a 0-tuply monoidal 0-category. -/
def setStructure : KTuplyMonoidalStructure 0 (NUpleSimplicialSpace.const 0 (discrete.obj α)) where
  delooping := NUpleSimplicialSpace.const 0 (discrete.obj α)
  isKMonoidal := isKMonoidal_zero ⟨⟨fun j => j.elim0, fun j => j.elim0⟩,
    fun _ => discrete_kanComplex _, fun i => i.elim0⟩
  shiftIso := Iso.refl _

end Sets

/-- A group as a connected space of objects: a 0-tuply monoidal `(∞, 0)`-category. -/
def loopStructure (G : Type u) [Group G] :
    KTuplyMonoidalStructure 0 (NUpleSimplicialSpace.const 0 (nerve (SingleObj G))) where
  delooping := NUpleSimplicialSpace.const 0 (nerve (SingleObj G))
  isKMonoidal := isKMonoidal_zero ⟨⟨fun j => j.elim0, fun j => j.elim0⟩,
    fun _ => kanComplex_nerve_of_groupoid _, fun i => i.elim0⟩
  shiftIso := Iso.refl _

/-! ### Monoids -/

section Monoids

variable (M : Type u) [Monoid M]

/-- A monoid as a 1-tuply monoidal 0-category, with the nerve as delooping. -/
def monoidStructure :
    KTuplyMonoidalStructure 1
      ((shiftIndexFunctor 1 0).op ⋙ ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete)) where
  delooping := ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete)
  isKMonoidal := discreteSpace.isKMonoidal_nerve_singleObj M
  shiftIso := Iso.refl _

/-- The elements of a monoid form a 0-category. -/
theorem isNCategory_monoid :
    IsNCategory
      ((shiftIndexFunctor 1 0).op ⋙ ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete)) :=
  (Iff.of_eq (IsNCategory.eq_1 _)).2
    ⟨⟨⟨fun j => j.elim0, fun j => j.elim0⟩, fun _ => discrete_kanComplex _, fun i => i.elim0⟩,
      isWeakEquivalence_toComponents_discrete _⟩

/-- A dagger of the category with one object of a monoid is an involution that reverses
products. -/
theorem nonempty_dagger_singleObj_iff :
    Nonempty (DaggerCategory (SingleObj M)) ↔ Nonempty (StarMul M) := by
  constructor
  · rintro ⟨E⟩
    exact ⟨{ star := fun x => E.dagger (X := SingleObj.star M) (Y := SingleObj.star M) x
             star_involutive := fun x => E.dagger_dagger (X := SingleObj.star M)
               (Y := SingleObj.star M) x
             star_mul := fun x y => E.dagger_comp (X := SingleObj.star M) (Y := SingleObj.star M)
               (Z := SingleObj.star M) y x }⟩
  · rintro ⟨E⟩
    exact ⟨{ dagger := fun {X Y} x => (star x : M)
             dagger_id := fun X => star_one M
             dagger_comp := fun {X Y Z} x y => star_mul (R := M) y x
             dagger_dagger := fun {X Y} x => star_star (R := M) x }⟩

end Monoids

/-- The monoid with a unit and two elements `a`, `b` such that `x y = x` for `x` other than the
unit. -/
inductive LeftZero where
  | one
  | a
  | b
deriving DecidableEq

/-- The product of `LeftZero`: the unit acts trivially and otherwise the first factor is kept. -/
instance LeftZero.instMonoid : Monoid LeftZero where
  one := .one
  mul x y := match x with
    | .one => y
    | .a => .a
    | .b => .b
  mul_assoc x y z := by cases x <;> rfl
  one_mul _ := rfl
  mul_one x := by cases x <;> rfl

/-- No involution of `LeftZero` reverses products: it would identify `a` and `b`. -/
theorem isEmpty_starMul_leftZero : IsEmpty (StarMul LeftZero) := by
  refine ⟨fun h => ?_⟩
  have h1 := star_mul LeftZero.a LeftZero.b
  have h2 := star_one LeftZero
  have inj : Function.Injective (star : LeftZero → LeftZero) := star_injective
  change star LeftZero.a = _ at h1
  rcases hsa : star LeftZero.a with _ | _ | _ <;> rcases hsb : star LeftZero.b with _ | _ | _ <;>
    first
      | exact absurd (inj (hsa.trans hsb.symm)) (by decide)
      | exact absurd (inj (hsa.trans h2.symm)) (by decide)
      | exact absurd (inj (hsb.trans h2.symm)) (by decide)
      | (rw [hsa, hsb] at h1; exact absurd h1 (by decide))

/-- A bisimplicial set that is the delooping of a monoidal category gives a 1-category. -/
theorem isNCategory_delooped (S : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u)
    (hS : IsKMonoidal 1 0 (S ⋙ discrete)) :
    IsNCategory ((shiftIndexFunctor 1 1).op ⋙ (S ⋙ discrete)) := by
  have hX := hS.1
  have e : shiftIndexFunctor 1 1 = consAt 1 ⦋1⦌ := by
    refine Functor.pi_ext _ _ fun i => ?_
    fin_cases i <;> rfl
  have hD : IsCompleteNFoldSegal ((shiftIndexFunctor 1 1).op ⋙ (S ⋙ discrete)) := by
    rw [e]
    exact ⟨hX.1.curry_obj (n := 1) ⦋1⦌, fun _ => hX.2.1 _,
      fun i => (hX.2.2.1 i.succ (Nat.succ_pos _)).curry_obj (n := 1) ⦋1⦌⟩
  let G : SimplexCategory ⥤ (Fin 1 → SimplexCategory) := Functor.pi' fun _ => 𝟭 _
  let T : SSet.{u} := G.op ⋙ (shiftIndexFunctor 1 1).op ⋙ S
  let e' : 𝟭 (Fin 1 → SimplexCategory) ≅ Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙ G :=
    eqToIso (Functor.pi_ext _ _ fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl)
  let φ : (shiftIndexFunctor 1 1).op ⋙ (S ⋙ discrete) ≅ discreteSpace.obj T :=
    Functor.isoWhiskerRight (NatIso.op e').symm
      ((shiftIndexFunctor 1 1).op ⋙ (S ⋙ discrete))
  refine (Iff.of_eq (IsNCategory.eq_2 0 _)).2 ⟨hD, fun x y =>
    (Iff.of_eq (IsNCategory.eq_1 _)).2 ⟨?_, ?_⟩⟩
  · exact ((isKMonoidal_zero hD).1.homSpace (n := 0) x y).imp_right fun h =>
      ⟨h.1, fun i => i.elim0⟩
  have := isIso_homSpaceMap φ.hom x y
  exact (isWeakEquivalence_toComponents_iff_of_iso
    ((asIso (homSpaceMap φ.hom x y)).app (op (zeroIndex 0)))).2
      (discreteSpace.isHomotopicallyDiscrete_homSpace T _ _)

/-! ### Partially ordered monoids -/

section Ordered

variable (P : Type u) [Monoid P] [PartialOrder P] [MulLeftMono P] [MulRightMono P]

/-- The monoidal category of a partially ordered monoid, with the double nerve as delooping. -/
noncomputable def orderedStructure :
    KTuplyMonoidalStructure 1 ((shiftIndexFunctor 1 1).op ⋙ (monoidNerveSet P ⋙ discrete)) where
  delooping := monoidNerveSet P ⋙ discrete
  isKMonoidal := isKMonoidal_one_monoidNerveSet_comp_discrete P fun _ _ => le_antisymm
  shiftIso := Iso.refl _

/-- The monoidal category of a partially ordered monoid is a 1-category. -/
theorem isNCategory_ordered :
    IsNCategory ((shiftIndexFunctor 1 1).op ⋙ (monoidNerveSet P ⋙ discrete)) :=
  isNCategory_delooped _ (orderedStructure P).isKMonoidal

end Ordered

/-- A monoid with the order of equality: only identities are morphisms. -/
def Discr (G : Type u) : Type u := G

namespace Discr

variable {G : Type u}

instance instMonoid [Monoid G] : Monoid (Discr G) := inferInstanceAs (Monoid G)

instance instPartialOrder : PartialOrder (Discr G) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

instance instMulLeftMono [Monoid G] : MulLeftMono (Discr G) :=
  ⟨fun _ _ _ h => congrArg _ (show _ = _ from h)⟩

instance instMulRightMono [Monoid G] : MulRightMono (Discr G) :=
  ⟨fun a _ _ h => congrArg (fun x => x * a) (show _ = _ from h)⟩

end Discr

section Arrows

variable {P : Type u} [Monoid P] [PartialOrder P] [MulLeftMono P] [MulRightMono P]

/-- Arrows with the same element are isomorphic. -/
theorem nonempty_iso_of_value_eq (hS : IsNFoldSegal (monoidFibre.space P))
    {a b : (monoidFibre.space P).Obj} {f g : ArrowCat (monoidFibre.space P) a b}
    (h : monoidFibre.value f = monoidFibre.value g) : Nonempty (f ≅ g) := by
  obtain ⟨u⟩ := (monoidFibre.nonempty_hom_iff_value hS f g).2 h.le
  obtain ⟨v⟩ := (monoidFibre.nonempty_hom_iff_value hS g f).2 h.ge
  exact ⟨⟨u, v, (monoidFibre.subsingleton_hom hS _ _).elim _ _,
    (monoidFibre.subsingleton_hom hS _ _).elim _ _⟩⟩

end Arrows

/-! ### The line and the zero space -/

section ZeroLine

/-- The 2-category of the line and the zero space has one object, and its second direction is
complete, as only identities are invertible. -/
theorem isKMonoidal_zeroLine : IsKMonoidal 1 0 (ZeroLine.nerveSet ⋙ discrete) := by
  have hsub (k l : Fin 2 → SimplexCategory) :
      Subsingleton (ZeroLine.nerveSet.obj (op ((freezeFunctor (0 : Fin 2) k).obj l))) :=
    ZeroLine.subsingleton_nerveSet _ rfl
  have hne (k : Fin 2 → SimplexCategory) : Nonempty (ZeroLine.nerveSet.obj (op k)) :=
    ⟨MonoidChain.unit (ZeroLineChain (k 1).len) (k 0).len⟩
  have hbij (k l : Fin 2 → SimplexCategory) : Function.Bijective
      (ZeroLine.nerveSet.map ((freezeFunctor (0 : Fin 2) k).map (toZero l)).op) :=
    ⟨fun a b _ => (hsub k _).elim a b, fun b => ⟨(hne _).some, (hsub k l).elim _ b⟩⟩
  refine ⟨⟨ZeroLine.isNFoldSegal_space, fun _ => discrete_kanComplex _, fun i hi => ?_,
    fun j hj => ?_⟩, fun j hj i hi k => ?_⟩
  · obtain rfl : i = 1 := by
      fin_cases i
      · exact absurd hi (by decide)
      · rfl
    exact (satisfiesCSS_comp_discrete_iff _ 1).2 fun k =>
      isCompleteSegalSpace_zeroLineRow (zeroAfter (1 : Fin 2) k 0).len
  · obtain rfl : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hj (by decide)
    exact (satisfiesSC_iff_isWeakEquivalence _ 0).2 fun k =>
      ⟨⟨_, 𝟙 _, isWeakEquivalence_id _⟩, fun x =>
        (isWeakEquivalence_discrete_map_iff _).2 (hbij k x)⟩
  · obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := Fin.ext hi
    have hs := hsub (fun _ => ⦋1⦌) k
    exact (isWeakEquivalence_toUnit_discrete_iff _).2 ⟨⟨⟨(hne _).some⟩, fun b => hs.elim _ _⟩⟩

/-- The monoidal category of the vector spaces of dimension at most one over the field with two
elements. -/
def zeroLineStructure :
    KTuplyMonoidalStructure 1 ((shiftIndexFunctor 1 1).op ⋙ (ZeroLine.nerveSet ⋙ discrete)) where
  delooping := ZeroLine.space
  isKMonoidal := isKMonoidal_zeroLine
  shiftIso := Iso.refl _

end ZeroLine

/-! ### A category with contractible levels -/

section Chaos

variable (N : SSet.{u})

/-- The simplicial space whose level `m` is the contractible space with the `m`-simplices of `N` as
vertices. -/
def chaos : NUpleSimplicialSpace.{u} 1 :=
  ofSimplicial.obj (N ⋙ Codiscrete.functorToCat ⋙ nerveFunctor)

/-- Its levels are Kan complexes. -/
theorem kanComplex_chaos (K : (Fin 1 → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((chaos N).obj K) :=
  kanComplex_nerve_codiscrete _

/-- All levels are equivalent. -/
theorem isCompleteNFoldSegal_chaos [Nonempty (N _⦋0⦌)] : IsCompleteNFoldSegal (chaos N) :=
  IsEssentiallyConstant.isCompleteNFoldSegal
    (fun _ => isWeakEquivalence_nerveMap_functorOfFun _) fun K => kanComplex_chaos N K

open MonoidalCategory CartesianMonoidalCategory

/-- Its levels are weakly contractible. -/
theorem isWeakEquivalence_toUnit_chaos [Nonempty (N _⦋0⦌)] (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((chaos N).obj K)) := by
  obtain ⟨x⟩ := ‹Nonempty (N _⦋0⦌)›
  have : Nonempty (N.obj (op (K.unop 0))) := ⟨N.map ((K.unop 0).const ⦋0⦌ 0).op x⟩
  have h : IsWeakEquivalence (nerveMap (Codiscrete.functorOfFun
      fun _ : N.obj (op (K.unop 0)) => PUnit.unit.{u + 1})) :=
    isWeakEquivalence_nerveMap_functorOfFun _
  refine (isWeakEquivalence_toUnit_iff h).2 ?_
  have hs (k : SimplexCategoryᵒᵖ) : Subsingleton ((nerve (Codiscrete PUnit.{u + 1})).obj k) :=
    ⟨fun F G => CategoryTheory.Functor.ext
      (fun i => congrArg Codiscrete.mk (Subsingleton.elim (F.obj i).as (G.obj i).as))
      fun _ _ _ => rfl⟩
  have ht : Limits.IsTerminal (nerve (Codiscrete PUnit.{u + 1})) :=
    Limits.IsTerminal.ofUniqueHom
      (fun X => { app := fun k => ↾fun _ => (Functor.const _).obj (Codiscrete.mk PUnit.unit)
                  naturality := fun k l f => by ext })
      fun X m => by ext
  have := Limits.isIso_of_isTerminal ht isTerminalTensorUnit (toUnit _)
  exact isWeakEquivalence_of_isIso _

/-- A product of two weakly contractible Kan complexes is weakly contractible. -/
theorem isWeakEquivalence_toUnit_tensor {A B : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B]
    (hA : IsWeakEquivalence (toUnit A)) (hB : IsWeakEquivalence (toUnit B)) :
    IsWeakEquivalence (toUnit (A ⊗ B)) := by
  have : SSet.KanComplex (𝟙_ SSet.{u}) := kanComplex_of_isTerminal isTerminalTensorUnit
  have e : toUnit (A ⊗ B) = (toUnit A ⊗ₘ toUnit B) ≫ (λ_ (𝟙_ SSet.{u})).hom := toUnit_unique _ _
  rw [e]
  exact (isWeakEquivalence_tensorHom_of_kanComplex hA hB).comp (isWeakEquivalence_of_isIso _)

/-- The spaces of arrows are weakly contractible. -/
theorem isWeakEquivalence_toUnit_homSpace_chaos [Nonempty (N _⦋0⦌)] (x y : (chaos N).Obj)
    (K : (Fin 0 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((homSpace (n := 0) (chaos N) x y).obj K)) := by
  have h := fun m : ℕ => isWeakEquivalence_toUnit_chaos N (op ((consFunctor 0).obj (⦋m⦌, K.unop)))
  have k := fun m : ℕ => kanComplex_chaos N (op ((consFunctor 0).obj (⦋m⦌, K.unop)))
  have h₁ : SSet.KanComplex (((chaos N).curry _⦋1⦌).obj K) := k 1
  have h₀ : SSet.KanComplex (((chaos N).curry _⦋0⦌).obj K) := k 0
  have : SSet.KanComplex (((chaos N).curry _⦋0⦌ ⊗ (chaos N).curry _⦋0⦌).obj K) :=
    kanComplex_tensor (((chaos N).curry _⦋0⦌).obj K) (((chaos N).curry _⦋0⦌).obj K)
  have := isWeakEquivalence_hoPullback_fst_of_toUnit
    (Z := ((chaos N).curry _⦋0⦌ ⊗ (chaos N).curry _⦋0⦌).obj K)
    (isWeakEquivalence_toUnit_tensor (h 0) (h 0))
    ((lift ((chaos N).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((chaos N).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K)
    ((lift ((chaos N).objPoint x) ((chaos N).objPoint y)).app K)
  exact (isWeakEquivalence_toUnit_iff this).2 (h 1)

/-- It is a 1-category. -/
theorem isNCategory_chaos [Nonempty (N _⦋0⦌)] : IsNCategory (chaos N) :=
  (Iff.of_eq (IsNCategory.eq_2 0 _)).2 ⟨isCompleteNFoldSegal_chaos N, fun x y =>
    (Iff.of_eq (IsNCategory.eq_1 _)).2
      ⟨((isKMonoidal_zero (isCompleteNFoldSegal_chaos N)).1.homSpace (n := 0) x y).imp_right
          fun h => ⟨h.1, fun i => i.elim0⟩,
        isWeakEquivalence_toComponents_of_toUnit
          (isWeakEquivalence_toUnit_homSpace_chaos N x y _)⟩⟩

/-- It is equivalent to the category with one morphism: between two objects there is exactly one
morphism. -/
theorem nonempty_unique_hom_chaos [Nonempty (N _⦋0⦌)] (x y : ComponentCat (n := 0) (chaos N)) :
    Nonempty (Unique (x ⟶ y)) := by
  have e := componentHomEquiv (isCompleteNFoldSegal_chaos N).1 x y
  have h := (isWeakEquivalence_toUnit_homSpace_chaos N (objZero (n := 0) _ x)
    (objZero (n := 0) _ y) (op (zeroIndex 0))).bijective_mapπ₀
  have : Subsingleton (SSet.π₀ (𝟙_ SSet.{u})) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    rfl
  obtain ⟨c, -⟩ := h.2 (SSet.π₀.mk PUnit.unit)
  exact ⟨⟨⟨e c⟩, fun u => (e.symm_apply_eq.1 (h.1 (Subsingleton.elim _ _)))⟩⟩

/-- It as a 0-tuply monoidal 1-category. -/
def chaosStructure [Nonempty (N _⦋0⦌)] : KTuplyMonoidalStructure 0 (chaos N) where
  delooping := chaos N
  isKMonoidal := isKMonoidal_zero (isCompleteNFoldSegal_chaos N)
  shiftIso := Iso.refl _

end Chaos

end ComplementaryLemmas
