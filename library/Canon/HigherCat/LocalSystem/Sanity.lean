import Canon.HigherCat.CompositionFunctor.Sanity
import Canon.HigherCat.LocalSystem
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for local systems on (∞,n)-categories

* On the nerve of a category local systems are functors to abelian groups; the sign action gives
  one that differs from its pullback along a constant map.
* On a 1-uple simplicial space with an object, constant components form a local system exactly
  when they are commuting idempotents, and a constant map between two such exactly when it
  commutes with both components.
* On the nerve of a monoid acting on a group, moving the first summand by the label of the second
  arrow is a local system; composition witnesses realise exactly the products.
* Pullback precomposes for `n = 0`, pulls back on the spaces of arrows in general, moves a
  twisted system to the one twisted by the labels of images, and fixes constant systems, which
  exist in every degree.
* On a complete (n+1)-fold Segal space the space of composition witnesses is equivalent, by its
  two short edges, to the product of the spaces of arrows, as the definition uses.
-/

namespace HigherCat

namespace LocalSystemSanity

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

open NUpleSimplicialSpace

section Uniform

variable {n : ℕ} {L : (NUpleSimplicialSpace.{u} n)ᵒᵖ ⥤ Cat.{u, u + 1}}
  (c : ∀ K, L.obj (op K)) (hc : ∀ {K K'} (f : K ⟶ K'), L.pullObj f (c K') = c K)

/-- An endomorphism of a uniform family is natural when pullback carries it to itself. -/
def IsNaturalEnd (p : ∀ K, c K ⟶ c K) : Prop :=
  ∀ {K K'} (f : K ⟶ K'), L.pullMap f (p K') = eqToHom (hc f) ≫ p K ≫ eqToHom (hc f).symm

theorem isNaturalEnd_id : IsNaturalEnd c hc fun K => 𝟙 (c K) := fun f => by simp

variable {c hc}

theorem pullHom_of_isNaturalEnd {p : ∀ K, c K ⟶ c K} (hp : IsNaturalEnd c hc p)
    {K K' W W' : NUpleSimplicialSpace.{u} n} (g : K ⟶ K') (a : K' ⟶ W) (b : K' ⟶ W')
    {A : L.obj (op W)} {B : L.obj (op W')} (ha : L.pullObj a A = c K')
    (hb : c K' = L.pullObj b B) {A' B' : L.obj (op K)} (hA : L.pullObj (g ≫ a) A = A')
    (hB : L.pullObj (g ≫ b) B = B') :
    L.pullHom g (eqToHom ha ≫ p K' ≫ eqToHom hb) hA hB =
      eqToHom (by rw [← hA, L.pullObj_comp, ha, hc]) ≫ p K ≫
        eqToHom (by rw [← hB, L.pullObj_comp, ← hb, hc]) := by
  subst hA hB
  simp [Functor.pullHom, eqToHom_map, hp g]

/-- Two commuting idempotent natural endomorphisms of a uniform family give a local system. -/
noncomputable def idemStep (X : NUpleSimplicialSpace.{u} (n + 1)) {p q : ∀ K, c K ⟶ c K}
    (hp : IsNaturalEnd c hc p) (hq : IsNaturalEnd c hc q) (hpp : ∀ K, p K ≫ p K = p K)
    (hqp : ∀ K, q K ≫ p K = p K ≫ q K) (hqq : ∀ K, q K ≫ q K = q K) :
    LocalSystemStep L X where
  hom x y := c (X.homSpace x y)
  mulFirst x y z := eqToHom (hc _) ≫ p (X.compSpace x y z) ≫ eqToHom (hc _).symm
  mulSecond x y z := eqToHom (hc _) ≫ q (X.compSpace x y z) ≫ eqToHom (hc _).symm
  assoc_first x y z w := by
    repeat rw [pullHom_of_isNaturalEnd (hc := @hc) hp]
    simp [reassoc_of% hpp]
  assoc_middle x y z w := by
    repeat rw [pullHom_of_isNaturalEnd (hc := @hc) hp]
    repeat rw [pullHom_of_isNaturalEnd (hc := @hc) hq]
    simp [reassoc_of% hqp]
  assoc_last x y z w := by
    repeat rw [pullHom_of_isNaturalEnd (hc := @hc) hq]
    simp [reassoc_of% hqq]

end Uniform

/-- The constant functor on the homotopy category of a space. -/
noncomputable def constZero (A : AddCommGrpCat.{u}) (K : NUpleSimplicialSpace.{u} 0) :
    LocalSystem K :=
  (Functor.const _).obj A

theorem constZero_pullObj (A : AddCommGrpCat.{u}) {K K' : NUpleSimplicialSpace.{u} 0}
    (f : K ⟶ K') : (localSystemFunctor 0).pullObj f (constZero A K') = constZero A K := rfl

/-- An endomorphism of a group, on the constant functors. -/
noncomputable def constZeroMap {A : AddCommGrpCat.{u}} (p : A ⟶ A)
    (K : NUpleSimplicialSpace.{u} 0) : constZero A K ⟶ constZero A K :=
  (Functor.const _).map p

theorem isNaturalEnd_constZeroMap {A : AddCommGrpCat.{u}} (p : A ⟶ A) :
    IsNaturalEnd (constZero A) (constZero_pullObj A) (constZeroMap p) := fun {K K'} f => by
  change (localSystemFunctor 0).pullMap f (constZeroMap p K') =
    𝟙 _ ≫ constZeroMap p K ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  rfl

theorem constZeroMap_comp {A : AddCommGrpCat.{u}} (p q : A ⟶ A) (K) :
    constZeroMap p K ≫ constZeroMap q K = constZeroMap (p ≫ q) K :=
  ((Functor.const _).map_comp p q).symm

/-- Two commuting idempotent endomorphisms of an abelian group give a local system on every
1-uple simplicial space. -/
noncomputable def idemSystem (X : NUpleSimplicialSpace.{u} 1) {A : AddCommGrpCat.{u}} (p q : A ⟶ A)
    (hp : p ≫ p = p) (hc : q ≫ p = p ≫ q) (hq : q ≫ q = q) : LocalSystem X :=
  idemStep (L := localSystemFunctor 0) (hc := fun f => constZero_pullObj A f) X (isNaturalEnd_constZeroMap p) (isNaturalEnd_constZeroMap q)
    (fun K => by rw [constZeroMap_comp, hp]) (fun K => by rw [constZeroMap_comp, constZeroMap_comp, hc])
    (fun K => by rw [constZeroMap_comp, hq])

/-! ### The case of an ∞-groupoid -/

/-- On a space a local system is a functor on its homotopy category. -/
theorem localSystem_zero (K : SSet.{u}) :
    LocalSystem (NUpleSimplicialSpace.const 0 K) =
      Cat.of (SSet.hoFunctor.obj K ⥤ AddCommGrpCat.{u}) := rfl

/-- The homotopy category of the nerve of a category is that category. -/
noncomputable def nerveEquiv (C : Cat.{u, u}) : SSet.hoFunctor.obj (nerve C) ≌ C :=
  Cat.equivOfIso ((nerveFunctorCompHoFunctorIso.app C : _) : SSet.hoFunctor.obj (nerve C) ≅ C)

/-- A representation of a category in abelian groups, as a local system on its nerve. -/
noncomputable def ofRepresentation (C : Cat.{u, u}) (F : C ⥤ AddCommGrpCat.{u}) :
    LocalSystem (NUpleSimplicialSpace.const 0 (nerve C)) :=
  (nerveEquiv C).functor ⋙ F

/-- Local systems on the nerve of a category are its functors to abelian groups. -/
theorem localSystem_nerve (C : Cat.{u, u}) :
    Nonempty ((LocalSystem (NUpleSimplicialSpace.const 0 (nerve C)) : Type (u + 1)) ≌
      (C ⥤ AddCommGrpCat.{u})) :=
  ⟨(nerveEquiv C).congrLeft⟩

/-- The sign action of the units of the integers on the integers. -/
noncomputable def sign : Cat.of (SingleObj ℤˣ) ⥤ AddCommGrpCat.{0} :=
  SingleObj.functor (X := AddCommGrpCat.of ℤ)
    { toFun := fun g => AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (g : ℤ))
      map_one' := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => one_mul x)
      map_mul' := fun g h => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => by
        change ((g * h : ℤˣ) : ℤ) * x = (g : ℤ) * ((h : ℤ) * x)
        rw [Units.val_mul, mul_assoc]) }

/-- The map of the classifying space of `ℤˣ` to itself that is constant at the vertex. -/
noncomputable def constantMap :
    nerve (Cat.of (SingleObj ℤˣ)) ⟶ nerve (Cat.of (SingleObj ℤˣ)) :=
  SSet.stdSimplex.isTerminalObj₀.from _ ≫
    SSet.const (ComposableArrows.mk₀ (SingleObj.star ℤˣ))

/-- A pullback along a constant map is a constant local system. -/
theorem exists_pullback_constantMap_iso_const
    (A : LocalSystem (NUpleSimplicialSpace.const 0 (nerve (Cat.of (SingleObj ℤˣ))))) :
    ∃ B : AddCommGrpCat.{0}, Nonempty
      (((localSystemFunctor 0).map ((Functor.const _).map constantMap).op).toFunctor.obj A ≅
        (Functor.const _).obj B) := by
  let F := (SSet.hoFunctor.map (SSet.stdSimplex.isTerminalObj₀.from
    (nerve (Cat.of (SingleObj ℤˣ))))).toFunctor
  let H := (SSet.hoFunctor.map (SSet.const (X := Δ[0])
    (Y := nerve (Cat.of (SingleObj ℤˣ))) (ComposableArrows.mk₀ (SingleObj.star ℤˣ)))).toFunctor
  let : Unique (SSet.hoFunctor.obj (Δ[0] : SSet.{0})) :=
    inferInstanceAs (Unique ((SSet.truncation.{0} 2).obj Δ[0]).HomotopyCategory)
  have hd : IsDiscrete (SSet.hoFunctor.obj (Δ[0] : SSet.{0})) :=
    inferInstanceAs (IsDiscrete ((SSet.truncation.{0} 2).obj Δ[0]).HomotopyCategory)
  refine ⟨A.obj (H.obj default), ⟨eqToIso ?_ ≪≫ Functor.isoWhiskerLeft F
    (NatIso.ofComponents (F := H ⋙ A) (G := (Functor.const _).obj (A.obj (H.obj default)))
      (fun d => eqToIso (congrArg (fun t => A.obj (H.obj t)) (Subsingleton.elim d default)))
      fun {d d'} m => ?_)⟩⟩
  · exact congrArg (fun t : Cat.Hom _ _ => t.toFunctor ⋙ A) (SSet.hoFunctor.map_comp _ _)
  · obtain rfl := Subsingleton.elim d d'
    have := hd.subsingleton d d
    simp [Subsingleton.elim m (𝟙 d)]

/-- The sign system on the classifying space of `ℤˣ` has non-trivial monodromy: it differs
from its pullback along the constant map at the vertex. -/
theorem exists_not_constant :
    ∃ A : LocalSystem (NUpleSimplicialSpace.const 0 (nerve (Cat.of (SingleObj ℤˣ)))),
      IsEmpty ((LocalSystem.pullback ((Functor.const _).map constantMap)).obj A ≅ A) := by
  refine ⟨ofRepresentation _ sign, ⟨fun e₀ => ?_⟩⟩
  obtain ⟨B, ⟨k⟩⟩ := exists_pullback_constantMap_iso_const (ofRepresentation _ sign)
  let e := e₀.symm ≪≫ k
  let e' : sign ≅ (Functor.const _).obj B :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (nerveEquiv _).counitIso.symm sign ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (nerveEquiv _).inverse e
  have h := e'.hom.naturality
    (show (SingleObj.star ℤˣ : Cat.of (SingleObj ℤˣ)) ⟶ SingleObj.star ℤˣ from (-1 : ℤˣ))
  have h₀ : sign.map (show (SingleObj.star ℤˣ : Cat.of (SingleObj ℤˣ)) ⟶ SingleObj.star ℤˣ
      from (-1 : ℤˣ)) = 𝟙 _ := by
    refine ((e'.app (SingleObj.star ℤˣ)).cancel_iso_hom_right _ _).1 ?_
    exact (h.trans (Category.comp_id _)).trans (Category.id_comp _).symm
  exact absurd (congrArg (fun t => t.hom (1 : ℤ)) h₀ : ((-1 : ℤˣ) : ℤ) * 1 = 1) (by simp)

/-! ### Which constant data form a local system -/

/-- The doubly degenerate composable triple on an object. -/
noncomputable def idTriple {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    (X.tripleSpace x x x x).Obj :=
  SSet.yonedaEquiv (hoPullback.lift
    (a := (X.objPoint x).app (op (zeroIndex n)) ≫
      (X.curry.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op).app (op (zeroIndex n)))
    (b := 𝟙 Δ[0]) (by
      have h : ∀ j : Fin 4, SimplexCategory.const ⦋0⦌ ⦋3⦌ j ≫ SimplexCategory.const ⦋3⦌ ⦋0⦌ 0 =
          𝟙 ⦋0⦌ := fun j => Subsingleton.elim _ _
      have h' : X.objPoint x ≫ X.curry.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op ≫ X.vertices₃ =
          lift (X.objPoint x) (lift (X.objPoint x) (lift (X.objPoint x) (X.objPoint x))) := by
        unfold vertices₃
        ext : 1
        · simp [← Functor.map_comp, ← op_comp, h]
        · ext : 1
          · simp [← Functor.map_comp, ← op_comp, h]
          · ext : 1 <;> simp [← Functor.map_comp, ← op_comp, h]
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun t => t.app (op (zeroIndex n))) h').trans (Category.id_comp _).symm)))

/-- The local system `S` has the constant components `p` and `q`. -/
def HasComponents {X : NUpleSimplicialSpace.{u} 1} (S : LocalSystem X) {A : AddCommGrpCat.{u}}
    (p q : A ⟶ A) : Prop :=
  ∃ h : ∀ x y, S.hom x y = constZero A (X.homSpace x y),
    (∀ x y z, S.mulFirst x y z =
      eqToHom ((congrArg _ (h x y)).trans (constZero_pullObj A _)) ≫ constZeroMap p _ ≫
        eqToHom ((congrArg _ (h x z)).trans (constZero_pullObj A _)).symm) ∧
    ∀ x y z, S.mulSecond x y z =
      eqToHom ((congrArg _ (h y z)).trans (constZero_pullObj A _)) ≫ constZeroMap q _ ≫
        eqToHom ((congrArg _ (h x z)).trans (constZero_pullObj A _)).symm

/-- An endomorphism of a group is determined by its constant natural transformation at a
vertex. -/
theorem constZeroMap_injective {K : NUpleSimplicialSpace.{u} 0} (v : K.Obj)
    {A : AddCommGrpCat.{u}} {p q : A ⟶ A} (h : constZeroMap p K = constZeroMap q K) : p = q :=
  congrArg (fun t => NatTrans.app t ((SSet.hoFunctor.obj.equiv _).symm v)) h

/-- Constant components form a local system exactly when they satisfy the three associativity
equations: both are idempotent and they commute. -/
theorem exists_hasComponents_iff (X : NUpleSimplicialSpace.{u} 1) (x : X.Obj)
    {A : AddCommGrpCat.{u}} (p q : A ⟶ A) :
    (∃ S : LocalSystem X, HasComponents S p q) ↔
      p ≫ p = p ∧ q ≫ p = p ≫ q ∧ q ≫ q = q := by
  constructor
  · rintro ⟨S, h, h₁, h₂⟩
    have hf := S.assoc_first x x x x
    have hm := S.assoc_middle x x x x
    have hl := S.assoc_last x x x x
    simp only [h₁, h₂, pullHom_of_isNaturalEnd (hc := fun f => constZero_pullObj A f)
        (isNaturalEnd_constZeroMap p),
      pullHom_of_isNaturalEnd (hc := fun f => constZero_pullObj A f) (isNaturalEnd_constZeroMap q),
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      reassoc_of% constZeroMap_comp, cancel_epi, cancel_mono] at hf hm hl
    exact ⟨constZeroMap_injective (idTriple X x) hf, constZeroMap_injective (idTriple X x) hm,
      constZeroMap_injective (idTriple X x) hl.symm⟩
  · rintro ⟨hp, hc, hq⟩
    exact ⟨idemSystem X p q hp hc hq, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ### Maps and pullback -/

/-- An endomorphism of a group gives a map between two constant systems exactly when it commutes
with both components. -/
theorem exists_hom_iff (X : NUpleSimplicialSpace.{u} 1) (x : X.Obj) {A : AddCommGrpCat.{u}}
    (p q p' q' r : A ⟶ A) (hp : p ≫ p = p) (hc : q ≫ p = p ≫ q) (hq : q ≫ q = q)
    (hp' : p' ≫ p' = p') (hc' : q' ≫ p' = p' ≫ q') (hq' : q' ≫ q' = q') :
    (∃ φ : idemSystem X p q hp hc hq ⟶ idemSystem X p' q' hp' hc' hq',
      ∀ y z, φ.app y z = constZeroMap r _) ↔ p ≫ r = r ≫ p' ∧ q ≫ r = r ≫ q' := by
  have hr : ∀ {K K' : NUpleSimplicialSpace.{u} 0} (f : K ⟶ K'),
      (localSystemFunctor 0).pullMap f (constZeroMap r K') = eqToHom (constZero_pullObj A f) ≫
        constZeroMap r K ≫ eqToHom (constZero_pullObj A f).symm :=
    fun f => isNaturalEnd_constZeroMap r f
  constructor
  · rintro ⟨φ, hφ⟩
    have h₁ := φ.mulFirst_app x x x
    have h₂ := φ.mulSecond_app x x x
    simp only [hφ, idemSystem, idemStep, hr, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, reassoc_of% constZeroMap_comp, cancel_epi, cancel_mono] at h₁ h₂
    exact ⟨constZeroMap_injective (X.idComp x) h₁, constZeroMap_injective (X.idComp x) h₂⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨{ app := fun y z => constZeroMap r _, mulFirst_app := ?_, mulSecond_app := ?_ },
      fun _ _ => rfl⟩ <;> intro a b c <;>
      simp only [idemSystem, idemStep, hr, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, reassoc_of% constZeroMap_comp, h₁, h₂]

/-- For `n + 1` local systems are the instance of the step at abelian local systems one level
down, with its maps. -/
theorem localSystem_succ {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) :
    LocalSystem X = Cat.of (LocalSystemStep (localSystemFunctor n) X) := rfl

/-- Pulling back a functor on a space along a map of spaces precomposes it. -/
theorem pullback_zero {K K' : NUpleSimplicialSpace.{u} 0} (f : K ⟶ K') (A : LocalSystem K') :
    (LocalSystem.pullback f).obj A =
      (SSet.hoFunctor.map (f.app (op (zeroIndex 0)))).toFunctor ⋙ A := rfl

/-- The part on the arrows from `x` to `y` of a pullback is pulled back along the induced map of
spaces of arrows. -/
theorem pullback_hom {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    (A : LocalSystem Y) (x y : X.Obj) :
    ((LocalSystem.pullback f).obj A).hom x y =
      (LocalSystem.pullback (homSpaceMap f x y)).obj
        (A.hom (objMap f x) (objMap f y)) := rfl

theorem eqToHom_conj_conj {C : Type*} [Category C] {A B A₁ B₁ A₂ B₂ : C} (φ : A ⟶ B) (h₁ : A₁ = A)
    (h₂ : B = B₁) (h₃ : A₁ = A₂) (h₄ : A₂ = A) (h₅ : B = B₂) (h₆ : B₂ = B₁) :
    eqToHom h₁ ≫ φ ≫ eqToHom h₂ =
      eqToHom h₃ ≫ (eqToHom h₄ ≫ φ ≫ eqToHom h₅) ≫ eqToHom h₆ := by
  subst h₁ h₂ h₄ h₅; simp

theorem idemStep_pullback {n : ℕ} {L : (NUpleSimplicialSpace.{u} n)ᵒᵖ ⥤ Cat.{u, u + 1}}
    {c : ∀ K, L.obj (op K)} {hc : ∀ {K K'} (f : K ⟶ K'), L.pullObj f (c K') = c K}
    {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) {p q : ∀ K, c K ⟶ c K}
    (hp : IsNaturalEnd c @hc p) (hq : IsNaturalEnd c @hc q) (hpp : ∀ K, p K ≫ p K = p K)
    (hqp : ∀ K, q K ≫ p K = p K ≫ q K) (hqq : ∀ K, q K ≫ q K = q K) :
    LocalSystemStep.pullback f (idemStep (hc := @hc) Y hp hq hpp hqp hqq) =
      idemStep (hc := @hc) X hp hq hpp hqp hqq := by
  refine LocalSystemStep.ext' (fun x y => hc _) (fun x y z => ?_) fun x y z => ?_ <;>
    dsimp only [LocalSystemStep.pullback, idemStep]
  · refine (pullHom_of_isNaturalEnd (hc := @hc) hp _ _ _ _ _ _ _).trans ?_
    exact eqToHom_conj_conj _ _ _ _ _ _ _
  · refine (pullHom_of_isNaturalEnd (hc := @hc) hq _ _ _ _ _ _ _).trans ?_
    exact eqToHom_conj_conj _ _ _ _ _ _ _

/-- Pulling back a constant system gives the constant system. -/
theorem pullback_idemSystem {X Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y) {A : AddCommGrpCat.{u}}
    (p q : A ⟶ A) (hp : p ≫ p = p) (hc : q ≫ p = p ≫ q) (hq : q ≫ q = q) :
    (LocalSystem.pullback f).obj (idemSystem Y p q hp hc hq) =
      idemSystem X p q hp hc hq :=
  idemStep_pullback (hc := fun g => constZero_pullObj A g) f (isNaturalEnd_constZeroMap p)
    (isNaturalEnd_constZeroMap q) (fun K => by rw [constZeroMap_comp, hp])
    (fun K => by rw [constZeroMap_comp, constZeroMap_comp, hc])
    fun K => by rw [constZeroMap_comp, hq]

/-- Pulling back along an identity changes nothing, and along a composite pulls back twice. -/
theorem pullback_functorial {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    LocalSystem.pullback (𝟙 X) = 𝟭 _ ∧
      LocalSystem.pullback (f ≫ g) = LocalSystem.pullback g ⋙ LocalSystem.pullback f :=
  ⟨congrArg Cat.Hom.toFunctor ((localSystemFunctor n).map_id (op X)),
    congrArg Cat.Hom.toFunctor ((localSystemFunctor n).map_comp g.op f.op)⟩

/-! ### Constant systems in every degree -/

/-- The constant local systems with value a group, with their stability under pullback. -/
noncomputable def constFamily (A : AddCommGrpCat.{u}) : (n : ℕ) →
    { c : ∀ K : NUpleSimplicialSpace.{u} n, LocalSystem K //
      ∀ {K K'} (f : K ⟶ K'), (localSystemFunctor n).pullObj f (c K') = c K }
  | 0 => ⟨constZero A, fun f => constZero_pullObj A f⟩
  | n + 1 =>
    ⟨fun K => idemStep (L := localSystemFunctor n) (hc := fun g => (constFamily A n).2 g) K
        (isNaturalEnd_id (constFamily A n).1 fun g => (constFamily A n).2 g)
        (isNaturalEnd_id (constFamily A n).1 fun g => (constFamily A n).2 g)
        (fun _ => Category.id_comp _) (fun _ => rfl) (fun _ => Category.id_comp _),
      fun f => idemStep_pullback (hc := fun g => (constFamily A n).2 g) f
        (isNaturalEnd_id (constFamily A n).1 fun g => (constFamily A n).2 g)
        (isNaturalEnd_id (constFamily A n).1 fun g => (constFamily A n).2 g)
        (fun _ => Category.id_comp _) (fun _ => rfl) (fun _ => Category.id_comp _)⟩

/-- In every degree there is a local system whose systems on the spaces of arrows are constant,
ending in any given group. -/
theorem constFamily_hom (A : AddCommGrpCat.{u}) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))
    (x y : X.Obj) : ((constFamily A (n + 1)).1 X).hom x y = (constFamily A n).1 (X.homSpace x y) :=
  rfl

/-! ### A non-constant system on the nerve of a group -/

section Twisted

variable {X : NUpleSimplicialSpace.{u} 1} {G : Type u} [Monoid G] {A : AddCommGrpCat.{u}}
  (ρ : G →* End A) (ℓ : ∀ x y : X.Obj,
    (X.homSpace x y).obj (op (zeroIndex 0)) ⟶ (SimplicialObject.const (Type u)).obj G)

/-- A labelling of the arrows turns composites of witnesses into products. -/
def IsMultiplicative : Prop :=
  ∀ (x y z : X.Obj) (t : (X.compSpace x y z).Obj),
    (ℓ x z).app (op ⦋0⦌) (objMap (X.compComposite x y z) t) =
      (show G from (ℓ y z).app (op ⦋0⦌) (objMap (X.compSecond x y z) t)) *
        (show G from (ℓ x y).app (op ⦋0⦌) (objMap (X.compFirst x y z) t))

/-- The action of the label of the second arrow of a witness, as a map of constant systems. -/
noncomputable def actSecond (x y z : X.Obj) :
    (localSystemFunctor 0).pullObj (X.compFirst x y z) (constZero A (X.homSpace x y)) ⟶
      (localSystemFunctor 0).pullObj (X.compComposite x y z) (constZero A (X.homSpace x z)) :=
  SSet.Truncated.HomotopyCategory.mkNatTrans
    (fun t => ρ (show G from (ℓ y z).app (op ⦋0⦌) (objMap (X.compSecond x y z) t)))
    fun v w e => by
      have h : ((X.compSecond x y z).app (op (zeroIndex 0)) ≫ ℓ y z).app (op ⦋0⦌) v =
          ((X.compSecond x y z).app (op (zeroIndex 0)) ≫ ℓ y z).app (op ⦋0⦌) w := by
        refine ((congrArg _ e.src_eq).symm.trans ?_).trans (congrArg _ e.tgt_eq)
        exact (ConcreteCategory.congr_hom
            (((X.compSecond x y z).app (op (zeroIndex 0)) ≫ ℓ y z).naturality (SimplexCategory.δ (1 : Fin 2)).op) e.edge).trans
          (ConcreteCategory.congr_hom
            (((X.compSecond x y z).app (op (zeroIndex 0)) ≫ ℓ y z).naturality (SimplexCategory.δ (0 : Fin 2)).op) e.edge).symm
      exact (Category.id_comp _).trans ((congrArg ρ h).symm.trans (Category.comp_id _).symm)

variable {ρ ℓ}

/-- A multiplicative labelling and an action give a local system: the first summand is moved by
the label of the second arrow. -/
noncomputable def twistedSystem (h : IsMultiplicative ℓ) : LocalSystem X :=
  ({ hom := fun x y => constZero A (X.homSpace x y)
     mulFirst := actSecond ρ ℓ
     mulSecond := fun x y z => eqToHom (constZero_pullObj A _) ≫ 𝟙 (constZero A (X.compSpace x y z)) ≫
       eqToHom (constZero_pullObj A _).symm
     assoc_first := fun x y z w => by
       refine NatTrans.ext (funext fun v => ?_)
       obtain ⟨t, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective v
       change (𝟙 A ≫ ρ (show G from (ℓ y z).app (op ⦋0⦌) (objMap (X.compSecond x y z)
             (objMap (X.tripleFace₃ x y z w) t))) ≫ 𝟙 A) ≫
           𝟙 A ≫ ρ (show G from (ℓ z w).app (op ⦋0⦌) (objMap (X.compSecond x z w)
             (objMap (X.tripleFace₁ x y z w) t))) ≫ 𝟙 A =
         𝟙 A ≫ ρ (show G from (ℓ y w).app (op ⦋0⦌) (objMap (X.compSecond x y w)
             (objMap (X.tripleFace₂ x y z w) t))) ≫ 𝟙 A
       have e₁ := congrArg (fun f => objMap f t) (X.tripleFace_second x y z w)
       have e₂ := congrArg (fun f => objMap f t) (X.tripleFace_third x y z w)
       have e₃ := congrArg (fun f => objMap f t) (X.tripleFace_right x y z w)
       have key : ∀ a b c : End A, b * a = c →
           (𝟙 A ≫ a ≫ 𝟙 A) ≫ 𝟙 A ≫ b ≫ 𝟙 A = 𝟙 A ≫ c ≫ 𝟙 A :=
         fun a b c h => by simpa [End.mul_def] using h
       exact key _ _ _ ((map_mul ρ _ _).symm.trans (congrArg ρ
         (((congrArg₂ (fun a b : G => a * b) (congrArg ((ℓ z w).app (op ⦋0⦌)) e₂)
           (congrArg ((ℓ y z).app (op ⦋0⦌)) e₁)).trans (h y z w _).symm).trans
             (congrArg ((ℓ y w).app (op ⦋0⦌)) e₃))))
     assoc_middle := fun x y z w => by
       refine NatTrans.ext (funext fun v => ?_)
       obtain ⟨t, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective v
       change (𝟙 A ≫ 𝟙 A ≫ 𝟙 A) ≫ 𝟙 A ≫ ρ (show G from (ℓ z w).app (op ⦋0⦌)
             (objMap (X.compSecond x z w) (objMap (X.tripleFace₁ x y z w) t))) ≫ 𝟙 A =
         (𝟙 A ≫ ρ (show G from (ℓ z w).app (op ⦋0⦌) (objMap (X.compSecond y z w)
             (objMap (X.tripleFace₀ x y z w) t))) ≫ 𝟙 A) ≫ 𝟙 A ≫ 𝟙 A ≫ 𝟙 A
       have e : objMap (X.compSecond x z w) (objMap (X.tripleFace₁ x y z w) t) =
           objMap (X.compSecond y z w) (objMap (X.tripleFace₀ x y z w) t) :=
         congrArg (fun f => objMap f t) (X.tripleFace_third x y z w)
       rw [e]
       have key : ∀ a : End A, (𝟙 A ≫ 𝟙 A ≫ 𝟙 A) ≫ 𝟙 A ≫ a ≫ 𝟙 A =
           (𝟙 A ≫ a ≫ 𝟙 A) ≫ 𝟙 A ≫ 𝟙 A ≫ 𝟙 A := fun a => by simp
       exact key _
     assoc_last := fun x y z w => by
       repeat rw [pullHom_of_isNaturalEnd (hc := fun f => constZero_pullObj A f)
         (isNaturalEnd_id (constZero A) fun f => constZero_pullObj A f)]
       simp } :
    LocalSystemStep (localSystemFunctor 0) X)

/-- The first component of a twisted system acts by the label of the second arrow. -/
theorem twistedSystem_mulFirst (h : IsMultiplicative ℓ) (x y z : X.Obj) :
    HEq ((twistedSystem (ρ := ρ) h).mulFirst x y z) (actSecond ρ ℓ x y z) := by
  delta twistedSystem
  exact HEq.rfl

/-- The labels pulled back along a map: an arrow gets the label of its image. -/
noncomputable def comapLabel {W : NUpleSimplicialSpace.{u} 1} (f : W ⟶ X)
    (ℓ : ∀ x y : X.Obj,
      (X.homSpace x y).obj (op (zeroIndex 0)) ⟶ (SimplicialObject.const (Type u)).obj G)
    (x y : W.Obj) :
    (W.homSpace x y).obj (op (zeroIndex 0)) ⟶ (SimplicialObject.const (Type u)).obj G :=
  (homSpaceMap f x y).app (op (zeroIndex 0)) ≫ ℓ _ _

theorem isMultiplicative_comapLabel {W : NUpleSimplicialSpace.{u} 1} (f : W ⟶ X)
    (h : IsMultiplicative ℓ) : IsMultiplicative (comapLabel f ℓ) := by
  intro x y z t
  have e₁ := congrArg (fun g => objMap g t) (compSpaceMap_comp_compFirst f x y z)
  have e₂ := congrArg (fun g => objMap g t) (compSpaceMap_comp_compSecond f x y z)
  have e₃ := congrArg (fun g => objMap g t) (compSpaceMap_comp_compComposite f x y z)
  exact ((congrArg ((ℓ _ _).app (op ⦋0⦌)) e₃).symm.trans
    (h _ _ _ (objMap (compSpaceMap f x y z) t))).trans
      (congrArg₂ (fun a b : G => a * b) (congrArg ((ℓ _ _).app (op ⦋0⦌)) e₂)
        (congrArg ((ℓ _ _).app (op ⦋0⦌)) e₁))

/-- The pullback of a twisted system is twisted by the labels of the images: a witness moves the
first summand by the action of the label of the image of its second arrow. -/
theorem pullback_twistedSystem {W : NUpleSimplicialSpace.{u} 1} (f : W ⟶ X)
    (h : IsMultiplicative ℓ) :
    (LocalSystem.pullback f).obj (twistedSystem (ρ := ρ) h) =
      twistedSystem (ρ := ρ) (isMultiplicative_comapLabel f h) := by
  refine LocalSystemStep.ext' (fun x y => rfl) (fun x y z => ?_) fun x y z => ?_
  · refine NatTrans.ext (funext fun v => ?_)
    obtain ⟨t, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective v
    have e := congrArg (fun g => objMap g t) (compSpaceMap_comp_compSecond f x y z)
    change 𝟙 A ≫ ρ (show G from (ℓ _ _).app (op ⦋0⦌)
        (objMap (X.compSecond _ _ _) (objMap (compSpaceMap f x y z) t))) ≫ 𝟙 A =
      𝟙 A ≫ ρ (show G from (ℓ _ _).app (op ⦋0⦌)
        (objMap (homSpaceMap f y z) (objMap (W.compSecond x y z) t))) ≫ 𝟙 A
    exact congrArg (fun a => 𝟙 A ≫ ρ (show G from (ℓ _ _).app (op ⦋0⦌) a) ≫ 𝟙 A) e
  · refine NatTrans.ext (funext fun v => ?_)
    obtain ⟨t, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective v
    rfl

/-- The element of a monoid labelling an arrow of the nerve of that monoid. -/
noncomputable def nerveLabel (G : Type u) [Monoid G]
    (x y : (discreteSpace.obj (nerve (SingleObj G))).Obj) :
    ((discreteSpace.obj (nerve (SingleObj G))).homSpace x y).obj (op (zeroIndex 0)) ⟶
      (SimplicialObject.const (Type u)).obj G :=
  hoPullback.fst _ _ ≫ discrete.map (↾ fun e => (e.map' 0 1 : G))

/-- The label of an arrow is the morphism that it stands for. -/
theorem nerveLabel_eq (G : Type u) [Monoid G] (a b : SingleObj G)
    (f : ((discreteSpace.obj (nerve (SingleObj G))).homSpace (CategoryTheory.nerveEquiv.symm a)
      (CategoryTheory.nerveEquiv.symm b)).Obj) :
    (nerveLabel G _ _).app (op ⦋0⦌) f = discreteSpace.nerveHomEquiv a b f := by
  change (((hoPullback.fst _ _).app (op ⦋0⦌) f).map' 0 1 : G) = nerve.homEquiv _
  rw [nerve.homEquiv_apply]
  simp
  rfl

/-- The labels of the nerve of a monoid multiply along composition witnesses. -/
theorem isMultiplicative_nerveLabel (G : Type u) [Monoid G] :
    IsMultiplicative (nerveLabel G) := by
  intro x y z t
  obtain ⟨a, rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective y
  obtain ⟨c, rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective z
  rw [nerveLabel_eq, nerveLabel_eq, nerveLabel_eq]
  exact ((discreteSpace.nerve_exists_comp_iff _ _ _).1 ⟨t, rfl, rfl, rfl⟩).symm

/-- On the nerve of a monoid acting on a group there is a local system in which a witness moves
the first summand by the action of its second arrow, and every pair of elements has a witness
whose composite is their product. -/
theorem exists_twistedSystem_nerve (G : Type u) [Monoid G] {A : AddCommGrpCat.{u}}
    (ρ : G →* End A) :
    (∃ S : LocalSystem (discreteSpace.obj (nerve (SingleObj G))),
      (∀ x y, S.hom x y = constZero A _) ∧
        ∀ x y z, HEq (S.mulFirst x y z) (actSecond ρ (nerveLabel G) x y z)) ∧
    ∀ g k : G, ∃ (x y z : _) (t : ((discreteSpace.obj (nerve (SingleObj G))).compSpace x y z).Obj),
      (nerveLabel G x y).app (op ⦋0⦌) (objMap (compFirst _ x y z) t) = g ∧
        (nerveLabel G y z).app (op ⦋0⦌) (objMap (compSecond _ x y z) t) = k ∧
          (nerveLabel G x z).app (op ⦋0⦌) (objMap (compComposite _ x y z) t) = k * g := by
  refine ⟨⟨twistedSystem (ρ := ρ) (isMultiplicative_nerveLabel G), fun _ _ => rfl,
    fun x y z => twistedSystem_mulFirst _ x y z⟩, fun g k => ?_⟩
  · let v := CategoryTheory.nerveEquiv.symm (SingleObj.star G)
    obtain ⟨t, h₁, h₂, h₃⟩ := (discreteSpace.nerve_exists_comp_iff
      ((discreteSpace.nerveHomEquiv (SingleObj.star G) (SingleObj.star G)).symm g)
      ((discreteSpace.nerveHomEquiv (SingleObj.star G) (SingleObj.star G)).symm k)
      ((discreteSpace.nerveHomEquiv (SingleObj.star G) (SingleObj.star G)).symm (k * g))).2
      (by simp [SingleObj.comp_as_mul])
    have key : ∀ {f f' : ((discreteSpace.obj (nerve (SingleObj G))).homSpace v v).Obj},
        SSet.π₀.mk f = SSet.π₀.mk f' →
          discreteSpace.nerveHomEquiv (SingleObj.star G) (SingleObj.star G) f =
            discreteSpace.nerveHomEquiv (SingleObj.star G) (SingleObj.star G) f' :=
      fun h => congrArg nerve.homEquiv ((discreteSpace.π₀_mk_eq_iff _ _ _ _ _).1 h)
    exact ⟨v, v, v, t, (nerveLabel_eq G _ _ _).trans ((key h₁).trans (Equiv.apply_symm_apply _ _)),
      (nerveLabel_eq G _ _ _).trans ((key h₂).trans (Equiv.apply_symm_apply _ _)),
      (nerveLabel_eq G _ _ _).trans ((key h₃).trans (Equiv.apply_symm_apply _ _))⟩

end Twisted

/-- On a complete (n+1)-fold Segal space the two short edges identify composition witnesses with
pairs of composable arrows, so that multiplication lives over their product. -/
theorem compEdges_isWeakEquivalence {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) (x y z : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((lift (X.compFirst x y z) (X.compSecond x y z)).app k) :=
  CompositionFunctorSanity.levelwiseWeakEquivalences_compEdges h x y z k

end LocalSystemSanity

end HigherCat
