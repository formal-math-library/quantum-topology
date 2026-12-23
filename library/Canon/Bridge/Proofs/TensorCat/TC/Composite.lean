import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Other.Proofs.HigherCategory.TensorMorita.BundledComposite
import Canon.Other.Proofs.HigherCategory.TensorMorita.Horizontal
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeProduct.Composite
import Canon.TensorCat.TC.Subcategory

/-!
# Composition along objects in the two parts of the library

A presentation `TensorCat.FinBimodCat.Composite` of a composite of bimodule categories is the
same thing as a `Canon.BimoduleBalancedFunctor` that is a relative tensor product. Comparison
isomorphisms that exhibit a bimodule functor or transformation as induced on composites give
horizontal composites in the sense of the other part of the library.

## Main definitions

* `TensorCat.BalancedFunctor.otherEquivalence`: balanced functors of the two parts of the library.
* `TensorCat.FinBimodCat.Composite.toOther`: the balanced functor of a composite.
* `TensorCat.FinBimodCat.Composite.toHorizontalComposite`: an induced functor.

## Main results

* `TensorCat.FinBimodCat.nonempty_composite_iff`: composites agree.
* `TensorCat.FinBimodCat.exists_composite`: composites exist.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace BalancedFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- A balanced functor of ours as one of the other part of the library. -/
@[simps]
def toOther (F : BalancedFunctor k C M N L) : Canon.BalancedFunctor k C M N L where
  toFunctor := F.functor
  rightExactLinear_left m := isRightExactLinear_iff_other.1 (F.isRightExactBilinear.1 m)
  rightExactLinear_right n := isRightExactLinear_iff_other.1 (F.isRightExactBilinear.2 n)
  balance := F.balancing
  balance_naturality_left f c n := by
    simpa using F.balancing_naturality f (𝟙 c) (𝟙 n)
  balance_naturality_middle m _ _ g n := by
    simpa using F.balancing_naturality (𝟙 m) g (𝟙 n)
  balance_naturality_right m c _ _ h := by
    simpa using F.balancing_naturality (𝟙 m) (𝟙 c) h
  pentagon m c c' n := (F.pentagon m c c' n).symm
  triangle m n := F.triangle m n

/-- A balanced functor of the other part of the library as one of ours. -/
@[simps]
def ofOther (F : Canon.BalancedFunctor k C M N L) : BalancedFunctor k C M N L where
  functor := F.toFunctor
  isRightExactBilinear :=
    ⟨fun m => isRightExactLinear_iff_other.2 (F.rightExactLinear_left m),
      fun n => isRightExactLinear_iff_other.2 (F.rightExactLinear_right n)⟩
  balancing := F.balance
  balancing_naturality {m m' c c' n n'} f g h := by
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      Functor.map_comp, NatTrans.comp_app, Functor.map_comp]
    simp only [Category.assoc]
    rw [F.balance_naturality_right, reassoc_of% (F.balance_naturality_middle m' g n),
      reassoc_of% (F.balance_naturality_left f c n)]
  pentagon m c c' n := (F.pentagon m c c' n).symm
  triangle m n := F.triangle m n

variable (k C M N L) in
/-- The categories of balanced functors of the two parts of the library are equivalent, by the translation
that keeps functors and balancings. -/
def otherEquivalence : BalancedFunctor k C M N L ≌ Canon.BalancedFunctor k C M N L where
  functor :=
    { obj := toOther
      map := fun η => { toNatTrans := η.natTrans, comm := η.comm }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  inverse :=
    { obj := ofOther
      map := fun η => { natTrans := η.toNatTrans, comm := η.comm }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.comp_id _

variable (k) in
/-- The categories of right exact linear functors of the two parts of the library are equivalent. -/
def rightExactLinearEquivalence (P : Type u) [Category.{v} P] [Preadditive P] [Linear k P]
    (Q : Type u) [Category.{v} Q] [Preadditive Q] [Linear k Q] :
    (rightExactLinear k P Q).FullSubcategory ≌ Canon.RightExactLinearFunctor k P Q where
  functor := (Canon.rightExactLinearFunctors k).lift (rightExactLinear k P Q).ι fun G =>
    isRightExactLinear_iff_other.1 G.property
  inverse := (rightExactLinear k P Q).lift (Canon.rightExactLinearFunctors k).ι fun G =>
    isRightExactLinear_iff_other.2 G.property
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end BalancedFunctor

/-- A balanced functor is a relative tensor product of the other part of the library exactly when it is a
relative Deligne tensor product of ours. -/
theorem isRelativeTensor_toOther_iff {k : Type w} [Field k] {C : Type (w + 1)}
    [Category.{w} C] [MonoidalCategory C] {M : Type (w + 1)} [Category.{w} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction C M] {N : Type (w + 1)} [Category.{w} N] [Preadditive N]
    [Linear k N] [MonoidalLeftAction C N] {P : Type (w + 1)} [Category.{w} P] [Abelian P]
    [Linear k P] (B : BalancedFunctor k C M N P) :
    B.toOther.IsRelativeTensor ↔ IsRelativeDeligneProduct k B := by
  have key : ∀ (L : Type (w + 1)) [Category.{w} L] [Abelian L] [Linear k L],
      (BalancedFunctor.rightExactLinearEquivalence k P L).functor ⋙ B.toOther.postcomp L =
        B.postcompFunctor L ⋙ (BalancedFunctor.otherEquivalence k C M N L).functor :=
    fun L _ _ _ => rfl
  constructor
  · intro h
    refine ⟨⟨inferInstance, rfl⟩, fun L _ _ _ => ?_⟩
    have := h L
    have : (B.postcompFunctor L ⋙
        (BalancedFunctor.otherEquivalence k C M N L).functor).IsEquivalence :=
      key L ▸ inferInstance
    exact Functor.isEquivalence_of_comp_right _
      (BalancedFunctor.otherEquivalence k C M N L).functor
  · intro h L _ _ _
    have := h.isEquivalence L
    have : ((BalancedFunctor.rightExactLinearEquivalence k P L).functor ⋙
        B.toOther.postcomp L).IsEquivalence :=
      (key L).symm ▸ inferInstance
    exact Functor.isEquivalence_of_comp_left
      (BalancedFunctor.rightExactLinearEquivalence k P L).functor _


namespace FinBimodCat

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k}
  {M M' : FinBimodCat k A B} {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- The balanced functor of a composite, with the lineators of the outer actions, as a bimodule
balanced functor of the other part of the library. -/
noncomputable def Composite.toOther (c : Composite M N P) :
    Canon.BimoduleBalancedFunctor k A.toOther.carrier B.toOther.carrier C.toOther.carrier
      M.toOther.carrier N.toOther.carrier P.toOther.carrier where
  toBalancedFunctor := c.functor.toOther
  leftIso (a : A.carrier) (m : M.carrier) (n : N.carrier) :=
    { hom := μₗ (c.functor.functor.flip.obj n) a m
      inv := δₗ (c.functor.functor.flip.obj n) a m
      hom_inv_id := Functor.LeftLinear.μₗ_comp_δₗ _ _ _
      inv_hom_id := Functor.LeftLinear.δₗ_comp_μₗ _ _ _ }
  rightIso (m : M.carrier) (n : N.carrier) (e : C.carrier) :=
    { hom := μᵣ (c.functor.functor.obj m) n e
      inv := δᵣ (c.functor.functor.obj m) n e
      hom_inv_id := Functor.RightLinear.μᵣ_comp_δᵣ _ _ _
      inv_hom_id := Functor.RightLinear.δᵣ_comp_μᵣ _ _ _ }
  leftIso_naturality_left f m n := μₗ_naturality_left (c.functor.functor.flip.obj n) f m
  leftIso_naturality_middle a _ _ g n := μₗ_naturality_right (c.functor.functor.flip.obj n) a g
  leftIso_naturality_right (a : A.carrier) (m : M.carrier) {n n' : N.carrier} (h : n ⟶ n') := by
    change a ⊴ₗ (c.functor.functor.obj m).map h ≫ μₗ (c.functor.functor.flip.obj n') a m =
      μₗ (c.functor.functor.flip.obj n) a m ≫ (c.functor.functor.obj (a ⊙ₗ m)).map h
    have hn := c.isBimoduleBalanced.1 a m h
    calc _ = μₗ (c.functor.functor.flip.obj n) a m ≫
          (δₗ (c.functor.functor.flip.obj n) a m ≫ a ⊴ₗ (c.functor.functor.obj m).map h) ≫
          μₗ (c.functor.functor.flip.obj n') a m := by
          simp
      _ = _ := by rw [← hn]; simp
  rightIso_naturality_left {m m' : M.carrier} (g : m ⟶ m') (n : N.carrier) (e : C.carrier) := by
    change (c.functor.functor.map g).app n ⊵ᵣ e ≫ μᵣ (c.functor.functor.obj m') n e =
      μᵣ (c.functor.functor.obj m) n e ≫ (c.functor.functor.map g).app (n ⊙ᵣ e)
    have hn := c.isBimoduleBalanced.2.1 g n e
    calc _ = μᵣ (c.functor.functor.obj m) n e ≫
          (δᵣ (c.functor.functor.obj m) n e ≫ (c.functor.functor.map g).app n ⊵ᵣ e) ≫
          μᵣ (c.functor.functor.obj m') n e := by
          simp
      _ = _ := by rw [← hn]; simp
  rightIso_naturality_middle m _ _ h e := μᵣ_naturality_left (c.functor.functor.obj m) h e
  rightIso_naturality_right m n _ _ f := μᵣ_naturality_right (c.functor.functor.obj m) n f
  leftIso_assoc a a' m n := μₗ_associativity (c.functor.functor.flip.obj n) a a' m
  leftIso_unit m n := (μₗ_unitality (c.functor.functor.flip.obj n) m).symm
  rightIso_assoc m n e e' := μᵣ_associativity (c.functor.functor.obj m) n e e'
  rightIso_unit m n := (μᵣ_unitality (c.functor.functor.obj m) n).symm
  leftIso_balance (a : A.carrier) (m : M.carrier) (d : B.carrier) (n : N.carrier) := by
    change a ⊴ₗ (c.functor.balancing m d n).hom ≫
        μₗ (c.functor.functor.flip.obj (d ⊙ₗ n)) a m =
      μₗ (c.functor.functor.flip.obj n) a (m ⊙ᵣ d) ≫
        (c.functor.functor.map (BimoduleCategory.middleAssocIso a m d).inv).app n ≫
          (c.functor.balancing (a ⊙ₗ m) d n).hom
    have hn := c.isBimoduleBalanced.2.2.2.1 a m d n
    calc _ = μₗ (c.functor.functor.flip.obj n) a (m ⊙ᵣ d) ≫
          (c.functor.functor.map (BimoduleCategory.middleAssocIso a m d).inv).app n ≫
          ((c.functor.functor.map (BimoduleCategory.middleAssocIso a m d).hom).app n ≫
            δₗ (c.functor.functor.flip.obj n) a (m ⊙ᵣ d) ≫
              a ⊴ₗ (c.functor.balancing m d n).hom) ≫
          μₗ (c.functor.functor.flip.obj (d ⊙ₗ n)) a m := by
          simp only [Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
            Iso.inv_hom_id]
          simp
      _ = _ := by rw [← hn]; simp
  rightIso_balance (m : M.carrier) (d : B.carrier) (n : N.carrier) (e : C.carrier) := by
    change (c.functor.balancing m d n).hom ⊵ᵣ e ≫
        μᵣ (c.functor.functor.obj m) (d ⊙ₗ n) e =
      μᵣ (c.functor.functor.obj (m ⊙ᵣ d)) n e ≫ (c.functor.balancing m d (n ⊙ᵣ e)).hom ≫
        (c.functor.functor.obj m).map (BimoduleCategory.middleAssocIso d n e).inv
    have hn := c.isBimoduleBalanced.2.2.2.2 m d n e
    calc _ = μᵣ (c.functor.functor.obj (m ⊙ᵣ d)) n e ≫
          (δᵣ (c.functor.functor.obj (m ⊙ᵣ d)) n e ≫
            (c.functor.balancing m d n).hom ⊵ᵣ e) ≫
          μᵣ (c.functor.functor.obj m) (d ⊙ₗ n) e := by
          simp
      _ = _ := by rw [← hn]; simp
  leftIso_rightIso (a : A.carrier) (m : M.carrier) (n : N.carrier) (e : C.carrier) := by
    change μₗ (c.functor.functor.flip.obj n) a m ⊵ᵣ e ≫
        μᵣ (c.functor.functor.obj (a ⊙ₗ m)) n e =
      (BimoduleCategory.middleAssocIso a ((c.functor.functor.obj m).obj n) e).hom ≫
        a ⊴ₗ μᵣ (c.functor.functor.obj m) n e ≫
          μₗ (c.functor.functor.flip.obj (n ⊙ᵣ e)) a m
    have hn := c.isBimoduleBalanced.2.2.1 a m n e
    calc _ = (μₗ (c.functor.functor.flip.obj n) a m ⊵ᵣ e ≫
            μᵣ (c.functor.functor.obj (a ⊙ₗ m)) n e) ≫
          (δₗ (c.functor.functor.flip.obj (n ⊙ᵣ e)) a m ≫
            a ⊴ₗ δᵣ (c.functor.functor.obj m) n e) ≫
          a ⊴ₗ μᵣ (c.functor.functor.obj m) n e ≫
            μₗ (c.functor.functor.flip.obj (n ⊙ᵣ e)) a m := by
          simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
            Functor.RightLinear.δᵣ_comp_μᵣ]
          simp
      _ = _ := by
          rw [hn]
          simp only [Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ_assoc,
            ← MonoidalRightAction.comp_actionHomLeft_assoc, Functor.LeftLinear.μₗ_comp_δₗ,
            MonoidalRightAction.id_actionHomLeft, Category.id_comp]

@[simp]
theorem Composite.toOther_toFunctor (c : Composite M N P) :
    c.toOther.toFunctor = c.functor.functor :=
  rfl

/-- The balanced functor of a composite is a relative tensor product. -/
theorem Composite.isRelativeTensor_toOther (c : Composite M N P) :
    c.toOther.toBalancedFunctor.IsRelativeTensor :=
  (TensorCat.isRelativeTensor_toOther_iff c.functor).2 c.isRelativeDeligneProduct

/-- A bimodule balanced functor of the other part of the library that is a relative tensor product presents a
composite. -/
noncomputable def Composite.ofOther
    (F : Canon.BimoduleBalancedFunctor k A.toOther.carrier B.toOther.carrier C.toOther.carrier
      M.toOther.carrier N.toOther.carrier P.toOther.carrier)
    (hF : F.toBalancedFunctor.IsRelativeTensor) : Composite M N P :=
  letI (n : N.carrier) : (F.toFunctor.flip.obj n).LeftLinear A.carrier :=
    { μₗ := fun a m => (F.leftIso a m n).hom
      δₗ := fun a m => (F.leftIso a m n).inv
      μₗ_naturality_left := fun f m => F.leftIso_naturality_left f m n
      μₗ_naturality_right := fun a _ _ g => F.leftIso_naturality_middle a g n
      μₗ_associativity := fun a a' m => F.leftIso_assoc a a' m n
      μₗ_unitality := fun m => (F.leftIso_unit m n).symm
      δₗ_naturality_left := fun {a a'} f m => by
        change (F.toFunctor.map (f ⊵ₗ m)).app n ≫ (F.leftIso a' m n).inv =
          (F.leftIso a m n).inv ≫ f ⊵ₗ (F.toFunctor.obj m).obj n
        rw [Iso.eq_inv_comp, ← reassoc_of% (F.leftIso_naturality_left f m n), Iso.hom_inv_id,
          Category.comp_id]
      δₗ_naturality_right := fun a {m m'} g => by
        change (F.toFunctor.map (a ⊴ₗ g)).app n ≫ (F.leftIso a m' n).inv =
          (F.leftIso a m n).inv ≫ a ⊴ₗ (F.toFunctor.map g).app n
        rw [Iso.eq_inv_comp, ← reassoc_of% (F.leftIso_naturality_middle a g n), Iso.hom_inv_id,
          Category.comp_id]
      δₗ_associativity := fun a a' m => by
        change (F.leftIso (a ⊗ a') m n).inv ≫ (αₗ a a' ((F.toFunctor.obj m).obj n)).hom =
          (F.toFunctor.map (αₗ a a' m).hom).app n ≫ (F.leftIso a (a' ⊙ₗ m) n).inv ≫
            a ⊴ₗ (F.leftIso a' m n).inv
        rw [Iso.inv_comp_eq, reassoc_of% (F.leftIso_assoc a a' m n), Iso.hom_inv_id_assoc,
          ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
          MonoidalLeftAction.actionHomRight_id, Category.comp_id]
      δₗ_unitality_inv := fun (m : M.carrier) => by
        change (λₗ ((F.toFunctor.obj m).obj n)).inv =
          (F.toFunctor.map (λₗ m).inv).app n ≫ (F.leftIso (𝟙_ A.carrier) m n).inv
        have h : (F.leftIso (𝟙_ A.carrier) m n).hom ≫ (F.toFunctor.map (λₗ m).hom).app n =
            (λₗ ((F.toFunctor.obj m).obj n)).hom := F.leftIso_unit m n
        rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← h, Category.assoc, ← NatTrans.comp_app,
          ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id]
        simp
      μₗ_comp_δₗ := fun a m => (F.leftIso a m n).hom_inv_id
      δₗ_comp_μₗ := fun a m => (F.leftIso a m n).inv_hom_id }
  letI (m : M.carrier) : (F.toFunctor.obj m).RightLinear C.carrier :=
    { μᵣ := fun n e => (F.rightIso m n e).hom
      δᵣ := fun n e => (F.rightIso m n e).inv
      μᵣ_naturality_left := fun g e => F.rightIso_naturality_middle m g e
      μᵣ_naturality_right := fun n _ _ f => F.rightIso_naturality_right m n f
      μᵣ_associativity := fun n e e' => F.rightIso_assoc m n e e'
      μᵣ_unitality := fun n => (F.rightIso_unit m n).symm
      δᵣ_naturality_left := fun {n n'} g e => by
        change (F.toFunctor.obj m).map (g ⊵ᵣ e) ≫ (F.rightIso m n' e).inv =
          (F.rightIso m n e).inv ≫ (F.toFunctor.obj m).map g ⊵ᵣ e
        rw [Iso.eq_inv_comp, ← reassoc_of% (F.rightIso_naturality_middle m g e), Iso.hom_inv_id,
          Category.comp_id]
      δᵣ_naturality_right := fun n {e e'} f => by
        change (F.toFunctor.obj m).map (n ⊴ᵣ f) ≫ (F.rightIso m n e').inv =
          (F.rightIso m n e).inv ≫ (F.toFunctor.obj m).obj n ⊴ᵣ f
        rw [Iso.eq_inv_comp, ← reassoc_of% (F.rightIso_naturality_right m n f), Iso.hom_inv_id,
          Category.comp_id]
      δᵣ_associativity := fun n e e' => by
        change (F.rightIso m n (e ⊗ e')).inv ≫ (αᵣ ((F.toFunctor.obj m).obj n) e e').hom =
          (F.toFunctor.obj m).map (αᵣ n e e').hom ≫ (F.rightIso m (n ⊙ᵣ e) e').inv ≫
            (F.rightIso m n e).inv ⊵ᵣ e'
        rw [Iso.inv_comp_eq, reassoc_of% (F.rightIso_assoc m n e e'), Iso.hom_inv_id_assoc,
          ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
          MonoidalRightAction.id_actionHomLeft, Category.comp_id]
      δᵣ_unitality_inv := fun (n : N.carrier) => by
        change (ρᵣ ((F.toFunctor.obj m).obj n)).inv =
          (F.toFunctor.obj m).map (ρᵣ n).inv ≫ (F.rightIso m n (𝟙_ C.carrier)).inv
        have h : (F.rightIso m n (𝟙_ C.carrier)).hom ≫ (F.toFunctor.obj m).map (ρᵣ n).hom =
            (ρᵣ ((F.toFunctor.obj m).obj n)).hom := F.rightIso_unit m n
        rw [Iso.eq_comp_inv, Iso.inv_comp_eq, ← h, Category.assoc,
          ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id]
        simp
      μᵣ_comp_δᵣ := fun n e => (F.rightIso m n e).hom_inv_id
      δᵣ_comp_μᵣ := fun n e => (F.rightIso m n e).inv_hom_id }
  { functor := BalancedFunctor.ofOther F.toBalancedFunctor
    isRelativeDeligneProduct := (TensorCat.isRelativeTensor_toOther_iff _).1 hF
    leftLinear := inferInstanceAs (∀ n : N.carrier, (F.toFunctor.flip.obj n).LeftLinear A.carrier)
    rightLinear := inferInstanceAs (∀ m : M.carrier, (F.toFunctor.obj m).RightLinear C.carrier)
    isBimoduleBalanced := by
      refine ⟨fun a m n n' h => ?_, fun {m m'} g n e => ?_, fun a m n e => ?_,
        fun a m d n => ?_, fun m d n e => ?_⟩
      · change (F.toFunctor.obj (a ⊙ₗ m)).map h ≫ (F.leftIso a m n').inv =
          (F.leftIso a m n).inv ≫ a ⊴ₗ (F.toFunctor.obj m).map h
        rw [Iso.eq_inv_comp, ← reassoc_of% (F.leftIso_naturality_right a m h), Iso.hom_inv_id,
          Category.comp_id]
      · change (F.toFunctor.map g).app (n ⊙ᵣ e) ≫ (F.rightIso m' n e).inv =
          (F.rightIso m n e).inv ≫ (F.toFunctor.map g).app n ⊵ᵣ e
        rw [Iso.eq_inv_comp, ← reassoc_of% (F.rightIso_naturality_left g n e), Iso.hom_inv_id,
          Category.comp_id]
      · change (F.leftIso a m (n ⊙ᵣ e)).inv ≫ a ⊴ₗ (F.rightIso m n e).inv =
          (F.rightIso (a ⊙ₗ m) n e).inv ≫ (F.leftIso a m n).inv ⊵ᵣ e ≫
            (BimoduleCategory.middleAssocIso a ((F.toFunctor.obj m).obj n) e).hom
        have hn : (F.leftIso a m n).hom ⊵ᵣ e ≫ (F.rightIso (a ⊙ₗ m) n e).hom =
            (BimoduleCategory.middleAssocIso a ((F.toFunctor.obj m).obj n) e).hom ≫
              a ⊴ₗ (F.rightIso m n e).hom ≫ (F.leftIso a m (n ⊙ᵣ e)).hom :=
          F.leftIso_rightIso a m n e
        calc _ = (F.rightIso (a ⊙ₗ m) n e).inv ≫ (F.leftIso a m n).inv ⊵ᵣ e ≫
              ((F.leftIso a m n).hom ⊵ᵣ e ≫ (F.rightIso (a ⊙ₗ m) n e).hom) ≫
              (F.leftIso a m (n ⊙ᵣ e)).inv ≫ a ⊴ₗ (F.rightIso m n e).inv := by
              simp
          _ = _ := by rw [hn]; simp
      · change (F.balance (a ⊙ₗ m) d n).hom ≫ (F.leftIso a m (d ⊙ₗ n)).inv =
          (F.toFunctor.map (BimoduleCategory.middleAssocIso a m d).hom).app n ≫
            (F.leftIso a (m ⊙ᵣ d) n).inv ≫ a ⊴ₗ (F.balance m d n).hom
        have hn : a ⊴ₗ (F.balance m d n).hom ≫ (F.leftIso a m (d ⊙ₗ n)).hom =
            (F.leftIso a (m ⊙ᵣ d) n).hom ≫
              (F.toFunctor.map (BimoduleCategory.middleAssocIso a m d).inv).app n ≫
                (F.balance (a ⊙ₗ m) d n).hom := F.leftIso_balance a m d n
        calc _ = (F.toFunctor.map (BimoduleCategory.middleAssocIso a m d).hom).app n ≫
              (F.leftIso a (m ⊙ᵣ d) n).inv ≫
              ((F.leftIso a (m ⊙ᵣ d) n).hom ≫
                (F.toFunctor.map (BimoduleCategory.middleAssocIso a m d).inv).app n ≫
                  (F.balance (a ⊙ₗ m) d n).hom) ≫
              (F.leftIso a m (d ⊙ₗ n)).inv := by
              simp only [Category.assoc, Iso.inv_hom_id_assoc, ← NatTrans.comp_app_assoc,
                ← Functor.map_comp, Iso.hom_inv_id]
              simp
          _ = _ := by rw [← hn]; simp
      · change (F.balance m d (n ⊙ᵣ e)).hom ≫
            (F.toFunctor.obj m).map (BimoduleCategory.middleAssocIso d n e).inv ≫
              (F.rightIso m (d ⊙ₗ n) e).inv =
          (F.rightIso (m ⊙ᵣ d) n e).inv ≫ (F.balance m d n).hom ⊵ᵣ e
        have hn : (F.balance m d n).hom ⊵ᵣ e ≫ (F.rightIso m (d ⊙ₗ n) e).hom =
            (F.rightIso (m ⊙ᵣ d) n e).hom ≫ (F.balance m d (n ⊙ᵣ e)).hom ≫
              (F.toFunctor.obj m).map (BimoduleCategory.middleAssocIso d n e).inv :=
          F.rightIso_balance m d n e
        rw [Iso.eq_inv_comp, ← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id] }

/-- A finite bimodule category is a composite in one library exactly when it is one in the
other. -/
theorem nonempty_composite_iff :
    M.toOther.IsComposite N.toOther P.toOther ↔ Nonempty (Composite M N P) :=
  ⟨fun ⟨F, hF⟩ => ⟨Composite.ofOther F hF⟩,
    fun ⟨c⟩ => ⟨c.toOther, c.isRelativeTensor_toOther⟩⟩

/-- Composable finite bimodule categories have a composite. -/
theorem exists_composite {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k}
    (M : FinBimodCat k A B) (N : FinBimodCat k B C) :
    ∃ P : FinBimodCat k A C, Nonempty (Composite M N P) := by
  obtain ⟨P, hP⟩ := Canon.FiniteBimoduleCat.exists_isComposite M.toOther N.toOther
  exact ⟨ofOther P, nonempty_composite_iff.1 hP⟩

variable (c : Composite M N P) (c' : Composite M' N' P')

variable {F F₁ : M ⟶ M'} {G G₁ : N ⟶ N'} {H H₁ : P ⟶ P'}

/-- Isomorphisms that exhibit a bimodule functor as induced on composites exhibit it as a
horizontal composite of the other part of the library. -/
noncomputable def Composite.toHorizontalComposite
    (e : ∀ (m : M.carrier) (n : N.carrier),
      H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))
    (h : c.IsInducedIso c' F G H e) :
    Canon.BimoduleFunctor.HorizontalComposite c.toOther c'.toOther (toOtherFunctor F)
      (toOtherFunctor G) (toOtherFunctor H) where
  source_isRelativeTensor := c.isRelativeTensor_toOther
  target_isRelativeTensor := c'.isRelativeTensor_toOther
  iso := e
  naturality_left {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) := by
    simpa using h.1 f (𝟙 n)
  naturality_right (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') := by
    simpa using h.1 (𝟙 m) g
  balance (m : M.carrier) (d : B.carrier) (n : N.carrier) := by
    change H.toFunctor.map (c.functor.balancing m d n).hom ≫ (e m (d ⊙ₗ n)).hom =
      (e (m ⊙ᵣ d) n).hom ≫
        (c'.functor.functor.map (δᵣ F.toFunctor m d)).app (G.toFunctor.obj n) ≫
          (c'.functor.balancing (F.toFunctor.obj m) d (G.toFunctor.obj n)).hom ≫
            (c'.functor.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor d n)
    calc _ = (H.toFunctor.map (c.functor.balancing m d n).hom ≫ (e m (d ⊙ₗ n)).hom ≫
          (c'.functor.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor d n)) ≫
          (c'.functor.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor d n) := by
          simp [← Functor.map_comp]
      _ = _ := by rw [h.2.1 m d n]; simp
  leftAction (a : A.carrier) (m : M.carrier) (n : N.carrier) := by
    change μₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫
        H.toFunctor.map (μₗ (c.functor.functor.flip.obj n) a m) ≫ (e (a ⊙ₗ m) n).hom =
      a ⊴ₗ (e m n).hom ≫
        μₗ (c'.functor.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m) ≫
          (c'.functor.functor.map (μₗ F.toFunctor a m)).app (G.toFunctor.obj n)
    have hn := h.2.2.1 a m n
    calc _ = (μₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫
            H.toFunctor.map (μₗ (c.functor.functor.flip.obj n) a m)) ≫
          ((e (a ⊙ₗ m) n).hom ≫
            (c'.functor.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n) ≫
              δₗ (c'.functor.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m)) ≫
          μₗ (c'.functor.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m) ≫
            (c'.functor.functor.map (μₗ F.toFunctor a m)).app (G.toFunctor.obj n) := by
          simp only [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc]
          simp [← NatTrans.comp_app, ← Functor.map_comp]
      _ = _ := by rw [← hn]; simp [← Functor.map_comp_assoc]
  rightAction (m : M.carrier) (n : N.carrier) (b : C.carrier) := by
    change μᵣ H.toFunctor ((c.functor.functor.obj m).obj n) b ≫
        H.toFunctor.map (μᵣ (c.functor.functor.obj m) n b) ≫ (e m (n ⊙ᵣ b)).hom =
      (e m n).hom ⊵ᵣ b ≫
        μᵣ (c'.functor.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) b ≫
          (c'.functor.functor.obj (F.toFunctor.obj m)).map (μᵣ G.toFunctor n b)
    have hn := h.2.2.2 m n b
    calc _ = (μᵣ H.toFunctor ((c.functor.functor.obj m).obj n) b ≫
            H.toFunctor.map (μᵣ (c.functor.functor.obj m) n b)) ≫
          ((e m (n ⊙ᵣ b)).hom ≫
            (c'.functor.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n b) ≫
              δᵣ (c'.functor.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) b) ≫
          μᵣ (c'.functor.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) b ≫
            (c'.functor.functor.obj (F.toFunctor.obj m)).map (μᵣ G.toFunctor n b) := by
          simp only [Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ_assoc]
          simp [← Functor.map_comp]
      _ = _ := by rw [← hn]; simp [← Functor.map_comp_assoc]

/-- A transformation induced on composites is a horizontal composite of transformations of the
other part of the library. -/
theorem isHorizontalTransformation_of_isInducedTransformation
    (e : ∀ (m : M.carrier) (n : N.carrier),
      H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))
    (e₁ : ∀ (m : M.carrier) (n : N.carrier),
      H₁.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F₁.toFunctor.obj m)).obj (G₁.toFunctor.obj n))
    {α : F ⟶ F₁} {β : G ⟶ G₁} {γ : H ⟶ H₁}
    (h : SubThreeCat.IsInducedTransformation c c' e e₁ α β γ) :
    (c.toHorizontalComposite c' e h.1).IsHorizontalTransformation
      (c.toHorizontalComposite c' e₁ h.2.1) (toOtherTransformation α) (toOtherTransformation β)
      (toOtherTransformation γ) :=
  h.2.2

end FinBimodCat

end TensorCat
