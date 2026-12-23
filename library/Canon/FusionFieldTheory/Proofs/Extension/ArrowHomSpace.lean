/-
Spaces of arrows of a space with its last index fixed.
-/
import Canon.FusionFieldTheory.Proofs.Extension.ArrowTarget
import Canon.HigherCat.LoopGamma

/-!
# Spaces of arrows with the last index fixed

Fixing the last index of a multiple simplicial space and forming the space of arrows between two
objects commute: the first direction, in which arrows are read, is not touched. The identification
is an isomorphism, natural in the simplex at which the index is fixed.

## Main definitions and results

* `FusionFieldTheory.appendObj`: an object read with the last index fixed.
* `FusionFieldTheory.homSpaceAppend`, `FusionFieldTheory.isIso_homSpaceAppend`: the identification.
* `FusionFieldTheory.homSpaceAppend_naturality`: it is natural in the simplex.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

/-- A pairing of maps of diagrams has the paired components. -/
theorem cartesianLift_app {J : Type*} [Category J] {F H H' : J ⥤ SSet.{u}} (p : F ⟶ H)
    (q : F ⟶ H') (j : J) : (lift p q).app j = lift (p.app j) (q.app j) :=
  CartesianMonoidalCategory.hom_ext _ _
    ((congrArg (_ ≫ ·) (Functor.Monoidal.fst_app H H' j).symm).trans
      ((congrArg (fun t => t.app j) (lift_fst p q)).trans (lift_fst _ _).symm))
    ((congrArg (_ ≫ ·) (Functor.Monoidal.snd_app H H' j).symm).trans
      ((congrArg (fun t => t.app j) (lift_snd p q)).trans (lift_snd _ _).symm))

/-- Pairings of maps of diagrams restrict to pairings. -/
theorem whiskerLeft_cartesianLift {J J' : Type*} [Category J] [Category J'] (L : J ⥤ J')
    {F H H' : J' ⥤ SSet.{u}} (p : F ⟶ H) (q : F ⟶ H') :
    Functor.whiskerLeft L (lift p q) =
      lift (Functor.whiskerLeft L p) (Functor.whiskerLeft L q) := by
  refine NatTrans.ext (funext fun k => ?_)
  rw [Functor.whiskerLeft_app, cartesianLift_app, cartesianLift_app]
  rfl

/-- A restricted pairing goes to a pairing when its two components do. -/
theorem whiskerLeft_cartesianLift_comp {J J' : Type*} [Category J] [Category J'] (L : J ⥤ J')
    {F H : J' ⥤ SSet.{u}} {F₁ H₁ : J ⥤ SSet.{u}} {p q : F ⟶ H} {i : L ⋙ F ⟶ F₁}
    {j : L ⋙ H ⟶ H₁} {p₁ q₁ : F₁ ⟶ H₁} (hp : Functor.whiskerLeft L p ≫ j = i ≫ p₁)
    (hq : Functor.whiskerLeft L q ≫ j = i ≫ q₁) :
    Functor.whiskerLeft L (lift p q) ≫ (j ⊗ₘ j) = i ≫ lift p₁ q₁ :=
  (congrArg (· ≫ (j ⊗ₘ j)) (whiskerLeft_cartesianLift L p q)).trans
    ((lift_map _ _ _ _).trans ((congrArg₂ lift hp hq).trans (comp_lift _ _ _).symm))

variable {n : ℕ}

/-- Putting an entry first commutes with putting one last. -/
theorem consFunctor_comp_appendIndex (q : SimplexCategory) :
    consFunctor n ⋙ appendIndex q =
      (𝟭 SimplexCategory).prod (appendIndex (n := n) q) ⋙ consFunctor (n + 1) := by
  refine Functor.pi_ext _ _ fun j => ?_
  induction j using Fin.lastCases with
  | last =>
    have h : Fin.last (n + 1) = (Fin.last n).succ := (Fin.succ_last n).symm
    refine (congrArg (consFunctor n ⋙ ·) (appendEntry_last q)).trans ?_
    conv_rhs => rw [h]
    exact (congrArg (fun F => CategoryTheory.Prod.snd SimplexCategory _ ⋙ F)
      (appendEntry_last q)).symm
  | cast j =>
    refine (congrArg (consFunctor n ⋙ ·) (appendEntry_castSucc q j)).trans ?_
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [← Fin.succ_castSucc]
      exact (congrArg (fun F => CategoryTheory.Prod.snd SimplexCategory _ ⋙ F)
        (appendEntry_castSucc q j)).symm

/-- An object read with the last index fixed. -/
def appendObj (q : SimplexCategory) (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj) :
    NUpleSimplicialSpace.Obj ((appendIndex q).op ⋙ X : NUpleSimplicialSpace.{u} n) :=
  (X.map (toZero ((appendIndex q).obj (zeroIndex n))).op).app (op ⦋0⦌) x

variable (q : SimplexCategory) (X : NUpleSimplicialSpace.{u} (n + 2))

/-- The comparison of the multi-indices. -/
def appendConsHom :
    consFunctor n ⋙ appendIndex q ⟶
      (𝟭 SimplexCategory).prod (appendIndex (n := n) q) ⋙ consFunctor (n + 1) :=
  eqToHom (consFunctor_comp_appendIndex q)

/-- The comparison of the indices is invertible. -/
instance : IsIso (appendConsHom (n := n) q) := by unfold appendConsHom; infer_instance

/-- The first direction and the fixed last index commute. -/
def appendCurry (a : SimplexCategoryᵒᵖ) :
    (appendIndex (n := n) q).op ⋙ X.curry.obj a ⟶
      (NUpleSimplicialSpace.curry ((appendIndex q).op ⋙ X)).obj a where
  app k := X.map ((appendConsHom q).app (a.unop, k.unop)).op
  naturality k k' f := by
    show X.map _ ≫ X.map _ = X.map _ ≫ X.map _
    rw [← X.map_comp, ← X.map_comp]
    exact congrArg X.map (congrArg Quiver.Hom.op ((appendConsHom q).naturality
      ((𝟙 _, f.unop) : ((a.unop, k'.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
        (a.unop, k.unop))).symm)

/-- The comparison of the curried spaces is invertible at each index. -/
instance (a : SimplexCategoryᵒᵖ) (k) : IsIso ((appendCurry q X a).app k) :=
  inferInstanceAs (IsIso (X.map ((appendConsHom q).app (a.unop, k.unop)).op))

/-- The identification is natural in the first direction. -/
theorem appendCurry_naturality {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') :
    Functor.whiskerLeft (appendIndex (n := n) q).op (X.curry.map θ) ≫ appendCurry q X a' =
      appendCurry q X a ≫ (NUpleSimplicialSpace.curry ((appendIndex q).op ⋙ X)).map θ := by
  refine NatTrans.ext (funext fun k => ?_)
  show X.map _ ≫ X.map _ = X.map _ ≫ X.map _
  rw [← X.map_comp, ← X.map_comp]
  refine congrArg X.map (congrArg Quiver.Hom.op ?_)
  have h := (appendConsHom q).naturality
    ((θ.unop, 𝟙 _) : ((a'.unop, k.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
      (a.unop, k.unop))
  dsimp at h ⊢
  rw [CategoryTheory.Functor.map_id] at h
  exact h.symm

/-- The identification carries degenerate images to degenerate images. -/
theorem objPoint_comp_appendCurry (x : X.Obj) :
    Functor.whiskerLeft (appendIndex (n := n) q).op (X.objPoint x) ≫ appendCurry q X (op ⦋0⦌) =
      NUpleSimplicialSpace.objPoint ((appendIndex q).op ⋙ X) (appendObj q X x) := by
  refine NatTrans.ext (funext fun k => ?_)
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  show (X.map _).app (op ⦋0⦌) ((X.map _).app (op ⦋0⦌) x) =
    (X.map _).app (op ⦋0⦌) ((X.map _).app (op ⦋0⦌) x)
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← X.map_comp, ← X.map_comp]
  exact congrArg (fun t => (X.map t).app (op ⦋0⦌) x) (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

variable (x y : X.Obj)

/-- **Arrows with the last index fixed.** -/
def homSpaceAppend :
    (appendIndex (n := n) q).op ⋙ X.homSpace x y ⟶
      NUpleSimplicialSpace.homSpace ((appendIndex q).op ⋙ X)
        (appendObj q X x) (appendObj q X y) :=
  hoPullbackFunctor.map
    (f := Functor.whiskerLeft (appendIndex (n := n) q).op
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)))
    (g := Functor.whiskerLeft (appendIndex (n := n) q).op (lift (X.objPoint x) (X.objPoint y)))
    (appendCurry q X (op ⦋1⦌)) (𝟙 _) (appendCurry q X (op ⦋0⦌) ⊗ₘ appendCurry q X (op ⦋0⦌))
    (whiskerLeft_cartesianLift_comp _ (appendCurry_naturality q X _)
      (appendCurry_naturality q X _))
    (whiskerLeft_cartesianLift_comp _
      ((objPoint_comp_appendCurry q X x).trans (Category.id_comp _).symm)
      ((objPoint_comp_appendCurry q X y).trans (Category.id_comp _).symm))

/-- Spaces of arrows commute with fixing the last index. -/
instance isIso_homSpaceAppend : IsIso (homSpaceAppend q X x y) := by
  have : IsIso (appendCurry q X (op ⦋0⦌)) := NatIso.isIso_of_isIso_app _
  have hT : IsIso (appendCurry q X (op ⦋0⦌) ⊗ₘ appendCurry q X (op ⦋0⦌)) := inferInstance
  have h : ∀ k, IsIso ((homSpaceAppend q X x y).app k) := fun k => by
    dsimp only [homSpaceAppend, hoPullbackFunctor.map]
    exact @hoPullback.isIso_map _ _ _ _ _ _ _ _ _ _ _ _ _
      (inferInstanceAs (IsIso ((appendCurry q X (op ⦋1⦌)).app k)))
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (IsIso.id _) _)
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ hT _) _ _
  exact NatIso.isIso_of_isIso_app _

/-- The change of the last simplex carries degenerate objects to degenerate objects. -/
theorem objMap_appendObj {q q' : SimplexCategory} (φ : q ⟶ q') :
    objMap (Functor.whiskerRight (NatTrans.op (appendIndexMap φ)) X) (appendObj q' X x) =
      appendObj q X x := by
  show (X.map _).app (op ⦋0⦌) ((X.map _).app (op ⦋0⦌) x) = (X.map _).app (op ⦋0⦌) x
  rw [← NatTrans.comp_app_apply, ← X.map_comp]
  exact congrArg (fun t => (X.map t).app (op ⦋0⦌) x) (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

/-- The comparison of multi-indices is natural in the last simplex. -/
theorem appendConsHom_naturality {q q' : SimplexCategory} (φ : q ⟶ q')
    (p : SimplexCategory × (Fin n → SimplexCategory)) :
    (appendIndexMap φ).app ((consFunctor n).obj p) ≫ (appendConsHom q').app p =
      (appendConsHom q).app p ≫ (consFunctor (n + 1)).map
        ((𝟙 p.1, (appendIndexMap φ).app p.2) :
          (p.1, (appendIndex q).obj p.2) ⟶ (p.1, (appendIndex q').obj p.2)) := by
  funext j
  have he : ∀ {A B : Fin (n + 2) → SimplexCategory} (e : A = B),
      eqToHom e j = eqToHom (congrFun e j) := by rintro A B rfl; rfl
  simp only [appendConsHom, eqToHom_app, Pi.comp_apply, he]
  have hc : ∀ {u v : SimplexCategory × (Fin (n + 1) → SimplexCategory)} (f : u ⟶ v)
      (i : Fin (n + 2)) (l : Fin (n + 1)) (h : i = l.succ),
      (consFunctor (n + 1)).map f i = eqToHom (by subst h; rfl) ≫ f.2 l ≫
        eqToHom (by subst h; rfl) := by
    rintro u v f i l rfl
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  induction j using Fin.lastCases with
  | last =>
    rw [hc _ _ (Fin.last n) (Fin.succ_last n).symm]
    simp only [appendIndexMap, NatTrans.pi', Fin.lastCases_last, eqToHom_app, NatTrans.comp_app,
      Functor.const_map_app]
    have key : ∀ {a a' b c c' d : SimplexCategory} (e₁ : a = q) (e₂ : q' = a') (e₃ : a' = d)
        (e₄ : a = b) (e₅ : b = c) (e₆ : c = q) (e₇ : q' = c') (e₈ : c' = d),
        (eqToHom e₁ ≫ φ ≫ eqToHom e₂) ≫ eqToHom e₃ = eqToHom e₄ ≫ eqToHom e₅ ≫
          (eqToHom e₆ ≫ φ ≫ eqToHom e₇) ≫ eqToHom e₈ := by
      intro a a' b c c' d e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
      subst e₁ e₂ e₃ e₄ e₅ e₇
      simp
    exact key _ _ _ _ _ _ _ _
  | cast j =>
    simp only [appendIndexMap, NatTrans.pi', Fin.lastCases_castSucc, eqToHom_app]
    cases j using Fin.cases with
    | zero =>
      have h₀ : ∀ (i : Fin (n + 2)) (h : i = 0) (e₁ e₂), (consFunctor (n + 1)).map
          ((𝟙 p.1, (appendIndexMap φ).app p.2) :
            (p.1, (appendIndex q).obj p.2) ⟶ (p.1, (appendIndex q').obj p.2)) i =
          eqToHom e₁ ≫ 𝟙 p.1 ≫ eqToHom e₂ := by
        rintro i rfl e₁ e₂
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      simp only [appendIndexMap, NatTrans.pi'] at h₀
      rw [h₀ _ Fin.castSucc_zero rfl rfl]
      exact (eqToHom_trans _ _).trans ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
        (Category.id_comp _)).trans (eqToHom_trans _ _))).trans (eqToHom_trans _ _)).symm
    | succ j =>
      rw [hc _ _ j.castSucc (Fin.succ_castSucc j).symm]
      simp only [Fin.lastCases_castSucc, eqToHom_app]
      exact (eqToHom_trans _ _).trans ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
        (eqToHom_trans _ _)).trans (eqToHom_trans _ _))).trans (eqToHom_trans _ _)).symm

/-- **Arrows with the last index fixed, as the index changes.** -/
theorem homSpaceAppend_naturality {q q' : SimplexCategory} (φ : q ⟶ q') :
    Functor.whiskerRight (NatTrans.op (appendIndexMap φ)) (X.homSpace x y) ≫
        homSpaceAppend q X x y =
      homSpaceAppend q' X x y ≫ homSpaceMapOfEq
        (Functor.whiskerRight (NatTrans.op (appendIndexMap φ)) X)
        (objMap_appendObj X x φ) (objMap_appendObj X y φ) := by
  have key : ∀ (a : SimplexCategoryᵒᵖ) k,
      (X.curry.obj a).map ((NatTrans.op (appendIndexMap φ)).app k) ≫ (appendCurry q X a).app k =
        (appendCurry q' X a).app k ≫
          ((curryMap (Functor.whiskerRight (NatTrans.op (appendIndexMap φ)) X)).app a).app k := by
    intro a k
    show X.map _ ≫ X.map _ = X.map _ ≫ X.map _
    rw [← X.map_comp, ← X.map_comp]
    exact congrArg X.map (Quiver.Hom.unop_inj
      (appendConsHom_naturality φ (a.unop, k.unop)).symm)
  refine NatTrans.ext (funext fun k => ?_)
  show (X.homSpace x y).map _ ≫ (homSpaceAppend q X x y).app k =
    (homSpaceAppend q' X x y).app k ≫ (homSpaceMapOfEq _ _ _).app k
  dsimp only [homSpaceAppend, homSpaceMapOfEq, homSpace, hoPullbackFunctor, hoPullbackFunctor.map]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ (key _ k) ?_ ?_
  · rfl
  · refine (MonoidalCategory.tensorHom_comp_tensorHom ..).trans
      (Eq.trans ?_ (MonoidalCategory.tensorHom_comp_tensorHom ..).symm)
    exact congrArg (fun t => t ⊗ₘ t) (key _ k)

end FusionFieldTheory
