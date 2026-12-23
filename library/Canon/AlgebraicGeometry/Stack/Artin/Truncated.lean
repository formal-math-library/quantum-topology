import Canon.AlgebraicGeometry.Stack.Artin
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# The quotient stack of an action of a smooth group scheme

A group scheme `G` over `S` acting on `X` gives a groupoid with objects `X` and arrows `G × X`: the
arrow `(g, x)` goes from `x` to `g x`.  When `G` is smooth it presents an Artin stack `[X / G]`.

## Main definitions

* `AlgebraicGeometry.ArtinStack.quotient`: this presentation.

Artin stacks without a chosen presentation, of all levels and over derived affines, are the
`DerivedGeometry.Prestack.IsHigherArtinStack` of `Canon.DerivedGeometry.ArtinStack.Levels`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.ArtinStack

section Quotient

open MonObj

variable {S : Scheme.{u}} (G X : Over S) [GrpObj G] [ModObj G X]

/-- The composite `(g h, x)` of the arrows `a = (g, h x)` and `b = (h, x)`. -/
noncomputable def quotientComp {T : Over S} (a b : T ⟶ G ⊗ X) : T ⟶ G ⊗ X :=
  lift ((a ≫ fst G X) * (b ≫ fst G X)) (b ≫ snd G X)

/-- The inverse of the arrow `(g, x)` of the action groupoid: `(g⁻¹, g x)`. -/
noncomputable def quotientInv : G ⊗ X ⟶ G ⊗ X :=
  lift (fst G X)⁻¹ (ModObj.smul (M := G) (X := X))

/-- The pairs of arrows `(a, b)` of the action groupoid with `a` starting where `b` ends. -/
noncomputable abbrev quotientPairs : Over S :=
  Over.mk (pullback.fst (snd G X).left (ModObj.smul (M := G) (X := X)).left ≫ (G ⊗ X).hom)

/-- The first arrow of a composable pair. -/
noncomputable def quotientPairFst : quotientPairs G X ⟶ G ⊗ X := Over.homMk (pullback.fst _ _)

/-- The second arrow of a composable pair. -/
noncomputable def quotientPairSnd : quotientPairs G X ⟶ G ⊗ X :=
  Over.homMk (pullback.snd _ _) ((congrArg (pullback.snd _ _ ≫ ·)
    (Over.w (ModObj.smul (M := G) (X := X)) : _ = (G ⊗ X).hom).symm).trans
      ((pullback.condition_assoc _).symm.trans
        (congrArg (pullback.fst _ _ ≫ ·) (Over.w (snd G X)))))

lemma quotientInv_snd : quotientInv G X ≫ snd G X = ModObj.smul (M := G) (X := X) :=
  lift_snd _ _

omit [ModObj G X] in
lemma quotientComp_fst {T : Over S} (a b : T ⟶ G ⊗ X) :
    quotientComp G X a b ≫ fst G X = (a ≫ fst G X) * (b ≫ fst G X) := lift_fst _ _

omit [ModObj G X] in
lemma quotientComp_snd {T : Over S} (a b : T ⟶ G ⊗ X) :
    quotientComp G X a b ≫ snd G X = b ≫ snd G X := lift_snd _ _

private lemma smul_eq_fst_smul_snd : ModObj.smul (M := G) (X := X) = fst G X • snd G X := by
  rw [Hom.smul_def, lift_fst_snd, Category.id_comp]

private lemma quotientInv_smul : quotientInv G X ≫ ModObj.smul (M := G) (X := X) = snd G X := by
  rw [smul_eq_fst_smul_snd G X, ModObj.comp_smul, quotientInv, lift_fst, lift_snd,
    smul_eq_fst_smul_snd G X, smul_smul, inv_mul_cancel, one_smul]

private lemma quotientInv_quotientInv : quotientInv G X ≫ quotientInv G X = 𝟙 _ := by
  ext1
  · rw [Category.assoc, quotientInv, lift_fst, GrpObj.comp_inv, ← quotientInv, quotientInv,
      lift_fst, inv_inv, Category.id_comp]
  · rw [Category.assoc, quotientInv_snd, quotientInv_smul, Category.id_comp]

private lemma comp_quotientComp {T : Over S} (a b : T ⟶ G ⊗ X)
    (φ : T.left ⟶ pullback (snd G X).left (ModObj.smul (M := G) (X := X)).left)
    (ha : φ ≫ pullback.fst _ _ = a.left) (hb : φ ≫ pullback.snd _ _ = b.left) :
    φ ≫ (quotientComp G X (quotientPairFst G X) (quotientPairSnd G X)).left =
      (quotientComp G X a b).left := by
  let ψ : T ⟶ quotientPairs G X :=
    Over.homMk φ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ha).trans (Over.w a)))
  have h₁ : ψ ≫ quotientPairFst G X = a := Over.OverMorphism.ext ha
  have h₂ : ψ ≫ quotientPairSnd G X = b := Over.OverMorphism.ext hb
  have : ψ ≫ quotientComp G X (quotientPairFst G X) (quotientPairSnd G X) =
      quotientComp G X a b := by
    rw [quotientComp, comp_lift, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, h₁, h₂, quotientComp]
  exact congrArg Over.Hom.left this

/-- The action groupoid `G × X ⇉ X` of a smooth group scheme `G` over `S` acting on `X`, which
presents the quotient stack `[X / G]`. -/
noncomputable def quotient (hG : Smooth G.hom) : ArtinStack S where
  obj := X.left
  arr := (G ⊗ X).left
  toBase := X.hom
  src := (snd G X).left
  tgt := (ModObj.smul (M := G) (X := X)).left
  unit := (lift 1 (𝟙 X)).left
  inv := (quotientInv G X).left
  comp := (quotientComp G X (quotientPairFst G X) (quotientPairSnd G X)).left
  src_toBase := (Over.w _).trans (Over.w _).symm
  unit_src := congrArg Over.Hom.left (lift_snd _ _)
  unit_tgt := congrArg Over.Hom.left (((Hom.smul_def _ _ _).symm.trans (one_smul _ _) :
    lift 1 (𝟙 X) ≫ ModObj.smul (M := G) (X := X) = 𝟙 X))
  inv_src := congrArg Over.Hom.left (quotientInv_snd G X)
  inv_tgt := congrArg Over.Hom.left (quotientInv_smul G X)
  comp_src := congrArg Over.Hom.left (quotientComp_snd G X _ _)
  comp_tgt := by
    have h : quotientPairFst G X ≫ snd G X =
        quotientPairSnd G X ≫ ModObj.smul (M := G) (X := X) := by
      exact Over.OverMorphism.ext pullback.condition
    refine congrArg Over.Hom.left (?_ : quotientComp G X (quotientPairFst G X)
      (quotientPairSnd G X) ≫ ModObj.smul (M := G) (X := X) =
        quotientPairFst G X ≫ ModObj.smul (M := G) (X := X))
    rw [smul_eq_fst_smul_snd G X, ModObj.comp_smul, ModObj.comp_smul, quotientComp_fst,
      quotientComp_snd,
      mul_smul, ← ModObj.comp_smul, ← smul_eq_fst_smul_snd G X, ← h]
  unit_comp := by
    refine (comp_quotientComp G X (ModObj.smul (M := G) (X := X) ≫ lift 1 (𝟙 X)) (𝟙 (G ⊗ X)) _
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).trans
        (congrArg Over.Hom.left (?_ : _ = 𝟙 (G ⊗ X)))
    ext1
    · rw [quotientComp_fst, Category.assoc, lift_fst, MonObj.comp_one, _root_.one_mul]
    · rw [quotientComp_snd]
  comp_unit := by
    refine (comp_quotientComp G X (𝟙 (G ⊗ X)) (snd G X ≫ lift 1 (𝟙 X)) _
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).trans
        (congrArg Over.Hom.left (?_ : _ = 𝟙 (G ⊗ X)))
    ext1
    · rw [quotientComp_fst, Category.assoc, lift_fst, MonObj.comp_one, _root_.mul_one]
    · rw [quotientComp_snd, Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  inv_comp := by
    refine (comp_quotientComp G X (quotientInv G X) (𝟙 (G ⊗ X)) _
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).trans
        (congrArg Over.Hom.left (?_ : _ = snd G X ≫ lift 1 (𝟙 X)))
    ext1
    · rw [quotientComp_fst, Category.assoc, lift_fst, MonObj.comp_one, quotientInv, lift_fst,
        Category.id_comp, inv_mul_cancel]
    · rw [quotientComp_snd, Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  comp_inv := by
    refine (comp_quotientComp G X (𝟙 (G ⊗ X)) (quotientInv G X) _
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).trans
        (congrArg Over.Hom.left (?_ : _ = ModObj.smul (M := G) (X := X) ≫ lift 1 (𝟙 X)))
    ext1
    · rw [quotientComp_fst, Category.assoc, lift_fst, MonObj.comp_one, quotientInv, lift_fst,
        Category.id_comp, mul_inv_cancel]
    · rw [quotientComp_snd, Category.assoc, lift_snd, Category.comp_id, quotientInv_snd]
  assoc := by
    have hs : (snd G X).left ≫ X.hom = (G ⊗ X).hom := Over.w _
    have ht : (ModObj.smul (M := G) (X := X)).left ≫ X.hom = (G ⊗ X).hom := Over.w _
    let src := (snd G X).left
    let tgt := (ModObj.smul (M := G) (X := X)).left
    let D := pullback (pullback.snd src tgt ≫ src) tgt
    let T : Over S := Over.mk (pullback.snd (pullback.snd src tgt ≫ src) tgt ≫ (G ⊗ X).hom)
    have wM : (pullback.fst (pullback.snd src tgt ≫ src) tgt ≫ pullback.snd src tgt) ≫
        (G ⊗ X).hom = T.hom := by
      change _ = pullback.snd (pullback.snd src tgt ≫ src) tgt ≫ (G ⊗ X).hom
      conv_lhs => rw [← hs]
      conv_rhs => rw [← ht]
      simp only [Category.assoc]
      rw [← Category.assoc (pullback.snd src tgt) src, ← Category.assoc (pullback.fst _ _),
        pullback.condition, Category.assoc]
    have wF : (pullback.fst (pullback.snd src tgt ≫ src) tgt ≫ pullback.fst src tgt) ≫
        (G ⊗ X).hom = T.hom := by
      have e : pullback.snd src tgt ≫ (G ⊗ X).hom = pullback.fst src tgt ≫ (G ⊗ X).hom :=
        Over.w (quotientPairSnd G X)
      rw [← wM, Category.assoc, Category.assoc, e]
    let F : T ⟶ G ⊗ X := Over.homMk _ wF
    let M : T ⟶ G ⊗ X := Over.homMk _ wM
    let H : T ⟶ G ⊗ X := Over.homMk (pullback.snd (pullback.snd src tgt ≫ src) tgt) rfl
    have e₁ := comp_quotientComp G X F M (pullback.fst _ _) rfl rfl
    refine (comp_quotientComp G X (quotientComp G X F M) H _ ((pullback.lift_fst _ _ _).trans e₁)
      (pullback.lift_snd _ _ _)).trans (Eq.trans (congrArg Over.Hom.left ?_)
        (comp_quotientComp G X F (quotientComp G X M H) _ (pullback.lift_fst _ _ _)
          ((pullback.lift_snd _ _ _).trans (comp_quotientComp G X M H _ (pullback.lift_fst _ _ _)
            (pullback.lift_snd _ _ _)))).symm)
    ext1
    · rw [quotientComp_fst, quotientComp_fst, quotientComp_fst, quotientComp_fst, _root_.mul_assoc]
    · rw [quotientComp_snd, quotientComp_snd, quotientComp_snd]
  smooth_src := by
    have : Smooth G.hom := hG
    exact inferInstanceAs (Smooth (pullback.snd G.hom X.hom))
  smooth_tgt := by
    have : Smooth G.hom := hG
    have : Smooth (pullback.snd G.hom X.hom) := inferInstance
    have : IsIso (quotientInv G X).left :=
      ⟨(quotientInv G X).left, congrArg Over.Hom.left (quotientInv_quotientInv G X),
        congrArg Over.Hom.left (quotientInv_quotientInv G X)⟩
    rw [← congrArg Over.Hom.left (quotientInv_snd G X), Over.comp_left]
    exact inferInstanceAs (Smooth ((quotientInv G X).left ≫ pullback.snd G.hom X.hom))

end Quotient

end AlgebraicGeometry.ArtinStack
