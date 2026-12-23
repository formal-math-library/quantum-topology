import Canon.Lemmas.AlgebraicGeometry.ClosedImmersionPoints
import Canon.Lemmas.AlgebraicGeometry.SchemePointsHom
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Surjective

/-!
# Ind-projectivity from an exhaustion by projective schemes

A functor over `Y` exhausted by an increasing sequence of subfunctors, each the functor of points
of a scheme projective over `Y`, is ind-projective over `Y`: the inclusions are maps of schemes,
proper and injective on points, so closed immersions.

## Main results

* `AlgebraicGeometry.exists_isIndPresentation_of_exhaustion`
* `AlgebraicGeometry.isIndProjective_of_exhaustion`
-/

noncomputable section

universe u w

open CategoryTheory

namespace AlgebraicGeometry

variable {k : CommRingCat.{u}} {F : CommAlgCat.{u} k ⥤ Type (max u w)}

/-- A point of a scheme in an algebra, as a point of the lifted functor of points. -/
abbrev liftedPoint {W : Over (Spec k)} {R : CommAlgCat.{u} k}
    (s : (algSpec k).obj (Opposite.op R) ⟶ W) :
    ((Scheme.schemePoints k).obj W ⋙ uliftFunctor.{w}).obj R :=
  ULift.up s

/-- A map of schemes between two subfunctors of `F` of which the first is contained in the
second. -/
theorem exists_hom_of_subfunctor {A B : Over (Spec k)}
    (α : (Scheme.schemePoints k).obj A ⋙ uliftFunctor.{w} ⟶ F)
    (β : (Scheme.schemePoints k).obj B ⋙ uliftFunctor.{w} ⟶ F)
    (hβ : ∀ R, Function.Injective (β.app R))
    (h : ∀ R z, ∃ z', β.app R z' = α.app R z) :
    ∃ f : A ⟶ B, Functor.whiskerRight ((Scheme.schemePoints k).map f) uliftFunctor.{w} ≫ β = α := by
  choose v hv using fun R z => h R (ULift.up z)
  let τ : (Scheme.schemePoints k).obj A ⟶ (Scheme.schemePoints k).obj B :=
    { app := fun R => ↾fun z => (v R z).down
      naturality := fun R S φ => by
        ext z
        refine congrArg ULift.down (hβ S ?_)
        refine (hv S _).trans ?_
        refine Eq.trans ?_
          (ConcreteCategory.congr_hom (C := Type (max u w)) (β.naturality φ) (v R z)).symm
        exact (ConcreteCategory.congr_hom (C := Type (max u w)) (α.naturality φ)
          (liftedPoint.{u, w} z)).trans (congrArg (F.map φ) (hv R z)).symm }
  obtain ⟨f, hf⟩ := Scheme.exists_hom_schemePoints τ
  refine ⟨f, NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun z => ?_)⟩
  exact (congrArg (fun τ : (Scheme.schemePoints k).obj A ⟶ (Scheme.schemePoints k).obj B =>
    β.app R (ULift.up (τ.app R z.down))) hf).trans (hv R z.down)

/-- A functor exhausted by projective schemes over `Y` is presented by a sequence of schemes
projective over `Y`. -/
theorem exists_isIndPresentation_of_exhaustion {Y : Over (Spec k)}
    (p : F ⟶ (Scheme.schemePoints k).obj Y ⋙ uliftFunctor.{w}) (Z : ℕ → Over (Spec k))
    (ι : ∀ m, (Scheme.schemePoints k).obj (Z m) ⋙ uliftFunctor.{w} ⟶ F) (q : ∀ m, Z m ⟶ Y)
    (hq : ∀ m, IsProjectiveOver (q m))
    (hιp : ∀ m, Functor.whiskerRight ((Scheme.schemePoints k).map (q m)) uliftFunctor.{w} =
      ι m ≫ p)
    (hinj : ∀ m R, Function.Injective ((ι m).app R))
    (hmono : ∀ m R z, ∃ z', (ι (m + 1)).app R z' = (ι m).app R z)
    (hex : ∀ R x, ∃ m z, (ι m).app R z = x) :
    ∃ (D : ULift.{u} ℕ ⥤ Over (Spec k))
      (ι' : ∀ j, (Scheme.schemePoints k).obj (D.obj j) ⋙ uliftFunctor.{w} ⟶ F),
      IsIndPresentation D ι' ∧ ∀ j, ∃ q' : D.obj j ⟶ Y, IsProjectiveOver q' ∧
        Functor.whiskerRight ((Scheme.schemePoints k).map q') uliftFunctor.{w} = ι' j ≫ p := by
  have hle : ∀ {m n : ℕ}, m ≤ n → ∀ R z, ∃ z', (ι n).app R z' = (ι m).app R z := by
    intro m n h
    induction h with
    | refl => exact fun R z => ⟨z, rfl⟩
    | step _ ih =>
      intro R z
      obtain ⟨z', hz'⟩ := ih R z
      obtain ⟨z'', hz''⟩ := hmono _ R z'
      exact ⟨z'', hz''.trans hz'⟩
  choose f hf using fun (m n : ℕ) (h : m ≤ n) =>
    exists_hom_of_subfunctor (ι m) (ι n) (hinj n) (hle h)
  have hf' : ∀ m n h (R : CommAlgCat.{u} k) (s : (algSpec k).obj (Opposite.op R) ⟶ Z m),
      (ι n).app R (liftedPoint.{u, w} (s ≫ f m n h)) = (ι m).app R (liftedPoint.{u, w} s) :=
    fun m n h R s =>
    ConcreteCategory.congr_hom (C := Type (max u w))
      (NatTrans.congr_app (hf m n h) R) (liftedPoint.{u, w} s)
  have huniq : ∀ {m n} (g g' : Z m ⟶ Z n), (∀ (R : CommAlgCat.{u} k)
      (s : (algSpec k).obj (Opposite.op R) ⟶ Z m),
      (ι n).app R (liftedPoint.{u, w} (s ≫ g)) = (ι n).app R (liftedPoint.{u, w} (s ≫ g'))) →
      g = g' := fun g g' h =>
    Scheme.schemePoints_hom_ext fun R s => congrArg ULift.down (hinj _ R (h R s))
  have le : ∀ {m n : ULift.{u} ℕ}, (m ⟶ n) → m.down ≤ n.down := fun {m n} h => (leOfHom h : m ≤ n)
  let D : ULift.{u} ℕ ⥤ Over (Spec k) :=
    { obj := fun m => Z m.down
      map := fun {m n} h => f m.down n.down (le h)
      map_id := fun m => huniq _ _ fun R s => by rw [hf', Category.comp_id]
      map_comp := fun {a b c} _ _ => huniq _ _ fun R s => by
        rw [hf', ← Category.assoc, hf', hf'] }
  refine ⟨D, fun m => ι m.down, ⟨fun m n h => ?_,
    fun m n h => hf m.down n.down (le h), fun m R => hinj m.down R, fun R x => ?_⟩,
    fun m => ⟨q m.down, hq m.down, hιp m.down⟩⟩
  · have hfq : f m.down n.down (le h) ≫ q n.down = q m.down :=
      Scheme.schemePoints_hom_ext fun R s => by
        refine congrArg ULift.down (show liftedPoint.{u, w} (s ≫ f _ _ (le h) ≫ q n.down) =
          liftedPoint.{u, w} (s ≫ q m.down) from ?_)
        rw [← Category.assoc]
        refine (ConcreteCategory.congr_hom (C := Type (max u w))
          (NatTrans.congr_app (hιp n.down) R) (liftedPoint.{u, w} (s ≫ f _ _ (le h)))).trans ?_
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (C := Type (max u w))
          (NatTrans.congr_app (hιp m.down) R) (liftedPoint.{u, w} s)).symm
        exact congrArg (p.app R) (hf' _ _ _ R s)
    have := (hq n.down).isProper
    have : IsProper ((f m.down n.down (le h)).left ≫ (q n.down).left) := by
      rw [← Over.comp_left, hfq]; exact (hq m.down).isProper
    refine isClosedImmersion_of_injective_points _ (q n.down).left fun B a b hab => ?_
    obtain ⟨alg, s, rfl⟩ := Scheme.exists_point_left_eq a
    let t : (algSpec k).obj (Opposite.op (@CommAlgCat.of k _ B _ alg)) ⟶ Z m.down :=
      Over.homMk b (by
      exact ((congrArg (b ≫ ·) (Over.w (f m.down n.down (le h))).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Z n.down).hom) hab.symm).trans
          ((Category.assoc _ _ _).trans
            (congrArg (s.left ≫ ·) (Over.w (f m.down n.down (le h)))))))).trans (Over.w s))
    exact congrArg (fun r => (ULift.down r).left) (hinj m.down _ (a₁ := liftedPoint.{u, w} s)
      (a₂ := liftedPoint.{u, w} t) (by rw [← hf' _ _ (le h), ← hf' _ _ (le h) _ t,
        show s ≫ f _ _ (le h) = t ≫ f _ _ (le h) from Over.OverMorphism.ext hab]))
  · obtain ⟨m, z, hz⟩ := hex R x
    exact ⟨⟨m⟩, z, hz⟩

/-- **A functor exhausted by projective schemes over `Y` is ind-projective over `Y`.** -/
theorem isIndProjective_of_exhaustion {Y : Over (Spec k)}
    (p : F ⟶ (Scheme.schemePoints k).obj Y ⋙ uliftFunctor.{w}) (Z : ℕ → Over (Spec k))
    (ι : ∀ m, (Scheme.schemePoints k).obj (Z m) ⋙ uliftFunctor.{w} ⟶ F) (q : ∀ m, Z m ⟶ Y)
    (hq : ∀ m, IsProjectiveOver (q m))
    (hιp : ∀ m, Functor.whiskerRight ((Scheme.schemePoints k).map (q m)) uliftFunctor.{w} =
      ι m ≫ p)
    (hinj : ∀ m R, Function.Injective ((ι m).app R))
    (hmono : ∀ m R z, ∃ z', (ι (m + 1)).app R z' = (ι m).app R z)
    (hex : ∀ R x, ∃ m z, (ι m).app R z = x) :
    IsIndProjectiveOnAlgebras p :=
  ⟨ULift.{u} ℕ, inferInstance, inferInstance,
    exists_isIndPresentation_of_exhaustion p Z ι q hq hιp hinj hmono hex⟩

end AlgebraicGeometry
