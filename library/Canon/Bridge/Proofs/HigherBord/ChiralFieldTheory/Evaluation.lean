import Canon.Bridge.Proofs.InfinityCat.Powers.Restrictions
import Canon.Bridge.Proofs.InfinityCat.Rectification.GammaPowers
import Canon.InfinityCat.CutPullback

/-!
# Evaluation of the first power and values at the identities

The trivial fibration of the first power onto a pullback of a symmetric monoidal infinity-category
along the cut functor carries the sections given by slice sections to their values at the
identities.

## Main results

* `InfinityCat.Rectification.exists_evaluation_deltaPower_one`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Rectification

section Sections

variable {I : Type u} [Category.{0} I] {X : SSet.{u}} {r : X ⟶ nerve I} {A P : Type u}
  [Category.{0} A] [Category.{0} P] {G : A ⥤ I} {H : P × A ⥤ I}

/-- When the arrows at `x₀` are identities, a map out of the coCartesian sections given by the
values at `x₀` sends the sections of slice sections to their values at the identities. -/
theorem alongToSections_comp_evaluation {x₀ : P} (β : CategoryTheory.Prod.snd P A ⋙ G ⟶ H)
    (hG : G = Functor.prod' ((Functor.const A).obj x₀) (𝟭 A) ⋙ H)
    (hβ : ∀ a, β.app (x₀, a) = eqToHom (Functor.congr_obj hG a)) {Y : SSet.{u}}
    {e : (coCartesianSections r (nerveProd P A ≫ nerveMap H) : SSet.{u}) ⟶ Y} {t : Y ⟶ X}
    (hv : e ≫ t = lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 _) ≫
      MonoidalClosed.uncurry
        ((coCartesianSections r (nerveProd P A ≫ nerveMap H)).ι ≫ fst _ _)) :
    alongToSections r β ≫ e ≫ t = alongToTotal r G := by
  rw [hv]
  refine (comp_lift_const_assoc (A := nerve P) (nerveEquiv.symm x₀) (alongToSections r β)
    _).trans ?_
  rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc (alongToSections r β),
    alongToSections_ι, lift_fst, MonoidalClosed.uncurry_curry]
  exact lift_const_alongEval x₀ β hG hβ

end Sections

variable {n : ℕ} {V C : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n} {t : C ⟶ V}

/-- The first power has a trivial fibration onto the pullback along the cut functor under which
slice sections go to their values at the identities. -/
theorem exists_evaluation_deltaPower_one (hq : IsCoCartesianFibration q)
    (ht : IsCutPullback q p t) :
    ∃ e : (deltaPower q n (1 : ℕ) : SSet.{u}) ⟶ C,
      e ≫ p = deltaPower.proj q n (1 : ℕ) ∧ (MorphismProperty.monomorphisms SSet.{u}).rlp e ∧
      (gammaToPower q n).app (1 : ℕ) ≫ e ≫ t =
        alongToTotal q ((gammaIndex.{u} n).obj (1 : ℕ)) ∧
      e ≫ t = (deltaPower q n (1 : ℕ)).ι ≫ fst _ _ ≫
        lift (SSet.const (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ)))))) (𝟙 _) ≫
          (ihom.ev (gammaUnder.{u}.obj (op (1 : ℕ)))).app V := by
  let m : HigherCat.SegalGamma := (1 : ℕ)
  let x₀ := Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m))
  have hF : Functor.prod' ((Functor.const (DeltaN.{u} n)ᵒᵖ).obj x₀) (𝟭 _) ⋙
      (Under.forget (FinPtd.ofGamma.{u}.obj m)).prod (DeltaN.cut.{u} n) ⋙ FinPtd.smash =
        DeltaN.cut.{u} n :=
    CategoryTheory.Functor.ext (fun I => ULift.ext _ _ (one_mul _)) fun I I' f =>
      FinPtd.smash_map_one ((DeltaN.cut.{u} n).map f)
  have he : lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 (NDelta.{u} n)) ≫ gammaBase.{u} n m =
      NDelta.cut.{u} n :=
    (lift_const_nerveProd_comp (B := (DeltaN.{u} n)ᵒᵖ) _ _).trans (congrArg nerveMap hF)
  have sq : IsPullback t p q
      (lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 (NDelta.{u} n)) ≫ gammaBase.{u} n m) := by
    rw [he]
    exact ht
  obtain ⟨e, hp, hv, hrlp⟩ := hq.exists_evaluation_trivialFibration
    (P := Under (FinPtd.ofGamma.{u}.obj m)) (g := gammaBase.{u} n m) Under.mkIdInitial sq
  refine ⟨e, hp, hrlp, ?_, hv.trans ?_⟩
  swap
  · rw [MonoidalClosed.uncurry_eq]
    refine (lift_whiskerLeft_assoc _ _ _ _).trans ?_
    rw [Category.id_comp]
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg ((deltaPower q n (1 : ℕ)).ι ≫ ·) (Category.assoc _ _ _)))
    exact congrArg (· ≫ _) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  have hG : (gammaIndex.{u} n).obj m = Functor.prod' ((Functor.const (DeltaN.{u} n)ᵒᵖ).obj x₀)
      (𝟭 _) ⋙ (Under.forget (FinPtd.ofGamma.{u}.obj m)).prod (DeltaN.cut.{u} n) ⋙ FinPtd.smash :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun a b g => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      show FinPtd.smash.map (Prod.mkHom (FinPtd.ofGamma.{u}.map (𝟙 m))
          ((DeltaN.cut.{u} n).map g)) =
        FinPtd.smash.map (Prod.mkHom (𝟙 (FinPtd.ofGamma.{u}.obj m)) ((DeltaN.cut.{u} n).map g))
      exact congrArg FinPtd.smash.map (Prod.ext (FinPtd.ofGamma.{u}.map_id m) rfl)
  exact alongToSections_comp_evaluation (gammaArrow n m) hG
    (fun a => FinPtd.smash.map_id _) hv

end InfinityCat.Rectification
