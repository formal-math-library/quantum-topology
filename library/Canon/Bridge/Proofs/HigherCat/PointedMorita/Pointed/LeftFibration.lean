/-
Coherent lifts along coCartesian fibrations all of whose edges are coCartesian.
-/
import Canon.Lemmas.InfinityCat.CoCartesianTransport

/-!
# Lifting cylinders along left fibrations

A left fibration, here a coCartesian fibration all of whose edges are coCartesian, lifts a cylinder
of its base extending given lifts over the initial end and over a simplicial subset times the
interval.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_lift_cylinder`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HomotopicalAlgebra MorphismProperty

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A cylinder of the base lifts along a left fibration, extending lifts over the initial end and
over a simplicial subset times the interval. -/
theorem IsCoCartesianFibration.exists_lift_cylinder (hp : IsCoCartesianFibration p)
    (hall : ∀ e, IsCoCartesianEdge p e) {K : SSet.{u}} (L : K.Subcomplex) (a : K ⟶ X)
    (H : K ⊗ Δ[1] ⟶ S) (G₀ : (L : SSet.{u}) ⊗ Δ[1] ⟶ X) (hH : ι₀ ≫ H = a ≫ p)
    (hG₀ : G₀ ≫ p = L.ι ▷ Δ[1] ≫ H) (hG₀' : ι₀ ≫ G₀ = L.ι ≫ a) :
    ∃ G : K ⊗ Δ[1] ⟶ X, ι₀ ≫ G = a ∧ G ≫ p = H ∧ L.ι ▷ Δ[1] ≫ G = G₀ := by
  let i₀ := (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι
  let pt : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hi₀ : i₀ = const pt := horn_one_zero_ι
  have hι : ∀ {Z : SSet.{u}}, lift (const pt) (𝟙 Z) ≫ (β_ Δ[1] Z).hom = ι₀ := fun {Z} => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, braiding_hom_fst, lift_snd, ι₀_fst]
    · rw [Category.assoc, braiding_hom_snd, lift_fst, ι₀_snd]
  have hw : ∀ {Z : SSet.{u}}, (i₀ ▷ Z) ≫ (β_ Δ[1] Z).hom =
      snd (Λ[1, 0] : SSet.{u}) Z ≫ (ι₀ : Z ⟶ Z ⊗ Δ[1]) := fun {Z} => by
    rw [← hι, ← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerRight_fst, hi₀, comp_const, Category.assoc, lift_fst, comp_const]
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i₀ p
  have hq : (monomorphisms SSet.{u}).rlp ((coCartesianArrows p).ι ≫ sq₁₃.π) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {t b} sq ↦ ?_⟩
    obtain ⟨l, h₁, h₂⟩ := hp.exists_lift_boundary sq₁₃ n t b sq.w
    exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩
  have hcompat : MonoidalClosed.curry (snd (Λ[1, 0] : SSet.{u}) K ≫ a) ≫
      (ihom (Λ[1, 0] : SSet.{u})).map p =
      MonoidalClosed.curry ((β_ Δ[1] K).hom ≫ H) ≫ (MonoidalClosed.pre i₀).app S := by
    refine (MonoidalClosed.curry_natural_right _ p).symm.trans
      ((congrArg MonoidalClosed.curry ?_).trans (MonoidalClosed.curry_pre_app i₀ _).symm)
    rw [Category.assoc, ← hH, ← Category.assoc, ← hw, Category.assoc]
  let bK : K ⟶ sq₁₃.pt := sq₁₃.isPullback.lift _ _ hcompat
  have hb₁ : bK ≫ sq₁₃.fst = MonoidalClosed.curry (snd (Λ[1, 0] : SSet.{u}) K ≫ a) :=
    sq₁₃.isPullback.lift_fst _ _ _
  have hb₂ : bK ≫ sq₁₃.snd = MonoidalClosed.curry ((β_ Δ[1] K).hom ≫ H) :=
    sq₁₃.isPullback.lift_snd _ _ _
  let t : (L : SSet.{u}) ⟶ (coCartesianArrows p : SSet.{u}) :=
    Subcomplex.lift (MonoidalClosed.curry ((β_ Δ[1] (L : SSet.{u})).hom ≫ G₀))
      (range_le_fullSubcomplex _ fun _ => hall _)
  have ht : t ≫ (coCartesianArrows p).ι =
      MonoidalClosed.curry ((β_ Δ[1] (L : SSet.{u})).hom ≫ G₀) := Subcomplex.lift_ι _ _
  have hsq : t ≫ (coCartesianArrows p).ι ≫ sq₁₃.π = L.ι ≫ bK := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sq₁₃.π) ht).trans ?_)
    apply sq₁₃.isPullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq₁₃.π_fst).trans ?_)
      refine Eq.trans ?_ ((congrArg (L.ι ≫ ·) hb₁).symm.trans (Category.assoc _ _ _).symm)
      refine (MonoidalClosed.curry_pre_app i₀ _).trans
        ((congrArg MonoidalClosed.curry ?_).trans (MonoidalClosed.curry_natural_left _ _))
      rw [← Category.assoc, hw, Category.assoc, hG₀', whiskerLeft_snd_assoc]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq₁₃.π_snd).trans ?_)
      refine Eq.trans ?_ ((congrArg (L.ι ≫ ·) hb₂).symm.trans (Category.assoc _ _ _).symm)
      refine (MonoidalClosed.curry_natural_right _ p).symm.trans
        ((congrArg MonoidalClosed.curry ?_).trans (MonoidalClosed.curry_natural_left _ _))
      rw [Category.assoc, hG₀, ← Category.assoc, ← Category.assoc]
      congr 1
  have : HasLiftingProperty L.ι ((coCartesianArrows p).ι ≫ sq₁₃.π) :=
    hq _ (monomorphisms.infer_property _)
  have sq : CommSq t L.ι ((coCartesianArrows p).ι ≫ sq₁₃.π) bK := ⟨hsq⟩
  let l : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X := sq.lift ≫ (coCartesianArrows p).ι
  have hl : l ≫ sq₁₃.π = bK := (Category.assoc _ _ _).trans sq.fac_right
  have h₁ : (i₀ ▷ K) ≫ MonoidalClosed.uncurry l = snd (Λ[1, 0] : SSet.{u}) K ≫ a := by
    have e₁ : l ≫ (MonoidalClosed.pre i₀).app X =
        MonoidalClosed.curry (snd (Λ[1, 0] : SSet.{u}) K ≫ a) :=
      (congrArg (l ≫ ·) sq₁₃.π_fst.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ sq₁₃.fst) hl).trans hb₁))
    exact (MonoidalClosed.uncurry_pre_app X l i₀).symm.trans
      ((congrArg MonoidalClosed.uncurry e₁).trans (MonoidalClosed.uncurry_curry _))
  have h₂ : MonoidalClosed.uncurry l ≫ p = (β_ Δ[1] K).hom ≫ H := by
    have e₂ : l ≫ (ihom (Δ[1] : SSet.{u})).map p =
        MonoidalClosed.curry ((β_ Δ[1] K).hom ≫ H) :=
      (congrArg (l ≫ ·) sq₁₃.π_snd.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ sq₁₃.snd) hl).trans hb₂))
    exact (MonoidalClosed.uncurry_natural_right l p).symm.trans
      ((congrArg MonoidalClosed.uncurry e₂).trans (MonoidalClosed.uncurry_curry _))
  have h₃ : Δ[1] ◁ L.ι ≫ MonoidalClosed.uncurry l = (β_ Δ[1] (L : SSet.{u})).hom ≫ G₀ := by
    rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc, sq.fac_left, ht,
      MonoidalClosed.uncurry_curry]
  refine ⟨(β_ Δ[1] K).inv ≫ MonoidalClosed.uncurry l, ?_, ?_, ?_⟩
  · rw [← hι, Category.assoc, Iso.hom_inv_id_assoc]
    have h' : lift (const pt) (𝟙 K) = lift (const hornZeroVertex) (𝟙 K) ≫ (i₀ ▷ K) := by
      rw [lift_whiskerRight, const_comp]
      rfl
    rw [h', Category.assoc, h₁, lift_snd_assoc, Category.id_comp]
  · rw [Category.assoc, h₂, Iso.inv_hom_id_assoc]
  · rw [← cancel_epi (β_ Δ[1] (L : SSet.{u})).hom, ← Category.assoc,
      ← BraidedCategory.braiding_naturality_right, Category.assoc, Iso.hom_inv_id_assoc, h₃]

end InfinityCat
