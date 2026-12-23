import Canon.Bridge.Proofs.InfinityCat.Sifted.LeftBaseChange
import Canon.Bridge.Proofs.InfinityCat.SiftedColimits

/-!
# Sifted colimits of spaces commute with finite products: the fibrational form

A diagram of spaces on `K` is a left fibration over `K`, with colimit its total space, and the
product of two diagrams is their fibre product over `K`. When `K` is sifted its diagonal is
cofinal, so the fibre product is weakly equivalent to the product of the two total spaces; for the
empty product, `K` is weakly contractible.

See more: Lurie, *Higher topos theory*, Lemma 5.5.8.11.

## Main results

* `SSet.leftFibrations.tensorHom`
* `InfinityCat.IsSifted.isWeakEquivalence_toPt`
* `InfinityCat.IsSifted.isWeakEquivalence_lift_of_isPullback`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Limits SSet
open CartesianMonoidalCategory (fst snd lift)

namespace SSet

/-- A product of two left fibrations is a left fibration. -/
theorem leftFibrations.tensorHom {E K E' K' : SSet.{u}} {p : E ⟶ K} {q : E' ⟶ K'}
    (hp : leftFibrations p) (hq : leftFibrations q) : leftFibrations (p ⊗ₘ q) := by
  rintro A B i hi
  have := hp i hi
  have := hq i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have h₁ : CommSq (f ≫ fst _ _) i p (g ≫ fst _ _) := ⟨by
    rw [← reassoc_of% sq.w, Category.assoc, CartesianMonoidalCategory.tensorHom_fst]⟩
  have h₂ : CommSq (f ≫ snd _ _) i q (g ≫ snd _ _) := ⟨by
    rw [← reassoc_of% sq.w, Category.assoc, CartesianMonoidalCategory.tensorHom_snd]⟩
  refine CommSq.HasLift.mk' ⟨lift h₁.lift h₂.lift, ?_, ?_⟩
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

end SSet

namespace InfinityCat

variable {K : SSet.{u}}

/-- A sifted simplicial set is weakly contractible. -/
theorem IsSifted.isWeakEquivalence_toPt (hK : IsSifted K) :
    Canon.IsWeakEquivalence (toPt_o K) :=
  SSet.IsSifted_o.isWeakEquivalence_toPt ⟨hK.1, (Export.isCofinal_iff_o _).1 hK.2⟩

/-- Over a sifted simplicial set the fibre product of two left fibrations is weakly equivalent to
their product. -/
theorem IsSifted.isWeakEquivalence_lift_of_isPullback (hK : IsSifted K) {P E E' : SSet.{u}}
    {a : P ⟶ E} {b : P ⟶ E'} {p : E ⟶ K} {q : E' ⟶ K} (sq : IsPullback a b p q)
    (hp : leftFibrations p) (hq : leftFibrations q) :
    Canon.IsWeakEquivalence (lift a b) := by
  have h := (hp.tensorHom hq).isWeakEquivalence_baseChange_snd hK.2
  have hcmp : IsPullback (lift a b) (a ≫ p) (p ⊗ₘ q) (lift (𝟙 K) (𝟙 K)) := by
    refine ⟨⟨CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [sq.w])⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun c ↦ sq.lift (c.fst ≫ fst _ _) (c.fst ≫ snd _ _) ?_)
        (fun c ↦ ?_) (fun c ↦ ?_) fun c m h₁ h₂ ↦ ?_⟩⟩
    · have e₁ := congrArg (· ≫ fst _ _) c.condition
      have e₂ := congrArg (· ≫ snd _ _) c.condition
      simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, Category.comp_id] at e₁ e₂
      rw [Category.assoc, Category.assoc, e₁, e₂]
    · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    · have e₁ := congrArg (· ≫ fst _ _) c.condition
      simpa using e₁
    · exact sq.hom_ext (by simp [← h₁]) (by simp [← h₁])
  rw [← hcmp.isoIsPullback_hom_fst _ _ (baseChange.isPullback (p ⊗ₘ q) (lift (𝟙 K) (𝟙 K)))]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp h

end InfinityCat
