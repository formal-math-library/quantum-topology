import Canon.InfinityFoundations.LeftFibrationCategory.Proofs
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Colimits of left fibrations are computed fibrewise

By straightening, left fibrations over a simplicial set `S` form the quasicategory of functors from
`S` to spaces, and the fibre at a vertex is evaluation.  So a cocone of left fibrations is a
colimit cocone as soon as it is one on every fibre (Lurie, *Higher topos theory*,
Corollary 5.1.2.3).

## Main results

* `InfinityFoundations.isColimitCocone_of_leftFibrationFibre`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
open CobordismGeneral.Localisation (natEquiv_trans natEquiv_symm)

namespace InfinityFoundations

/-- **Colimits of left fibrations are computed fibrewise.** -/
theorem isColimitCocone_of_leftFibrationFibre {S : SSet.{u}} {K : SSet.{u + 1}}
    {h : K ⊗ Δ[1] ⟶ leftFibrationCategory S} {x : (leftFibrationCategory S) _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x)
    (hs : ∀ s : S _⦋0⦌, InfinityCat.IsColimitCocone (h ≫ leftFibrationFibre s)
      ((leftFibrationFibre s).app _ x)) :
    InfinityCat.IsColimitCocone h x := by
  obtain ⟨Φ, hΦ, -, -, hfib⟩ := exists_straightening_leftFibrations_proved.{u}
  obtain ⟨hD, hC, Ψ, -, hΨ⟩ := hΦ S
  have hSp : SSet.infinityCategoryOfSpaces.{u}.Quasicategory :=
    SSet.quasicategory_infinityCategoryOfSpaces
  have hx' : ι₁ ≫ h ≫ Ψ = SSet.const (Ψ.app _ x) := ι₁_comp_comp_eq_const Ψ hx
  -- the fibres are the values of the straightened cocone
  have hev : InfinityCat.IsColimitCocone (h ≫ Ψ) (Ψ.app _ x) := by
    refine isColimitCocone_of_evalAt hx' fun s => ?_
    have e : AreNaturallyEquivalent (leftFibrationFibre s.down)
        (Ψ ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} s) := by
      have h₁ := hΨ.comp_right (leftFibrationFibre s.down)
      have h₂ := (areNaturallyEquivalent_iff_natEquiv.2 (hfib S s.down)).comp_left Ψ
      rw [areNaturallyEquivalent_iff_natEquiv] at h₁ h₂ ⊢
      rw [Category.assoc, Category.id_comp] at h₁
      exact natEquiv_trans (natEquiv_symm h₁) h₂
    have := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hx).1 (hs s.down)
    rwa [NatTrans.comp_app_apply, ← Category.assoc] at this
  have hΦΨ := preservesColimitsOfShape_of_isEquivalence (hΦ S) K _ _ hev
  rw [Category.assoc, ← NatTrans.comp_app_apply] at hΦΨ
  have := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hΨ hx).1 hΦΨ
  simpa using this

end InfinityFoundations
