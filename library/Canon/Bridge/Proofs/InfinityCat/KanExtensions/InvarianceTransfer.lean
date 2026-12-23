import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Transport
import Canon.InfinityFoundations.ColimitCofinal

/-!
# Colimit invariance passes to colimit cocones

Along a functor that is cofinal for colimits colimit cocones restrict to colimit cocones, by
definition.  So they do along any second factor of the functor after a right anodyne map.

## Main results

* `InfinityCat.KanExtensions.isColimitCocone_precomp_of_isCofinalForColimits`
* `InfinityCat.KanExtensions.isColimitCylinder_precomp_of_rightAnodyne_comp`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace InfinityCat.KanExtensions

variable {C D E Z : SSet.{u}} [Quasicategory E] {f : C ⟶ D}

/-- Along a functor that is cofinal for colimits colimit cocones restrict to colimit cocones. -/
theorem isColimitCocone_precomp_of_isCofinalForColimits
    (hf : InfinityFoundations.IsCofinalForColimits f) {k : D ⊗ Δ[1] ⟶ E} {z : E _⦋0⦌}
    (hk : IsColimitCocone k z) : IsColimitCocone (f ▷ Δ[1] ≫ k) z :=
  (hf E (ι₀ ≫ k)).2 k z rfl hk

/-- If a right anodyne map followed by `q` is cofinal for colimits, colimit cylinders restrict
along `q` to colimit cylinders. -/
theorem isColimitCylinder_precomp_of_rightAnodyne_comp
    (hf : InfinityFoundations.IsCofinalForColimits f) (i : C ⟶ Z) (hi : rightAnodyne i)
    (q : Z ⟶ D) (hiq : i ≫ q = f) {k : D ⊗ Δ[1] ⟶ E} {z : E _⦋0⦌}
    (hk : IsColimitCylinder k z) : IsColimitCylinder (q ▷ Δ[1] ≫ k) z := by
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  have hk' := isColimitCocone_iff_isColimitCylinder.2 hk
  have hq₁ : ι₁ ≫ q ▷ Δ[1] ≫ k = SSet.const z := by rw [ι₁_comp_assoc, hk'.1, comp_const]
  refine (IsColimitCylinder.precomp_iff_rightAnodyne hq₁ i hi).1 ?_
  rw [← comp_whiskerRight_assoc, hiq]
  exact isColimitCocone_iff_isColimitCylinder.1
    (isColimitCocone_precomp_of_isCofinalForColimits hf hk')

end InfinityCat.KanExtensions
