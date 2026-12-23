import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreHoPullback

/-!
# The spaces of points of a fibre product of prestacks

A fibre product of prestacks is computed over each animated algebra: its space of points there is
the homotopy fibre product of the spaces of points.

## Main results

* `DerivedGeometry.Prestack.fibreProduct.exists_iso_hoPullback`.
-/

universe u

open CategoryTheory Simplicial SSet HigherCat InfinityCat

/-- The comparison with the homotopy fibre product keeps the two projections. -/
theorem InfinityCat.pathFibreProduct.toFibreHoPullback_fst_snd {B : SSet.{u}} {X U V : Over B}
    (f : X ⟶ V) (g : U ⟶ V) (s : B _⦋0⦌) :
    toFibreHoPullback f g s ≫ hoPullback.fst _ _ =
        pullbackFibreMap (fst f g).left (Over.w _) (SSet.const s) ∧
      toFibreHoPullback f g s ≫ hoPullback.snd _ _ =
        pullbackFibreMap (snd f g).left (Over.w _) (SSet.const s) := by
  constructor <;> simp [toFibreHoPullback, hoPullback.mk_fst, hoPullback.mk_snd]

namespace DerivedGeometry.Prestack

/-- **The fibre product of prestacks is the homotopy fibre product of the spaces of points** over
every animated algebra, and its two projections are those of the homotopy fibre product. -/
theorem fibreProduct.exists_iso_hoPullback {k : Type u} [CommRing k] {X U V : Prestack k}
    (f : X ⟶ V) (g : U ⟶ V) (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ e : Limits.pullback (fibreProduct f g).proj (SSet.const A : Δ[0] ⟶ _) ≅
        hoPullback (pullbackFibreMap (Hom.points f) (Hom.points_proj f) (SSet.const A : Δ[0] ⟶ _))
          (pullbackFibreMap (Hom.points g) (Hom.points_proj g) (SSet.const A : Δ[0] ⟶ _)),
      e.hom ≫ hoPullback.fst _ _ =
          pullbackFibreMap (Hom.points (fst f g)) (Hom.points_proj _) (SSet.const A) ∧
        e.hom ≫ hoPullback.snd _ _ =
          pullbackFibreMap (Hom.points (snd f g)) (Hom.points_proj _) (SSet.const A) :=
  ⟨@asIso _ _ _ _ (pathFibreProduct.toFibreHoPullback f.hom g.hom A)
    (pathFibreProduct.isIso_toFibreHoPullback f.hom g.hom A),
    pathFibreProduct.toFibreHoPullback_fst_snd f.hom g.hom A⟩

end DerivedGeometry.Prestack
