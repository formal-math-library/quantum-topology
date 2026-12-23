import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapOver

/-!
# Maps to a fibre product of prestacks

The space of maps from a prestack to a fibre product is the homotopy fibre product of the spaces of
maps to the two factors.

## Main results

* `DerivedGeometry.Prestack.fibreProduct.exists_iso_mapOver`.
-/

universe u

open CategoryTheory SSet HigherCat InfinityCat

namespace DerivedGeometry.Prestack

/-- **The universal property of the fibre product of prestacks**: the space of maps from a prestack
`T` to it is the homotopy fibre product of the spaces of maps to the two factors, with both
projections. -/
theorem fibreProduct.exists_iso_mapOver {k : Type u} [CommRing k] {X U V : Prestack k}
    (f : X ⟶ V) (g : U ⟶ V) (T : Prestack k) :
    ∃ e : mapOver T.proj (fibreProduct f g).proj ≅
        hoPullback (mapOver.postcomp T.proj (Hom.points f) (Hom.points_proj f))
          (mapOver.postcomp T.proj (Hom.points g) (Hom.points_proj g)),
      e.hom ≫ hoPullback.fst _ _ =
          mapOver.postcomp T.proj (Hom.points (fst f g)) (Hom.points_proj _) ∧
        e.hom ≫ hoPullback.snd _ _ =
          mapOver.postcomp T.proj (Hom.points (snd f g)) (Hom.points_proj _) :=
  ⟨@asIso _ _ _ _ (pathFibreProduct.toMapOverHoPullback f.hom g.hom T.proj)
    (pathFibreProduct.isIso_toMapOverHoPullback f.hom g.hom T.proj),
    pathFibreProduct.toMapOverHoPullback_fst f.hom g.hom T.proj,
    pathFibreProduct.toMapOverHoPullback_snd f.hom g.hom T.proj⟩

end DerivedGeometry.Prestack
