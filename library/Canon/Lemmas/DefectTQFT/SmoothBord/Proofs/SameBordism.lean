/-
Bordisms of complexes that triangulate one bordism with smooth strata.
-/
import Canon.Lemmas.DefectTQFT.Bord.Proofs.CurveHomeomorphism
import Canon.Lemmas.DefectTQFT.Bord.Proofs.HomeomorphicBordisms
import Canon.Lemmas.DefectTQFT.Bord.Proofs.SurfaceHomeomorphism
import Canon.Lemmas.DefectTQFT.SmoothBord.TwoTriangulations

/-!
# Two triangulations of one bordism

Two bordisms of decorated complexes that triangulate one bordism with smooth strata are isomorphic.

## Main results

* `DefectTQFT.DefectBordism.isoRelEnds_of_isTriangulation`: in dimension at most three.
-/

universe u

namespace DefectTQFT.DefectBordism

open OrientedStratified

variable {n : ℕ} {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
  {M N : DefectObj D} {X Y : DecoratedClosed F} {a : M.complex.Space ≃ₜ X.carrier}
  {b : N.complex.Space ≃ₜ Y.carrier} {W W' : DefectBordism M N} {B : DecoratedBord X Y}
  {h : W.complex.Space ≃ₜ B.carrier} {h' : W'.complex.Space ≃ₜ B.carrier}

/-- Bordisms of dimension at most three that triangulate one bordism with smooth strata are
isomorphic by an isomorphism that is the identity of the ends. -/
theorem isoRelEnds_of_isTriangulation (hn : n + 1 ≤ 3)
    (hh : W.toPrebordism.IsTriangulation B.toLabelledBord a b h)
    (hh' : W'.toPrebordism.IsTriangulation B.toLabelledBord a b h') :
    W.toPrebordism.IsoRelEnds W'.toPrebordism := by
  have hg := hh.isTopIso W.hasEnds hh'
  have hin := fun x y => hh.apply_in hh' (x := x) (y := y)
  have hout := fun x y => hh.apply_out hh' (x := x) (y := y)
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  exacts [isoRelEnds_of_homeomorph_one W W' _ hg hin hout,
    isoRelEnds_of_homeomorph_two W W' _ hg hin hout,
    isoRelEnds_of_homeomorph_three W W' _ hg hin hout]

end DefectTQFT.DefectBordism
