/-
Equivalence of decorated bordisms in terms of smooth stratified bordisms.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Equivalence
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SameBordism
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SameTriangulation
import Canon.Lemmas.DefectTQFT.SmoothBord.TopOriented
import Canon.Lemmas.OrientedStratified.OrientationInterior

/-!
# Equivalence of decorated bordisms

In dimension at most three, bordisms of decorated complexes are equivalent exactly when they
triangulate equivalent bordisms with smooth strata: some homeomorphism that is a diffeomorphism on
every stratum keeps the labels and all orientations and commutes with the parametrisations of the
ends on germs of collars.

## Main results

* `DefectTQFT.DefectBordism.Equivalent.equiv`, `DefectTQFT.DefectBordism.equivalent_iff_equiv`
* `DefectTQFT.DefectBordism.toHom_eq_toHom_iff_equiv`: bordisms that represent the same morphism.
* `DefectTQFT.DecoratedBord.isOrientedIsoAt`: such a homeomorphism keeps the orientation of the
  manifold.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT

open OrientedStratified Stratification

variable {n : ℕ}

/-- An equivalence of decorated bordisms keeps the orientation of the manifold as well. -/
theorem DecoratedBord.isOrientedIsoAt {L : Fin (n + 2) → Type u}
    {F : (adjacencyLevel.{u} (n + 1)).Maps L} {X Y : DecoratedClosed F} {B B' : DecoratedBord X Y}
    {h : B.carrier ≃ₜ B'.carrier} (hh : Bord.IsEquiv B.toBord B'.toBord h) (x : B.carrier) :
    B.strat.IsOrientedIsoAt B'.strat h x := by
  obtain ⟨hi, δ, hδ, hin, hout⟩ := hh
  by_cases hx : x ∈ B.strat.interior
  · refine isOrientedIsoAt_of_isIsoAt B.isTopOriented B'.isTopOriented h.continuous h.injective
      hi (fun y hy => (Bord.mem_interior_iff (W := B.toBord) (W' := B'.toBord) h
        (fun _ => hin _ hδ) (fun _ => hout _ hδ) y).2 hy) (fun y hy hyn => ?_) hx
      (B.mem_closure_stratum hx)
    filter_upwards [(B.isProductAt hy _ hyn).2.1] with z hz
    exact ⟨by rw [B.strat.skeleton_top]; trivial, hz⟩
  · obtain ⟨h1, h2⟩ := Bord.isOrientedIsoAt_of_collar (W := B.toBord) (W' := B'.toBord) hin hout
    rcases B.boundary_eq.subset hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [h1 _ hδ, h2 _ hδ]

variable {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
  {M N : DefectObj D} {X Y : DecoratedClosed F}

variable {a : M.complex.Space ≃ₜ X.carrier} {b : N.complex.Space ≃ₜ Y.carrier}
  {W W' : DefectBordism M N} {B B' : DecoratedBord X Y} {h : W.complex.Space ≃ₜ B.carrier}
  {h' : W'.complex.Space ≃ₜ B'.carrier}

/-- Equivalent bordisms of decorated complexes, of dimension at most three, triangulate equivalent
bordisms with smooth strata. -/
theorem DefectBordism.Equivalent.equiv (e : W.Equivalent W') (hn : n + 1 ≤ 3)
    (hh : W.toPrebordism.IsTriangulation B.toLabelledBord a b h)
    (hh' : W'.toPrebordism.IsTriangulation B'.toLabelledBord a b h') :
    B.toLabelledBord.Equiv B'.toLabelledBord :=
  have ⟨_, hk⟩ := hh.of_isoRelEnds B.mem_stratum (equivalent_iff_isoRelEnds.1 e)
  DecoratedBord.equiv_of_isTriangulation hn hk hh'

/-- **Equivalence of bordisms.**  Let bordisms `W`, `W'` of decorated complexes, of dimension at
most three, triangulate bordisms `B`, `B'` with smooth strata, with the same triangulations of the
ends.  Then `W` and `W'` are equivalent exactly when `B` and `B'` are. -/
theorem DefectBordism.equivalent_iff_equiv (hn : n + 1 ≤ 3)
    (hh : W.toPrebordism.IsTriangulation B.toLabelledBord a b h)
    (hh' : W'.toPrebordism.IsTriangulation B'.toLabelledBord a b h') :
    W.Equivalent W' ↔ B.toLabelledBord.Equiv B'.toLabelledBord :=
  ⟨fun e => e.equiv hn hh hh', fun e => equivalent_iff_isoRelEnds.2 <|
    have ⟨_, hk⟩ := hh.of_equiv e
    isoRelEnds_of_isTriangulation hn hk hh'⟩

/-- Bordisms of decorated complexes, of dimension at most three, represent the same morphism exactly
when the bordisms with smooth strata that they triangulate are equivalent. -/
theorem DefectBordism.toHom_eq_toHom_iff_equiv (hn : n + 1 ≤ 3)
    (hh : W.toPrebordism.IsTriangulation B.toLabelledBord a b h)
    (hh' : W'.toPrebordism.IsTriangulation B'.toLabelledBord a b h') :
    W.toHom = W'.toHom ↔ B.toLabelledBord.Equiv B'.toLabelledBord :=
  toHom_eq_toHom_iff.trans (equivalent_iff_equiv hn hh hh')

end DefectTQFT
