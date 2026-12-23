import Canon.Lemmas.LanglandsSpectral.LS.DiscreteTargets

/-!
# Maps to points over discrete algebras

In a left fibration over animated algebras let `z` be a point whose algebra is equivalent to a
discrete one. The maps to `z` that extend a given map are the maps of `π₀` that do.

## Main results

* `DerivedGeometry.exists_edge_of_pointMap_comp`: existence;
* `DerivedGeometry.edgeClass_eq_of_pointMap_eq`: uniqueness.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet (hoObj edgeClass)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map of animated algebras to a discrete one is given by its map of `π₀`. -/
private theorem exists_comp_edgeClass_eq {A B C : (animatedAlgebras k) _⦋0⦌} {R : CommAlgCat.{u} k}
    (hC : C = discreteVertex R) (e : Edge A B) (d : Edge A C)
    (ψ : pointRing (animatedAlgebras.piZero k) (𝟙 _) B ⟶
      pointRing (animatedAlgebras.piZero k) (𝟙 _) C)
    (h : edgeMap (animatedAlgebras.piZero k) e ≫ ψ = edgeMap (animatedAlgebras.piZero k) d) :
    ∃ β : Edge B C, edgeMap (animatedAlgebras.piZero k) β = ψ ∧
      edgeClass e ≫ edgeClass β = edgeClass d := by
  have := animatedAlgebras.quasicategory k
  subst hC
  obtain ⟨β, hβ⟩ := exists_edge_discreteVertex B (ψ ≫ (discreteRingIso R).hom)
  have hβ' := (cancel_mono (discreteRingIso R).hom).1 hβ
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (edgeClass e ≫ edgeClass β)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e β c).2 hc.symm
  refine ⟨β, hβ', hc.symm.trans (edgeClass_eq_of_edgeMap_piZero_eq c d ?_)⟩
  rw [← h, ← hβ', edgeMap_comp (animatedAlgebras.piZero k) s]

variable {X : SSet.{u + 1}} [Quasicategory X] {q : X ⟶ animatedAlgebras k} (hq : leftFibrations q)

omit [Quasicategory X] in
/-- The map of rings of an edge, on its class. -/
private theorem map_edgeClass {x y : X _⦋0⦌} (e : Edge x y) :
    (pointRingFunctor (animatedAlgebras.piZero k) q).map (edgeClass e) =
      pointMap (animatedAlgebras.piZero k) q e :=
  pointRingFunctor_map_homMk _ _ e

include hq

/-- A map to a point over a discrete algebra that extends a given one, from its map of `π₀`. -/
private theorem exists_hom_of_discrete {x y z : X _⦋0⦌} {R : CommAlgCat.{u} k}
    (hz : q.app _ z = discreteVertex R) (a : Edge x y) (c : Edge x z)
    (φ : pointRing (animatedAlgebras.piZero k) q y ⟶ pointRing (animatedAlgebras.piZero k) q z)
    (h : pointMap (animatedAlgebras.piZero k) q a ≫ φ = pointMap (animatedAlgebras.piZero k) q c) :
    ∃ t : Edge y z, edgeClass a ≫ edgeClass t = edgeClass c ∧
      pointMap (animatedAlgebras.piZero k) q t = φ := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨β, hβ, hβ'⟩ := exists_comp_edgeClass_eq hz (a.map q) (c.map q) φ h
  obtain ⟨t, ht, htβ⟩ := LanglandsSpectral.exists_comp_eq_of_edge hq a c β hβ'
  obtain rfl : t.map q = β := Edge.ext htβ
  exact ⟨t, ht, hβ⟩

/-- **Maps to a point over a discrete algebra realise the maps of `π₀`.** -/
theorem exists_edge_of_pointMap_comp {x y z : X _⦋0⦌} {R : CommAlgCat.{u} k}
    {j : Edge (q.app _ z) (discreteVertex R)} (hj : IsInvertibleEdge j) (a : Edge x y)
    (c : Edge x z)
    (φ : pointRing (animatedAlgebras.piZero k) q y ⟶ pointRing (animatedAlgebras.piZero k) q z)
    (h : pointMap (animatedAlgebras.piZero k) q a ≫ φ = pointMap (animatedAlgebras.piZero k) q c) :
    ∃ t : Edge y z, Nonempty (Edge.CompStruct a t c) ∧
      pointMap (animatedAlgebras.piZero k) q t = φ := by
  obtain ⟨z', b, hz', hb⟩ := hq.exists_edge_lift z j
  have hiso : IsIso (edgeClass b) := (SSet.isInvertibleEdge_iff_isIso_homMk b).1
    (hq.isInvertibleEdge_of_map (by
      rw [hb]
      exact (InfinityCat.isInvertibleEdge_iff_edge j).1 hj))
  obtain ⟨d, ⟨s⟩⟩ := InfinityCat.exists_compStruct c b
  obtain ⟨t', ht', hφ⟩ := exists_hom_of_discrete hq hz' a d
    (φ ≫ pointMap (animatedAlgebras.piZero k) q b) (by
      rw [← Category.assoc, h, AffineOpenPoints.pointMap_comp _ _ s])
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq (edgeClass t' ≫ inv (edgeClass b))
  refine ⟨t, (TwoCells.nonempty_compStruct_iff a t c).2 ?_, ?_⟩
  · exact (congrArg (_ ≫ ·) ht).trans ((Category.assoc _ _ _).symm.trans
      ((IsIso.comp_inv_eq _).2 (ht'.trans ((TwoCells.nonempty_compStruct_iff c b d).1 ⟨s⟩).symm)))
  · refine (map_edgeClass t).symm.trans
      ((congrArg (pointRingFunctor (animatedAlgebras.piZero k) q).map ht).trans ?_)
    rw [Functor.map_comp, Functor.map_inv]
    exact (IsIso.comp_inv_eq _).2
      ((map_edgeClass t').trans (hφ.trans (congrArg (φ ≫ ·) (map_edgeClass b).symm)))

/-- **They are determined by them.** -/
theorem edgeClass_eq_of_pointMap_eq {x y z : X _⦋0⦌} {R : CommAlgCat.{u} k}
    {j : Edge (q.app _ z) (discreteVertex R)} (hj : IsInvertibleEdge j) {a : Edge x y}
    {c : Edge x z} {t t' : Edge y z} (ht : Nonempty (Edge.CompStruct a t c))
    (ht' : Nonempty (Edge.CompStruct a t' c))
    (h : pointMap (animatedAlgebras.piZero k) q t = pointMap (animatedAlgebras.piZero k) q t') :
    edgeClass t = edgeClass t' :=
  LanglandsSpectral.eq_of_comp_eq_of_piZero hq j hj (edgeClass a) _ _
    (((TwoCells.nonempty_compStruct_iff a t c).1 ht).trans
      ((TwoCells.nonempty_compStruct_iff a t' c).1 ht').symm)
    ((map_edgeClass t).trans (h.trans (map_edgeClass t').symm))

end DerivedGeometry

end
