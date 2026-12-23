/-
Naturality of Pontryagin-Thom collapses for adjoint bundles.
-/
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.AdjointThom
import Canon.Lemmas.Topology.FormalSuspensionCategory

/-!
# Naturality of the Pontryagin–Thom collapse

A pointed map between `N`-fold suspensions represents a stable map.  The collapse for the bundle
`E/K → E/G` and the collapse for a `G`-space `P` over `E`, embedded through `E`, form a commutative
square with the maps of Thom spaces.

## Main results

* `ComplementaryLemmas.eq_pt_or_exists_suspPoint`: the points of an `N`-fold suspension.
* `ComplementaryLemmas.desuspend_map`, `ComplementaryLemmas.desuspend_comp`: stable maps of pointed maps.
* `ComplementaryLemmas.AdjointCollapse.natural`, `ComplementaryLemmas.AdjointCollapse.natural_desuspend`: the
  commutative square, for the pointed maps and for the stable maps.
-/

universe u t

open CategoryTheory Unitary OnePoint
open PointedTopCat (iteratedSuspension)
open FurtherProofs.ReflectionComparison (surjective_cubeSuspend cubeSuspend_eq_pt map_cubeSuspend
  cubeSuspend)

namespace ComplementaryLemmas

variable {A : Type t} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] {G K : Subgroup (unitary A)}

/-- A point of the suspension is the base point or is given by a vector of `ℝ^N` and a point of the
space other than the base point. -/
theorem eq_pt_or_exists_suspPoint {N : ℕ} {X : PointedTopCat.{t}}
    (q : ((iteratedSuspension N).obj X).right) :
    q = ((iteratedSuspension N).obj X).pt ∨ ∃ x y, x ≠ X.pt ∧ q = suspPoint x y := by
  obtain ⟨⟨s, x⟩, rfl⟩ := surjective_cubeSuspend N q
  by_cases h : s ∈ Cube.boundary (Fin N) ∨ x = X.pt
  · exact .inl (cubeSuspend_eq_pt N s x h)
  · rw [not_or] at h
    have hs (i : Fin N) : ∃ y, unitInterval.sigmoid y = s i := by
      have hi : s i ∈ Set.Ioo (0 : unitInterval) 1 := by
        have h1 : s i ≠ 0 := fun h' => h.1 ⟨i, .inl h'⟩
        have h2 : s i ≠ 1 := fun h' => h.1 ⟨i, .inr h'⟩
        exact ⟨unitInterval.pos_iff_ne_zero.2 h1, unitInterval.lt_one_iff_ne_one.2 h2⟩
      rwa [← unitInterval.range_sigmoid] at hi
    choose y hy using hs
    exact .inr ⟨x, WithLp.toLp 2 y, h.2, by
      refine congrArg (fun s => cubeSuspend X N (s, x)) (funext fun i => (hy i).symm)⟩

/-- The suspension of a pointed map acts on the point of the space. -/
theorem suspension_map_suspPoint {N : ℕ} {X Y : PointedTopCat.{t}} (f : X ⟶ Y) (x : X.right)
    (y : EuclideanSpace ℝ (Fin N)) :
    ((iteratedSuspension N).map f).right.hom (suspPoint x y) =
      suspPoint (f.right.hom x) y :=
  map_cubeSuspend f N _ x

/-- **Naturality.**  If `P` is embedded in `ℝ^N` through an equivariant map `f : P → E`, with the
same radius and the same retraction, the collapse maps of `P` and `E` commute with the maps of Thom
spaces. -/
theorem AdjointCollapse.natural {hK : K ≤ G} {P E : Action TopCat.{t} G} (f : P ⟶ E) {N : ℕ}
    (c : AdjointCollapse hK E N) (c' : AdjointCollapse hK P N)
    (he : ∀ x, c'.emb x = c.emb (f.hom.hom x)) (hd : ∀ x, c'.deriv x = c.deriv (f.hom.hom x))
    (hr : c'.radius = c.radius) (hq : c'.retract = c.retract) :
    (iteratedSuspension N).map (adjointThomMap G f) ≫ c.map = c'.map ≫ (iteratedSuspension N).map
      (adjointThomMap K ((Action.res TopCat.{t} (Subgroup.inclusion hK)).map f)) := by
  have hf (g : G) (x : P.V) : f.hom.hom ((P.ρ g).hom x) = (E.ρ g).hom (f.hom.hom x) :=
    ConcreteCategory.congr_hom (f.comm g) x
  ext q
  obtain rfl | ⟨q, z, hq', rfl⟩ := eq_pt_or_exists_suspPoint q
  · exact (PointedTopCat.hom_pt _).trans (PointedTopCat.hom_pt (c'.map ≫ _)).symm
  · obtain ⟨x, X, rfl⟩ := (adjointThom_eq_pt_or q).resolve_left hq'
    change c.map.right.hom (((iteratedSuspension N).map _).right.hom _) =
      ((iteratedSuspension N).map _).right.hom (c'.map.right.hom _)
    rw [suspension_map_suspPoint]
    change c.map.right.hom (suspPoint (adjointThomMk G (f.hom.hom x) X) z) = _
    by_cases h : ∃ (g : G) (y : EuclideanSpace ℝ (Fin N)),
        (∀ Y, inner ℝ (c'.deriv ((P.ρ g).hom x) Y) y = 0) ∧
          OpenPartialHomeomorph.univBall (c'.emb ((P.ρ g).hom x)) c'.radius y = z
    · obtain ⟨g, y, hy, rfl⟩ := h
      have h1 : adjointThomMk G x X = adjointThomMk G ((P.ρ g).hom x) (adjointRep G g X) :=
        adjointThomMk_eq_iff.2 ⟨g, rfl, rfl⟩
      have h2 : adjointThomMk G (f.hom.hom x) X =
          adjointThomMk G (f.hom.hom ((P.ρ g).hom x)) (adjointRep G g X) :=
        adjointThomMk_eq_iff.2 ⟨g, (hf g x).symm, rfl⟩
      rw [h1, h2, c'.map_tube _ _ _ hy, suspension_map_suspPoint, he, hr, c.map_tube _ _ _ (by
        intro Y; rw [← hd]; exact hy Y), hd, hq]
      rfl
    · rw [c'.map_outside x X z fun g y hy hz => h ⟨g, y, hy, hz⟩,
        c.map_outside _ _ _ fun g y hy hz =>
          h ⟨g, y, by simpa only [hd, hf] using hy, by rw [he, hf, hr]; exact hz⟩]
      exact (PointedTopCat.hom_pt _).symm

/-- A pointed map and its suspensions represent the same stable map. -/
theorem desuspend_map {X Y : PointedTopCat.{t}} (f : X ⟶ Y) (N : ℕ) :
    desuspend ((iteratedSuspension N).map f) = suspensionSpectrum.map f := by
  induction N with
  | zero => rfl
  | succ N ih =>
    exact (Topology.FormalSuspension.StableMap.mk_susp (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩)
      ⟨⟨(N, N), rfl⟩, (iteratedSuspension N).map f⟩).trans ih

/-- Stable maps represented after `N` suspensions are composed there. -/
theorem desuspend_comp {X Y Z : PointedTopCat.{t}} {N : ℕ}
    (f : (iteratedSuspension N).obj X ⟶ (iteratedSuspension N).obj Y)
    (g : (iteratedSuspension N).obj Y ⟶ (iteratedSuspension N).obj Z) :
    desuspend f ≫ desuspend g = desuspend (f ≫ g) :=
  Topology.FormalSuspension.StableMap.comp_of_of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) (G := ⟨Z, 0⟩)
    N N N rfl rfl f g

/-- Naturality of the stable maps of the collapses. -/
theorem AdjointCollapse.natural_desuspend {hK : K ≤ G} {P E : Action TopCat.{t} G} (f : P ⟶ E)
    {N : ℕ} (c : AdjointCollapse hK E N) (c' : AdjointCollapse hK P N)
    (he : ∀ x, c'.emb x = c.emb (f.hom.hom x)) (hd : ∀ x, c'.deriv x = c.deriv (f.hom.hom x))
    (hr : c'.radius = c.radius) (hq : c'.retract = c.retract) :
    suspensionSpectrum.map (adjointThomMap G f) ≫ desuspend c.map = desuspend c'.map ≫
      suspensionSpectrum.map
        (adjointThomMap K ((Action.res TopCat.{t} (Subgroup.inclusion hK)).map f)) := by
  rw [← desuspend_map _ N, ← desuspend_map _ N, desuspend_comp, desuspend_comp,
    AdjointCollapse.natural f c c' he hd hr hq]

end ComplementaryLemmas
