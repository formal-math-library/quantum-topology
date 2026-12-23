/-
Pontryagin-Thom collapses for the whole group.
-/
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.BallHomotopy
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.Naturality

/-!
# The Pontryagin–Thom collapse for `K = G`

For `K = G` the fibres of `P/K → P/G` are points, and each of them carries one ball.  The collapse
onto these balls is homotopic to the identity, so it represents the identity of the Thom spectrum.

## Main results

* `ComplementaryLemmas.desuspend_congr`, `ComplementaryLemmas.desuspend_id`: homotopic maps represent the same
  stable map, and the identity represents the identity.
* `ComplementaryLemmas.AdjointCollapse.desuspend_eq_id`: the collapse for `K = G` is the identity.
-/

universe t

open CategoryTheory Topology Unitary OnePoint
open PointedTopCat (iteratedSuspension)
open FurtherProofs.ReflectionComparison (cubeSuspend cubeSuspend_eq_pt)

namespace ComplementaryLemmas

/-- Homotopic pointed maps represent the same stable map. -/
theorem desuspend_congr {X Y : PointedTopCat.{t}} {N : ℕ}
    {f g : (iteratedSuspension N).obj X ⟶ (iteratedSuspension N).obj Y}
    (h : PointedTopCat.homotopic f g) : desuspend f = desuspend g :=
  Quot.sound (Or.inl ⟨g, h, rfl⟩)

/-- The identity represents the identity. -/
theorem desuspend_id (X : PointedTopCat.{t}) (N : ℕ) :
    desuspend (𝟙 ((iteratedSuspension N).obj X)) = 𝟙 (suspensionSpectrum.obj X) :=
  Topology.FormalSuspension.StableMap.of_id ⟨X, 0⟩ N

variable {A : Type t} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] {G : Subgroup (unitary A)}
  {P : Action TopCat.{t} G}

/-- The identity induces the identity of the Thom space. -/
theorem adjointThomMap_id (P : Action TopCat.{t} G) : adjointThomMap G (𝟙 P) = 𝟙 _ := by
  ext q
  obtain ⟨⟨x, X⟩ | _, rfl⟩ := Quot.exists_rep q <;> rfl

/-- For `K = G` the map to `ℝ^N` is constant on the orbits, so its derivative is zero. -/
theorem AdjointCollapse.deriv_eq_zero {N : ℕ} (c : AdjointCollapse (le_refl G) P N) (x : P.V) :
    c.deriv x = 0 := by
  ext1 X
  obtain ⟨γ, h0, hγ⟩ := X.2
  refine (c.hasDerivAt x γ X h0 hγ).unique ?_
  exact (hasDerivAt_const (0 : ℝ) (c.emb x)).congr_of_eventuallyEq
    (.of_forall fun t => c.emb_smul (γ t) x)

/-- **The collapse for `K = G`** represents the identity. -/
theorem AdjointCollapse.desuspend_eq_id [CompactSpace P.V] {N : ℕ}
    (c : AdjointCollapse (le_refl G) P N) :
    desuspend (X := adjointThom G P) (Y := adjointThom G P) c.map = 𝟙 _ := by
  refine (desuspend_congr ?_).trans (desuspend_id _ N)
  have hpt (y : EuclideanSpace ℝ (Fin N)) : cubeSuspend (adjointThom G P) N
      (fun i => unitInterval.sigmoid (y i), (adjointThom G P).pt) =
        ((iteratedSuspension N).obj (adjointThom G P)).pt :=
    cubeSuspend_eq_pt N _ _ (.inr rfl)
  have hbase (y z : EuclideanSpace ℝ (Fin N)) (q : (adjointThom G P).right)
      (hq : q = (adjointThom G P).pt) : c.map.right.hom (cubeSuspend (adjointThom G P) N
        (fun i => unitInterval.sigmoid (y i), q)) = cubeSuspend (adjointThom G P) N
          (fun i => unitInterval.sigmoid (z i), q) := by
    rw [hq, hpt, hpt]
    exact PointedTopCat.hom_pt c.map
  refine homotopic_id_of_ball_collapse (Q := (P.V × OnePoint (lieAlgebra G)) ⊕ PUnit.{t + 1})
    (X := adjointThom G P) (π := Quot.mk _) isQuotientMap_quot_mk
    (c := Sum.elim (fun q => c.emb q.1) fun _ => 0)
    ((c.emb.continuous.comp continuous_fst).sumElim continuous_const) c.radius_pos c.map ?_ ?_
  · rintro (⟨x, X⟩ | _) y
    · induction X using OnePoint.rec with
      | infty => exact hbase _ _ _ (adjointThom_infty x)
      | coe X =>
        refine (c.map_tube x X y fun Y => ?_).trans ?_
        · rw [c.deriv_eq_zero]; exact inner_zero_left _
        · rw [c.deriv_eq_zero, c.retract_of_mem X X.2, LinearMap.zero_apply, zero_add]
          rfl
    · exact hbase _ _ _ rfl
  · rintro (⟨x, X⟩ | _) z hz
    · induction X using OnePoint.rec with
      | infty =>
        exact (hbase z z _ (adjointThom_infty x)).trans
          (cubeSuspend_eq_pt N _ _ (.inr (adjointThom_infty x)))
      | coe X =>
        refine c.map_outside x X z fun g y _ h => hz ?_
        rw [show c.emb ((P.ρ g).hom x) = c.emb x from c.emb_smul g x] at h
        rw [← h, ← OpenPartialHomeomorph.univBall_target _ c.radius_pos]
        exact OpenPartialHomeomorph.map_source _ (by
          rw [OpenPartialHomeomorph.univBall_source]; trivial)
    · exact (hbase z z _ rfl).trans (hpt z)

end ComplementaryLemmas
