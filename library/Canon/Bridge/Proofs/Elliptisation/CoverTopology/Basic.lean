/-
Higher homotopy of closed 3-manifolds with finite fundamental group.
-/
import Canon.Bridge.Proofs.Elliptisation.CoverTopology.SphericalClasses
import Canon.Bridge.Proofs.Elliptisation.CoverTopology.UniversalCover
import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.SecondHomology

/-!
# The second and third homotopy groups of closed 3-manifolds with finite fundamental group

A closed simply connected 3-manifold has no second homology and a fundamental cycle which is not
a boundary, so its second homotopy group is trivial and its third is not.  A covering does not
change these groups, so the same holds for a closed orientable 3-manifold with finite fundamental
group, which therefore has a map of the 3-sphere that is not null-homotopic: the non-trivial
sweep-out from which the width argument starts.

## Main results

* `Elliptisation.subsingleton_piTwo`: `π₂` is trivial.
* `Elliptisation.nontrivial_piThree`: `π₃` is not trivial.
* `Elliptisation.exists_not_nullhomotopic_sphereThree`: a map of `S³` that is not null-homotopic.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff Topology.Homotopy

universe u

namespace Elliptisation

section SimplyConnected

variable {E : Type} [TopologicalSpace E] [T2Space E] [CompactSpace E] [SimplyConnectedSpace E]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) E] [IsManifold (𝓡 3) 1 E]

/-- A closed simply connected 3-manifold has trivial second homotopy group. -/
theorem subsingleton_piTwo_of_simplyConnected (o : Manifold.Orientation (𝓡 3) E) (e : E) :
    Subsingleton (π_ 2 E e) := by
  refine subsingleton_piTwo_of_forall_exists_boundary (fun z hz => ?_) e
  refine Canon.exists_boundary_eq_of_oriented o.toOther (fun y => ?_) hz
  exact Quot.mk_surjective.subsingleton (α := FundamentalGroup E y)

/-- A closed simply connected 3-manifold has non-trivial third homotopy group. -/
theorem nontrivial_piThree_of_simplyConnected (o : Manifold.Orientation (𝓡 3) E) (e : E) :
    Nontrivial (π_ 3 E e) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro h₃
  obtain ⟨z, hz⟩ := Canon.exists_isFundamentalCycle (m := 2) o.toOther
  have hπ : ∀ p, 0 < p → p ≤ 3 → Subsingleton (π_ p E e) := fun p hp hp' => by
    interval_cases p
    exacts [subsingleton_piOne e, subsingleton_piTwo_of_simplyConnected o e, h₃]
  obtain ⟨w, hw⟩ :=
    exists_boundary_eq_of_subsingleton_homotopyGroup e hπ (z := z) hz.isSingularCycle
  obtain ⟨σ, s, hσ, hs⟩ := hz.hasLocalOrientationClass (m := 2) e
  have hs0 : s ≠ 0 := by
    obtain ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hσ <;> decide
  refine hσ.not_isNullAway_zsmul hs0 (Canon.classAway_eq_zero.1 ?_)
  rw [← Canon.classAway_eq.2 hs, ← hw]
  exact Canon.classAway_eq_zero.2 (Canon.isNullAway_boundary w)

end SimplyConnected

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A closed orientable 3-manifold with finite fundamental group has trivial `π₂`. -/
theorem subsingleton_piTwo (hM : Manifold.IsOrientableB (𝓡 3) M) {x : M}
    (hx : Finite (FundamentalGroup M x)) (y : M) : Subsingleton (π_ 2 M y) := by
  obtain ⟨E, _, _, _, _, _, _, p, -, hp, hsurj, hE⟩ := exists_universalCover hM hx
  have : IsManifold (𝓡 3) 1 E := .of_le (n := ∞) (by decide)
  obtain ⟨o⟩ := hE
  obtain ⟨e, rfl⟩ := hsurj y
  exact (hp.subsingleton_homotopyGroup_iff e).2 (subsingleton_piTwo_of_simplyConnected o e)

/-- A closed orientable 3-manifold with finite fundamental group has non-trivial `π₃`. -/
theorem nontrivial_piThree (hM : Manifold.IsOrientableB (𝓡 3) M) {x : M}
    (hx : Finite (FundamentalGroup M x)) (y : M) : Nontrivial (π_ 3 M y) := by
  obtain ⟨E, _, _, _, _, _, _, p, -, hp, hsurj, hE⟩ := exists_universalCover hM hx
  have : IsManifold (𝓡 3) 1 E := .of_le (n := ∞) (by decide)
  obtain ⟨o⟩ := hE
  obtain ⟨e, rfl⟩ := hsurj y
  rw [← not_subsingleton_iff_nontrivial, hp.subsingleton_homotopyGroup_iff e,
    not_subsingleton_iff_nontrivial]
  exact nontrivial_piThree_of_simplyConnected o e

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A non-trivial element of `π₃` is carried by a map of `S³` that is not null-homotopic. -/
theorem exists_not_nullhomotopic_of_nontrivial {y : M} (h : Nontrivial (π_ 3 M y)) :
    ∃ g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, M), ¬ g.Nullhomotopic := by
  by_contra! hall
  refine (not_subsingleton_iff_nontrivial.2 h) ((HomotopyGroup.subsingleton_iff).2 fun f => ?_)
  let q := SphereCollapse.collapse 3
  have hq : IsQuotientMap q.1 := q.1.continuous.isClosedMap.isQuotientMap q.1.continuous
    (SphereCollapse.collapse_surjective (by norm_num))
  have hfac : Function.FactorsThrough f.1 q.1 := fun u u' hu => by
    rcases SphereCollapse.eq_of_collapse_eq hu with ⟨hb, hb'⟩ | rfl
    · exact (f.2 u hb).trans (f.2 u' hb').symm
    · rfl
  obtain ⟨c, ⟨K⟩⟩ := hall (hq.lift f.1 hfac)
  have hv : ∀ u, hq.lift f.1 hfac (q.1 u) = f.1 u := fun u =>
    congrArg (fun g : C(_, M) => g u) (hq.lift_comp f.1 hfac)
  refine GenLoop.homotopic_const_of_homotopy f
    ({ toFun := fun p => K (p.1, q.1 p.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun u => by simpa using hv u
       map_one_left := fun u => by simp } : ContinuousMap.Homotopy f.1 (ContinuousMap.const _ c))
    fun s t ht t' ht' => congrArg (fun v => K (s, v)) ((q.2 t ht).trans (q.2 t' ht').symm)

/-- A closed orientable 3-manifold with finite fundamental group admits a map of the 3-sphere
that is not null-homotopic. -/
theorem exists_not_nullhomotopic_sphereThree (hM : Manifold.IsOrientableB (𝓡 3) M) {x : M}
    (hx : Finite (FundamentalGroup M x)) :
    ∃ g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, M), ¬ g.Nullhomotopic :=
  exists_not_nullhomotopic_of_nontrivial (nontrivial_piThree hM hx x)

/-- Every map of the 2-sphere into a closed orientable 3-manifold with finite fundamental group
is null-homotopic. -/
theorem nullhomotopic_sphereTwo (hM : Manifold.IsOrientableB (𝓡 3) M) {x : M}
    (hx : Finite (FundamentalGroup M x))
    (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, M)) : g.Nullhomotopic := by
  by_contra hg
  exact EuclideanSpace.not_subsingleton_homotopyGroup_of_not_nullhomotopic (by norm_num) g hg
    (subsingleton_piTwo hM hx _)

end Elliptisation
