import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.Stalks

/-!
# The sheaf of continuous maps to a topological abelian group

## Main results

* `AdditionalLemmas.continuousSheaf`: the sheaf of abelian groups of the continuous maps to a topological
  abelian group.
* `AdditionalLemmas.exists_continuous_lift`: a continuous map from an open set of the real line to the
  circle has a continuous lift to the real line.
-/

open CategoryTheory Opposite TopologicalSpace Topology Set

noncomputable section

namespace AdditionalLemmas

/-- The sheaf of abelian groups on `X` whose sections over `U` are the continuous maps from `U` to a
topological abelian group `A`. -/
def continuousSheaf (X : TopCat.{0}) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] : TopCat.Sheaf (ModuleCat.{0} ℤ) X :=
  let P : X.Presheaf (ModuleCat.{0} ℤ) :=
    { obj U := ModuleCat.of ℤ C(U.unop, A)
      map i := ModuleCat.ofHom (ContinuousMap.compAddMonoidHom'
        ((Opens.toTopCat X).map i.unop).hom).toIntLinearMap }
  ⟨P, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{0} ℤ)) P).mpr <|
    TopCat.Presheaf.isSheaf_of_iso
      (NatIso.ofComponents (fun U => Equiv.toIso
        { toFun := fun (g : (Opens.toTopCat X).obj U.unop ⟶ TopCat.of A) => (g.hom : C(U.unop, A))
          invFun := fun g => TopCat.ofHom g
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }) (fun _ => rfl))
      (TopCat.sheafToTop (X := X) (TopCat.of A)).property⟩

/-- A continuous map from an interval to the circle has a continuous lift. -/
theorem exists_continuousOn_lift {J : Set ℝ} (hc : Convex ℝ J)
    {s : ℝ → UnitAddCircle} (hs : ContinuousOn s J) :
    ∃ g : ℝ → ℝ, ContinuousOn g J ∧ ∀ x ∈ J, (g x : UnitAddCircle) = s x := by
  obtain rfl | ⟨x₀, hx₀⟩ := J.eq_empty_or_nonempty
  · exact ⟨0, continuousOn_empty _, fun x hx ↦ hx.elim⟩
  have := hc.contractibleSpace ⟨x₀, hx₀⟩
  have := hc.locallyPathConnectedSpace
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (s x₀)
  obtain ⟨f, ⟨-, hf⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨J.domRestrict s, continuousOn_iff_continuous_domRestrict.1 hs⟩ ⟨x₀, hx₀⟩ r hr
  classical
  refine ⟨fun x ↦ if hx : x ∈ J then f ⟨x, hx⟩ else 0, ?_, fun x hx ↦ ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun x ↦ ?_)
    simp [Set.domRestrict]
  · simpa [hx] using congrFun hf ⟨x, hx⟩

/-- A continuous map from an open set of the real line to the circle has a continuous lift to the
real line. -/
theorem exists_continuous_lift {V : Set ℝ} (hV : IsOpen V) (s : C(V, UnitAddCircle)) :
    ∃ f : C(V, ℝ), ∀ x, (f x : UnitAddCircle) = s x := by
  classical
  let s' : ℝ → UnitAddCircle := fun x ↦ if hx : x ∈ V then s ⟨x, hx⟩ else 0
  have hs' (x : V) : s' x = s x := dif_pos x.2
  have hs : ContinuousOn s' V :=
    continuousOn_iff_continuous_domRestrict.2 (s.continuous.congr fun x ↦ (hs' x).symm)
  have key (J : Set ℝ) (hJ : ∃ x, connectedComponentIn V x = J) :
      ∃ g : ℝ → ℝ, ContinuousOn g J ∧ ∀ x ∈ J, (g x : UnitAddCircle) = s' x := by
    obtain ⟨x, rfl⟩ := hJ
    exact exists_continuousOn_lift isPreconnected_connectedComponentIn.ordConnected.convex
      (hs.mono (connectedComponentIn_subset V x))
  choose! g hg hgs using key
  have hf : ContinuousOn (fun x ↦ g (connectedComponentIn V x) x) V := fun x hx ↦ by
    have hn : connectedComponentIn V x ∈ 𝓝 x :=
      hV.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)
    refine (((hg _ ⟨x, rfl⟩).continuousAt hn).congr ?_).continuousWithinAt
    filter_upwards [hn] with y hy
    rw [connectedComponentIn_eq hy]
  exact ⟨⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩, fun x ↦
    (hgs _ ⟨x, rfl⟩ x (mem_connectedComponentIn x.2)).trans (hs' x)⟩

end AdditionalLemmas
