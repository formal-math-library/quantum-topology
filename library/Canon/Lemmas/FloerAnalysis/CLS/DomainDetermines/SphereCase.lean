/-
Paths off a divisor on a sphere, with one point in each tuple.
-/
import Canon.Lemmas.FloerAnalysis.CLS.TubePaths
import Canon.Lemmas.FloerAnalysis.NICE.WedgeDomination
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The tube on a sphere

For tuples of one point on a sphere the complement of the divisor of a point is simply connected,
so there, too, a path off the divisor with ends in a tube is homotopic into the tube.

## Main results

* `FloerAnalysis.DomainDetermines.simplyConnectedSpace_puncture`: the punctured sphere.
* `FloerAnalysis.DomainDetermines.exists_homotopy_into_tube_sphere`: the homotopy.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace FloerAnalysis.DomainDetermines

/-- A sphere without a point is simply connected. -/
theorem simplyConnectedSpace_puncture {S : Type*} [TopologicalSpace S] [T2Space S]
    (hS : Surface.IsOfType S 0 0 0) (p : S) : SimplyConnectedSpace (puncture p) := by
  obtain ⟨f, h, H⟩ := exists_wedge_domination hS p
  have e : h.comp f = ContinuousMap.const _ (h ⟨fun i => i.elim0, fun i => i.elim0⟩) :=
    ContinuousMap.ext fun x => congrArg h (Subtype.ext (funext fun i => i.elim0))
  have : ContractibleSpace (puncture p) :=
    (contractible_iff_id_nullhomotopic _).2 ⟨_, (e ▸ H).symm⟩
  exact SimplyConnectedSpace.ofContractible _

open DivisorAvoid SymmetricProductSpace HeegaardFloer HeegaardFloer.DivisorLift

/-- On a sphere a path of single points off the divisor with ends in the tube is homotopic, off
the divisor and relative to its ends, into the tube. -/
theorem exists_homotopy_into_tube_sphere {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {p : S} {ρ : ℝ} (hS : Surface.IsOfType S 0 0 0) {d : ℕ} (hd : d = 1)
    (hρ : ρ < radius p) {x y : SymmetricProductSpace S d} (γ : Path x y) (hx : x ∈ tube p ρ)
    (hy : y ∈ tube p ρ) (hγ : ∀ t, p ∉ points (γ t)) :
    ∃ G : C(I × I, SymmetricProductSpace S d), (∀ t, G (0, t) = γ t) ∧
      (∀ r, G (r, 0) = x ∧ G (r, 1) = y) ∧ (∀ q, p ∉ points (G q)) ∧
      ∀ t, G (1, t) ∈ tube p ρ := by
  subst hd
  let one : S → SymmetricProductSpace S 1 := fun z => mk fun _ => z
  have hone : IsHomeomorph one := by
    refine ⟨mk.continuous.comp (continuous_pi fun _ => continuous_id),
      (isOpenMap_mk (S := S) (d := 1)).comp (Homeomorph.funUnique (Fin 1) S).symm.isOpenMap,
      fun z z' h => ?_, fun s => ?_⟩
    · have h' := congrArg points h
      simp only [one, points_mk, List.ofFn_succ, List.ofFn_zero, Multiset.coe_singleton,
        Multiset.singleton_inj] at h'
      exact h'
    · obtain ⟨P, rfl⟩ := mk_surjective s
      exact ⟨P 0, congrArg mk (funext fun k => congrArg P (Subsingleton.elim 0 k))⟩
  let e := hone.homeomorph
  have he : ∀ s, one (e.symm s) = s := e.apply_symm_apply
  have hp : ∀ z, (p ∉ points (one z) ↔ z ≠ p) := fun z => by simp [one, mem_points_mk]
  have htube : ∀ z, one z ∈ tube p ρ ↔ z ∈ near p ρ := fun z => by
    simp [one, mk_mem_tube]
  let f : I → puncture p := fun t => ⟨e.symm (γ t), (hp _).1 (by rw [he]; exact hγ t)⟩
  let e₀ : Path (f 0) (f 1) :=
    { toFun := f
      continuous_toFun := (e.symm.continuous.comp γ.continuous).subtype_mk _
      source' := rfl
      target' := rfl }
  obtain ⟨K, hK⟩ := joinedIn_near (p := p) hρ.le (a := f 0) (b := f 1)
    ((htube _).1 (by rw [he, γ.source]; exact hx)) ((htube _).1 (by rw [he, γ.target]; exact hy))
  have := simplyConnectedSpace_puncture hS p
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic e₀ K
  refine ⟨⟨fun q => one (H q : S), hone.continuous.comp
      (continuous_subtype_val.comp H.continuous)⟩,
    fun t => ?_, fun r => ⟨?_, ?_⟩, fun q => (hp _).2 (H q).2, fun t => ?_⟩
  · show one (H (0, t) : S) = γ t
    rw [H.apply_zero]
    exact he _
  · show one (H (r, 0) : S) = x
    rw [H.source]
    exact (he _).trans γ.source
  · show one (H (r, 1) : S) = y
    rw [H.target]
    exact (he _).trans γ.target
  · show one (H (1, t) : S) ∈ tube p ρ
    rw [H.apply_one]
    exact (htube _).2 (hK t)

end FloerAnalysis.DomainDetermines
