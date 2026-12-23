/-
Locally constant cocycles of an open cover of a simply connected space.
-/
import Canon.Lemmas.Covering.CocyclePotential
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Locally constant cocycles on a simply connected space

A locally constant cocycle of an open cover compares local sections of a torsor that are given up
to constants.  On a simply connected space the torsor has a section, so the cocycle is a coboundary.

## Main results

* `exists_sub_eq_of_cover`
-/

open Filter Set
open scoped Topology

/-- On a simply connected space a locally constant cocycle of an open cover by connected sets is a
coboundary of constants. -/
theorem exists_sub_eq_of_cover {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {A : Type*} [AddCommGroup A] {ι : Type*} {N : ι → Set X}
    (hN : ∀ i, IsOpen (N i)) (hc : ∀ i, IsPreconnected (N i)) (hcov : ∀ x, ∃ i, x ∈ N i)
    {δ : ι → ι → X → A} (hδ : ∀ i j, ∀ x ∈ N i ∩ N j, ∀ᶠ y in 𝓝 x, δ i j y = δ i j x)
    (hadd : ∀ i j k, ∀ x ∈ N i ∩ N j ∩ N k, δ i k x = δ i j x + δ j k x) :
    ∃ u : ι → A, ∀ i j, ∀ x ∈ N i ∩ N j, u i - u j = δ i j x := by
  choose i hi using hcov
  have h0 : ∀ j, ∀ x ∈ N j, δ j j x = 0 := fun j x hx => by
    simpa using hadd j j j x ⟨⟨hx, hx⟩, hx⟩
  have hφ : IsLocalCocycle fun x y : X => Multiplicative.ofAdd (δ (i x) (i y) y) := by
    refine ⟨fun x => congrArg Multiplicative.ofAdd (h0 _ x (hi x)), fun x => ?_⟩
    filter_upwards [(hN (i x)).mem_nhds (hi x)] with y hy
    filter_upwards [(hN (i x)).mem_nhds hy, (hN (i y)).mem_nhds (hi y),
      hδ (i x) (i y) y ⟨hy, hi y⟩] with z hzx hzy hz
    rw [← ofAdd_add, ← hz, ← hadd (i x) (i y) (i z) z ⟨⟨hzx, hzy⟩, hi z⟩]
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have : Subsingleton (FundamentalGroup X x₀) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient x₀ x₀))
  obtain ⟨g, hg⟩ := hφ.exists_potential x₀ (MonoidHom.ext fun p => by
    rw [Subsingleton.elim p 1, map_one, map_one])
  let w (j : ι) (x : X) : A := (g x).toAdd + δ (i x) j x
  have hw (j : ι) (x : X) (hx : x ∈ N j) : ∀ᶠ y in 𝓝 x, w j y = w j x := by
    filter_upwards [hg x, (hN j).mem_nhds hx, (hN (i x)).mem_nhds (hi x),
      hδ (i x) j x ⟨hi x, hx⟩] with y hy hyj hyx hy'
    change (g y).toAdd + δ (i y) j y = (g x).toAdd + δ (i x) j x
    rw [hy, ← hy', toAdd_mul, toAdd_ofAdd, hadd (i x) (i y) j y ⟨⟨hyx, hi y⟩, hyj⟩, add_assoc]
  have hconst (j : ι) : ∃ c, ∀ x ∈ N j, w j x = c := by
    let : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    rcases (N j).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨0, by simp [h]⟩
    · refine ⟨w j x, fun y hy => (hc j).constant (fun z hz => ?_) hy hx⟩
      refine ContinuousAt.continuousWithinAt ?_
      exact continuousAt_const.congr ((hw j z hz).mono fun _ h => h.symm)
  choose c hc using hconst
  refine ⟨fun j => -c j, fun j k x hx => ?_⟩
  change -c j - -c k = _
  rw [← hc j x hx.1, ← hc k x hx.2]
  change -((g x).toAdd + δ (i x) j x) - -((g x).toAdd + δ (i x) k x) = _
  rw [hadd (i x) j k x ⟨⟨hi x, hx.1⟩, hx.2⟩]
  abel
