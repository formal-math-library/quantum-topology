/-
An isolated state of a side flow gives an isolated generator of a diagram read off the flow.
-/
import Canon.Lemmas.FloerApplications.Sutured.IsolatedGenerator
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Corners
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence

/-!
# States and generators of a reading

The generators of a diagram read off a side flow are the states, by the lines over their points.
The domain of a class that vanishes in the outer regions, taken below, is a domain of the flow
between the states, non-negative when it is, and zero only when it is zero off the circles.  So an
isolated state gives an isolated generator.

## Main results

* `FarFloer.Sutured.TautFlow.FlowReading.bijective_stateOf`
* `FarFloer.Sutured.TautFlow.FlowReading.isDomain_back`
* `FarFloer.Sutured.TautFlow.FlowReading.isAdmissible_of_isIsolated`
* `FarFloer.Sutured.TautFlow.FlowReading.isIsolatedGenerator_of_isIsolated`
-/

noncomputable section

open Set Filter Function Topology HeegaardFloer Canon Canon.Sutured
open Manifold3 (circleSet)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow.FlowReading

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}
  {F : SideFlow oN h s}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {e : M → N} (R : FlowReading γ F e)

/-- The state of a generator: the lines over its points. -/
def stateOf (t : R.diagram.Generator) : Set N :=
  {q ∈ R.domain | R.back q ∈ SymmetricProductSpace.points t.1}

open Classical in
/-- A generator passes through a point at most once. -/
theorem count_points (t : R.diagram.Generator) (P : R.diagram.Surface) :
    ((SymmetricProductSpace.points t.1).count P : ℤ) =
      if P ∈ SymmetricProductSpace.points t.1 then 1 else 0 := by
  obtain ⟨Q, hQ, hQt⟩ := t.2.1
  have hnd : (SymmetricProductSpace.points t.1).Nodup := by
    rw [← hQt, SymmetricProductSpace.points_mk, Multiset.coe_nodup, List.nodup_ofFn]
    intro a b hab
    by_contra hne
    exact disjoint_left.1 (R.diagram.lower_pairwise_disjoint hne) (hQ a) (hab ▸ hQ b)
  split_ifs with hP
  · simp [Multiset.count_eq_one_of_mem hnd hP]
  · simp [Multiset.count_eq_zero.2 hP]

/-- **The state of a generator is a state.** -/
theorem isState_stateOf (t : R.diagram.Generator) : F.IsState (R.stateOf t) := by
  obtain ⟨⟨P, hP, hPt⟩, P', hP', hPt'⟩ := t.2
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P P').1 (hPt.trans hPt'.symm)
  set p : Fin F.size → N := fun i => e (R.diagram.inclusion (P (R.lowIndex.symm i))) with hpdef
  have hp : ∀ i, p i ∈ F.connection i
      (R.highIndex (τ.symm (R.lowIndex.symm i))) := fun i => by
    have h1 := R.mem_connection (R.inclusion_mem (P (R.lowIndex.symm i)))
      (a := R.lowIndex.symm i) (b := τ.symm (R.lowIndex.symm i))
      (by rw [R.back_inclusion]; exact hP _) (by
        rw [R.back_inclusion]
        have := hP' (τ.symm (R.lowIndex.symm i))
        simpa only [hτ, Function.comp_apply, Equiv.apply_symm_apply] using this)
    rwa [Equiv.apply_symm_apply] at h1
  refine ⟨R.lowIndex.symm.trans (τ.symm.trans R.highIndex), p, hp, ?_⟩
  simp only [Equiv.trans_apply]
  rw [iUnion_congr fun i => R.connectedComponentIn_connection (hp i)]
  ext q
  simp only [stateOf, mem_ofPred_eq, mem_iUnion, ← hPt, SymmetricProductSpace.mem_points_mk, hpdef,
    R.back_inclusion]
  exact ⟨fun ⟨hq, k, hk⟩ => ⟨R.lowIndex k, hq, by rw [Equiv.symm_apply_apply]; exact hk.symm⟩,
    fun ⟨i, hq, hi⟩ => ⟨hq, _, hi.symm⟩⟩

/-- Every state is that of a generator. -/
theorem exists_stateOf_eq {x : Set N} (hx : F.IsState x) :
    ∃ t : R.diagram.Generator, R.stateOf t = x := by
  obtain ⟨σ, p, hp, rfl⟩ := hx
  set P : Fin R.diagram.size → R.diagram.Surface := fun a => R.back (p (R.lowIndex a))
  set τ : Equiv.Perm (Fin R.diagram.size) := R.lowIndex.trans (σ.trans R.highIndex.symm)
  have hlo : ∀ a, P a ∈ range (R.diagram.lower a) := fun a => by
    simpa using (R.back_mem_of_connection (hp (R.lowIndex a))).1
  have hup : ∀ b, P (τ.symm b) ∈ range (R.diagram.upper b) := fun b => by
    have := (R.back_mem_of_connection (hp (R.lowIndex (τ.symm b)))).2
    rwa [show σ (R.lowIndex (τ.symm b)) = R.highIndex b by simp [τ],
      Equiv.symm_apply_apply] at this
  refine ⟨⟨SymmetricProductSpace.mk P, ⟨P, hlo, rfl⟩, ⟨P ∘ τ.symm, hup,
    ((SymmetricProductSpace.mk_eq_mk_iff P _).2 ⟨τ.symm, rfl⟩).symm⟩⟩, ?_⟩
  ext q
  simp only [stateOf, mem_ofPred_eq, mem_iUnion, R.connectedComponentIn_connection (hp _),
    SymmetricProductSpace.mem_points_mk, P]
  exact ⟨fun ⟨hq, a, ha⟩ => ⟨_, hq, ha.symm⟩,
    fun ⟨i, hq, hi⟩ => ⟨hq, R.lowIndex.symm i, by rw [Equiv.apply_symm_apply]; exact hi.symm⟩⟩

/-- **The generators are the states.** -/
theorem bijective_stateOf :
    Bijective fun t => (⟨R.stateOf t, R.isState_stateOf t⟩ : {x // F.IsState x}) := by
  refine ⟨fun t t' htt => ?_, fun x => ?_⟩
  · classical
    have he : R.stateOf t = R.stateOf t' := congrArg Subtype.val htt
    have hmem : ∀ P, P ∈ SymmetricProductSpace.points t.1 ↔
        P ∈ SymmetricProductSpace.points t'.1 := fun P => by
      have := Set.ext_iff.1 he (e (R.diagram.inclusion P))
      simpa only [stateOf, mem_ofPred_eq, R.inclusion_mem, R.back_inclusion, true_and] using this
    have hpts : SymmetricProductSpace.points t.1 = SymmetricProductSpace.points t'.1 :=
      Multiset.ext.2 fun P => by
        exact_mod_cast ((R.count_points t P).trans (if_congr (hmem P) rfl rfl)).trans
          (R.count_points t' P).symm
    exact Subtype.ext (SymmetricProductSpace.ext hpts)
  · obtain ⟨t, ht⟩ := R.exists_stateOf_eq x.2
    exact ⟨t, Subtype.ext ht⟩

variable [T2Space N] [CompactSpace N]

/-- **A function constant on the regions that has the corners of two generators and vanishes in
the outer regions is a domain of the flow**, taken below. -/
theorem isDomain_back_of_hasCorners (hc : γ.IsSideCopy oN h s e) (hh : Continuous h)
    {x y : R.diagram.Generator} {f : R.diagram.Surface → ℤ}
    (hreg : ∀ P ∉ circleSet R.diagram.lower ∪ circleSet R.diagram.upper,
      ∀ P' ∈ connectedComponentIn (circleSet R.diagram.lower ∪ circleSet R.diagram.upper)ᶜ P,
        f P' = f P)
    (hco : FloerAnalysis.DomainBoundary.HasCorners (circleSet R.diagram.lower)
      (circleSet R.diagram.upper) f x.1 y.1)
    (hout : ∀ P ∈ R.diagram.outerRegions, f P = 0) :
    F.IsDomain (R.stateOf x) (R.stateOf y) fun q => f (R.back q) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isFlowOf F.contMDiff_field
  have := R.diagram.t2Space_surface
  have := ChartedSpace.locallyConnectedSpace ℂ R.diagram.Surface
  have hopen : IsOpen (circleSet R.diagram.lower ∪ circleSet R.diagram.upper)ᶜ :=
    ((isClosed_iUnion_of_finite fun k =>
      (isCompact_range (R.diagram.isCurveFamily_lower.continuous k)).isClosed).union
      (isClosed_iUnion_of_finite fun k =>
        (isCompact_range (R.diagram.isCurveFamily_upper.continuous k)).isClosed)).isOpen_compl
  have hev : ∀ P ∉ circleSet R.diagram.lower ∪ circleSet R.diagram.upper,
      ∀ᶠ Q in 𝓝 P, f Q = f P := fun P hP =>
    mem_of_superset (hopen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hP)) (hreg P hP)
  refine ⟨fun q hq => ?_, fun q hq hs => ?_, fun i j p hp => ?_⟩
  · have hd := R.regular_subset hq
    exact nhdsWithin_le_nhds ((R.continuousOn_back.continuousAt
      (R.isOpen_domain.mem_nhds hd)).eventually (hev _ ((R.mem_regular_iff q hd).1 hq)))
  · exact (R.near_suture q hq hs).mono fun r hr => hout _ hr
  · obtain ⟨χ, hχ, hpχ, hχ0, hb, hfield, v, hv, hsum⟩ := R.exists_corner hc hφ hh hreg hco hp
    refine ⟨χ, hχ, hpχ, hχ0, hb, hfield, v, hv, hsum.trans ?_⟩
    simp only [count_points, stateOf, mem_ofPred_eq, (R.connection_subset i j hp).1, true_and]

/-- **The domain of a class that vanishes in the outer regions is a domain of the flow**, taken
below. -/
theorem isDomain_back [Nonempty R.diagram.Surface] (hc : γ.IsSideCopy oN h s e)
    (hh : Continuous h) {x y : R.diagram.Generator} {f : R.diagram.Surface → ℤ} {μ : ℤ}
    (hf : R.diagram.IsClassDomain x y f μ) :
    F.IsDomain (R.stateOf x) (R.stateOf y) fun q => f (R.back q) := by
  obtain ⟨ψ, hψ, -, hout⟩ := hf
  exact R.isDomain_back_of_hasCorners hc hh
    (fun P hP P' hP' => hψ.eq_of_mem_connectedComponentIn
      (fun k => (isCompact_range (R.diagram.isCurveFamily_lower.continuous k)).isClosed)
      (fun k => (isCompact_range (R.diagram.isCurveFamily_upper.continuous k)).isClosed) hP hP')
    (hψ.hasCorners R.diagram.isCurveFamily_lower R.diagram.isCurveFamily_upper
      R.diagram.transverse) hout

/-- **A reading of a flow with an isolated state is admissible**: a periodic domain is a domain of
the flow from the state to itself. -/
theorem isAdmissible_of_isIsolated (hc : γ.IsSideCopy oN h s e) (hh : Continuous h) {x : Set N}
    (hx : F.IsIsolated x) : R.diagram.IsAdmissible := by
  obtain ⟨t, rfl⟩ := R.exists_stateOf_eq hx.1
  intro f hf hpos P hP
  have := R.diagram.t2Space_surface
  have hdom := R.isDomain_back_of_hasCorners hc hh (x := t) (y := t)
    (FloerAnalysis.DomainBoundary.eq_on_regions_of_isPeriodicDomain hf)
    (FloerAnalysis.DomainBoundary.hasCorners_of_isPeriodicDomain R.diagram.isCurveFamily_lower
      R.diagram.isCurveFamily_upper R.diagram.transverse hf _) hf.2.1
  have h0 := hx.2 (R.stateOf t) (fun q => f (R.back q)) (R.isState_stateOf t) (.inl hdom)
    (fun q hq => hpos _ ⟨mem_univ _, (R.mem_regular_iff q (R.regular_subset hq)).1 hq⟩)
    (e (R.diagram.inclusion P))
    ((R.mem_regular_iff _ (R.inclusion_mem P)).2 (by rw [R.back_inclusion]; exact hP.2))
  simpa only [R.back_inclusion] using h0

/-- **An isolated state gives an isolated generator.** -/
theorem isIsolatedGenerator_of_isIsolated [Nonempty R.diagram.Surface]
    (hc : γ.IsSideCopy oN h s e) (hh : Continuous h) {t : R.diagram.Generator}
    (ht : F.IsIsolated (R.stateOf t)) : IsIsolatedGenerator R.diagram t := by
  intro y f μ hf hpos P hP
  have hd := R.inclusion_mem P
  have h0 := ht.2 (R.stateOf y) (fun q => f (R.back q)) (R.isState_stateOf y)
    (hf.imp (R.isDomain_back hc hh) (R.isDomain_back hc hh))
    (fun q hq => hpos _ ((R.mem_regular_iff q (R.regular_subset hq)).1 hq))
    (e (R.diagram.inclusion P)) ((R.mem_regular_iff _ hd).2 (by rwa [R.back_inclusion]))
  simpa only [R.back_inclusion] using h0

/-- An isolated flow with a reading gives a diagram with an isolated generator. -/
theorem exists_isIsolatedGenerator [Nonempty R.diagram.Surface] (hc : γ.IsSideCopy oN h s e)
    (hh : Continuous h) {x : Set N} (hx : F.IsIsolated x) :
    ∃ t, IsIsolatedGenerator R.diagram t := by
  obtain ⟨t, rfl⟩ := R.exists_stateOf_eq hx.1
  exact ⟨t, R.isIsolatedGenerator_of_isIsolated hc hh hx⟩

end FarFloer.Sutured.TautFlow.FlowReading

end
