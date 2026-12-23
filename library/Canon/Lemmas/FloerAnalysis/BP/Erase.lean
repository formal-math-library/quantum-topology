/-
A function on the regions of some curves which does not jump across some of them.
-/
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Erasing curves across which a domain does not jump

Let `U ⊆ U'` be sets, the complements of a family of curves and of a smaller family, with
`U'` open and `U` dense in it, and let `f` have near every point of `U'` one value on `U`.  Then `f` is the
restriction of a function that is constant on the components of `U'`, and the closure of every
level set stays the same.  In a finger model this carries a polygon of the diagram with the added
pair of circles to a polygon of the diagram without it.

## Main results

* `FloerAnalysis.BP.exists_extend_of_eventually_const`: the extension.
* `FloerAnalysis.BP.closure_level_eq`: the closures of the level sets agree.
* `FloerAnalysis.BP.notMem_closure_level`: a point with another value is off the closure.
-/

open Set Filter Topology

namespace FloerAnalysis.BP

variable {X Z : Type*} [TopologicalSpace X] {U U' : Set X}

/-- A function that is locally constant along a set is constant on each of its components. -/
theorem eq_of_mem_connectedComponentIn {g : X → Z}
    (hg : ∀ p ∈ U', ∀ᶠ q in 𝓝 p, g q = g p) {p q : X}
    (hq : q ∈ connectedComponentIn U' p) : g q = g p := by
  have hp : p ∈ U' := connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩
  have hc : IsLocallyConstant fun x : U' => g x :=
    IsLocallyConstant.iff_eventually_eq _ |>.2 fun x =>
      continuous_subtype_val.continuousAt.eventually (hg x x.2)
  rw [connectedComponentIn_eq_image hp] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  exact hc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hx mem_connectedComponent

/-- A function which near every point of `U'` has one value on the dense part `U` extends to a
function that is locally constant along `U'`. -/
theorem exists_extend_of_eventually_const (hU' : IsOpen U') (hsub : U ⊆ U')
    (hdense : U' ⊆ closure U) (f : X → Z)
    (h : ∀ p ∈ U', ∃ c, ∀ᶠ q in 𝓝 p, q ∈ U → f q = c) :
    ∃ g : X → Z, EqOn g f U ∧ ∀ p ∈ U', ∀ᶠ q in 𝓝 p, g q = g p := by
  classical
  set g : X → Z := fun p => if hp : p ∈ U' then (h p hp).choose else f p with hgdef
  -- the value at a point is the only one that the nearby points of the dense part allow
  have huniq : ∀ p ∈ U', ∀ c, (∀ᶠ q in 𝓝 p, q ∈ U → f q = c) → g p = c := fun p hp c hc => by
    obtain ⟨q, ⟨hq, hqc⟩, hqU⟩ :=
      mem_closure_iff_nhds.1 (hdense hp) _ ((h p hp).choose_spec.and hc)
    simp only [hgdef, dif_pos hp]
    exact (hq hqU).symm.trans (hqc hqU)
  refine ⟨g, fun p hpU => ?_, fun p hp => ?_⟩
  · obtain ⟨c, hc⟩ := h p (hsub hpU)
    rw [huniq p (hsub hpU) c hc]
    exact (hc.self_of_nhds hpU).symm
  · obtain ⟨c, hc⟩ := h p hp
    rw [huniq p hp c hc]
    filter_upwards [hc.eventually_nhds, hU'.mem_nhds hp] with q hq hqU' using huniq q hqU' c hq

/-- The closure of a level set on the dense part is that of the level set of the extension. -/
theorem closure_level_eq (hsub : U ⊆ U') (hdense : U' ⊆ closure U) {f g : X → Z}
    (heq : EqOn g f U) (hg : ∀ p ∈ U', ∀ᶠ q in 𝓝 p, g q = g p) (v : Z) :
    closure {q ∈ U | f q = v} = closure {q ∈ U' | g q = v} := by
  refine subset_antisymm (closure_mono fun q hq => ⟨hsub hq.1, (heq hq.1).trans hq.2⟩)
    (closure_minimal (fun p hp => ?_) isClosed_closure)
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨q, ⟨hqN, hqg⟩, hqU⟩ :=
    mem_closure_iff_nhds.1 (hdense hp.1) _ (inter_mem hN (hg p hp.1))
  exact ⟨q, hqN, hqU, (heq hqU).symm.trans ((hqg : g q = g p).trans hp.2)⟩

/-- A point at which the extension has another value is off the closure of a level set. -/
theorem notMem_closure_level {f g : X → Z}
    (heq : EqOn g f U) (hg : ∀ p ∈ U', ∀ᶠ q in 𝓝 p, g q = g p) {p : X} {v : Z}
    (hp : p ∈ U') (hv : g p ≠ v) : p ∉ closure {q ∈ U | f q = v} := fun hc => by
  obtain ⟨q, hqg, hqU, hqf⟩ := mem_closure_iff_nhds.1 hc _ (hg p hp)
  exact hv ((hqg : g q = g p).symm.trans ((heq hqU).trans hqf))

/-- The values of the extension lie where those of the function on the dense part lie. -/
theorem extend_mem_of_forall (hdense : U' ⊆ closure U) {f g : X → Z} {T : Set Z}
    (heq : EqOn g f U) (hg : ∀ p ∈ U', ∀ᶠ q in 𝓝 p, g q = g p) (hf : ∀ q ∈ U, f q ∈ T)
    {p : X} (hp : p ∈ U') : g p ∈ T := by
  obtain ⟨q, hqg, hqU⟩ := mem_closure_iff_nhds.1 (hdense hp) _ (hg p hp)
  rw [← (hqg : g q = g p), heq hqU]
  exact hf q hqU

end FloerAnalysis.BP
