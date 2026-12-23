/-
The crossing cocycle is universal among the cocycles that are trivial about the walls.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CrossingWord
import Mathlib.Tactic.Group

/-!
# Universality of the crossing cocycle

A local cocycle on a space with walls is carried along the neighbourhood of each wall, whose two
sides are connected, and along the complement of the walls; so it is a potential times a
homomorphic image of the crossing cocycle, and every map which kills the crossing cocycle kills
it. For a cut system of a surface with two basepoints, joined by an arc off the system, this says
that the kernel of the system is the normal closure of its curves.

## Main results

* `FloerAnalysis.Walls.exists_factor`: the factorisation.
* `FloerAnalysis.Walls.exists_follows_of_follows`: maps killing the crossing cocycle kill every
  such cocycle.
-/

open Set Filter Topology

noncomputable section

namespace FloerAnalysis

namespace Walls

open IsLocalCocycle

variable {X ι G : Type*} [TopologicalSpace X] [Group G] (W : Walls X ι) {φ : X → X → G}

/-- The complement of all walls. -/
def free : Set X := {x | ∀ i, x ∉ W.wall i}

/-- The complement of all walls is open. -/
theorem isOpen_free : IsOpen W.free := by
  convert W.isClosed_wall.isOpen_compl using 1
  ext x
  simp [free, wall]

variable {W}

/-- Two functions which follow a cocycle on an open set differ by a constant on each of its
connected parts. -/
theorem exists_eq_mul_const {U : Set X} {k u : X → G}
    (hk : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, k x = φ x y * k y)
    (hu : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, u x = φ x y * u y) {S : Set X} (hS : IsPreconnected S)
    (hSU : S ⊆ U) : ∃ a, ∀ x ∈ S, u x = k x * a := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, fun x hx => absurd hx (notMem_empty x)⟩
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hlc : IsLocallyConstant fun r : S => (k r)⁻¹ * u r :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun r => by
      refine (continuous_subtype_val.tendsto r).eventually
        (p := fun y => (k y)⁻¹ * u y = (k r)⁻¹ * u r) ?_
      filter_upwards [hk r (hSU r.2), hu r (hSU r.2)] with y h h'
      rw [h, h']
      group
  exact ⟨(k x₀)⁻¹ * u x₀, fun x hx => by
    have h : (k x)⁻¹ * u x = (k x₀)⁻¹ * u x₀ :=
      hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₀, hx₀⟩
    rw [← h, mul_inv_cancel_left]⟩

/-- **Universality.** A cocycle with a potential on the neighbourhood of each wall and on the
complement of the walls is, up to a potential, the image of the crossing cocycle under a
homomorphism. -/
theorem exists_factor
    (hneg : ∀ i, IsPreconnected {x ∈ W.nbhd i | W.coord i x < 0})
    (hpos : ∀ i, IsPreconnected {x ∈ W.nbhd i | 0 < W.coord i x}) {u : X → G}
    (hu : ∀ x ∈ W.free, ∀ᶠ y in 𝓝 x, u x = φ x y * u y) {k : ι → X → G}
    (hk : ∀ i, ∀ x ∈ W.nbhd i, ∀ᶠ y in 𝓝 x, k i x = φ x y * k i y) :
    ∃ (h : FreeGroup ι →* G) (w : X → G),
      ∀ x, ∀ᶠ y in 𝓝 x, φ x y * w y = w x * h (W.cocycle x y) := by
  classical
  have hsub : ∀ i, {x ∈ W.nbhd i | W.coord i x < 0} ⊆ W.nbhd i ∩ W.free ∧
      {x ∈ W.nbhd i | 0 < W.coord i x} ⊆ W.nbhd i ∩ W.free := fun i => by
    refine ⟨fun x hx => ⟨hx.1, fun j hj => ?_⟩, fun x hx => ⟨hx.1, fun j hj => ?_⟩⟩ <;>
      obtain rfl := W.index_eq hx.1 hj.1 <;> have := hx.2 <;> rw [hj.2] at this <;>
      exact lt_irrefl _ this
  choose a ha using fun i => exists_eq_mul_const
    (U := W.nbhd i ∩ W.free) (fun x hx => hk i x hx.1) (fun x hx => hu x hx.2) (hneg i) (hsub i).1
  choose b hb using fun i => exists_eq_mul_const
    (U := W.nbhd i ∩ W.free) (fun x hx => hk i x hx.1) (fun x hx => hu x hx.2) (hpos i) (hsub i).2
  let w : X → G := fun x => if h : ∃ i, x ∈ W.wall i then k h.choose x * b h.choose else u x
  have hwall : ∀ {i x}, x ∈ W.wall i → w x = k i x * b i := fun {i x} hx => by
    have h : ∃ j, x ∈ W.wall j := ⟨i, hx⟩
    simp only [w, dif_pos h, W.index_eq h.choose_spec.1 hx.1]
  have hfree : ∀ {x}, x ∈ W.free → w x = u x := fun {x} hx => dif_neg (not_exists.2 hx)
  refine ⟨FreeGroup.lift fun i => (a i)⁻¹ * b i, w, fun x => ?_⟩
  by_cases hx : x ∈ W.free
  · filter_upwards [hu x hx, W.eventually_cocycle_eq_one hx, W.isOpen_free.mem_nhds hx]
      with y h h1 hy
    rw [hfree hx, hfree hy, h1, map_one, mul_one, h]
  · simp only [free, mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨i, hi⟩ := hx
    filter_upwards [hk i x hi.1, (W.isOpen_nbhd i).mem_nhds hi.1] with y h hy
    rw [W.cocycle_eq hi.1 hy, map_zpow, FreeGroup.lift_apply_of, hwall hi]
    have hsx : W.side i x = 1 := by simp [side, hi.2]
    rcases lt_trichotomy (W.coord i y) 0 with hc | hc | hc
    · rw [hfree ((hsub i).1 ⟨hy, hc⟩).2, ha i y ⟨hy, hc⟩, hsx,
        show W.side i y = 0 by simp [side, hc], h]
      group
    · rw [hwall ⟨hy, hc⟩, hsx, show W.side i y = 1 by simp [side, hc], h]
      group
    · rw [hfree ((hsub i).2 ⟨hy, hc⟩).2, hb i y ⟨hy, hc⟩, hsx,
        show W.side i y = 1 by simp [side, hc.le.not_gt], h]
      group

/-- **Kernels.** A map along which the crossing cocycle can be followed follows every cocycle
with potentials about the walls and off them. -/
theorem exists_follows_of_follows
    (hneg : ∀ i, IsPreconnected {x ∈ W.nbhd i | W.coord i x < 0})
    (hpos : ∀ i, IsPreconnected {x ∈ W.nbhd i | 0 < W.coord i x}) {u : X → G}
    (hu : ∀ x ∈ W.free, ∀ᶠ y in 𝓝 x, u x = φ x y * u y) {k : ι → X → G}
    (hk : ∀ i, ∀ x ∈ W.nbhd i, ∀ᶠ y in 𝓝 x, k i x = φ x y * k i y)
    {Z : Type*} [TopologicalSpace Z] {f : Z → X} (hf : Continuous f) {ν : Z → FreeGroup ι}
    (hν : Follows W.cocycle f ν) : ∃ μ : Z → G, Follows φ f μ := by
  obtain ⟨h, w, hw⟩ := exists_factor hneg hpos hu hk
  refine ⟨fun z => w (f z) * h (ν z), fun z => ?_⟩
  filter_upwards [hν z, (hf.tendsto z).eventually (hw (f z))] with z' hz hz'
  rw [hz, smul_eq_mul, smul_eq_mul, map_mul, ← mul_assoc, ← hz', mul_assoc]

end Walls

end FloerAnalysis

end
