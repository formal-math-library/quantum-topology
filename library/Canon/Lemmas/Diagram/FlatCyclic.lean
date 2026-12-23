/-
Cyclicity of the spaces of flat diagrams without ends under their dots.
-/
import Canon.Lemmas.Diagram.FlatWord
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Exact.Basic

/-!
# The space of a flat diagram without ends is cyclic over its dots

Give every flat word without ends a vector space with a set of operators, the dots at its points.
If exchanges of heights and zigzags carry dots to dots, and a bubble sits in an exact sequence of
two copies of the space of the word without it, whose dots it keeps and in which one dot goes
from the first copy onto the second, then one vector generates each space under its dots.  With
the dimension `2 ^ m` on `m` circles this gives the basis of the labellings.

## Main results

* `Diagram.FlatWord.exists_cyclic_vector`
* `Diagram.FlatWord.sq_eq_zero`: the dots square to zero.
* `Diagram.FlatWord.component_ne_zero`: the dot of a bubble beside a strand moves up.
-/

namespace Diagram.FlatWord

variable {K : Type*} [Ring K] {V : List (Bool × ℕ) → Type*} [∀ w, AddCommGroup (V w)]
  [∀ w, Module K (V w)]

/-- The vector `g` generates the space under the operators of `T`. -/
def IsCyclicVector {M : Type*} [AddCommGroup M] [Module K M] (T : Set (Module.End K M)) (g : M) :
    Prop :=
  ∀ S : Submodule K M, g ∈ S → (∀ y ∈ T, ∀ u ∈ S, y u ∈ S) → S = ⊤

/-- A surjection that carries operators to operators carries generating vectors to generating
vectors. -/
theorem IsCyclicVector.map {M M' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M']
    [Module K M'] {T : Set (Module.End K M)} {T' : Set (Module.End K M')} {g : M}
    (h : IsCyclicVector T g) (φ : M →ₗ[K] M') (hφ : Function.Surjective φ)
    (hT : ∀ y ∈ T, ∃ y' ∈ T', ∀ u, y' (φ u) = φ (y u)) : IsCyclicVector T' (φ g) := by
  intro S hg hS
  have htop := h (S.comap φ) hg fun y hy u hu => by
    obtain ⟨y', hy', he⟩ := hT y hy
    show φ (y u) ∈ S
    exact he u ▸ hS y' hy' _ hu
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨u, rfl⟩ := hφ v
  exact (htop.ge Submodule.mem_top : u ∈ S.comap φ)

/-- A vector that generates the space under combinations of some operators generates it under
these operators. -/
theorem IsCyclicVector.of_span {M : Type*} [AddCommGroup M] [Module K M] [SMulCommClass K K M]
    {T T' : Set (Module.End K M)} {g : M} (h : IsCyclicVector T g)
    (hT : ∀ y ∈ T, y ∈ Submodule.span K T') : IsCyclicVector T' g := by
  intro S hg hS
  refine h S hg fun y hy u hu => ?_
  replace hy := hT y hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact hS z hz u hu
  | zero => exact S.zero_mem
  | add a b _ _ ha hb => exact S.add_mem ha hb
  | smul r a _ ha => exact S.smul_mem r ha

/-- An extension of a cyclic space by itself is cyclic once one operator goes from the first copy
onto the second. -/
theorem IsCyclicVector.extension {M M' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M']
    [Module K M'] {T : Set (Module.End K M)} {T' : Set (Module.End K M')} {g : M}
    (h : IsCyclicVector T g) (ι : M →ₗ[K] M') (π : M' →ₗ[K] M) (hex : Function.Exact ι π)
    (hT : ∀ y ∈ T, ∃ y' ∈ T', ∀ u, y' (ι u) = ι (y u)) {b : Module.End K M'} (hb : b ∈ T')
    (honto : Function.Surjective fun u => π (b (ι u))) : IsCyclicVector T' (ι g) := by
  intro S hg hS
  have hι : ∀ u, ι u ∈ S := fun u => by
    have htop := h (S.comap ι) hg fun y hy u hu => by
      obtain ⟨y', hy', he⟩ := hT y hy
      show ι (y u) ∈ S
      exact he u ▸ hS y' hy' _ hu
    exact (htop.ge Submodule.mem_top : u ∈ S.comap ι)
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨u, hu⟩ := honto (π v)
  obtain ⟨z, hz⟩ := (hex _).1 (show π (v - b (ι u)) = 0 by
    rw [map_sub]
    exact sub_eq_zero.2 hu.symm)
  rw [← sub_add_cancel v (b (ι u)), ← hz]
  exact S.add_mem (hι z) (hS b hb _ (hι u))

/-- An operator that commutes with the others and has its square vanish on a generating vector
squares to zero. -/
theorem IsCyclicVector.sq_eq_zero {M : Type*} [AddCommGroup M] [Module K M]
    {T : Set (Module.End K M)} {g : M} (h : IsCyclicVector T g) {b : Module.End K M}
    (hcomm : ∀ y ∈ T, Commute y b) (hb : b (b g) = 0) : b * b = 0 := by
  have htop := h (LinearMap.ker (b * b)) hb fun y hy u hu => by
    show (b * b * y) u = 0
    rw [← ((hcomm y hy).mul_right (hcomm y hy)).eq]
    show y ((b * b) u) = 0
    rw [LinearMap.mem_ker.1 hu, map_zero]
  exact LinearMap.ext fun u => (htop.ge Submodule.mem_top : u ∈ LinearMap.ker (b * b))

/-- Operators carried by a surjection from operators of square zero square to zero. -/
theorem sq_eq_zero_of_surjective {M M' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M']
    [Module K M'] {T : Set (Module.End K M)} (hT : ∀ y ∈ T, y * y = 0) (φ : M →ₗ[K] M')
    (hφ : Function.Surjective φ) {b : Module.End K M'}
    (hb : ∃ y ∈ T, ∀ u, b (φ u) = φ (y u)) : b * b = 0 := by
  obtain ⟨y, hy, he⟩ := hb
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := hφ v
  show b (b (φ u)) = 0
  rw [he, he, show y (y u) = (y * y) u from rfl, hT y hy, LinearMap.zero_apply, map_zero]

/-- **The dot of a bubble beside a strand moves up.**  Let `a'` be the dot `a` of the strand on the
space with the bubble and `b` that of the bubble.  If every vector upstairs lifts to one killed by
`a' + b` and to one killed by `a' - b`, as the two crossings of the bubble with the strand show by
their curls, then `b` has a component from the lower copy to the upper one. -/
theorem component_ne_zero {M M' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M']
    [Module K M'] (ι : M →ₗ[K] M') (π : M' →ₗ[K] M) (hex : Function.Exact ι π)
    {a : Module.End K M} {a' b : Module.End K M'} (ha : ∀ v, π (a' v) = a (π v))
    (hsum : ∀ g, ∃ v, π v = g ∧ a' v + b v = 0) (hdiff : ∀ g, ∃ v, π v = g ∧ a' v = b v)
    {g : M} (hg : a g + a g ≠ 0) : π ∘ₗ b ∘ₗ ι ≠ 0 := by
  intro h
  obtain ⟨v, hv, hv'⟩ := hsum g
  obtain ⟨v', hw, hw'⟩ := hdiff g
  obtain ⟨u, hu⟩ := (hex (v' - v)).1 (by rw [map_sub, hv, hw, sub_self])
  have h0 : π (b (v' - v)) = 0 := hu ▸ LinearMap.congr_fun h u
  rw [map_sub, map_sub, ← hw', eq_neg_of_add_eq_zero_right hv', map_neg, sub_neg_eq_add, ha, ha,
    hv, hw] at h0
  exact hg h0

/-- The lifts killed by a sum come from a map onto the space downstairs that is bijective on the
lower copy and kills only what the sum kills. -/
theorem exists_lift_of_ker_le {M M' N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M']
    [Module K M'] [AddCommGroup N] [Module K N] (ι : M →ₗ[K] M') (π : M' →ₗ[K] M)
    (hex : Function.Exact ι π) (hπ : Function.Surjective π) (u : M' →ₗ[K] N)
    (hu : Function.Surjective (u ∘ₗ ι)) {c : Module.End K M'}
    (hker : LinearMap.ker u ≤ LinearMap.ker c) (g : M) : ∃ v, π v = g ∧ c v = 0 := by
  obtain ⟨v₀, rfl⟩ := hπ g
  obtain ⟨z, hz⟩ := hu (u v₀)
  refine ⟨v₀ - ι z, by rw [map_sub, hex.apply_apply_eq_zero, sub_zero],
    LinearMap.mem_ker.1 (hker (LinearMap.mem_ker.2 ?_))⟩
  rw [map_sub]
  exact sub_eq_zero.2 hz.symm

/-- **The dots of a flat word without ends square to zero.**  Every dot after an exchange of
heights or a zigzag comes from one before, and every dot after a bubble has square zero or that
of one which comes from before. -/
theorem sq_eq_zero (T : ∀ w, Set (Module.End K (V w)))
    (hcomm : ∀ w, IsPath 0 w 0 → ∀ y ∈ T w, ∀ y' ∈ T w, Commute y y')
    (nil : ∀ y ∈ T [], y * y = 0)
    (exchange : ∀ (A C : List (Bool × ℕ)) (i j : ℕ),
      IsPath 0 (A ++ ([(true, i), (false, j)] ++ C)) 0 →
        (j ≤ i → ∃ e : V (A ++ ([(true, i), (false, j)] ++ C)) →ₗ[K]
            V (A ++ ([(false, j), (true, i + 2)] ++ C)), Function.Surjective e ∧
          ∀ y' ∈ T _, ∃ y ∈ T _, ∀ u, y' (e u) = e (y u)) ∧
        (i ≤ j → ∃ e : V (A ++ ([(true, i), (false, j)] ++ C)) →ₗ[K]
            V (A ++ ([(false, j + 2), (true, i)] ++ C)), Function.Surjective e ∧
          ∀ y' ∈ T _, ∃ y ∈ T _, ∀ u, y' (e u) = e (y u)))
    (zigzag : ∀ (A C : List (Bool × ℕ)) (j : ℕ), IsPath 0 (A ++ C) 0 →
      (IsPath 0 (A ++ ([(false, j), (true, j + 1)] ++ C)) 0 →
        ∃ e : V (A ++ C) →ₗ[K] V (A ++ ([(false, j), (true, j + 1)] ++ C)),
          Function.Surjective e ∧ ∀ y' ∈ T _, ∃ y ∈ T _, ∀ u, y' (e u) = e (y u)) ∧
      (IsPath 0 (A ++ ([(false, j + 1), (true, j)] ++ C)) 0 →
        ∃ e : V (A ++ C) →ₗ[K] V (A ++ ([(false, j + 1), (true, j)] ++ C)),
          Function.Surjective e ∧ ∀ y' ∈ T _, ∃ y ∈ T _, ∀ u, y' (e u) = e (y u)))
    (circle : ∀ (A C : List (Bool × ℕ)) (j : ℕ), IsPath 0 (A ++ C) 0 →
      IsPath 0 (A ++ ([(false, j), (true, j)] ++ C)) 0 →
        ∃ ι : V (A ++ C) →ₗ[K] V (A ++ ([(false, j), (true, j)] ++ C)),
          (∃ g, IsCyclicVector (T (A ++ ([(false, j), (true, j)] ++ C))) (ι g)) ∧
          ∀ b ∈ T _, b * b = 0 ∨
            ∃ b' ∈ T _, b' * b' = b * b ∧ ∃ y ∈ T _, ∀ u, b' (ι u) = ι (y u))
    {w : List (Bool × ℕ)} (hw : IsPath 0 w 0) : ∀ y ∈ T w, y * y = 0 := by
  refine induction_on_closed (P := fun w => ∀ y ∈ T w, y * y = 0) nil
    (fun A C i j h hV => ⟨fun hji _ => ?_, fun hij _ => ?_⟩)
    (fun A C j h hV => ⟨fun h' => ?_, fun h' => ?_⟩) (fun A C j h hV h' b hb => ?_) hw
  · obtain ⟨e, he, hT⟩ := (exchange A C i j h).1 hji
    exact fun b hb => sq_eq_zero_of_surjective hV e he (hT b hb)
  · obtain ⟨e, he, hT⟩ := (exchange A C i j h).2 hij
    exact fun b hb => sq_eq_zero_of_surjective hV e he (hT b hb)
  · obtain ⟨e, he, hT⟩ := (zigzag A C j h).1 h'
    exact fun b hb => sq_eq_zero_of_surjective hV e he (hT b hb)
  · obtain ⟨e, he, hT⟩ := (zigzag A C j h).2 h'
    exact fun b hb => sq_eq_zero_of_surjective hV e he (hT b hb)
  · obtain ⟨ι, ⟨g, hg⟩, hT⟩ := circle A C j h h'
    obtain h0 | ⟨b', hb', he, y, hy, hι⟩ := hT b hb
    · exact h0
    rw [← he]
    refine hg.sq_eq_zero (fun z hz => hcomm _ h' z hz b' hb') ?_
    rw [hι, hι, show y (y g) = (y * y) g from rfl, hV y hy, LinearMap.zero_apply, map_zero]

/-- **The space of a flat word without ends is cyclic over its dots.** -/
theorem exists_cyclic_vector (T : ∀ w, Set (Module.End K (V w)))
    (nil : ∃ g : V [], Submodule.span K {g} = ⊤)
    (exchange : ∀ (A C : List (Bool × ℕ)) (i j : ℕ),
      IsPath 0 (A ++ ([(true, i), (false, j)] ++ C)) 0 →
        (j ≤ i → ∃ e : V (A ++ ([(true, i), (false, j)] ++ C)) →ₗ[K]
            V (A ++ ([(false, j), (true, i + 2)] ++ C)), Function.Surjective e ∧
          ∀ y ∈ T _, ∃ y' ∈ T _, ∀ u, y' (e u) = e (y u)) ∧
        (i ≤ j → ∃ e : V (A ++ ([(true, i), (false, j)] ++ C)) →ₗ[K]
            V (A ++ ([(false, j + 2), (true, i)] ++ C)), Function.Surjective e ∧
          ∀ y ∈ T _, ∃ y' ∈ T _, ∀ u, y' (e u) = e (y u)))
    (zigzag : ∀ (A C : List (Bool × ℕ)) (j : ℕ), IsPath 0 (A ++ C) 0 →
      (IsPath 0 (A ++ ([(false, j), (true, j + 1)] ++ C)) 0 →
        ∃ e : V (A ++ C) →ₗ[K] V (A ++ ([(false, j), (true, j + 1)] ++ C)),
          Function.Surjective e ∧ ∀ y ∈ T _, ∃ y' ∈ T _, ∀ u, y' (e u) = e (y u)) ∧
      (IsPath 0 (A ++ ([(false, j + 1), (true, j)] ++ C)) 0 →
        ∃ e : V (A ++ C) →ₗ[K] V (A ++ ([(false, j + 1), (true, j)] ++ C)),
          Function.Surjective e ∧ ∀ y ∈ T _, ∃ y' ∈ T _, ∀ u, y' (e u) = e (y u)))
    (circle : ∀ (A C : List (Bool × ℕ)) (j : ℕ), IsPath 0 (A ++ C) 0 →
      IsPath 0 (A ++ ([(false, j), (true, j)] ++ C)) 0 →
        ∃ (ι : V (A ++ C) →ₗ[K] V (A ++ ([(false, j), (true, j)] ++ C)))
          (π : V (A ++ ([(false, j), (true, j)] ++ C)) →ₗ[K] V (A ++ C)), Function.Exact ι π ∧
          (∀ y ∈ T _, ∃ y' ∈ T _, ∀ u, y' (ι u) = ι (y u)) ∧
          ∃ b ∈ T _, Function.Surjective fun u => π (b (ι u)))
    {w : List (Bool × ℕ)} (hw : IsPath 0 w 0) : ∃ g : V w, IsCyclicVector (T w) g := by
  refine induction_on_closed (P := fun w => ∃ g : V w, IsCyclicVector (T w) g) ?_
    (fun A C i j h hV => ⟨fun hji _ => ?_, fun hij _ => ?_⟩)
    (fun A C j h hV => ⟨fun h' => ?_, fun h' => ?_⟩) (fun A C j h hV h' => ?_) hw
  · obtain ⟨g, hg⟩ := nil
    exact ⟨g, fun S hS _ => eq_top_iff.2 (hg ▸ Submodule.span_le.2 (by simpa using hS))⟩
  · obtain ⟨e, he, hT⟩ := (exchange A C i j h).1 hji
    exact hV.elim fun g hg => ⟨e g, hg.map e he hT⟩
  · obtain ⟨e, he, hT⟩ := (exchange A C i j h).2 hij
    exact hV.elim fun g hg => ⟨e g, hg.map e he hT⟩
  · obtain ⟨e, he, hT⟩ := (zigzag A C j h).1 h'
    exact hV.elim fun g hg => ⟨e g, hg.map e he hT⟩
  · obtain ⟨e, he, hT⟩ := (zigzag A C j h).2 h'
    exact hV.elim fun g hg => ⟨e g, hg.map e he hT⟩
  · obtain ⟨ι, π, hex, hT, b, hb, honto⟩ := circle A C j h h'
    exact hV.elim fun g hg => ⟨ι g, hg.extension ι π hex hT hb honto⟩

end Diagram.FlatWord
