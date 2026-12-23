/-
Tests for closures of braids in the 3-sphere.
-/
import Canon.Braid.LabelledClosure
import Canon.Export.FiniteType.FramedBraidClosure
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Export.FiniteType.BlackboardClosure
import Canon.Lemmas.FurtherNotions.BraidClosure.LinkingNumbers
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.QuantumInvariant.ClosureSurgery

/-!
# Tests for closures of braids in the 3-sphere

The component map, existence for every braid, uniqueness and invariance under isotopy, conjugation
and stabilisation, the unknot, the figure-eight knot, the torus knots and non-examples, the linking
numbers of the components, the link with the closure in space and with the labelled closure, and the
framings that a closure can carry, among them the blackboard framing, which on several components
counts only the crossings of each with itself.
-/

namespace Export.FramedBraidClosureSanity

open scoped Manifold
open Metric (sphere)

open Braid Braid.BraidGroup

variable {n m : ℕ} {β : BraidGroup n} {g : Fin n → Fin m}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- Two positions lie on one component exactly when they lie in one cycle. -/
theorem apply_eq_iff (h : IsBraidClosureThrough β g L) (p q : Fin n) :
    g p = g q ↔ (toPerm n β).SameCycle p q :=
  FurtherNotions.BraidClosure.apply_eq_iff h p q

/-- Every component passes through some position. -/
theorem surjective (h : IsBraidClosureThrough β g L) : Function.Surjective g :=
  (FurtherNotions.BraidClosure.exists_isBraidClosureThrough_iff.1 ⟨L, h⟩).1

/-- Every braid has a closure in the 3-sphere. -/
theorem exists_closure (β : BraidGroup n) :
    ∃ (m : ℕ) (g : Fin n → Fin m) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      IsBraidClosureThrough β g L := by
  obtain ⟨x, rfl⟩ := mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  have hf := ClosedBraid.existsUnique_sameCycle_cycleMin (strandPerm w)
  choose g hg using fun k => (hf k).exists
  exact ⟨_, g, _, w, _, _, rfl, ClosedBraid.isClosedBraidFrom_closedBraid w _ hf,
    Knot.Link.IsotopicB.refl _,
    fun p => (FurtherNotions.BraidClosure.sameCycle_strandPerm_iff rfl _ _).1 (hg p)⟩

/-- Closures are invariant under isotopy. -/
theorem of_isotopic (h : IsBraidClosureThrough β g L)
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hiso : L'.IsotopicB L) : IsBraidClosureThrough β g L' :=
  FurtherNotions.BraidClosure.isBraidClosureThrough_of_isotopicB h hiso

/-- A braid has one closure with given components through the positions, up to isotopy component by
component. -/
theorem isotopicB (h : IsBraidClosureThrough β g L)
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h' : IsBraidClosureThrough β g L') : L.IsotopicB L' :=
  FurtherNotions.BraidClosure.isotopicB_of_isBraidClosureThrough h h'

/-- Conjugate braids have the same closures, the positions moved by the permutation. -/
theorem conj_iff (α : BraidGroup n) :
    IsBraidClosureThrough (α⁻¹ * β * α) (g ∘ toPerm n α) L ↔ IsBraidClosureThrough β g L :=
  FurtherNotions.BraidClosure.isBraidClosureThrough_conj_iff α

/-- A stabilised braid has the closures of the braid, the new position on the component of the last
old one. -/
theorem stabilise_iff {i : Fin n} (hi : i.val + 1 = n) (b : Bool) :
    IsBraidClosureThrough (inclSucc n β * (if b then σ (n := n + 1) i else (σ (n := n + 1) i)⁻¹))
      (Fin.snoc (α := fun _ => Fin m) g (g i)) L ↔ IsBraidClosureThrough β g L :=
  FurtherNotions.BraidClosure.isBraidClosureThrough_stabilise_iff hi b

/-- The closures of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands are the figure-eight knots. -/
theorem figureEight_iff {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsBraidClosureThrough (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : BraidGroup 3) (fun _ => 0) L ↔
      L.IsotopicB Knot.figureEight.toSphere :=
  FurtherNotions.BraidClosure.isBraidClosureThrough_figureEight_iff

/-- The closures of the torus braid on `p` strands with `q` twists are the torus knots. -/
theorem torusKnot_iff {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) (h : Int.gcd q p = 1)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsBraidClosureThrough (torusBraid p q) (fun _ => 0) L ↔ L.IsotopicB (Knot.torusKnot q p h) :=
  FurtherNotions.BraidClosure.isBraidClosureThrough_torusKnot_iff hp hq h

/-- The crossings of two components of a closure count twice their linking number. -/
theorem crossingCount_eq (h : IsBraidClosureThrough β g L) {p q : Fin n} (hpq : g p ≠ g q) :
    crossingCount β g s(g p, g q) = 2 * L.sphereLinkingNumber (g p) (g q) :=
  FurtherNotions.BraidClosure.crossingCount_eq_two_mul_sphereLinkingNumber h hpq

/-- Of a link in space whose components are named, the closures in the 3-sphere are those of the
braids that it closes in space. -/
theorem exists_iff_isClosure (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    (∃ g : Fin n → Fin m, IsBraidClosureThrough β g K.toSphere) ↔ IsClosure β K := by
  constructor
  · rintro ⟨g, w, f, L₀, hw, hL₀, hi, -⟩
    exact ⟨w, L₀, hw, ⟨f, hL₀⟩, (Knot.Link.isotopic_toSphere_iff.1 hi).symm⟩
  · rintro ⟨w, L₀, hw, ⟨f, hL₀⟩, hi⟩
    choose g hg using fun k => (hL₀.1 k).exists
    exact ⟨g, w, f, L₀, hw, hL₀, hi.symm.toSphere,
      fun p => (FurtherNotions.BraidClosure.sameCycle_strandPerm_iff hw _ _).1 (hg p)⟩

/-- The unknot closes the trivial braid on one strand. -/
theorem unknot : IsBraidClosureThrough (1 : BraidGroup 1) id Knot.unknot.toSphere := by
  obtain ⟨f, hf⟩ := ClosedBraid.isClosedBraid_nil_unknot
  exact ⟨[], f, Knot.unknot, map_one (mk 1), hf, Knot.Link.IsotopicB.refl _,
    fun p => by rw [Subsingleton.elim (f (id p)) p]⟩

/-- The left trefoil closes no trivial braid on one strand. -/
theorem not_leftTrefoil :
    ¬ IsBraidClosureThrough (1 : BraidGroup 1) id Knot.leftTrefoil.toSphere := by
  rintro ⟨w, f, L₀, -, hf, hiso, -⟩
  obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun l _ => l.1.elim0
  obtain ⟨g, hg⟩ := ClosedBraid.isClosedBraid_nil_unknot
  rw [show f = g from funext fun _ => Subsingleton.elim _ _] at hf
  rw [show L₀ = Knot.unknot from Knot.Link.ext fun c t => (hf.2 c t).trans (hg.2 c t).symm] at hiso
  exact Knot.not_isotopic_leftTrefoil_unknot (Knot.Link.isotopic_toSphere_iff.1 hiso)

/-- Two straight strands cannot be closed with both positions on one component. -/
theorem not_one_component
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) :
    ¬ IsBraidClosureThrough (1 : BraidGroup 2) (fun _ => 0) L := by
  intro h
  have h' := (apply_eq_iff h 0 1).1 rfl
  rw [map_one, Equiv.Perm.sameCycle_one] at h'
  exact absurd h' (by decide)

/-- The closure of one crossing of two strands is connected. -/
theorem apply_eq_of_crossing {g : Fin 2 → Fin m}
    (h : IsBraidClosureThrough (σ (n := 2) 0) g L) : g 0 = g 1 :=
  (apply_eq_iff h 0 1).2 ⟨1, by simp [toPerm_σ, adjSwap]⟩

/-- A positive full twist closes to a link with linking number `1`. -/
theorem linkingNumber_hopf (g : Fin 2 → Fin 2)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h : IsBraidClosureThrough (mk 2 (FreeGroup.mk [(0, true), (0, true)])) g L) :
    L.sphereLinkingNumber 0 1 = 1 := by
  obtain ⟨w, f, L₀, hw, hL₀, hi, -⟩ := h
  obtain ⟨L₁, ⟨f₁, hf₁⟩, h₁⟩ := IsClosedBraid.exists_isotopic_of_mk_eq hw ⟨f, hL₀⟩
  rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hi 0 1, h₁.linkingNumber_eq 0 1,
    ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hf₁ (by decide)]
  have hne : ¬ (strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).SameCycle
      (f₁ 0) (f₁ 1) := fun hc =>
    absurd ((hf₁.1 (f₁ 1)).unique hc (Equiv.Perm.SameCycle.refl _ _)) (by decide)
  generalize f₁ 0 = a, f₁ 1 = b at hne ⊢
  revert a b
  decide

/-- A negative full twist closes to a link with linking number `-1`. -/
theorem linkingNumber_hopf_negative (g : Fin 2 → Fin 2)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h : IsBraidClosureThrough (mk 2 (FreeGroup.mk [(0, false), (0, false)])) g L) :
    L.sphereLinkingNumber 0 1 = -1 := by
  obtain ⟨w, f, L₀, hw, hL₀, hi, -⟩ := h
  obtain ⟨L₁, ⟨f₁, hf₁⟩, h₁⟩ := IsClosedBraid.exists_isotopic_of_mk_eq hw ⟨f, hL₀⟩
  rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hi 0 1, h₁.linkingNumber_eq 0 1,
    ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hf₁ (by decide)]
  have hne : ¬ (strandPerm ([(0, false), (0, false)] : List (Fin (2 - 1) × Bool))).SameCycle
      (f₁ 0) (f₁ 1) := fun hc =>
    absurd ((hf₁.1 (f₁ 1)).unique hc (Equiv.Perm.SameCycle.refl _ _)) (by decide)
  generalize f₁ 0 = a, f₁ 1 = b at hne ⊢
  revert a b
  decide

/-- The integers that a closure can carry at the positions are those constant on the cycles. -/
theorem exists_framed_iff_constant (β : BraidGroup n) (φ : Fin n → ℤ) :
    (∃ (m : ℕ) (g : Fin n → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      IsBraidClosureThrough β g L.toLink ∧ ∀ p, L.framing (g p) = φ p) ↔
      ∀ p q, (toPerm n β).SameCycle p q → φ p = φ q := by
  constructor
  · rintro ⟨m, g, L, h, hφ⟩ p q hpq
    rw [← hφ p, ← hφ q, (apply_eq_iff h p q).2 hpq]
  · intro hφ
    obtain ⟨m, g, L, h⟩ := exists_closure β
    choose p hp using surjective h
    exact ⟨m, g, ⟨L, fun c => φ (p c)⟩, h,
      fun q => hφ _ _ ((apply_eq_iff h _ _).1 (hp (g q)))⟩

/-- Forgetting the component map gives the image of a labelled closure of a word of the braid. -/
theorem exists_isLabelledClosure (h : IsBraidClosureThrough β g L) :
    ∃ (w : List (Fin (n - 1) × Bool)) (f : Fin m → Fin n)
      (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      mk n (FreeGroup.mk w) = β ∧ IsLabelledClosure w f K ∧ L.IsotopicB K.toSphere := by
  obtain ⟨w, f, L₀, hw, hL₀, hi, -⟩ := h
  exact ⟨w, f, L₀, hw, ⟨L₀, hL₀, Knot.Link.IsotopicB.refl _⟩, hi⟩

/-- The Hopf link carries any two integers: the positive full twist on two strands has a closure
framed `a` and `b`. -/
theorem exists_hopf (a b : ℤ) :
    ∃ (m : ℕ) (g : Fin 2 → Fin m)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      IsBraidClosureThrough (σ (n := 2) 0 * σ 0) g L.toLink ∧
        ∀ p, L.framing (g p) = ![a, b] p := by
  rw [exists_framed_iff_constant]
  intro p q h
  rw [show toPerm 2 (σ (n := 2) 0 * σ 0) = 1 by
    rw [map_mul, toPerm_σ]; exact Equiv.swap_mul_self _ _, Equiv.Perm.sameCycle_one] at h
  rw [h]

/-- Framed by the writhes, the closure of a braid is exactly the closure of one of its words with
the blackboard framing. -/
theorem writhe_iff_blackboard
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (∃ g : Fin n → Fin m, IsFramedBraidClosure β g L) ↔
      ∃ (w : List (Fin (n - 1) × Bool)) (e : Fin m → ReshetikhinTuraev.Component w),
        mk n (FreeGroup.mk w) = β ∧ IsFramedClosure w L e := by
  refine ⟨fun ⟨g, h⟩ => h.exists_isFramedClosure, fun ⟨w, e, hw, h⟩ => ?_⟩
  subst hw
  exact exists_isFramedBraidClosure_of_isFramedClosure h

/-- The closure of one crossing of two strands is an unknot whose blackboard framing is `1`. -/
theorem framing_kink {g : Fin 2 → Fin m}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsFramedBraidClosure (σ (n := 2) 0) g L) : L.framing (g 0) = 1 := by
  rw [h.2 0, show σ (n := 2) 0 = mk 2 (FreeGroup.mk [(0, true)]) from (mk_of 0).symm,
    crossingCount_mk_eq, weightedExponent_cons, weightedExponent_nil]
  simp [apply_eq_of_crossing h.1]

/-- Drawn as the closure of `q` twists on `p` strands a torus knot has the blackboard framing
`q (p - 1)`. -/
theorem framing_torusKnot {p q : ℕ} (hp : 0 < p)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsFramedBraidClosure (torusBraid p q) (fun _ => 0) L) :
    L.framing 0 = q * (p - 1 : ℕ) :=
  FurtherNotions.BraidClosure.framing_torusKnot hp h

/-- Drawn as the closure of two crossings of two strands the Hopf link has the blackboard framings
`0`, both crossings being between its components. -/
theorem framing_hopf {g : Fin 2 → Fin m}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsFramedBraidClosure (σ (n := 2) 0 * σ 0) g L) (p : Fin 2) : L.framing (g p) = 0 :=
  FurtherNotions.BraidClosure.framing_hopf h p

/-- Every braid has a framed closure. -/
theorem exists_framedClosure (β : BraidGroup n) :
    ∃ (m : ℕ) (g : Fin n → Fin m)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      IsFramedBraidClosure β g L := by
  obtain ⟨m, g, L, h⟩ := exists_closure β
  exact ⟨m, g, ⟨L, fun c => crossingCount β g s(c, c)⟩, h, fun _ => rfl⟩

/-- The unknot framed `0` is no framed closure of one crossing of two strands. -/
theorem not_zero_of_blackboard_kink {g : Fin 2 → Fin m}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hL : ∀ c, L.framing c = 0) : ¬ IsFramedBraidClosure (σ (n := 2) 0) g L := fun h =>
  one_ne_zero ((framing_kink h).symm.trans (hL _))

end Export.FramedBraidClosureSanity
