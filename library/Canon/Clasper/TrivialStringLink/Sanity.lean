/-
Tests of `Clasper.StringLink.IsTrivial`: the vertical arcs over distinct interior points of a
surface with boundary and the trivial string knot in the thickened disc as examples, a braid
making a full turn as a non-example, the arcs staying over their points, existence exactly over
distinct interior points, the carrier, and the behaviour under composition.
-/
import Canon.Clasper.TrivialStringLink
import Canon.Clasper.StringLink.Sanity
import Canon.Lemmas.Clasper.VerticalLink
import Canon.Lemmas.Clasper.TurnBraid
import Canon.Manifold.Models.ClosedBall

namespace Clasper.TrivialStringLinkSanity

open scoped Manifold ContDiff
open Set Clasper.StringLinkSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-! ### Examples -/

/-- The vertical arcs over distinct interior points of a Hausdorff smooth manifold of finite
dimension, which may have a boundary, form the trivial string link. -/
theorem isTrivial_verticalLink [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    (x : Fin n → S) (hx : Function.Injective x) (hint : ∀ i, x i ∈ I.interior S) :
    StringLink.IsTrivial (I := I) (x := x) (verticalLink x hx hint) := by
  intro i
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, mem_univ _⟩
  · rintro ⟨hq, -⟩
    exact ⟨q.2, Prod.ext hq.symm rfl⟩

/-- The trivial string knot in the thickened disc: over the centre of the closed unit disc there
is a string link on one string whose arc is the vertical arc over the centre. -/
theorem exists_isTrivial_closedBall :
    ∃ γ : StringLink (𝓡∂ 2) (fun _ : Fin 1 => Manifold.ClosedBall.mk (n := 2) 0 (by simp)),
      γ.IsTrivial ∧ ∀ t, γ.arc 0 t = (Manifold.ClosedBall.mk (n := 2) 0 (by simp), t) := by
  have hint : ∀ _ : Fin 1, Manifold.ClosedBall.mk (n := 2) 0 (by simp) ∈
      (𝓡∂ 2).interior (Manifold.ClosedBall 2) := by
    intro _
    rw [Manifold.ClosedBall.interior_eq]
    show ‖(Manifold.ClosedBall.mk (n := 2) 0 (by simp)).val‖ < 1
    simp
  exact ⟨verticalLink _ (Function.injective_of_subsingleton _) hint,
    isTrivial_verticalLink _ _ hint, fun _ => rfl⟩

/-- The trivial string link on two strings in the thickened plane over the points `-1` and `1`
is the braid that makes no turn. -/
theorem isTrivial_turnBraid_zero :
    StringLink.IsTrivial (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid 0) := by
  intro i
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, mem_univ _⟩
    show turnPath (stepAngle 0) i t = basePoints i
    exact turnPath_stepAngle_zero i t
  · rintro ⟨hq, -⟩
    refine ⟨q.2, Prod.ext ?_ rfl⟩
    show turnPath (stepAngle 0) i q.2 = q.1
    rw [turnPath_stepAngle_zero]
    exact hq.symm

/-- A string link on no strings is trivial. -/
theorem isTrivial_zero (x : Fin 0 → S) (γ : StringLink I x) : γ.IsTrivial :=
  fun i => i.elim0

/-! ### The arcs stay over their points -/

/-- The heights reached by an arc of a string link fill the interval `[0, 1]`. -/
theorem exists_arc_snd_eq {x : Fin n → S} (γ : StringLink I x) (i : Fin n) (s : unitInterval) :
    ∃ t, (γ.arc i t).2 = s := by
  have hc : Continuous fun t => ((γ.arc i t).2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp (γ.arc_contMDiff i).continuous)
  have h0 : ((γ.arc i 0).2 : ℝ) = 0 := by
    rw [stringLink_arc_zero γ i]
    rfl
  have h1 : ((γ.arc i 1).2 : ℝ) = 1 := by
    rw [stringLink_arc_one γ i]
    rfl
  have hs : (s : ℝ) ∈ Icc ((γ.arc i 0).2 : ℝ) ((γ.arc i 1).2 : ℝ) := by
    rw [h0, h1]
    exact s.2
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc hs
  exact ⟨t, Subtype.ext ht⟩

/-- A string link is trivial exactly when each of its arcs stays over its point: an arc that
stays over `x i` runs through all the heights, so it fills the vertical arc over `x i`. -/
theorem isTrivial_iff_fst {x : Fin n → S} (γ : StringLink I x) :
    γ.IsTrivial ↔ ∀ i t, (γ.arc i t).1 = x i := by
  constructor
  · intro h i t
    have ht : γ.arc i t ∈ range (γ.arc i) := mem_range_self t
    rw [h i] at ht
    exact ht.1
  · intro h i
    ext q
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨h i t, mem_univ _⟩
    · rintro ⟨hq, -⟩
      obtain ⟨t, ht⟩ := exists_arc_snd_eq γ i q.2
      exact ⟨t, Prod.ext ((h i t).trans hq.symm) ht⟩

/-- An arc of a trivial string link is the vertical arc run through by the height of the arc, a
map of the interval onto itself that fixes `0` and `1`. -/
theorem IsTrivial.exists_arc_eq {x : Fin n → S} {γ : StringLink I x} (h : γ.IsTrivial)
    (i : Fin n) :
    ∃ φ : unitInterval → unitInterval, Continuous φ ∧ Function.Bijective φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ t, γ.arc i t = (x i, φ t) := by
  have hfst := (isTrivial_iff_fst γ).1 h i
  refine ⟨fun t => (γ.arc i t).2, continuous_snd.comp (γ.arc_contMDiff i).continuous, ⟨?_, ?_⟩,
    ?_, ?_, fun t => Prod.ext (hfst t) rfl⟩
  · intro t t' htt
    exact (γ.arc_injective (Prod.ext ((hfst t).trans (hfst t').symm) htt)).2
  · exact fun s => exists_arc_snd_eq γ i s
  · show (γ.arc i 0).2 = 0
    rw [stringLink_arc_zero γ i]
  · show (γ.arc i 1).2 = 1
    rw [stringLink_arc_one γ i]

/-- Two trivial string links over the same points have the same arcs, as sets: the trivial
string link is determined up to the parametrisation of its arcs. -/
theorem IsTrivial.range_arc_eq {x : Fin n → S} {γ γ' : StringLink I x} (h : γ.IsTrivial)
    (h' : γ'.IsTrivial) (i : Fin n) : range (γ.arc i) = range (γ'.arc i) :=
  (h i).trans (h' i).symm

/-- The carrier of a trivial string link is the union of the vertical arcs over its points. -/
theorem IsTrivial.carrier_eq {x : Fin n → S} {γ : StringLink I x} (h : γ.IsTrivial) :
    γ.carrier = range x ×ˢ (univ : Set unitInterval) := by
  ext q
  rw [Link.mem_carrier]
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨j, -⟩)
    · have ht : γ.arc i t ∈ range (γ.arc i) := mem_range_self t
      rw [h i] at ht
      exact ⟨⟨i, ht.1.symm⟩, mem_univ _⟩
    · exact j.elim0
  · rintro ⟨⟨i, hi⟩, -⟩
    have hq : q ∈ range (γ.arc i) := by
      rw [h i]
      exact ⟨hi.symm, mem_univ _⟩
    obtain ⟨t, ht⟩ := hq
    exact Or.inl ⟨i, t, ht⟩

/-! ### Existence: the setting of the source -/

/-- Over points of a Hausdorff smooth manifold of finite dimension there is a trivial string link
exactly when the points are distinct and lie in the interior: the setting in which the source
defines it. -/
theorem exists_isTrivial_iff [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]
    (x : Fin n → S) :
    (∃ γ : StringLink I x, γ.IsTrivial) ↔
      Function.Injective x ∧ ∀ i, x i ∈ I.interior S := by
  constructor
  · rintro ⟨γ, -⟩
    exact ⟨injective_of_stringLink γ, mem_interior_of_stringLink γ⟩
  · rintro ⟨hx, hint⟩
    exact ⟨verticalLink x hx hint, isTrivial_verticalLink x hx hint⟩

/-! ### Non-examples -/

/-- The braid in which the points `-1` and `1` make a full turn about the origin is a string
link over these points, but it is not the trivial string link: its arcs leave the vertical
arcs. -/
theorem not_isTrivial_turnBraid_one :
    ¬ StringLink.IsTrivial (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid 1) := by
  intro h
  have ht : ((1 / 2 : ℝ)) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have h1 := (isTrivial_iff_fst (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid 1)).1 h 0
    ⟨1 / 2, ht⟩
  have h2 : turnPath (stepAngle 1) 0 (1 / 2) = basePoints 0 := h1
  exact turnPath_stepAngle_one_half_ne (h2.trans (by simp [basePoints]))

/-! ### Composition -/

/-- A composition of two string links is trivial exactly when both factors are. -/
theorem isTrivial_iff_of_isComposition {x : Fin n → S} {γ γ' γ'' : StringLink I x}
    (h : IsComposition γ γ' γ'') : γ''.IsTrivial ↔ γ.IsTrivial ∧ γ'.IsTrivial := by
  simp only [isTrivial_iff_fst]
  constructor
  · intro h'' 
    refine ⟨fun i t => ?_, fun i t => ?_⟩
    · have hm : lowerHalf (γ.arc i t) ∈ range (γ''.arc i) := by
        rw [h i]
        exact Or.inl ⟨_, mem_range_self t, rfl⟩
      obtain ⟨s, hs⟩ := hm
      have := h'' i s
      rw [hs] at this
      exact this
    · have hm : upperHalf (γ'.arc i t) ∈ range (γ''.arc i) := by
        rw [h i]
        exact Or.inr ⟨_, mem_range_self t, rfl⟩
      obtain ⟨s, hs⟩ := hm
      have := h'' i s
      rw [hs] at this
      exact this
  · rintro ⟨h1, h2⟩ i t
    have hm : γ''.arc i t ∈ range (γ''.arc i) := mem_range_self t
    rw [h i] at hm
    rcases hm with ⟨q, ⟨s, rfl⟩, hq⟩ | ⟨q, ⟨s, rfl⟩, hq⟩
    · rw [← hq]
      exact h1 i s
    · rw [← hq]
      exact h2 i s

/-- The trivial string link is its own square: a trivial string link is a composition of itself
with itself. -/
theorem IsTrivial.isComposition_self {x : Fin n → S} {γ : StringLink I x} (h : γ.IsTrivial) :
    IsComposition γ γ γ := by
  intro i
  rw [h i]
  ext q
  constructor
  · rintro ⟨hq, -⟩
    by_cases hle : (q.2 : ℝ) ≤ 1 / 2
    · refine Or.inl ⟨(q.1, doubleTime q.2), ⟨hq, mem_univ _⟩, Prod.ext rfl (Subtype.ext ?_)⟩
      show (doubleTime q.2 : ℝ) / 2 = q.2
      rw [coe_doubleTime hle]
      ring
    · refine Or.inr ⟨(q.1, doubleTimeSub q.2), ⟨hq, mem_univ _⟩, Prod.ext rfl (Subtype.ext ?_)⟩
      show 1 / 2 + (doubleTimeSub q.2 : ℝ) / 2 = q.2
      rw [coe_doubleTimeSub (le_of_not_ge hle)]
      ring
  · rintro (⟨r, ⟨hr, -⟩, rfl⟩ | ⟨r, ⟨hr, -⟩, rfl⟩)
    · exact ⟨hr, mem_univ _⟩
    · exact ⟨hr, mem_univ _⟩

end Clasper.TrivialStringLinkSanity
