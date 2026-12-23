/-
Two pushes of one part of a graph after each other.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Unwound

/-!
# Two pushes in succession

A graph of two closed parts is improved by two successive pushes of one part that keep the points
of both parts and bring a point of the pushed part to the other, if some map to the circle that is
one on the graph winds along the way of that point.

## Main results

* `Sutured.Nice.improves_of_two_pushes`.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Sutured.Nice

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {A B : Set X}

/-- **Two pushes.**  Their end improves the graph when the two lifts along the way of the point
brought to the other part do not cancel. -/
theorem improves_of_two_pushes (x₀ : X) [Finite (ZerothHomotopy (A ∪ B : Set X))]
    (hA : IsClosed A) (hB : IsClosed B) (Φ Ψ : C(ℝ × X, X)) (hΦ : ∀ z, Φ (0, z) = z)
    (hΨ : ∀ z, Ψ (0, z) = z)
    (hfix : ∀ t, ∀ z ∈ A, z ∈ B → Φ (t, z) = z ∧ Ψ (t, z) = z) {p : X} (hp : p ∈ A)
    (hpB : Ψ (1, Φ (1, p)) ∈ B) {f : C(X, Circle)} (hf : ∀ z ∈ A ∪ B, f z = 1)
    (hne : ∀ L M : C(I, ℝ), (∀ t : I, Circle.exp (L t) = f (Φ ((t : ℝ), p))) →
      (∀ t : I, Circle.exp (M t) = f (Ψ ((t : ℝ), Φ (1, p)))) →
      L 1 - L 0 + (M 1 - M 0) ≠ 0) :
    Improves x₀ ((fun z => Ψ (1, Φ (1, z))) '' A ∪ B) (A ∪ B) := by
  classical
  set m : I → X → X := fun t z => Ψ (max (2 * (t : ℝ) - 1) 0, Φ (min (2 * (t : ℝ)) 1, z))
  have hm : Continuous fun w : I × X => m w.1 w.2 := by
    show Continuous fun w : I × X => Ψ (_, Φ (_, w.2))
    fun_prop
  have hm0 : ∀ z, m 0 z = z := fun z => by simp [m, hΦ, hΨ]
  have hm1 : ∀ z, m 1 z = Ψ (1, Φ (1, z)) := fun z => by norm_num [m]
  have hmf : ∀ t, ∀ z ∈ A, z ∈ B → m t z = z := fun t z h1 h2 => by
    simp only [m, (hfix _ z h1 h2).1, (hfix _ z h1 h2).2]
  let h : I × (A ∪ B : Set X) → X := fun w => if (w.2 : X) ∈ A then m w.1 w.2 else w.2
  have hcl : ∀ {C : Set X}, IsClosed C → IsClosed {w : I × (A ∪ B : Set X) | (w.2 : X) ∈ C} :=
    fun hC => hC.preimage (continuous_subtype_val.comp continuous_snd)
  have hc : Continuous h := by
    rw [← continuousOn_univ, show (univ : Set (I × (A ∪ B : Set X))) =
      {w | (w.2 : X) ∈ A} ∪ {w | (w.2 : X) ∈ B} from (eq_univ_of_forall fun w => w.2.2).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hcl hA) (hcl hB)
    · exact (hm.comp (continuous_fst.prodMk (continuous_subtype_val.comp
        continuous_snd))).continuousOn.congr fun w hw => if_pos hw
    · refine (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun w hw => ?_
      show (if _ then _ else _) = _
      split_ifs with hwA
      exacts [hmf _ _ hwA hw, rfl]
  let q : (A ∪ B : Set X) := ⟨_, Or.inr hpB⟩
  have hp1 : h (1, ⟨p, Or.inl hp⟩) = Ψ (1, Φ (1, p)) := (if_pos hp).trans (hm1 p)
  have hq1 : ∀ t, h (t, q) = Ψ (1, Φ (1, p)) := fun t => by
    show (if _ then _ else _) = _
    split_ifs with hqA
    exacts [hmf _ _ hqA hpB, rfl]
  refine improves_of_push x₀ ⟨h, hc⟩ (fun z => ?_) ?_ (p := ⟨p, Or.inl hp⟩) (q := q)
    (hp1.trans (hq1 1).symm) hf fun L M hL hM => ?_
  · show (if _ then _ else _) = _
    split_ifs
    exacts [hm0 _, rfl]
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      show (if _ then _ else _) ∈ _
      split_ifs with hzA
      exacts [Or.inl ⟨z, hzA, (hm1 _).symm⟩, Or.inr (z.2.resolve_left hzA)]
    · rintro (⟨z, hz, rfl⟩ | hy)
      · exact ⟨⟨z, Or.inl hz⟩, (if_pos hz).trans (hm1 z)⟩
      · refine ⟨⟨y, Or.inr hy⟩, ?_⟩
        show (if _ then _ else _) = y
        split_ifs with hyA
        exacts [hmf _ _ hyA hy, rfl]
  · have hM0 := lift_eq_of_eq_one hf (α := ⟨fun t => h (t, q), hc.comp (by fun_prop)⟩)
      (range_subset_iff.2 fun t => by
        show h (t, q) ∈ _
        rw [hq1]
        exact Or.inr hpB) hM
    let a : C(I, I) := ⟨fun t => ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩,
      by fun_prop⟩
    let b : C(I, I) := ⟨fun t => ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩,
      by fun_prop⟩
    have hhp : ∀ t, h (t, ⟨p, Or.inl hp⟩) = m t p := fun t => if_pos hp
    have hLa : ∀ t : I, Circle.exp (L (a t)) = f (Φ ((t : ℝ), p)) := fun t => by
      have ht := t.2.2
      refine ((hL (a t)).trans (congrArg f (hhp (a t)))).trans ?_
      simp [m, a, show 2 * ((t : ℝ) / 2) = t by ring, ht, hΨ]
    have hLb : ∀ t : I, Circle.exp (L (b t)) = f (Ψ ((t : ℝ), Φ (1, p))) := fun t => by
      have ht := t.2.1
      refine ((hL (b t)).trans (congrArg f (hhp (b t)))).trans ?_
      simp [m, b, show 2 * (((t : ℝ) + 1) / 2) = t + 1 by ring, ht]
    have := hne (L.comp a) (L.comp b) hLa hLb
    simp only [ContinuousMap.comp_apply] at this
    rw [show a 0 = 0 from Subtype.ext (by simp [a]),
      show a 1 = b 0 from Subtype.ext (by simp [a, b]),
      show b 1 = 1 from Subtype.ext (by norm_num [b])] at this
    rw [hM0, sub_self]
    intro h0
    exact this (by linarith)

end Sutured.Nice
