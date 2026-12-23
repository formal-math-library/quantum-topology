/-
A product of a surface with a segment, rearranged by a jump inside.
-/
import Canon.Lemmas.BordismPresentation.Generators.SmallSurfaces

/-!
# A product with a jump

* `jump`: the identity of `[-1, 2] × P` for the closed sphere `P`, except that the levels `0` and
  `1` are exchanged: a bijection of the inside, the identity at both ends, not continuous.
* `exists_jumpDouble`: the two ends as one map of `P` next to its reverse.
-/

open BordismB

open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.GeneratorsWitnesses

/-- The product of the closed sphere with the line, with the levels `0` and `1` exchanged. -/
def jump (z : ℝ × closedSphere.carrier) : ℝ × closedSphere.carrier :=
  (Equiv.swap (0 : ℝ) 1 z.1, z.2)

/-- Inside the parameters the jump is a bijection. -/
theorem bijOn_jump :
    Set.BijOn jump (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior closedSphere.carrier)
      (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior closedSphere.carrier) := by
  have h : Set.MapsTo jump (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior closedSphere.carrier)
      (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior closedSphere.carrier) := by
    rintro ⟨u, p⟩ ⟨hu, hp⟩
    refine ⟨?_, hp⟩
    show Equiv.swap (0 : ℝ) 1 u ∈ Set.Ioo (-1 : ℝ) 2
    rcases eq_or_ne u 0 with rfl | h₀
    · rw [Equiv.swap_apply_left]; norm_num
    rcases eq_or_ne u 1 with rfl | h₁
    · rw [Equiv.swap_apply_right]; norm_num
    · rwa [Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  have hi : ∀ z, jump (jump z) = z := fun z => Prod.ext (Equiv.swap_apply_self _ _ _) rfl
  exact Set.BijOn.mk h (fun a _ b _ e => by rw [← hi a, e, hi]) fun z hz => ⟨jump z, h hz, hi z⟩

open scoped Classical in
/-- The two copies of the sphere at the ends, as one map of the sphere next to its reverse. -/
theorem exists_jumpDouble :
    ∃ double : (glue closedSphere closedSphere.reverse).carrier → ℝ × closedSphere.carrier,
      (∀ p, double (glueL closedSphere closedSphere.reverse p) = jump (-1, p)) ∧
        ∀ q, double (glueR closedSphere closedSphere.reverse q) = jump (2, q) := by
  have hg := isGluing_glueL_glueR closedSphere closedSphere.reverse
  refine ⟨fun x => if h : ∃ p, glueL closedSphere closedSphere.reverse p = x then
    jump (-1, h.choose) else if h : ∃ q, glueR closedSphere closedSphere.reverse q = x then
      jump (2, h.choose) else Classical.arbitrary _, fun p => ?_, fun q => ?_⟩
  · have h : ∃ p', glueL closedSphere closedSphere.reverse p' =
        glueL closedSphere closedSphere.reverse p := ⟨p, rfl⟩
    simp only [dif_pos h, hg.2.1.1 h.choose_spec]
  · have h' : ∃ q', glueR closedSphere closedSphere.reverse q' =
        glueR closedSphere closedSphere.reverse q := ⟨q, rfl⟩
    by_cases h : ∃ p, glueL closedSphere closedSphere.reverse p =
        glueR closedSphere closedSphere.reverse q
    · obtain ⟨y, -, -⟩ := (hg.2.2.1.2 _ _).1 h.choose_spec
      exact isEmptyElim y
    · simp only [dif_neg h, dif_pos h', hg.2.1.2 h'.choose_spec]

end BordismPresentation.GeneratorsWitnesses
