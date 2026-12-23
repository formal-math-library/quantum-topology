import Canon.Lemmas.ComplementaryLemmas.EquivariantDerived.TopologicalGroup
import Canon.Lemmas.Topology.PrincipalBundle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMultiples

/-!
# Translations of the line by integers and by rational numbers

The translations of the real line by integers make the line a principal bundle over the circle,
which is locally trivial but has no section.

The group of rational numbers with the discrete topology acts on the real line by translations.
The action is free, but the element of the group that carries one point to another does not depend
continuously on the two points: small translations are far from the identity. So the quotient of
the line by this group is no principal bundle.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology

namespace ComplementaryLemmas.EquivariantDerived

attribute [local instance] grpObjTop modObjTop

/-- The additive group of rational numbers with the discrete topology, written
multiplicatively. -/
def DiscreteRat : Type := Multiplicative ℚ

noncomputable instance : Group DiscreteRat := inferInstanceAs (Group (Multiplicative ℚ))

instance : TopologicalSpace DiscreteRat := ⊥

instance : DiscreteTopology DiscreteRat := ⟨rfl⟩

/-- The translation of the line by a rational number. -/
noncomputable instance : MulAction DiscreteRat ℝ where
  smul r x := (Multiplicative.toAdd r : ℚ) + x
  one_smul x := by
    change ((0 : ℚ) : ℝ) + x = x
    simp
  mul_smul r s x := by
    change ((Multiplicative.toAdd r + Multiplicative.toAdd s : ℚ) : ℝ) + x =
      (Multiplicative.toAdd r : ℚ) + ((Multiplicative.toAdd s : ℚ) + x)
    push_cast
    ring

theorem smul_def (r : DiscreteRat) (x : ℝ) : r • x = (Multiplicative.toAdd r : ℚ) + x := rfl

instance : ContinuousSMul DiscreteRat ℝ where
  continuous_smul := by
    have h : Continuous fun p : DiscreteRat × ℝ => ((Multiplicative.toAdd p.1 : ℚ) : ℝ) + p.2 :=
      ((continuous_of_discreteTopology (f := fun r : DiscreteRat =>
        ((Multiplicative.toAdd r : ℚ) : ℝ))).comp continuous_fst).add continuous_snd
    exact h

/-- The translations by rational numbers act freely on the line. -/
theorem eq_of_smul_eq {r s : DiscreteRat} {x : ℝ} (h : r • x = s • x) : r = s := by
  rw [smul_def, smul_def, add_left_inj, Rat.cast_inj] at h
  exact h

/-- For the translations of the line by rational numbers, `(r, x) ↦ (r + x, x)` is injective. -/
theorem mono_shear_discreteRat : Mono (lift γ[TopCat.of DiscreteRat, TopCat.of ℝ]
    (snd (TopCat.of DiscreteRat) (TopCat.of ℝ))) := by
  rw [TopCat.mono_iff_injective]
  intro p q h
  have h1 : (p.1 : DiscreteRat) • (p.2 : ℝ) = (q.1 : DiscreteRat) • (q.2 : ℝ) :=
    congrArg (fun z : ℝ × ℝ => z.1) h
  have h2 : (p.2 : ℝ) = q.2 := congrArg (fun z : ℝ × ℝ => z.2) h
  rw [h2] at h1
  exact Prod.ext (eq_of_smul_eq h1) h2

/-- For the translations of the line by rational numbers, `(r, x) ↦ (r + x, x)` is no embedding. -/
theorem not_isEmbedding_shear : ¬ IsEmbedding (lift γ[TopCat.of DiscreteRat, TopCat.of ℝ]
    (snd (TopCat.of DiscreteRat) (TopCat.of ℝ))) := by
  intro h
  let r (n : ℕ) : DiscreteRat := Multiplicative.ofAdd (1 / ((n : ℚ) + 1))
  have h1 : Tendsto (fun n => ((r n, (0 : ℝ)) : DiscreteRat × ℝ)) atTop (𝓝 (1, 0)) := by
    refine h.isInducing.tendsto_nhds_iff.mpr ?_
    have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1), (0 : ℝ)) : ℝ × ℝ)) atTop (𝓝 (0, 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
    have h1 : ((1 : DiscreteRat) • (0 : ℝ), (0 : ℝ)) = ((0, 0) : ℝ × ℝ) := by rw [one_smul]
    change Tendsto (fun n => ((r n • (0 : ℝ), (0 : ℝ)) : ℝ × ℝ)) atTop
      (𝓝 ((1 : DiscreteRat) • (0 : ℝ), (0 : ℝ)))
    rw [h1]
    have h2 (n : ℕ) : ((1 / ((n : ℝ) + 1), (0 : ℝ)) : ℝ × ℝ) = (r n • (0 : ℝ), 0) := by
      refine Prod.ext ?_ rfl
      change 1 / ((n : ℝ) + 1) = ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) + 0
      push_cast
      ring
    exact h0.congr h2
  have h2 : Tendsto r atTop (𝓝 1) := (continuous_fst.tendsto _).comp h1
  rw [nhds_discrete, tendsto_pure] at h2
  obtain ⟨n, hn⟩ := h2.exists
  have h3 : 1 / ((n : ℚ) + 1) = 0 := hn
  have h4 : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
  exact h4.ne' h3

/-- The universal covering of the circle is a principal bundle for the translations of the line by
integers. -/
theorem isPrincipalBundle_circle :
    IsPrincipalBundle (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) :=
  ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _).isPrincipalBundle

instance : ContinuousSMul (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) ℝ :=
  isPrincipalBundle_circle.continuousSMul

/-- The universal covering of the circle has no continuous section. -/
theorem not_exists_section_circle :
    ¬ ∃ s : UnitAddCircle → ℝ, Continuous s ∧ ∀ x, (s x : UnitAddCircle) = x := by
  rintro ⟨s, hs, hsx⟩
  have h1 (x : ℝ) : ∃ n : ℤ, (n : ℝ) = s x - x := by
    have h0 : ((s x - x : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hsx, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp h0
    exact ⟨n, by simpa using hn⟩
  have h2 : s (1 : ℝ) = s (0 : ℝ) := congrArg s (by simp)
  have hc : Continuous fun x : ℝ => s x - x :=
    (hs.comp (AddCircle.continuous_mk' 1)).sub continuous_id
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show s (0 : ℝ) - 1 / 2 ∈ Set.Icc (s (1 : ℝ) - 1) (s (0 : ℝ) - 0) by
      rw [h2]
      constructor <;> linarith)
  obtain ⟨n, hn⟩ := h1 x
  obtain ⟨m, hm⟩ := h1 0
  have h3 : (2 * (m - n) : ℝ) = 1 := by
    rw [hn, hm]
    simp only at hx
    linarith
  have h4 : 2 * (m - n) = 1 := by exact_mod_cast h3
  omega

end ComplementaryLemmas.EquivariantDerived
