/-
Straight families of connections on a surface bundle.
-/
import Canon.Lemmas.ChernSimons.CovariantDerivative.CornerIntegral
import Canon.Lemmas.ChernSimons.Prequantum.RadialFrame

/-!
# Straight families of connections

The connections on a surface bundle form an affine space.  A smooth path `c` of connections is
`c 0 + t r(t)` for a smooth family `r` of variations.

## Main definitions

* `ChernSimons.SurfaceBundle.translate A a`: the connection `A + a`.

## Main results

* `ChernSimons.SurfaceBundle.IsSmoothVariationFamily.isSmoothFamily_translate`: smooth families of
  variations give smooth families of connections.
* `ChernSimons.SurfaceBundle.IsSmoothFamily.exists_quotient`: difference quotients of smooth paths.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {P : SurfaceBundle I G}

/-- The connection `A + a`. -/
def translate (A : P.Connection) (a : P.Variation) : P.Connection :=
  ⟨_, vadd_mem_connection A a⟩

theorem translate_zero (A : P.Connection) : translate A 0 = A := Subtype.ext (zero_add A.1)

theorem translate_difference (A A' : P.Connection) : translate A (difference A' A) = A' :=
  Subtype.ext (sub_add_cancel A'.1 A.1)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth family of variations gives a smooth family of connections. -/
theorem IsSmoothVariationFamily.isSmoothFamily_translate {a : V → P.Variation}
    (ha : P.IsSmoothVariationFamily a) (A : P.Connection) :
    P.IsSmoothFamily fun v => translate A (a v) :=
  ContMDiff.add (G := E) ha (A.2.contMDiff.comp contMDiff_snd)

/-- **Difference quotients of a smooth path of connections.** -/
theorem IsSmoothFamily.exists_quotient [FiniteDimensional ℝ E] {c : ℝ → P.Connection}
    (hc : P.IsSmoothFamily c) {a : P.Variation} (ha : P.HasVariation c 0 1 a) :
    ∃ r : ℝ → P.Variation, P.IsSmoothVariationFamily r ∧ r 0 = a ∧
      ∀ t, translate (c 0) (t • r t) = c t := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨g, hg, hq, h0⟩ := exists_eq_add_smul
    (f := fun z : ℝ × TangentBundle P.IQ P.bundle.E => @id E ((c z.1).1 z.2.1 z.2.2)) hc
  let r : ℝ → P.Variation := fun t => if t = 0 then a else t⁻¹ • difference (c t) (c 0)
  have hr : ∀ t (p : TangentBundle P.IQ P.bundle.E), @id E ((r t).1 p.1 p.2) = g (t, p) := by
    intro t p
    by_cases ht : t = 0
    · subst ht
      have h1 := ha p.1 p.2
      simp only [zero_add, smul_eq_mul, mul_one] at h1
      rw [h0, h1.deriv]
      simp [r]
    · have h1 : @id E ((c t).1 p.1 p.2) - @id E ((c 0).1 p.1 p.2) = t • g (t, p) :=
        sub_eq_of_eq_add' (hq t p)
      have h2 : @id E ((r t).1 p.1 p.2) =
          t⁻¹ • (@id E ((c t).1 p.1 p.2) - @id E ((c 0).1 p.1 p.2)) := by
        simp only [r, if_neg ht]
        rfl
      rw [h2, h1, inv_smul_smul₀ ht]
  refine ⟨r, hg.congr fun z => hr z.1 z.2, if_pos rfl, fun t => ?_⟩
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, translate_zero]
  · simp only [r, if_neg ht, smul_inv_smul₀ ht, translate_difference]

end ChernSimons.SurfaceBundle

end
