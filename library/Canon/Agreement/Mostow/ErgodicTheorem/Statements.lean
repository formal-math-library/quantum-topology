import Canon.Agreement.Mostow.FiniteCovolume
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Mostow's ergodic theorem
-/

open MeasureTheory

namespace RefAgreement.Mostow

/-- Mostow's ergodic theorem: if a one-parameter subgroup `A ≅ ℝ_{>0}` and one-parameter
subgroups `B i`, each multiplying with `A` as translations and dilations of the line do, generate
`G`, then for almost every coset of a discrete subgroup of finite covolume the orbit of the half
`A⁺` of `A` is dense.

Catalogue: qt-thm-w-ref-add-ergodictheorem -/
theorem ergodicTheorem {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (Γ : Subgroup G) (hΓd : DiscreteTopology Γ) (hΓ : HasFiniteCovolume Γ)
    (A : Subgroup G) (a : {t : ℝ // 0 < t} →* G) (ha : Topology.IsEmbedding a)
    (haA : Set.range a = (A : Set G))
    {ι : Type*} (B : ι → Subgroup G) (b : ι → Multiplicative ℝ →* G)
    (hb : ∀ i, Topology.IsEmbedding (b i)) (hbB : ∀ i, Set.range (b i) = (B i : Set G))
    (haff : ∀ i, ∃ α : {t : ℝ // 0 < t} →* G, Topology.IsEmbedding α ∧
      Set.range α = (A : Set G) ∧
      ∀ (s s' : ℝ) (t t' : {t : ℝ // 0 < t}),
        b i (Multiplicative.ofAdd s) * α t * (b i (Multiplicative.ofAdd s') * α t') =
          b i (Multiplicative.ofAdd (s + t * s')) * α (t * t'))
    (hgen : A ⊔ ⨆ i, B i = ⊤) :
    letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
    ∀ ν : Measure (G ⧸ Γ), SigmaFinite ν → SMulInvariantMeasure G (G ⧸ Γ) ν →
      ∀ᵐ q ∂ν, Dense {g : G | ∃ t : {t : ℝ // 0 < t}, (t : ℝ) ≤ 1 ∧
        ∃ y : G, (y : G ⧸ Γ) = q ∧ g = a t * y} := sorry

end RefAgreement.Mostow
