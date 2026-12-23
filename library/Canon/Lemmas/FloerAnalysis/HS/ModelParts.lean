/-
The properties of a quadruple model from the cycles, periodic classes, domains and counts.
-/
import Canon.Lemmas.FloerAnalysis.HS.SmallMapModel
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FloerAnalysis.HS.TopProduct
import Canon.Lemmas.FloerAnalysis.HS.TriangleLevel

/-!
# A quadruple model from its parts

The properties that make a quadruple a model follow from the cycles, the periodic classes at the
first top generator, one class of triangles at the three tops that avoids the filtering points,
the domains of a small translate and, near the complex structure, two odd counts: of the
triangles at the tops and of those from every generator to its translate.

## Main results

* `FloerAnalysis.HS.quadrupleModel_of_parts`: the model.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open HeegaardFloer Set

namespace FloerAnalysis.HS

/-- **A model from its parts.** -/
theorem quadrupleModel_of_parts {Q : MultiDiagram 4} {Δ : MultiAnalyticData Q}
    {u : Finset Q.Surface}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))}
    {θ : Q.Generator 1 2} {θ' : Q.Generator 2 3} {θ'' : Q.Generator 1 3}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d)))
    (hu : ∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (Q.curve i c))
    (hvan : (Q.pair 0 1 (by decide)).VanishesOnPeriodic u →
      ∀ φ, Q.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0)
    (h₁₂ : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      (Q.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0)
    (h₂₃ : (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
      (Q.pair 2 3 (by decide)).hatDifferential J (Finsupp.single θ' 1) = 0)
    (h₁₃ : (Δ.pairData 1 3 (by decide)).HoldsForGenericPath fun J =>
      (Q.pair 1 3 (by decide)).hatDifferential J (Finsupp.single θ'' 1) = 0)
    (hθ : HasPrescribedJumps Q θ)
    {ψ₀ : TriangleClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2))
      (torus (range ∘ Q.curve 3)) θ.1 θ'.1 θ''.1}
    (hw₀ : IsWFreeTriangle Q.w ψ₀)
    (hμ₀ : IsTriangleIndex (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3) ψ₀ 0)
    (h₀ : ∀ p ∈ u, IsTriangleMultiplicity p ψ₀ 0)
    (hdeg : ∀ (v : Q.Generator 1 3)
      (φ : WhitneyClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 3)) θ''.1 v.1),
      IsMaslovIndex (range ∘ Q.curve 1) (range ∘ Q.curve 3) φ 0 →
      IsWFree (range ∘ Q.curve 1) (range ∘ Q.curve 3) Q.w φ → v = θ'')
    (htop : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
      (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 1) (range ∘ Q.curve 2)
          (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
        ∃ K, P K ∧ Odd (rigidTriangles (range ∘ Q.curve 1) (range ∘ Q.curve 2)
          (range ∘ Q.curve 3) Q.w K θ.1 θ'.1 θ''.1).ncard)
    {E : Set Q.Surface} (huE : (u : Set Q.Surface) ⊆ E)
    {e : Q.Generator 0 1 ≃ Q.Generator 0 3}
    (htr : HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) E θ''.1 e)
    (hsmall : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
      (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
      ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1)
          (range ∘ Q.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
        ∃ K, P K ∧ ∀ x, Odd (rigidTriangles (range ∘ Q.curve 0) (range ∘ Q.curve 1)
          (range ∘ Q.curve 3) Q.w K x.1 θ''.1 (e x).1).ncard) :
    QuadrupleModel Δ u O θ θ' θ'' where
  nhds := hO
  notMem := hu
  vanishes := hvan
  cycle₁₂ := h₁₂
  cycle₂₃ := h₂₃
  cycle₁₃ := h₁₃
  product J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP :=
    exists_topProduct hθ hw₀ hμ₀ hdeg (htop J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃) P hP
  level _ hz _ hA := level_eq_of_avoids (by decide) (by decide) ψ₀ hw₀ h₀ hz hA
  small J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP :=
    exists_bijective_smallMap Δ hu huE htr (hsmall J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃) P hP
  pass _ _ hz _ hA _ _ _ _ hx hy :=
    passesClasses_of_topJoined hθ hA
      (fun p hp i k hk => hu p (hz hp) (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, hk⟩⟩)) hx hy

end FloerAnalysis.HS
