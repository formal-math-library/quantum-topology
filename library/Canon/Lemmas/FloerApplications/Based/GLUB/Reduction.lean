/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TR.DiskSpace
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction

/-!
# Reduction of the ends theorem, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.GLUB.Reduction`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Metric Set Filter Topology
open scoped Manifold ContDiff

open HeegaardFloer (IsWhitneyDisk WhitneyClass moduliSpace unparametrizedModuli IsTranslate torus
  IsMaslovIndex)

namespace FarFloer.Based.GLUB

open FloerAnalysis
open FloerAnalysis.GLUB

section Diagram

variable (D : BasedDiagram)
  (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

/-- The boundary index of the ends theorem: a generator, two `w`-free classes of index one with
juxtaposition `φ`, and a pair of their orbits. -/
abbrev BrokenPair {x z : D.Generator}
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 z.1) :
    Type :=
  Σ (y : D.Generator)
    (φ₁ : {φ₁ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        x.1 y.1 //
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ₁ ∧
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ₁ 1})
    (φ₂ : {φ₂ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        y.1 z.1 //
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ₂ ∧
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ₂ 1 ∧
      juxtapose φ₁.1 φ₂ = φ}),
    ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) x.1 y.1 φ₁.1) ×
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) y.1 z.1 φ₂.1)

/-- **The ends theorem from gluing and breaking.**  For one path `J` and one class: if the disks
of the class and of the classes of index one are non-constant, the orbit space has charts on the
line, there are finitely many broken pairs, every pair of disks representing one is gluable, and
every sequence subconverges or breaks along such a pair of disks, then the orbit space is the
interior of a compact one-manifold with boundary the broken pairs. -/
theorem exists_compactification_of_gluing_data {x z : D.Generator}
    {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 z.1}
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W} (he : Continuous e)
    (hinj : Function.Injective e)
    (hne : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ x.1 z.1 φ, ∃ p q, u p ≠ u q)
    (hne₁ : ∀ (a b : D.Generator)
      (ψ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) a.1 b.1),
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) ψ 1 →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ a.1 b.1 ψ, ∃ p q, u p ≠ u q)
    (hM : ∀ p : UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) x.1 z.1 φ,
      ∃ Φ : OpenPartialHomeomorph (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J
        (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 z.1 φ) ℝ, p ∈ Φ.source)
    (hfin : Finite (BrokenPair D J φ))
    (hglue : ∀ b : BrokenPair D J φ, ∀ u₁ ∈ b.2.2.2.1.1, ∀ u₂ ∈ b.2.2.2.2.1,
      IsGluable 𝓘(ℝ, Fin D.d → ℂ) J φ e u₁ u₂)
    (hbreak : ∀ w : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) x.1 z.1 φ,
      (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n => UnparametrizedModuliSpace.mk
        𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
        x.1 z.1 φ (w (k n))) atTop (𝓝 p)) ∨
      ∃ b : BrokenPair D J φ, ∃ u₁ ∈ b.2.2.2.1.1, ∃ u₂ ∈ b.2.2.2.2.1, ∃ k : ℕ → ℕ,
        StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
          IsNearBroken (stripCurve e u₁) (stripCurve e u₂) ε (stripCurve e (w (k n)).1)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (_ : ChartedSpace (EuclideanHalfSpace 1) P),
      Nonempty (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
          (torus (Set.range ∘ D.upper)) x.1 z.1 φ ≃ₜ ↥((𝓡∂ 1).interior P)) ∧
        Nonempty (↥((𝓡∂ 1).boundary P) ≃ BrokenPair D J φ) := by
  have := secondCountableTopology_symmetricProduct D
  choose w₁ hw₁ hO₁ using fun b : BrokenPair D J φ => b.2.2.2.1.2
  choose w₂ hw₂ hO₂ using fun b : BrokenPair D J φ => b.2.2.2.2.2
  have hm₁ : ∀ b : BrokenPair D J φ, w₁ b ∈ b.2.2.2.1.1 := fun b =>
    (hO₁ b).symm ▸ HeegaardFloer.IsTranslate.refl (w₁ b)
  have hm₂ : ∀ b : BrokenPair D J φ, w₂ b ∈ b.2.2.2.2.1 := fun b =>
    (hO₂ b).symm ▸ HeegaardFloer.IsTranslate.refl (w₂ b)
  have hW₁ : ∀ b : BrokenPair D J φ, IsWhitneyDisk _ _ x.1 b.1.1 (w₁ b) := fun b =>
    (hw₁ b).2.1
  have hW₂ : ∀ b : BrokenPair D J φ, IsWhitneyDisk _ _ b.1.1 z.1 (w₂ b) := fun b =>
    (hw₂ b).2.1
  refine exists_compactification_of_pairs he hinj hne hM (y := fun b => b.1.1) hW₁ hW₂
    (fun b => hne₁ _ _ _ b.2.1.2.2 _ (hw₁ b)) (fun b => hne₁ _ _ _ b.2.2.1.2.2.1 _ (hw₂ b))
    ?_ (fun b => hglue b _ (hm₁ b) _ (hm₂ b)) fun w => ?_
  · rintro b c hbc ⟨ht₁, ht₂⟩
    apply hbc
    have hyy : b.1 = c.1 := by
      refine Subtype.ext ?_
      obtain ⟨τ, hτ⟩ := exists_translate_eq ht₁
      have h' := (hW₁ c).2.1 ⟨Complex.I, by simp⟩ rfl
      rw [← hτ] at h'
      refine ((hW₁ b).2.1 _ ?_).symm.trans h'
      exact HeegaardFloer.diskTranslationFun_I (abs_shiftParam_lt τ)
    have hO : b.2.2.2.1.1 = c.2.2.2.1.1 := by
      have hmem : w₁ c ∈ b.2.2.2.1.1 := by rw [hO₁ b]; exact ht₁
      exact (eq_setOf_isTranslate b.2.2.2.1.2 hmem).1.trans
        (hO₁ c).symm
    have hO' : b.2.2.2.2.1 = c.2.2.2.2.1 := by
      have hmem : w₂ c ∈ b.2.2.2.2.1 := by rw [hO₂ b]; exact ht₂
      exact (eq_setOf_isTranslate b.2.2.2.2.2 hmem).1.trans
        (hO₂ c).symm
    obtain ⟨y, ⟨φ₁, hφ₁⟩, ⟨φ₂, hφ₂⟩, ⟨O₁, hmO₁⟩, ⟨O₂, hmO₂⟩⟩ := b
    obtain ⟨y', ⟨φ₁', hφ₁'⟩, ⟨φ₂', hφ₂'⟩, ⟨O₁', hmO₁'⟩, ⟨O₂', hmO₂'⟩⟩ := c
    dsimp only at hyy hO hO'
    subst hyy hO hO'
    have hcls : ∀ {a a' : SymmetricProductSpace D.Surface D.d}
        {ψ ψ' : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) a a'}
        {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J _ _ a a' ψ →
        O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J _ _ a a' ψ' → ψ = ψ' := by
      intro a a' ψ ψ' O hO hO'
      obtain ⟨v, hv⟩ : O.Nonempty := by
        obtain ⟨w, -, rfl⟩ := id hO
        exact ⟨w, HeegaardFloer.IsTranslate.refl w⟩
      obtain ⟨-, h, hψ, -⟩ := (eq_setOf_isTranslate hO hv).2
      obtain ⟨-, h', hψ', -⟩ := (eq_setOf_isTranslate hO' hv).2
      exact hψ.symm.trans hψ'
    obtain rfl := hcls hmO₁ hmO₁'
    obtain rfl := hcls hmO₂ hmO₂'
    rfl
  · refine (hbreak w).imp_right ?_
    rintro ⟨b, u₁, hu₁, u₂, hu₂, k, hk, hnear⟩
    rw [hO₁ b] at hu₁
    rw [hO₂ b] at hu₂
    obtain ⟨r₁, hr₁⟩ := exists_translate_eq hu₁
    obtain ⟨r₂, hr₂⟩ := exists_translate_eq hu₂
    have hsh : ∀ {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {r : ℝ},
        stripCurve e (translate r u) = fun s t => stripCurve e u s (t + r) := fun {u r} =>
      funext fun s => funext fun t => congrArg e (translate_stripPointIn r u s t)
    refine ⟨b, k, hk, fun ε hε => ?_⟩
    obtain ⟨ε', hε', hsub⟩ := exists_isNearBroken_of_shift (hasLimits_stripCurve he (hW₁ b))
      (hasLimits_stripCurve he (hW₂ b)) r₁ r₂ hε
    filter_upwards [hnear ε' hε'] with n hn
    rw [← hr₁, ← hr₂, hsh, hsh] at hn
    exact hsub _ hn

end Diagram

end FarFloer.Based.GLUB
