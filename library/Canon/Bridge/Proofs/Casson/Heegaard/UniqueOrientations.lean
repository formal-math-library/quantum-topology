/-
Casson's conventions determine the orientations of the loci.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.IndependenceMarkings

/-!
# Casson's conventions determine the orientations

A presentation of a group induces at most one orientation of its irreducible locus, and so does a
system of standard generators of a surface group. So a Heegaard splitting of an integral homology
sphere has exactly one orientation of the locus of the surface that follows Casson's conventions,
and exactly one pair of orientations of the loci of the two handlebodies up to a common sign.

## Main results

* `Bridge.exists_isCassonOrientation_iff`
-/

noncomputable section

open SU2Rep
open Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace Bridge

/-- Two orientations of the source for which a map preserves orientation at a point agree there. -/
private theorem toFun_eq_of_preservesAt {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {X X' : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [TopologicalSpace X']
    [ChartedSpace H' X'] [IsManifold I' 1 X'] {o o₁ : Manifold.Orientation I X}
    {o' : Manifold.Orientation I' X'} {f : X → X'} {x : X} (h : o.PreservesAt o' f x)
    (h₁ : o₁.PreservesAt o' f x) : o.toFun x = o₁.toFun x := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h₁⟩ := h₁
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact (Orientation.map _ A).injective ((Orientation.reindex _ _ _).injective (h.trans h₁.symm))

section

variable {Γ : Type*} [Group Γ] {n : ℕ} [HasTraceCharts Γ n]
  {o o' : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}

/-- A presentation induces at most one orientation. -/
theorem eq_of_isPresentationOrientation {F : Type*} [Group F] {m k : ℕ}
    {c : FreeGroupBasis (Fin m) F} {r : Fin k → F} {p : F →* Γ}
    (h : IsPresentationOrientation c r p o) (h' : IsPresentationOrientation c r p o') :
    o = o' := by
  refine Manifold.Orientation.ext ?_
  rintro ⟨_, ρ, rfl, hρ⟩
  obtain ⟨γ, hγ⟩ := (h.2.2 ρ ⟨ρ, rfl, hρ⟩).1
  exact toFun_eq_of_preservesAt ((h.2.2 ρ _).2 γ hγ) ((h'.2.2 ρ _).2 γ hγ)

/-- Standard generators of a surface group induce at most one symplectic orientation. -/
theorem eq_of_isSymplecticOrientation {g : ℕ} {a b : Fin g → Γ}
    (h : IsSymplecticOrientation a b o) (h' : IsSymplecticOrientation a b o') : o = o' := by
  refine Manifold.Orientation.ext ?_
  rintro ⟨_, ρ, rfl, hρ⟩
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  obtain ⟨γ, hγ⟩ := (h ρ ⟨ρ, rfl, hρ⟩).1
  exact toFun_eq_of_preservesAt ((h ρ _).2 γ hγ) ((h' ρ _).2 γ hγ)

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {H₁ H₂ : Set M} {g : ℕ} [T2Space M] {x₀ : M}

/-- **Casson's conventions determine the orientations.**  For a Heegaard splitting of an integral
homology sphere exactly one orientation of the locus of the surface follows the conventions, and
exactly one pair of orientations of the loci of the two handlebodies up to a common sign. -/
theorem exists_isCassonOrientation_iff (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (o : Manifold.Orientation (𝓡 3) M)
    (hx₀ : x₀ ∈ H₁ ∩ H₂)
    [HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6)] :
    ∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
          (irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)))
      (o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
          (irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)))
      (oS : Manifold.Orientation (𝓡 (6 * g - 6))
          (irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))),
      ∀ o₁' o₂' oS', Casson.IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁' o₂' oS' ↔
        (o₁' = o₁ ∧ o₂' = o₂ ∨ o₁' = -o₁ ∧ o₂' = -o₂) ∧ oS' = oS := by
  obtain ⟨o₁, o₂, oS, h⟩ := exists_isCassonOrientation hM hs o hx₀
  have hneg {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
      [IsManifold (𝓡 n) 1 X] (u : Manifold.Orientation (𝓡 n) X) : - -u = u :=
    Manifold.Orientation.ext fun x => neg_neg (u.toFun x)
  refine ⟨o₁, o₂, oS, fun o₁' o₂' oS' => ⟨fun h' => ?_, ?_⟩⟩
  · obtain ⟨ψ, hψ, ℓ, c, x₁, x₂, hm⟩ := h.2.1
    obtain ⟨hp, hS⟩ := h.2.2 ψ hψ ℓ c x₁ x₂ hm
    obtain ⟨hp', hS'⟩ := h'.2.2 ψ hψ ℓ c x₁ x₂ hm
    refine ⟨?_, eq_of_isSymplecticOrientation hS' hS⟩
    have he {Γ : Type} [Group Γ] {n : ℕ} [HasTraceCharts Γ n] {x : FreeGroupBasis (Fin g) Γ}
        {u v : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
        (hu : IsPresentationOrientation x (fun i : Fin 0 => i.elim0) (MonoidHom.id _) u)
        (hv : IsPresentationOrientation x (fun i : Fin 0 => i.elim0) (MonoidHom.id _) v) : u = v :=
      eq_of_isPresentationOrientation hu hv
    rcases hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hp' with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
    · exact .inl ⟨he h₁' h₁, he h₂' h₂⟩
    · exact .inr ⟨(hneg _).symm.trans (congrArg _ (he h₁' h₁)),
        (hneg _).symm.trans (congrArg _ (he h₂' h₂))⟩
    · exact .inr ⟨he h₁' h₁, he h₂' h₂⟩
    · exact .inl ⟨(hneg _).symm.trans ((congrArg _ (he h₁' h₁)).trans (hneg _)),
        (hneg _).symm.trans ((congrArg _ (he h₂' h₂)).trans (hneg _))⟩
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
    · exact h
    · refine ⟨h.1, h.2.1, fun ψ hψ ℓ c x₁ x₂ hm => ?_⟩
      obtain ⟨hp, hS⟩ := h.2.2 ψ hψ ℓ c x₁ x₂ hm
      exact ⟨by rw [hneg, hneg]; exact hp.symm, hS⟩

end Bridge
