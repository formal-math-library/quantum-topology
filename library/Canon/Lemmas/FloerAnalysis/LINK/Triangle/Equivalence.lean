/-
The triangle map with a cycle in the second variable gives equivalent link minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.ALG.MinusCriterion
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChainMap
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Laws

/-!
# Triangle maps give equivalent link minus complexes

For three families of curves with numbered pairs `w i`, `z i` of points, each on a component
`comp i`, let `θ` be a cycle of the minus complex of the second pair.  Then `x ↦ F(x, θ)` is a
chain map that moves degree and levels by constants.  If at zero variables it is bijective on the
homology of the associated graded complexes for the levels that the triangles relate, the minus
complexes of the first and of the third pair are filtered homotopy equivalent after a shift of
the gradings (Manolescu, Ozsváth and Sarkar, Section 2; Ozsváth and Szabó, Theorem 9.5).

## Main results

* `FloerAnalysis.Link.Triangle.exists_filteredHomotopyEquivalent_shift`: the equivalence.
-/

open scoped Manifold ContDiff TensorProduct

open HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis.MinusTriangle

noncomputable section

namespace FloerAnalysis.Link.Triangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k r : ℕ} {w z : Fin k → S} {comp : Fin k → Fin r}

variable {α β γ : Fin d → Circle → S}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **Triangles give equivalent link minus complexes.**  The complexes of the pairs `(α, β)` and
`(α, γ)` are equivalent for gradings up to shifts when `θ` is a cycle of `(β, γ)`, rigid triangles
are non-negative at every further point and, for the levels that the triangles through `θ`
relate, the map with `θ` fixed is at zero variables bijective on the homology of the associated
graded complexes. -/
theorem exists_filteredHomotopyEquivalent_shift (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    (hw : ∀ i m, w i ∉ range (α m) ∧ w i ∉ range (β m) ∧ w i ∉ range (γ m))
    (hz : ∀ i m, z i ∉ range (α m) ∧ z i ∉ range (β m) ∧ z i ∉ range (γ m))
    (hends : Ends (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K w)
    (θ : ↥(torus (range ∘ β) ∩ torus (range ∘ γ)))
    (hθ : minusDifferential (range ∘ β) (range ∘ γ) w Jbc (Finsupp.single θ 1) = 0)
    {M : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) → ℤ}
    {A : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) → Fin r → ℚ}
    {M' : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)) → ℤ}
    {A' : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)) → Fin r → ℚ}
    (hM : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1) (μ : ℤ)
      (nw : Fin k → ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ α) (range ∘ β) φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) (w i) φ
        (nw i)) →
      M x - M y = maslovDifference μ nw)
    (hA : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1) (j : Fin r)
      (nw nz : Fin k → ℤ),
      (∀ i, comp i = j →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) (w i) φ (nw i)) →
      (∀ i, comp i = j →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) (z i) φ (nz i)) →
      A x j - A y j = alexanderDifference comp nw nz j)
    (hM' : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) x.1 y.1) (μ : ℤ)
      (nw : Fin k → ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) (w i) φ
        (nw i)) →
      M' x - M' y = maslovDifference μ nw)
    (hA' : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) x.1 y.1) (j : Fin r)
      (nw nz : Fin k → ℤ),
      (∀ i, comp i = j →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) (w i) φ (nw i)) →
      (∀ i, comp i = j →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) (z i) φ (nz i)) →
      A' x j - A' y j = alexanderDifference comp nw nz j)
    (hc : Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) (minusDifferential (range ∘ α) (range ∘ β) w Jab))
    (hc' : Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M')
      (alexanderLevel comp A') (minusDifferential (range ∘ α) (range ∘ γ) w Jac))
    (hjoin : ∀ x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)),
      Nonempty (WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1))
    (hjoin' : ∀ x y : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)),
      Nonempty (WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) x.1 y.1))
    (hrigid : ∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (ψ ψ' : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        x.1 θ.1 v.1) (μ μ' : ℤ) (nw nw' nz nz' : Fin k → ℤ),
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ μ →
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ' μ' →
      (∀ i, IsTriangleMultiplicity (w i) ψ (nw i)) →
      (∀ i, IsTriangleMultiplicity (w i) ψ' (nw' i)) →
      (∀ i, IsTriangleMultiplicity (z i) ψ (nz i)) →
      (∀ i, IsTriangleMultiplicity (z i) ψ' (nz' i)) →
      maslovDifference μ nw = maslovDifference μ' nw' ∧
        ∀ j, alexanderDifference comp nw nz j = alexanderDifference comp nw' nz' j)
    (hpos : ∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        x.1 θ.1 v.1),
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ).Nonempty →
      ∀ i n, IsTriangleMultiplicity (z i) ψ n → 0 ≤ n)
    (hbij : ∀ t : Fin r → ℚ, (∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
        (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
        (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
          x.1 θ.1 v.1) (nw nz : Fin k → ℤ),
        (∀ i, IsTriangleMultiplicity (w i) ψ (nw i)) →
        (∀ i, IsTriangleMultiplicity (z i) ψ (nz i)) →
          ∀ j, A' v j + alexanderDifference comp nw nz j = A x j + t j) →
      ∀ hcomm : HS.sameLevel A (fun v => A' v - t)
            (HS.slot (triangleMap (range ∘ α) (range ∘ β) (range ∘ γ) w K) θ) ∘ₗ
          HS.sameLevel A A
            (constantPart (minusDifferential (range ∘ α) (range ∘ β) w Jab)) =
        HS.sameLevel (fun v => A' v - t) (fun v => A' v - t)
            (constantPart (minusDifferential (range ∘ α) (range ∘ γ) w Jac)) ∘ₗ
          HS.sameLevel A (fun v => A' v - t)
            (HS.slot (triangleMap (range ∘ α) (range ∘ β) (range ∘ γ) w K) θ),
        Function.Bijective (homologyMap _ hcomm)) :
    ∃ (a : ℤ) (t : Fin r → ℚ), FilteredHomotopyEquivalent
      (fun i : Fin k => Pi.single (comp i) (1 : ℚ))
      (maslovPiece M) (alexanderLevel comp A) (minusDifferential (range ∘ α) (range ∘ β) w Jab)
      (maslovPiece fun v => M' v - a) (alexanderLevel comp fun v => A' v - t)
      (minusDifferential (range ∘ α) (range ∘ γ) w Jac) := by
  classical
  have := hends.finite_ab
  have := hends.finite_ac
  have := Fintype.ofFinite ↥(torus (range ∘ α) ∩ torus (range ∘ β))
  have := Fintype.ofFinite ↥(torus (range ∘ α) ∩ torus (range ∘ γ))
  have hfin := fun x v => hends.triangles x θ v
  obtain ⟨a, t, hrel, hmon⟩ := exists_monomial_shifts hα hβ hγ hαβ hβγ hαγ hw hz θ hM hA hM' hA'
    hjoin hjoin' hrigid hfin hpos
  set F := (map (range ∘ α) (range ∘ β) (range ∘ γ) w K).flip (Finsupp.single θ 1)
  have hFd := flip_map_comp_differential hα hβ hγ hαβ hβγ hαγ hw hends hθ
  have hc'' : Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ))
      (maslovPiece fun v => M' v - a) (alexanderLevel comp fun v => A' v - t)
      (minusDifferential (range ∘ α) (range ∘ γ) w Jac) :=
    isFilteredComplex_shift hc' a t
  have hdegF : ∀ e, ∀ c ∈ maslovPiece M e, F c ∈ maslovPiece (fun v => M' v - a) e :=
    fun e c hc => by
    rw [MinusLaws.mem_maslovPiece_iff] at hc ⊢
    intro v m hm
    obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map F hm
    have e1 := (hmon x v m₂ h₂).1
    have e2 := hc x m₁ h₁
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib] at e2 ⊢
    linarith
  have hlevF : ∀ s, ∀ c ∈ alexanderLevel comp A s,
      F c ∈ alexanderLevel comp (fun v => A' v - t) s := fun s c hc => by
    rw [MinusLaws.mem_alexanderLevel_iff] at hc ⊢
    intro v m hm j
    obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map F hm
    have e1 := (hmon x v m₂ h₂).2 j
    have e2 := hc x m₁ h₁ j
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, Pi.sub_apply] at e2 ⊢
    linarith
  refine ⟨a, t, FilteredHomotopyEquivalent.of_sameLevel_bijective hc hc'' F hdegF hlevF hFd ?_⟩
  suffices h : ∀ (g : (↥(torus (range ∘ α) ∩ torus (range ∘ β)) →₀ ZMod 2) →ₗ[ZMod 2]
        (↥(torus (range ∘ α) ∩ torus (range ∘ γ)) →₀ ZMod 2)),
      g = HS.slot (triangleMap (range ∘ α) (range ∘ β) (range ∘ γ) w K) θ →
      ∀ hg : HS.sameLevel A (fun v => A' v - t) g ∘ₗ HS.sameLevel A A
            (constantPart (minusDifferential (range ∘ α) (range ∘ β) w Jab)) =
          HS.sameLevel (fun v => A' v - t) (fun v => A' v - t)
            (constantPart (minusDifferential (range ∘ α) (range ∘ γ) w Jac)) ∘ₗ
            HS.sameLevel A (fun v => A' v - t) g, Function.Bijective (homologyMap _ hg) from
    h _ (constantPart_flip_map (J := K) θ hfin) _
  rintro g rfl hg
  exact hbij t hrel hg

end FloerAnalysis.Link.Triangle
