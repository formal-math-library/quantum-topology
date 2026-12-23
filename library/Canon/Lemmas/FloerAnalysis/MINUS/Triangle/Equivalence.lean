/-
The triangle map with a cycle in the second variable gives equivalent minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Triangle.Equivalence

/-!
# Triangle maps give equivalent minus complexes

For three families of curves with one basepoint `w` and one further point `z`, let `θ` be a
generator of the second pair that is a cycle of the minus complex.  Then `x ↦ F(x, θ)` is a chain
map that moves degree and levels by constants.  If the hat triangle map with `θ` fixed is
bijective on the homology of the associated graded complexes for the levels that the triangles
relate, the minus complexes of the first and of the third pair are filtered homotopy equivalent
after a shift of the gradings.

## Main results

* `FloerAnalysis.MinusTriangle.exists_filteredHomotopyEquivalent_shift`: the equivalence.
-/

open scoped Manifold ContDiff TensorProduct

open HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.MinusTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {w z : S}

variable {α β γ : Fin d → Circle → S}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **Triangles give equivalent minus complexes.**  The complexes of the pairs `(α, β)` and
`(α, γ)` are equivalent for gradings up to shifts when `θ` is a cycle of `(β, γ)` and, for the
levels that the triangles through `θ` relate, the hat triangle map with `θ` fixed is bijective on
the homology of the associated graded complexes. -/
theorem exists_filteredHomotopyEquivalent_shift (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    (hw : ∀ k, w ∉ range (α k) ∧ w ∉ range (β k) ∧ w ∉ range (γ k))
    (hz : ∀ k, z ∉ range (α k) ∧ z ∉ range (β k) ∧ z ∉ range (γ k))
    (hends : Ends (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K (fun _ : Fin 1 => w))
    (θ : ↥(torus (range ∘ β) ∩ torus (range ∘ γ)))
    (hθ : minusDifferential (range ∘ β) (range ∘ γ) (fun _ : Fin 1 => w) Jbc
      (Finsupp.single θ 1) = 0)
    {M : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) → ℤ}
    {A : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) → Fin 1 → ℚ}
    {M' : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)) → ℤ}
    {A' : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)) → Fin 1 → ℚ}
    (hM : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1) (μ : ℤ)
      (nw : Fin 1 → ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ α) (range ∘ β) φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) w φ
        (nw i)) →
      M x - M y = maslovDifference μ nw)
    (hA : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1) (j : Fin 1)
      (nw nz : Fin 1 → ℤ),
      (∀ i, id i = j →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) w φ (nw i)) →
      (∀ i, id i = j →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z φ (nz i)) →
      A x j - A y j = alexanderDifference (id : Fin 1 → Fin 1) nw nz j)
    (hM' : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) x.1 y.1) (μ : ℤ)
      (nw : Fin 1 → ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) w φ
        (nw i)) →
      M' x - M' y = maslovDifference μ nw)
    (hA' : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) x.1 y.1) (j : Fin 1)
      (nw nz : Fin 1 → ℤ),
      (∀ i, id i = j →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) w φ (nw i)) →
      (∀ i, id i = j →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) z φ (nz i)) →
      A' x j - A' y j = alexanderDifference (id : Fin 1 → Fin 1) nw nz j)
    (hc : Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) (minusDifferential (range ∘ α) (range ∘ β) (fun _ : Fin 1 => w) Jab))
    (hc' : Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M')
      (alexanderLevel id A') (minusDifferential (range ∘ α) (range ∘ γ) (fun _ : Fin 1 => w) Jac))
    (hjoin : ∀ x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)),
      Nonempty (WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1))
    (hjoin' : ∀ x y : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)),
      Nonempty (WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) x.1 y.1))
    (hrigid : ∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (ψ ψ' : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        x.1 θ.1 v.1) (μ μ' n n' m m' : ℤ),
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ μ →
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ' μ' →
      IsTriangleMultiplicity w ψ n → IsTriangleMultiplicity w ψ' n' →
      IsTriangleMultiplicity z ψ m → IsTriangleMultiplicity z ψ' m' →
        μ - 2 * n = μ' - 2 * n' ∧ m - n = m' - n')
    (hpos : ∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        x.1 θ.1 v.1),
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ).Nonempty →
      ∀ n, IsTriangleMultiplicity z ψ n → 0 ≤ n)
    (hbij : ∀ t : ℚ, (∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
        (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
        (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
          x.1 θ.1 v.1) (n m : ℤ),
        IsTriangleMultiplicity w ψ n → IsTriangleMultiplicity z ψ m →
          A' v 0 + ((m : ℚ) - n) = A x 0 + t) →
      ∀ hcomm : HS.sameLevel A (fun v j => A' v j - t)
            (HS.slot (triangleMap (range ∘ α) (range ∘ β) (range ∘ γ) (fun _ : Fin 1 => w) K) θ) ∘ₗ
          HS.sameLevel A A
            (constantPart (minusDifferential (range ∘ α) (range ∘ β) (fun _ : Fin 1 => w) Jab)) =
        HS.sameLevel (fun v j => A' v j - t) (fun v j => A' v j - t)
            (constantPart (minusDifferential (range ∘ α) (range ∘ γ) (fun _ : Fin 1 => w) Jac)) ∘ₗ
          HS.sameLevel A (fun v j => A' v j - t)
            (HS.slot (triangleMap (range ∘ α) (range ∘ β) (range ∘ γ) (fun _ : Fin 1 => w) K) θ),
        Function.Bijective (homologyMap _ hcomm)) :
    ∃ (a : ℤ) (t : Fin 1 → ℚ), FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
      (maslovPiece M) (alexanderLevel id A)
      (minusDifferential (range ∘ α) (range ∘ β) (fun _ : Fin 1 => w) Jab)
      (maslovPiece fun v => M' v - a) (alexanderLevel id fun v => A' v - t)
      (minusDifferential (range ∘ α) (range ∘ γ) (fun _ : Fin 1 => w) Jac) := by
  refine Link.Triangle.exists_filteredHomotopyEquivalent_shift (comp := (id : Fin 1 → Fin 1))
    (z := fun _ => z) hα hβ hγ hαβ hβγ hαγ (fun _ => hw) (fun _ => hz) hends θ hθ hM hA hM' hA'
    hc hc' hjoin hjoin' (fun x v ψ ψ' μ μ' nw nw' nz nz' hμ hμ' hnw hnw' hnz hnz' => ?_)
    (fun x v ψ h0 hne _ n hn => hpos x v ψ h0 hne n hn) fun t hrel hcomm => ?_
  · obtain ⟨h1, h2⟩ := hrigid x v ψ ψ' μ μ' _ _ _ _ hμ hμ' (hnw 0) (hnw' 0) (hnz 0) (hnz' 0)
    refine ⟨by simp only [maslovDifference, Fin.sum_univ_one]; omega, fun j => ?_⟩
    simp only [alexanderDifference, id_eq, Subsingleton.elim j 0, Finset.sum_filter,
      Fin.sum_univ_one, if_true]
    exact_mod_cast h2
  · have key := hbij (t 0) fun x v ψ n m hn hm => by
      have := hrel x v ψ (fun _ => n) (fun _ => m) (fun _ => hn) (fun _ => hm) 0
      simpa [alexanderDifference, Finset.filter_true_of_mem] using this
    suffices h : ∀ L : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)) → Fin 1 → ℚ,
        L = (fun v j => A' v j - t 0) →
        ∀ hg : HS.sameLevel A L
              (HS.slot (triangleMap (range ∘ α) (range ∘ β) (range ∘ γ) (fun _ : Fin 1 => w) K) θ)
              ∘ₗ HS.sameLevel A A
              (constantPart (minusDifferential (range ∘ α) (range ∘ β) (fun _ : Fin 1 => w) Jab)) =
            HS.sameLevel L L
              (constantPart (minusDifferential (range ∘ α) (range ∘ γ) (fun _ : Fin 1 => w) Jac))
              ∘ₗ HS.sameLevel A L
              (HS.slot (triangleMap (range ∘ α) (range ∘ β) (range ∘ γ) (fun _ : Fin 1 => w) K) θ),
          Function.Bijective (homologyMap _ hg) from
      h _ (funext₂ fun v j => by rw [Pi.sub_apply, Subsingleton.elim j 0]) hcomm
    rintro L rfl hg
    exact key hg

end FloerAnalysis.MinusTriangle
