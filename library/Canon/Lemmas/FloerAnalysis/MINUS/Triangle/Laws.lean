/-
Degrees and levels of the triangle map with a fixed generator in the second variable.
-/
import Canon.Lemmas.FloerAnalysis.ALG.MinusEquivalence
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.HS.TriangleInjective
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Map
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Degrees and levels of the triangle map with a fixed second variable

Let potentials on the generators of the first and of the third pair change along classes of discs
by a fixed linear function of the index and the multiplicities, as gradings do.  If any two
generators of a pair are joined and this function agrees on the classes of triangles with the same
corners, it changes along all triangles with a fixed generator `θ` by one shift.  So the monomials
of `F(·, θ)` have the degree of their source up to one shift and do not raise its level by more
than one shift.

## Main results

* `FloerAnalysis.MinusTriangle.exists_shift`: one shift for all triangles through `θ`.
* `FloerAnalysis.MinusTriangle.exists_monomial_shifts`: the degrees and levels of the monomials.
* `FloerAnalysis.MinusTriangle.constantPart_flip_map`: with no variable it is the map on hat
  complexes.
-/

open scoped Manifold ContDiff TensorProduct

open HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.MinusTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S}

/-- **One shift for all triangles through a generator.**  A linear function `c₀ μ + ∑ e i n_{p i}`
of the index and the multiplicities that gives the differences of `A` along the discs of the first
pair and of `A'` along those of the third, and agrees on triangles with the same corners, has one
value plus the difference of `A'` and `A` on all triangles with the middle corner `θ`. -/
theorem exists_shift (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ) {ι : Type*} [Fintype ι]
    (p : ι → S) (hp : ∀ i k, p i ∉ range (α k) ∧ p i ∉ range (β k) ∧ p i ∉ range (γ k))
    {R : Type*} [CommRing R] (c₀ : R) (e : ι → R)
    (A : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) → R)
    (A' : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)) → R)
    (θ : ↥(torus (range ∘ β) ∩ torus (range ∘ γ)))
    (hA : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1) (μ : ℤ) (n : ι → ℤ),
      IsMaslovIndex (range ∘ α) (range ∘ β) φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) (p i) φ (n i)) →
      A x - A y = c₀ * μ + ∑ i, e i * n i)
    (hA' : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) x.1 y.1) (μ : ℤ) (n : ι → ℤ),
      IsMaslovIndex (range ∘ α) (range ∘ γ) φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) (p i) φ (n i)) →
      A' x - A' y = c₀ * μ + ∑ i, e i * n i)
    (hjoin : ∀ x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)),
      Nonempty (WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1))
    (hjoin' : ∀ x y : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)),
      Nonempty (WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) x.1 y.1))
    (hrigid : ∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (ψ ψ' : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        x.1 θ.1 v.1) (μ μ' : ℤ) (n n' : ι → ℤ),
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ μ →
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ' μ' →
      (∀ i, IsTriangleMultiplicity (p i) ψ (n i)) → (∀ i, IsTriangleMultiplicity (p i) ψ' (n' i)) →
      c₀ * μ + ∑ i, e i * n i = c₀ * μ' + ∑ i, e i * n' i) :
    ∃ s : R, ∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        x.1 θ.1 v.1) (μ : ℤ) (n : ι → ℤ),
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ μ →
      (∀ i, IsTriangleMultiplicity (p i) ψ (n i)) →
      A' v + (c₀ * μ + ∑ i, e i * n i) = A x + s := by
  by_cases hne : ∃ (x₀ : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (v₀ : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (ψ₀ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        x₀.1 θ.1 v₀.1) (μ₀ : ℤ) (n₀ : ι → ℤ),
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ₀ μ₀ ∧
        ∀ i, IsTriangleMultiplicity (p i) ψ₀ (n₀ i)
  swap
  · exact ⟨0, fun x v ψ μ n hμ hn => absurd ⟨x, v, ψ, μ, n, hμ, hn⟩ hne⟩
  obtain ⟨x₀, v₀, ψ₀, μ₀, n₀, hμ₀, hn₀⟩ := hne
  refine ⟨A' v₀ + (c₀ * μ₀ + ∑ i, e i * n₀ i) - A x₀, fun x v ψ μ n hμ hn => ?_⟩
  obtain ⟨φ⟩ := hjoin x₀ x
  obtain ⟨φ'⟩ := hjoin' v v₀
  obtain ⟨μ₁, hμ₁, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ φ
  obtain ⟨μ₂, hμ₂, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hα hγ hαγ φ'
  choose n₁ hn₁ using fun i => (CLS.existsUnique_hasClassMultiplicity
    (a := range ∘ α) (b := range ∘ β) (fun k => (hp i k).1) (fun k => (hp i k).2.1) φ).exists
  choose n₂ hn₂ using fun i => (CLS.existsUnique_hasClassMultiplicity
    (a := range ∘ α) (b := range ∘ γ) (fun k => (hp i k).1) (fun k => (hp i k).2.2) φ').exists
  have key := hrigid x₀ v₀ ψ₀ (spliceThird (spliceFirst φ ψ) φ') μ₀ (μ₁ + μ + μ₂) n₀
    (fun i => n₁ i + n i + n₂ i) hμ₀
    (Polygon.isTriangleIndex_spliceThird hα hβ hγ hαβ hβγ hαγ
      (Polygon.isTriangleIndex_spliceFirst hα hβ hγ hαβ hβγ hαγ hμ₁ hμ) hμ₂) hn₀
    fun i => isTriangleMultiplicity_spliceThird (fun k => (hp i k).1) (fun k => (hp i k).2.1)
      (fun k => (hp i k).2.2) (isTriangleMultiplicity_spliceFirst (fun k => (hp i k).1)
        (fun k => (hp i k).2.1) (fun k => (hp i k).2.2) (hn₁ i) (hn i)) (hn₂ i)
  have h₁ := hA x₀ x φ μ₁ n₁ hμ₁ hn₁
  have h₂ := hA' v v₀ φ' μ₂ n₂ hμ₂ hn₂
  simp only [Int.cast_add, mul_add, Finset.sum_add_distrib] at key
  linear_combination h₁ + h₂ - key

variable {l r : ℕ} {w z : Fin l → S} {comp : Fin l → Fin r}
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **Degrees and levels of the monomials of `F(·, θ)`.**  With gradings up to shifts of the first and
the third pair, joined generators, triangles with the same corners agreeing on `μ - 2 n_w` and on
`n_z - n_w`, and rigid triangles non-negative at `z`, there are shifts `s` and `t` such that a
monomial `U^m v` of `F(x, θ)` has `M' v - 2|m| = M x + s` and level at most `A x + t`; along all
classes of triangles through `θ` the levels differ by `t` and the multiplicities. -/
theorem exists_monomial_shifts (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    (hw : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k))
    (hz : ∀ i k, z i ∉ range (α k) ∧ z i ∉ range (β k) ∧ z i ∉ range (γ k))
    [Finite ↥(torus (range ∘ α) ∩ torus (range ∘ γ))]
    (θ : ↥(torus (range ∘ β) ∩ torus (range ∘ γ)))
    {M : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) → ℤ}
    {A : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) → Fin r → ℚ}
    {M' : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)) → ℤ}
    {A' : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)) → Fin r → ℚ}
    (hM : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1) (μ : ℤ)
      (nw : Fin l → ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ α) (range ∘ β) φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) (w i) φ
        (nw i)) →
      M x - M y = maslovDifference μ nw)
    (hA : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1) (j : Fin r)
      (nw nz : Fin l → ℤ),
      (∀ i, comp i = j →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) (w i) φ (nw i)) →
      (∀ i, comp i = j →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) (z i) φ (nz i)) →
      A x j - A y j = alexanderDifference comp nw nz j)
    (hM' : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) x.1 y.1) (μ : ℤ)
      (nw : Fin l → ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) (w i) φ
        (nw i)) →
      M' x - M' y = maslovDifference μ nw)
    (hA' : ∀ (x y : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) x.1 y.1) (j : Fin r)
      (nw nz : Fin l → ℤ),
      (∀ i, comp i = j →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) (w i) φ (nw i)) →
      (∀ i, comp i = j →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ γ) (z i) φ (nz i)) →
      A' x j - A' y j = alexanderDifference comp nw nz j)
    (hjoin : ∀ x y : ↥(torus (range ∘ α) ∩ torus (range ∘ β)),
      Nonempty (WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1))
    (hjoin' : ∀ x y : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)),
      Nonempty (WhitneyClass (torus (range ∘ α)) (torus (range ∘ γ)) x.1 y.1))
    (hrigid : ∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (ψ ψ' : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        x.1 θ.1 v.1) (μ μ' : ℤ) (nw nw' nz nz' : Fin l → ℤ),
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ μ →
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ' μ' →
      (∀ i, IsTriangleMultiplicity (w i) ψ (nw i)) →
      (∀ i, IsTriangleMultiplicity (w i) ψ' (nw' i)) →
      (∀ i, IsTriangleMultiplicity (z i) ψ (nz i)) →
      (∀ i, IsTriangleMultiplicity (z i) ψ' (nz' i)) →
      maslovDifference μ nw = maslovDifference μ' nw' ∧
        ∀ j, alexanderDifference comp nw nz j = alexanderDifference comp nw' nz' j)
    (hfin : ∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ))),
      Finite (RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) J x.1 θ.1 v.1))
    (hpos : ∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        x.1 θ.1 v.1),
      IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ).Nonempty →
      ∀ i n, IsTriangleMultiplicity (z i) ψ n → 0 ≤ n) :
    ∃ (s : ℤ) (t : Fin r → ℚ), (∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ)))
      (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ)) x.1 θ.1 v.1)
      (nw nz : Fin l → ℤ), (∀ i, IsTriangleMultiplicity (w i) ψ (nw i)) →
      (∀ i, IsTriangleMultiplicity (z i) ψ (nz i)) →
        ∀ j, A' v j + alexanderDifference comp nw nz j = A x j + t j) ∧
      ∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
        (v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ))),
      ∀ m ∈ ((map (range ∘ α) (range ∘ β) (range ∘ γ) w J).flip (Finsupp.single θ 1)
        (Finsupp.single x 1) v).support,
      M' v - 2 * ∑ i, (m i : ℤ) = M x + s ∧
        ∀ j, A' v j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) ≤ A x j + t j := by
  classical
  have hwz : ∀ (i : Fin l ⊕ Fin l) k, Sum.elim w z i ∉ range (α k) ∧
      Sum.elim w z i ∉ range (β k) ∧ Sum.elim w z i ∉ range (γ k) :=
    Sum.rec hw hz
  have hzt : ∀ (i : Fin l) {x : ↥(torus (range ∘ α) ∩ torus (range ∘ β))}
      {v : ↥(torus (range ∘ α) ∩ torus (range ∘ γ))}
      (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        x.1 θ.1 v.1), ∃ n, IsTriangleMultiplicity (z i) ψ n := fun i x v ψ =>
    exists_isTriangleMultiplicity (fun k => (hz i k).1) (fun k => (hz i k).2.1)
      (fun k => (hz i k).2.2) ψ
  obtain ⟨s, hs⟩ := exists_shift hα hβ hγ hαβ hβγ hαγ (Sum.elim w z) hwz (1 : ℤ)
    (Sum.elim (fun _ => -2) fun _ => 0) M M' θ
    (fun x y φ μ n hμ hn => by
      rw [hM x y φ μ (n ∘ Sum.inl) hμ fun i => hn (Sum.inl i)]
      simp [maslovDifference, Finset.mul_sum, sub_eq_add_neg, Fintype.sum_sum_type])
    (fun x y φ μ n hμ hn => by
      rw [hM' x y φ μ (n ∘ Sum.inl) hμ fun i => hn (Sum.inl i)]
      simp [maslovDifference, Finset.mul_sum, sub_eq_add_neg, Fintype.sum_sum_type])
    hjoin hjoin' fun x v ψ ψ' μ μ' n n' hμ hμ' hn hn' => by
      have := (hrigid x v ψ ψ' μ μ' _ _ _ _ hμ hμ' (fun i => hn (Sum.inl i))
        (fun i => hn' (Sum.inl i)) (fun i => hn (Sum.inr i)) fun i => hn' (Sum.inr i)).1
      simpa [maslovDifference, Finset.mul_sum, sub_eq_add_neg, Fintype.sum_sum_type] using this
  choose t ht using fun j => exists_shift hα hβ hγ hαβ hβγ hαγ (Sum.elim w z) hwz (0 : ℚ)
    (Sum.elim (fun i => if comp i = j then -1 else 0) fun i => if comp i = j then 1 else 0)
    (fun x => A x j) (fun v => A' v j) θ
    (fun x y φ μ n hμ hn => by
      rw [hA x y φ j (n ∘ Sum.inl) (n ∘ Sum.inr) (fun i _ => hn (Sum.inl i))
        fun i _ => hn (Sum.inr i)]
      simp [alexanderDifference, Fintype.sum_sum_type, Finset.sum_filter, ← Finset.sum_add_distrib,
        sub_eq_neg_add, apply_ite₂])
    (fun x y φ μ n hμ hn => by
      rw [hA' x y φ j (n ∘ Sum.inl) (n ∘ Sum.inr) (fun i _ => hn (Sum.inl i))
        fun i _ => hn (Sum.inr i)]
      simp [alexanderDifference, Fintype.sum_sum_type, Finset.sum_filter, ← Finset.sum_add_distrib,
        sub_eq_neg_add, apply_ite₂])
    hjoin hjoin' fun x v ψ ψ' μ μ' n n' hμ hμ' hn hn' => by
      have := (hrigid x v ψ ψ' μ μ' _ _ _ _ hμ hμ' (fun i => hn (Sum.inl i))
        (fun i => hn' (Sum.inl i)) (fun i => hn (Sum.inr i)) fun i => hn' (Sum.inr i)).2 j
      simpa [alexanderDifference, Fintype.sum_sum_type, Finset.sum_filter,
        ← Finset.sum_add_distrib, sub_eq_neg_add, apply_ite₂] using this
  refine ⟨s, t, fun x v ψ nw nz hnw hnz j => ?_, fun x v m hm => ?_⟩
  · obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex hα hβ hγ hαβ hβγ hαγ ψ
    have := ht j x v ψ μ (Sum.elim nw nz) hμ (Sum.rec hnw hnz)
    simpa [alexanderDifference, Fintype.sum_sum_type, Finset.sum_filter, ← Finset.sum_add_distrib,
      sub_eq_neg_add, apply_ite₂] using this
  rw [LinearMap.flip_apply] at hm
  obtain ⟨ψ, h0, hmw, hne⟩ := exists_class_of_mem_support (hfin x v) hm
  choose nz hnz using fun i => hzt i ψ
  have hn : ∀ i, IsTriangleMultiplicity (Sum.elim w z i) ψ
      (Sum.elim (fun i => (m i : ℤ)) nz i) := Sum.rec hmw hnz
  refine ⟨?_, fun j => ?_⟩
  · have := hs x v ψ 0 _ h0 hn
    simp only [mul_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Int.cast_zero, Int.cast_id,
      ← Finset.mul_sum] at this
    linarith
  · have := ht j x v ψ 0 _ h0 hn
    have hz0 : 0 ≤ ∑ i, (if comp i = j then (1 : ℚ) else 0) * (nz i : ℚ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by split_ifs <;> norm_num)
        (Int.cast_nonneg (hpos x v ψ h0 hne i _ (hnz i)))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, zero_add] at this
    rw [Finset.sum_filter]
    have hneg : ∑ i, (if comp i = j then (-1 : ℚ) else 0) * ((m i : ℤ) : ℚ) =
        -∑ i, if comp i = j then (m i : ℚ) else 0 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    linarith

/-- With no variable, `F(·, θ)` is the map on hat complexes with its second argument fixed. -/
theorem constantPart_flip_map {a b c : Fin d → Set S} [Finite ↥(torus a ∩ torus c)]
    (θ : ↥(torus b ∩ torus c))
    (hfin : ∀ (x : ↥(torus a ∩ torus b)) (v : ↥(torus a ∩ torus c)),
      Finite (RigidTriangles a b c J x.1 θ.1 v.1)) :
    constantPart ((map a b c w J).flip (Finsupp.single θ 1)) =
      HS.slot (triangleMap a b c w J) θ := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, constantPart_single, HS.slot_apply]
  exact constantCoeff_map_apply x θ v (hfin x v)

end FloerAnalysis.MinusTriangle
