import Canon.GukovManolescu.KnotSurgery
import Canon.Lemmas.FurtherTheorems.SurgeryNumber.Number
import Canon.Lemmas.FurtherTheorems.SurgeryNumber.Unknot
import Canon.FurtherTheorems.SurgeryNumber

/-!
# Tests of the numbers of spinᶜ structures

* The Chern class of the structure with the number `b` is `2 b` times the new core, of which the
  meridian of the knot is `r` times.
* Conjugation is negation of the numbers.
* For `r = 1` the structure with Turaev's charge `2 j + 1` has the number `j`.
* Lens spaces: on every surgery with the coefficient `p / r` on the unknot there are structures with
  the numbers `(r - 1) / 2` and `-(r + 1) / 2`.
* On `S¹ × S²` a structure has at most one number, and different structures have different numbers.
-/

namespace FurtherTheorems.SurgeryNumber.Tests

open AlgebraicTopology FurtherTheory Knot.SphereTube
open scoped ContDiff Manifold

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℤ} {r : ℕ}
  {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {σ : SmoothEulerStructure (𝓡 3) M}
  {b : ℚ}

/-- Property. The structures of surgeries have numbers, those of no other manifolds. -/
theorem isKnotSurgery (h : IsSurgeryNumber K p r o ψ σ b) :
    GukovManolescu.IsKnotSurgery K p r o ψ := by
  obtain ⟨U, m, -, -, -, -, -, -, -, -, -, -, rfl, hψ, -⟩ := h
  exact ⟨U, hψ⟩

/-- Property. The numbers lie in `ℤ + (r + 1) / 2`, and a multiple of `p` may be added. -/
theorem exists_eq_add_and_add (h : IsSurgeryNumber K p r o ψ σ b) :
    (∃ i : ℤ, b = i + (r + 1) / 2) ∧ ∀ i : ℤ, IsSurgeryNumber K p r o ψ σ (b + p * i) := by
  obtain ⟨U, m, C, V, ε, a, a', u, u₀, u₁, G, hG, hm, hψ, hV, hu, hu₀, hu₁, hgl, hσ, n, rfl⟩ := h
  refine ⟨?_, fun i => ⟨U, m, C, V, ε, a, a', u, u₀, u₁, G, hG, hm, hψ, hV, hu, hu₀, hu₁, hgl, hσ,
    n + i, by push_cast; ring⟩⟩
  obtain ⟨k, -, -, -, -, ⟨j, hj⟩, hk, -⟩ := hu₁
  have h1 : (2 : ℚ) * a' = 2 * j + 1 + (ε : ℤ) * r := by
    rw [hj] at hk
    push_cast at hk
    linear_combination -hk
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨r * a + j + p * n, by push_cast at h1 ⊢; linear_combination h1 / 2⟩
  · exact ⟨r * a + j - r + p * n, by push_cast at h1 ⊢; linear_combination h1 / 2⟩

/-- Property. **The sign is harmless**: for both signs the fields are the same, with numbers `a + 1`
and `a` on the exterior, `a - r` and `a` on the solid torus, so that `r a + a'` does not change. -/
theorem neg_one_iff {U : Knot.Tube K} {a : ℤ} {a' : ℚ} {C : Knot.Link (𝓡 3) M 1} {V : Knot.Tube C}
    {u : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y}
    {u₁ : ∀ x : M, TangentSpace (𝓡 3) x} :
    (IsExteriorField U (-1) (a + 1) u ↔ IsExteriorField U 1 a u) ∧
      (IsSolidTorusField V r (-1) (a' - r) u₁ ↔ IsSolidTorusField V r 1 a' u₁) := by
  have h1 : 2 * (a + 1) + ((-1 : ℤˣ) : ℤ) = 2 * a + ((1 : ℤˣ) : ℤ) := by push_cast; ring
  have h2 : 2 * (a' - r) - ((-1 : ℤˣ) : ℤ) * r = 2 * a' - ((1 : ℤˣ) : ℤ) * r := by push_cast; ring
  rw [IsExteriorField, h1, IsSolidTorusField, h2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Value. **The Chern class** of the structure with the number `b` is `2 b` times a class `c`, the
new core, such that the meridian of the knot is `r` times `c`. -/
theorem exists_isEulerChernClass [TopologicalSpace.MetrizableSpace M]
    (h : IsSurgeryNumber K p r o ψ σ b) {T : Knot.Tube K}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {μ : C(stdSimplex ℝ (Fin 2), M)}
    (hμ : ∀ x, μ x = ψ (T 0 (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1)))) {N : ℤ}
    (hN : (N : ℚ) = 2 * b) :
    ∃ c, (r : ℤ) • c =
        cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 μ) ∧
      IsEulerChernClass o σ (N • c) :=
  h.exists_isEulerChernClass hT hμ hN

/-- Property. **Conjugation is negation** of the numbers, on every surgery. -/
theorem conj [TopologicalSpace.MetrizableSpace M] (h : IsSurgeryNumber K p r o ψ σ b) :
    IsSurgeryNumber K p r o ψ σ.conj (-b) :=
  h.conj

/-- Value. **Integral surgeries**: for `r = 1` the structure which Turaev presents by the charge
`2 j + 1` has the number `j`. -/
theorem of_isChargeStructure {U : Knot.Tube K} {j : ℤ}
    (h : Manifold3.IsChargeStructure o U ψ (fun _ => 2 * j + 1) σ) :
    IsSurgeryNumber K ((U.corePair 0).sphereLinkingNumber 0 1) 1 o ψ σ j := by
  obtain ⟨hψ, -, u, C, V, u₀, u₁, G, hG, hu, ⟨s, hs⟩, hu₀, hu₁, hgl, rfl⟩ := h
  refine ⟨U, 0, C, V, 1, j, 0, u, u₀, u₁, G, hG, by simp, hψ,
    ⟨1, -s 0, by norm_num, fun t a θ => ?_⟩, hu, hu₀, ?_, hgl, rfl, 0, by simp⟩
  · rw [hs]
    refine congrArg (fun q => ψ (U 0 q)) (Prod.ext ?_ (congrArg Complex.exp ?_))
    · push_cast
      ring
    · push_cast
      ring
  · obtain ⟨l, W, s, w, hs, hw, hl, hW⟩ := exists_knot_of_isDistinguishedField (hu₁ 0)
    exact ⟨-1, l, W, s, w, by decide, by simp, hs, hw, hl, hW⟩

end

/-- Every surgery on the unknot has structures with the numbers `±(r - 1) / 2` and `±(r + 1) / 2`. -/
theorem exists_isSurgeryNumber_greatCircle {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {p : ℤ} {r : ℕ} (hr : r ≠ 0)
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) (fun _ => p) (fun _ => r)
      o ψ) (k ε : ℤˣ) :
    ∃ σ, IsSurgeryNumber greatCircle p r o ψ σ ((r * (k : ℤ) - (ε : ℤ)) / 2) := by
  have h (ε : ℤˣ) : ∃ σ, IsSurgeryNumber greatCircle p r o ψ σ (((ε : ℤ) * r - 1) / 2) := by
    obtain ⟨C, V, x, y, u, u₀, u₁, G, hG, hd, hV, hu, hu₀, hu₁, hgl⟩ :=
      exists_isGluedField_greatCircle (k := ε) (by exact_mod_cast hr) hψ
        ((Int.units_eq_one_or ε).imp (by rintro rfl; rfl) (by rintro rfl; rfl))
    obtain ⟨l, W, s, w, hs, hw, hl, hW⟩ := exists_knot_of_isDistinguishedField hu₁
    exact ⟨_, tube 0, p, C, V, ε, 0, ((ε : ℤ) * r - 1) / 2, u, u₀, u₁, G, hG,
      by simp [sphereLinkingNumber_corePair_tube], hψ, ⟨x, y, hd, hV⟩,
      by simpa [IsExteriorField] using hu, hu₀,
      ⟨-1, l, W, s, w, by decide, by push_cast; ring, hs, hw, hl, hW⟩, hgl, rfl, 0, by simp⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨σ, hσ⟩ := h k
    refine ⟨σ, ?_⟩
    convert hσ using 1
    push_cast
    ring
  · have := hψ.compactSpace_and_metrizableSpace.2
    obtain ⟨σ, hσ⟩ := h (-k)
    refine ⟨σ.conj, ?_⟩
    convert hσ.conj using 1
    push_cast
    ring

/-- Example. **Lens spaces**: every coefficient `p / r` is that of a surgery on the unknot which has
structures with the numbers `±(r - 1) / 2` and `±(r + 1) / 2`. -/
theorem exists_lensSpace {p : ℤ} {r : ℕ} (hr : r ≠ 0) (hpr : IsCoprime p (r : ℤ)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) (fun _ => p) (fun _ => r) o ψ ∧
        ∀ k ε : ℤˣ, ∃ σ, IsSurgeryNumber greatCircle p r o ψ σ ((r * (k : ℤ) - (ε : ℤ)) / 2) := by
  obtain ⟨M, i₁, i₂, i₃, o, hM⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere (tube 0)
    (fun i => preserves_sphereOrientation 0 i) (p := fun _ => p) (q := fun _ => r) fun _ => hpr
  obtain ⟨ψ, hψ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ o).1 hM
  exact ⟨M, i₁, i₂, i₃, o, ψ, hψ, exists_isSurgeryNumber_greatCircle hr hψ⟩

section

variable {M : Type} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- Property. On `S¹ × S²`, the surgery with the coefficient `0` on the unknot, a structure has at
most one number, different structures have different numbers, and conjugation changes the sign. -/
theorem eq_neg_iff_eq_conj
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o ψ)
    {σ τ : SmoothEulerStructure (𝓡 3) M} {b c : ℚ}
    (hσ : IsSurgeryNumber greatCircle 0 1 o ψ σ b) (hτ : IsSurgeryNumber greatCircle 0 1 o ψ τ c) :
    (b = c ↔ σ = τ) ∧ (b = -c ↔ σ = τ.conj) := by
  obtain ⟨D, hD, hconj, h⟩ := exists_number_greatCircle_zero hψ
  rw [h σ b hσ, h τ c hτ, ← Int.cast_neg, Int.cast_inj, Int.cast_inj, ← hconj]
  exact ⟨hD.eq_iff, hD.eq_iff⟩

/-- Example. On `S¹ × S²` there is a structure with the number `1` whose conjugate has the number
`-1`. -/
theorem exists_isSurgeryNumber_one
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o ψ) :
    ∃ σ : SmoothEulerStructure (𝓡 3) M, IsSurgeryNumber greatCircle 0 1 o ψ σ 1 ∧
      IsSurgeryNumber greatCircle 0 1 o ψ σ.conj (-1) := by
  obtain ⟨σ, hσ⟩ := exists_isSurgeryNumber_greatCircle one_ne_zero hψ 1 (-1)
  obtain ⟨τ, hτ⟩ := exists_isSurgeryNumber_greatCircle one_ne_zero hψ (-1) 1
  norm_num at hσ hτ
  exact ⟨σ, hσ, (eq_neg_iff_eq_conj hψ hτ hσ).2.1 rfl ▸ hτ⟩

end

end FurtherTheorems.SurgeryNumber.Tests
