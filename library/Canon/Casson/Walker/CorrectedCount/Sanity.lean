/-
Tests for Walker's corrected count of representations.
-/
import Canon.Casson.Walker.CorrectedCount
import Canon.Casson.Walker.CorrectedCount.Witnesses.Casson
import Canon.Casson.Walker.CorrectedCount.Witnesses.GenusOne
import Canon.Casson.Walker.CorrectedCount.Witnesses.GenusZero
import Canon.Casson.Walker.CorrectedCount.Witnesses.Infinite
import Canon.Casson.Walker.CorrectedCount.Witnesses.Isotopy
import Canon.Casson.Walker.CorrectedCount.Witnesses.LensValue
import Canon.Casson.Walker.CorrectedCount.Witnesses.Quaternion
import Canon.Casson.Walker.CorrectedCount.Witnesses.Reversal
import Canon.Lemmas.Walker.LensSpace.WalkerValue
import Canon.Lemmas.Walker.Perturbation.SmoothFamily
import Canon.Lemmas.Walker.Quaternion.Model

/-!
# Tests for the corrected count

* The 3-sphere has the value `0` only, by its splitting into two balls.
* The lens space `L(p, p - 1)` of odd order `p` has the value `-(p - 1) (p - 2) / (12 p)` and no
  other, so `L(3, 2)` has the value `-1/18`.  Walker's surgery formula gives the same number.
* The value changes its sign with the orientation of the manifold.
* For an integral homology sphere it is minus the intersection number in Casson's invariant.
* The quaternion splitting, with one irreducible class and four central characters in common, has
  the corrected intersection number `1`, whatever the isotopy.
* The product of the two-sphere and the circle, whose first homology is infinite, has no value.
* The twists along a separating curve are an isotopy compatible with the stratification, the
  conjugations by a one-parameter group are none.
-/

namespace ComparisonTheorems.Walker.CorrectedCountSanity

open Set Manifold3
open Casson.IsCassonOrientation
open Published3 (lensLower lensUpper)
open scoped Manifold ContDiff

section Isotopy

variable {Γ : Type*} [Group Γ]

/-- The constant family of the identity is an isotopy compatible with the stratification. -/
theorem isStratifiedIsotopy_one : IsStratifiedIsotopy (Γ := Γ) fun _ => 1 := .one

/-- One such isotopy followed by another is one again. -/
theorem isStratifiedIsotopy_mul
    {Φ Ψ : ℝ → Equiv.Perm (Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (hΦ : IsStratifiedIsotopy Φ) (hΨ : IsStratifiedIsotopy Ψ) :
    IsStratifiedIsotopy fun t => Φ t * Ψ t := hΦ.mul hΨ

/-- For the group of a closed surface of genus two some isotopy compatible with the stratification
moves a representation. -/
theorem exists_isStratifiedIsotopy_ne {a b : Fin 2 → Γ} (hab : SU2Rep.IsStandardGenerators a b) :
    ∃ Φ : ℝ → Equiv.Perm (Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ),
      IsStratifiedIsotopy Φ ∧ ∃ t ρ, Φ t ρ ≠ ρ :=
  ⟨_, isStratifiedIsotopy_handleTwist hab 0, exists_handleTwist_apply_ne hab⟩

/-- The conjugations by the elements of a one-parameter group are no isotopy compatible with the
stratification: they move abelian representations. -/
theorem not_isStratifiedIsotopy_conj :
    ¬ IsStratifiedIsotopy fun t : ℝ =>
      conjPerm (Γ := Multiplicative ℤ) (Gauge.torusSU2 (Circle.exp t)) :=
  ComparisonTheorems.Walker.not_isStratifiedIsotopy_conj.2

end Isotopy

section Infinite

attribute [local instance] HeegaardFloer.SphereCircleModel.fact_finrank
  HeegaardFloer.SphereCircleModel.chartedSpace HeegaardFloer.SphereCircleModel.isManifold

/-- The product of the two-sphere and the circle has no value. -/
theorem not_isCorrectedCount_sphereCircle
    (o : Manifold.Orientation (𝓡 3) HeegaardFloer.SphereCircleModel.Space) (v : ℝ) :
    ¬ IsCorrectedCount o isHeegaardSplitting_sphereCircle v :=
  ComparisonTheorems.Walker.not_isCorrectedCount_sphereCircle o v

end Infinite

section GenusZero

/-- **The 3-sphere has the value `0`** and no other, by its splitting into two hemispheres. -/
theorem isCorrectedCount_sphere_iff {v : ℝ} :
    IsCorrectedCount (Manifold.sphereOrientation 3)
      (isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
        (-EuclideanSpace.single 3 1) (by simp)) v ↔ v = 0 :=
  ComparisonTheorems.Walker.isCorrectedCount_sphere_iff

end GenusZero

section GenusOne

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {W₁ W₂ : Set M}

/-- The value of the corrected count from a marking of a splitting of genus one. -/
theorem isCorrectedCount_of_isMarking (hs : IsHeegaardSplitting 1 W₁ W₂) {x₀ : M}
    {hx₀ : x₀ ∈ W₁ ∩ W₂} {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ}
    {ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ))}
    {c : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩)}
    {x₁ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩)}
    {x₂ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)}
    (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    (hab : SU2Rep.IsStandardGenerators
      (fun i => FundamentalGroup.map
        (⟨inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface W₁ W₂ ψ), ↥(W₁ ∩ W₂))) ⟨x₀, hψ⟩ (evenTerms c i))
      (fun i => FundamentalGroup.map
        (⟨inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface W₁ W₂ ψ), ↥(W₁ ∩ W₂))) ⟨x₀, hψ⟩ (oddTerms c i)))
    {m n : Fin (2 * 1) → ℤ}
    (h₁ : ∀ k, FundamentalGroup.map
      ⟨inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hψ⟩ (c k) =
        x₁ 0 ^ m k)
    (h₂ : ∀ k, FundamentalGroup.map
      ⟨inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩ (c k) =
        x₂ 0 ^ n k)
    {I : (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩ →* Circle) → ℝ}
    (hI : ∀ χ, abelianRep χ ∈ Torus.solidTorus c m ∩ Torus.solidTorus c n →
      MeetCleanly (Torus.solidTorus c m) (Torus.solidTorus c n) χ ∧
        IsCorrectionTerm c (fun _ => Torus.solidTorus c m) (Torus.solidTorus c n) χ (I χ))
    {v : ℝ} (hv : firstHomologyOrder M * v =
      (∑ᶠ χ ∈ {χ | abelianRep χ ∈ Torus.solidTorus c m ∩ Torus.solidTorus c n}, I χ) / 2) :
    IsCorrectedCount o hs v := by
  have hS := Casson.CliffordSplitting.isEmpty_locus (hab.mul_comm_of_le_one le_rfl)
  have hG₁ := Casson.CliffordSplitting.isEmpty_locus (mul_comm_of_basis x₁)
  have hG₂ := Casson.CliffordSplitting.isEmpty_locus (mul_comm_of_basis x₂)
  have e₁ : movedRestrictions (inclusionHom sdiff_subset hψ)
      (inclusionHom inter_subset_left hx₀) id = Torus.solidTorus c m :=
    movedRestrictions_eq_solidTorus c x₁ fun k =>
    (FundamentalGroup.map_comp_apply _ _ _ _).symm.trans (h₁ k)
  have e₂ : movedRestrictions (inclusionHom sdiff_subset hψ)
      (inclusionHom inter_subset_right hx₀) id = Torus.solidTorus c n :=
    movedRestrictions_eq_solidTorus c x₂ fun k =>
    (FundamentalGroup.map_comp_apply _ _ _ _).symm.trans (h₂ k)
  have := hs.hasTraceCharts_fst hx₀.1
  have := hs.hasTraceCharts_snd hx₀.2
  have := hs.hasTraceCharts_inter hx₀
  refine ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, fun _ => 1, hm, isStratifiedIsotopy_one, ?_⟩
  refine ⟨⟨isEmptyElim, isEmptyElim⟩, ⟨isEmptyElim, isEmptyElim⟩, ⟨isEmptyElim, isEmptyElim⟩,
    isEmptyElim, isEmptyElim, I, Casson.CliffordSplitting.isPresentationOrientation_of_isEmpty x₁ _,
    Casson.CliffordSplitting.isPresentationOrientation_of_isEmpty x₂ _,
    ⟨hab, fun ρ hρ => (hS.false ⟨_, hρ⟩).elim⟩, fun σ hσ => (hG₁.false ⟨_, hσ⟩).elim,
    fun σ hσ => (hG₂.false ⟨_, hσ⟩).elim, isEmptyElim, ?_, ?_⟩
  · intro χ hχ
    have h := hI χ (by rwa [← e₁, ← e₂])
    rwa [← e₁, ← e₂] at h
  · rw [hv, ← e₁, ← e₂]
    exact (sub_eq_self.2 (Int.cast_eq_zero.2 (finsum_of_isEmpty _))).symm

end GenusOne

section LensSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- **The lens space `L(p, p - 1)` of odd order `p = 2 m + 1` has the value
`-(p - 1) (p - 2) / (12 p)`.** -/
theorem isCorrectedCount_lensSpace_odd {m : ℕ}
    {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ : IsLensSpaceProjection (𝓡 3) (2 * m + 1) (2 * m) (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π)
    (hs : IsHeegaardSplitting 1 (lensLower (π ∘ complexCoordinates))
      (lensUpper (π ∘ complexCoordinates))) :
    IsCorrectedCount o hs (-(2 * m) * (2 * m - 1) / (12 * (2 * m + 1))) := by
  have hdet : (![-(m + 1), m] : Fin 2 → ℤ) 0 * ![(m : ℤ), -(m + 1)] 1 -
      ![-(m + 1 : ℤ), m] 1 * ![(m : ℤ), -(m + 1)] 0 = (2 * m + 1 : ℕ) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  have hdvd : ∀ k, ((2 * m + 1 : ℕ) : ℤ) ∣
      (![-(m + 1), m] : Fin 2 → ℤ) k + 2 * m * ![(m : ℤ), -(m + 1)] k :=
    Fin.forall_fin_two.2 ⟨⟨m - 1, by simp; ring⟩, ⟨-m, by simp; ring⟩⟩
  have hp : 0 < 2 * m + 1 := by omega
  obtain ⟨Θ, -, hr, -⟩ := exists_torus_lens hp hπ hdet hdvd
  have hx₀ := hr.subset (mem_range_self (1, 1))
  obtain ⟨ψ, hψ, ℓ, c, x₁, x₂, hm, h₁, h₂⟩ :=
    exists_isMarking_lens hp hπ ho hdet hdvd rfl rfl hx₀
  obtain ⟨r, hr, hsum⟩ := OddLensSpace.exists_isCorrectionTerm c (m := m)
  refine isCorrectedCount_of_isMarking hs hm
    (isStandardGenerators_lens hp hπ rfl rfl hm.1 hx₀ hψ c) h₁ h₂
    (fun χ hχ => ⟨OddLensSpace.meetCleanly c hχ.1 hχ.2, hr χ hχ⟩) ?_
  have hp' : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  rw [hsum, firstHomologyOrder_of_projection hp hπ]
  push_cast
  field_simp
  ring

/-- The lens space `L(3, 2)` has the value `-1/18`. -/
theorem isCorrectedCount_lensSpace {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ : IsLensSpaceProjection (𝓡 3) 3 2 (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π)
    (hs : IsHeegaardSplitting 1 (lensLower (π ∘ complexCoordinates))
      (lensUpper (π ∘ complexCoordinates))) : IsCorrectedCount o hs (-1 / 18) := by
  convert isCorrectedCount_lensSpace_odd (m := 1) hπ ho hs using 1
  norm_num

/-- The lens space `L(p, p - 1)` of odd order has no other value, whatever the marking and the
isotopy. -/
theorem isCorrectedCount_lensSpace_odd_iff {m : ℕ}
    {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ : IsLensSpaceProjection (𝓡 3) (2 * m + 1) (2 * m) (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π)
    (hs : IsHeegaardSplitting 1 (lensLower (π ∘ complexCoordinates))
      (lensUpper (π ∘ complexCoordinates))) {v : ℝ} :
    IsCorrectedCount o hs v ↔ v = -(2 * m) * (2 * m - 1) / (12 * (2 * m + 1)) :=
  ⟨eq_of_isCorrectedCount_lensSpace hπ ho hs, fun h => h ▸ isCorrectedCount_lensSpace_odd hπ ho hs⟩

/-- For every odd number `p = 2 m + 1` there are an oriented 3-manifold, the lens space
`L(p, p - 1)`, and a Heegaard splitting of genus one with this value and no other. -/
theorem exists_isCorrectedCount_iff (m : ℕ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M) (W₁ W₂ : Set M) (hs : IsHeegaardSplitting 1 W₁ W₂),
      ∀ v : ℝ, IsCorrectedCount o hs v ↔ v = -(2 * m) * (2 * m - 1) / (12 * (2 * m + 1)) := by
  obtain ⟨M, _, _, _, _, o, π, hπ, ho, hs⟩ := exists_lensSpace (p := 2 * m + 1) (q := 2 * m)
    (by omega) ⟨1, -1, by push_cast; ring⟩
  exact ⟨M, _, _, _, _, o, _, _, hs, fun _ => isCorrectedCount_lensSpace_odd_iff hπ ho hs⟩

/-- The number `-1/6`, which the lens space `L(3, 2)` would have without the division by the order
of its first homology, is no value of it. -/
theorem not_isCorrectedCount_lensSpace {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ : IsLensSpaceProjection (𝓡 3) 3 2 (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π)
    (hs : IsHeegaardSplitting 1 (lensLower (π ∘ complexCoordinates))
      (lensUpper (π ∘ complexCoordinates))) : ¬ IsCorrectedCount o hs (-1 / 6) := fun h => by
  have := eq_of_isCorrectedCount_lensSpace (m := 1) hπ ho hs h
  norm_num at this

/-- **The surgery formula gives the same number.**  For the lens space `L(p, p - 1)` of odd order
the only value is that of each function with the properties of Walker's invariant. -/
theorem isCorrectedCount_lensSpace_iff_of_isWalkerInvariant
    {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → ℚ} (hlam : Casson.IsWalkerInvariant lam)
    {M : BordismB.ClosedOrientedManifold 3} (hM : IsRationalHomologySphere (𝓡 3) M.carrier) {m : ℕ}
    {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier}
    (hπ : IsLensSpaceProjection (𝓡 3) (2 * m + 1) (2 * m) (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves M.orientation π)
    (hs : IsHeegaardSplitting 1 (lensLower (π ∘ complexCoordinates))
      (lensUpper (π ∘ complexCoordinates))) {v : ℝ} :
    IsCorrectedCount M.orientation hs v ↔ v = lam M hM := by
  have h := dedekindSum_sub_one (p := 2 * m + 1) (by omega)
  rw [isCorrectedCount_lensSpace_odd_iff hπ ho hs,
    eq_dedekindSum_of_isOrientedLensSpace hlam hM ⟨by omega, π, hπ, ho⟩]
  push_cast at h
  rw [add_sub_cancel_right] at h
  rw [h]
  push_cast
  ring_nf

/-- Whatever the marking and the isotopy, a value of `L(3, 2)` differs from `-1/18` by a multiple of
`1/12`. -/
theorem exists_int_of_isCorrectedCount_lensSpace
    {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ : IsLensSpaceProjection (𝓡 3) 3 2 (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π)
    (hs : IsHeegaardSplitting 1 (lensLower (π ∘ complexCoordinates))
      (lensUpper (π ∘ complexCoordinates))) {v : ℝ} (h : IsCorrectedCount o hs v) :
    ∃ n : ℤ, v = -1 / 18 + n / 12 := by
  have := eq_of_isCorrectedCount_lensSpace (m := 1) hπ ho hs h
  exact ⟨0, by norm_num at this ⊢; exact this⟩

end LensSpace

section Orientation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The value changes its sign with the orientation of the manifold.** -/
theorem isCorrectedCount_neg_iff {g : ℕ} {W₁ W₂ : Set M} {hs : IsHeegaardSplitting g W₁ W₂}
    {v : ℝ} : IsCorrectedCount (-o) hs (-v) ↔ IsCorrectedCount o hs v :=
  ComparisonTheorems.Walker.isCorrectedCount_neg_iff

attribute [local instance] finrank_real_complexPlane_eq_three_add_one in
/-- The lens space `L(3, 1)`, which is `L(3, 2)` with the opposite orientation, has the value `1/18`
and no other. -/
theorem isCorrectedCount_neg_lensSpace_iff
    {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hπ : IsLensSpaceProjection (𝓡 3) 3 2 (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π)
    (hs : IsHeegaardSplitting 1 (lensLower (π ∘ complexCoordinates))
      (lensUpper (π ∘ complexCoordinates))) {v : ℝ} : IsCorrectedCount (-o) hs v ↔ v = 1 / 18 := by
  rw [← neg_neg v, isCorrectedCount_neg_iff, isCorrectedCount_lensSpace_odd_iff (m := 1) hπ ho hs,
    neg_neg, neg_eq_iff_eq_neg]
  norm_num

end Orientation

section IntegralHomologySphere

open SU2Rep

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {W₁ W₂ : Set M} {x₀ : M}
  {hx₀ : x₀ ∈ W₁ ∩ W₂}

/-- **For an integral homology sphere** minus the intersection number of the representation spaces
of the two handlebodies is a value, with the orientations of Casson's conventions. -/
theorem isCorrectedCount_of_isCassonOrientation (hs : IsHeegaardSplitting g W₁ W₂)
    [HasTraceCharts (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩) (6 * g - 6)]
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
      (irreducibleLocus (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩))}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
      (irreducibleLocus (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩))}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6))
      (irreducibleLocus (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩))}
    (ho : Casson.IsCassonOrientation g o W₁ W₂ x₀ hx₀ hs o₁ o₂ oS)
    {r₁ : irreducibleLocus (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩) →
      irreducibleLocus (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩)}
    {r₂ : irreducibleLocus (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩) →
      irreducibleLocus (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩)}
    (hr₁ : IsMovedRestriction (inclusionHom inter_subset_left hx₀) id r₁)
    (hr₂ : IsMovedRestriction (inclusionHom inter_subset_right hx₀) id r₂)
    (ht : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂) :
    IsCorrectedCount o hs (-Manifold.intersectionNumber o₁ o₂ oS r₁ r₂) :=
  ComparisonTheorems.Walker.isCorrectedCount_of_isCassonOrientation hs ho hr₁ hr₂ ht

end IntegralHomologySphere

section Quaternion

open SU2Rep

variable {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]
  {c : FreeGroupBasis (Fin (2 * 2)) F} {p : F →* Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
  {x₁ : FreeGroupBasis (Fin 2) G₁} {x₂ : FreeGroupBasis (Fin 2) G₂}

/-- **The corrected intersection number of the quaternion splitting** is `1`. -/
theorem isCorrectedIntersection_quaternion_iff [HasTraceCharts G₁ (3 * 2 - 3)]
    [HasTraceCharts G₂ (3 * 2 - 3)] [HasTraceCharts Γ (6 * 2 - 6)]
    (h : Quaternion.IsSplitting (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i)) j₁ j₂ x₁
      x₂) {w : ℝ} : IsCorrectedIntersection c p j₁ j₂ x₁ x₂ (fun _ => 1) w ↔ w = 1 :=
  ⟨(isCorrectedIntersection_quaternion h).2 _ w .one,
    fun hw => hw ▸ (isCorrectedIntersection_quaternion h).1⟩

/-- There are homomorphisms from the group of a surface of genus two to a free group with this
corrected intersection number. -/
theorem exists_isCorrectedIntersection_iff : ∃ j₁ j₂ : SurfaceGroup 2 →* FreeGroup (Fin 2), ∀ w : ℝ,
    IsCorrectedIntersection (.ofFreeGroup (Fin (2 * 2))) (PresentedGroup.mk {boundaryWord 2}) j₁ j₂
      (.ofFreeGroup (Fin 2)) (.ofFreeGroup (Fin 2)) (fun _ => 1) w ↔ w = 1 :=
  have ⟨j₁, j₂, h⟩ := Quaternion.exists_isSplitting
  ⟨j₁, j₂, fun _ => isCorrectedIntersection_quaternion_iff h⟩

/-- **A value in genus two**: a manifold `M` with a marking by which its splitting is the quaternion
splitting has the value `v` with `|H₁(M; ℤ)| v = 1`. -/
theorem isCorrectedCount_quaternion {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {W₁ W₂ : Set M} (hs : IsHeegaardSplitting 2 W₁ W₂) {x₀ : M}
    {hx₀ : x₀ ∈ W₁ ∩ W₂} {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ}
    {ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ))}
    {c : FreeGroupBasis (Fin (2 * 2)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩)}
    {x₁ : FreeGroupBasis (Fin 2) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩)}
    {x₂ : FreeGroupBasis (Fin 2) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)}
    (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    (h : Quaternion.IsSplitting (fun i => inclusionHom sdiff_subset hψ (evenTerms c i))
      (fun i => inclusionHom sdiff_subset hψ (oddTerms c i)) (inclusionHom inter_subset_left hx₀)
      (inclusionHom inter_subset_right hx₀) x₁ x₂) {v : ℝ} (hv : firstHomologyOrder M * v = 1) :
    IsCorrectedCount o hs v := by
  have := hs.hasTraceCharts_fst hx₀.1
  have := hs.hasTraceCharts_snd hx₀.2
  have := hs.hasTraceCharts_inter hx₀
  refine ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, fun _ => 1, hm, isStratifiedIsotopy_one, ?_⟩
  rw [hv]
  exact (isCorrectedIntersection_quaternion h).1

/-- Every isotopy that is compatible with the stratification gives this number. -/
theorem eq_one_of_isCorrectedIntersection [HasTraceCharts G₁ (3 * 2 - 3)]
    [HasTraceCharts G₂ (3 * 2 - 3)] [HasTraceCharts Γ (6 * 2 - 6)]
    (h : Quaternion.IsSplitting (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i)) j₁ j₂ x₁
      x₂) {Φ : ℝ → Equiv.Perm (Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    (hΦ : IsStratifiedIsotopy Φ) {w : ℝ} (hw : IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w) :
    w = 1 :=
  (isCorrectedIntersection_quaternion h).2 Φ w hΦ hw

end Quaternion

end ComparisonTheorems.Walker.CorrectedCountSanity
