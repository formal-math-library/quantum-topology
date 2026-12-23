/-
Walker's correction terms of the standard splitting of a lens space.
-/
import Canon.Casson.Walker.CorrectionTerm.Witnesses.Splitting
import Canon.Lemmas.Walker.LensSpace.Model
import Canon.Lemmas.Walker.LensSpace.OddLensSpace
import Canon.Lemmas.Walker.LensSpace.Unique
import Canon.Lemmas.Walker.Marking.Change

/-!
# The correction terms of a lens space

The Heegaard surface of the standard splitting of a lens space is a torus.  Its group is
commutative, so no isotopy moves the representations.  The correction terms of every marking are
those of the standard one, in which the generators of the torus are powers of the cores of the two
solid tori.

## Main results

* `ComparisonTheorems.Walker.exists_basis_lens`: the correction terms from the standard words.
* `ComparisonTheorems.Walker.exists_orderOf_eq_isCorrectionTerm`: those of `L(p, p - 1)` for `p` odd.
-/

open Function Set Manifold3 SU2Rep
open Casson.IsCassonOrientation
open Published3 (lensLower lensUpper)
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- An isotopy of the representations of a commutative group does not move them. -/
theorem IsStratifiedIsotopy.eq_one {Γ : Type*} [Group Γ]
    {Φ : ℝ → Equiv.Perm (Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    (h : ∀ x y : Γ, x * y = y * x) : Φ = fun _ => 1 :=
  have := Casson.CliffordSplitting.isEmpty_locus h
  funext fun t => Equiv.ext fun ρ => hΦ.2.2.2.2 t ρ fun hρ =>
    (this.false (⟨_, ρ, rfl, hρ⟩ : irreducibleLocus Γ)).elim

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {W₁ W₂ : Set M}
  {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {x₀ : M} {hx₀ : x₀ ∈ W₁ ∩ W₂}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ}
  {ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ))}
  {c : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩)}
  {x₁ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩)}
  {x₂ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)}
  {Φ : ℝ → Equiv.Perm (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →*
    Matrix.specialUnitaryGroup (Fin 2) ℂ)}

/-- **The correction terms of a lens space** from the standard words of its generators. -/
theorem exists_basis_lens {p : ℕ} {q : ℤ} (hp : 0 < p)
    (hπ : IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π)
    (hW₁ : lensLower (π ∘ complexCoordinates) = W₁) (hW₂ : lensUpper (π ∘ complexCoordinates) = W₂)
    {i j : Fin 2 → ℤ} (hdet : i 0 * j 1 - i 1 * j 0 = p) (hij : ∀ k, (p : ℤ) ∣ i k + q * j k)
    (hs : IsHeegaardSplitting 1 W₁ W₂) (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    (hΦ : IsStratifiedIsotopy Φ) :
    ∃ b : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩),
      movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
        (inclusionHom inter_subset_left hx₀) id = Torus.solidTorus b i ∧
      movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
        (inclusionHom inter_subset_right hx₀) id = Torus.solidTorus b j ∧
      ∀ (χ : FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →* Circle) (r : ℝ),
        IsCorrectionTerm c
          (fun s => movedRestrictions
            (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
            (inclusionHom inter_subset_left hx₀) (Φ s))
          (movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
            (inclusionHom inter_subset_right hx₀) id)
          (χ.comp (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)) r ↔
        IsCorrectionTerm b (fun _ => Torus.solidTorus b i) (Torus.solidTorus b j)
          (χ.comp (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)) r := by
  obtain ⟨ψ', hψ', ℓ', c', y₁, y₂, hm', h₁, h₂⟩ :=
    exists_isMarking_lens hp hπ ho hdet hij hW₁ hW₂ hx₀
  obtain ⟨b, hb, hbc⟩ := Casson.exists_isMarking_transport hs.isConnected_inter.isPreconnected
    (fun x hx => by subst hW₁ hW₂; exact exists_isDiscChart_lens hp hπ ho hx) hm hm'
  have e₁ : movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
      (inclusionHom inter_subset_left hx₀) id = Torus.solidTorus b i :=
    range_comp_eq_solidTorus b y₁ fun k => (congrArg (inclusionHom inter_subset_left hx₀)
      (hbc k)).trans ((FundamentalGroup.map_comp_apply _ _ _ _).symm.trans (h₁ k))
  have e₂ : movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
      (inclusionHom inter_subset_right hx₀) id = Torus.solidTorus b j :=
    range_comp_eq_solidTorus b y₂ fun k => (congrArg (inclusionHom inter_subset_right hx₀)
      (hbc k)).trans ((FundamentalGroup.map_comp_apply _ _ _ _).symm.trans (h₂ k))
  refine ⟨b, e₁, e₂, fun χ r => ?_⟩
  have hc := Casson.isConj_commutatorWord_of_isMarking hm hb
  have hQ₁ := comp_conj_mem_movedRestrictions_iff
    (p := inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
    (j := inclusionHom inter_subset_left hx₀) (φ := id) fun _ _ => rfl
  have hQ₂ := comp_conj_mem_movedRestrictions_iff
    (p := inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
    (j := inclusionHom inter_subset_right hx₀) (φ := id) fun _ _ => rfl
  have hQ (s : ℝ) : movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
      (inclusionHom inter_subset_left hx₀) (Φ s) = Torus.solidTorus b i := by
    rw [hΦ.eq_one ((isStandardGenerators_inclusionHom hs hm).mul_comm_of_le_one le_rfl)]
    exact e₁
  simp only [hQ, e₂]
  rw [e₁] at hQ₁
  rw [e₂] at hQ₂
  exact ⟨isCorrectionTerm_of_isConj hc (fun _ => hQ₁) hQ₂,
    isCorrectionTerm_of_isConj hc.symm (fun _ => hQ₁) hQ₂⟩

/-- The first character of the lens space `L(p, p - 1)` of odd order `p = 2 m + 1` has the order
`p`. -/
theorem orderOf_character_firstLog {F : Type*} [Group F] (c : FreeGroupBasis (Fin (2 * 1)) F)
    (m : ℕ) : orderOf (character (OddLensSpace.firstLog c m 1)) = 2 * m + 1 := by
  set ξ := character (OddLensSpace.firstLog c m 1)
  have h1 : ξ ^ (2 * m + 1) = 1 := by
    refine c.ext_hom _ _ fun k => ?_
    rw [MonoidHom.pow_apply, LensSpace.character_apply, OddLensSpace.firstLog_apply,
      ← Circle.exp_nsmul, MonoidHom.one_apply, Circle.exp_eq_one]
    have hp : (2 * m + 1 : ℝ) ≠ 0 := by positivity
    refine ⟨-(![-(m + 1), m] : Fin 2 → ℤ) k, ?_⟩
    push_cast
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
  have h2 := orderOf_dvd_of_pow_eq_one h1
  by_contra h
  obtain ⟨k, hk⟩ := h2
  have hk1 : 1 < k := by
    rcases k with _ | _ | k
    · omega
    · exact absurd (by omega) h
    · omega
  have hm : orderOf ξ ≤ m := by nlinarith
  have h3 : (orderOf ξ : ℤ) = 0 := OddLensSpace.injOn_zpow c (m := m) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (by
      beta_reduce
      rw [zpow_natCast, pow_orderOf_eq_one, zpow_zero])
  have h4 : 0 < 2 * m + 1 := by omega
  rw [hk, Nat.cast_eq_zero.1 h3, zero_mul] at h4
  exact lt_irrefl _ h4

/-- **The correction terms of the lens space `L(p, p - 1)`** of odd order `p = 2 m + 1`. -/
theorem exists_orderOf_eq_isCorrectionTerm {m : ℕ}
    (hπ : IsLensSpaceProjection (𝓡 3) (2 * m + 1) (2 * m : ℕ) (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π)
    (hW₁ : lensLower (π ∘ complexCoordinates) = W₁) (hW₂ : lensUpper (π ∘ complexCoordinates) = W₂)
    (hs : IsHeegaardSplitting 1 W₁ W₂) (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    (hΦ : IsStratifiedIsotopy Φ) :
    ∃ χ : FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →* Circle, orderOf χ = 2 * m + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ m → ∀ r : ℝ,
        IsCorrectionTerm c
          (fun s => movedRestrictions
            (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
            (inclusionHom inter_subset_left hx₀) (Φ s))
          (movedRestrictions (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)
            (inclusionHom inter_subset_right hx₀) id)
          ((χ ^ j).comp (inclusionHom (A := puncturedSurface W₁ W₂ ψ) sdiff_subset hψ)) r ↔
          r = (1 - 4 * j + 8 * j ^ 2 / (2 * m + 1)) / 2 := by
  obtain ⟨b, e₁, e₂, hb⟩ := exists_basis_lens (i := ![-(m + 1), m]) (j := ![(m : ℤ), -(m + 1)])
    (Nat.succ_pos _) hπ ho hW₁ hW₂ (by simp; ring)
    (Fin.forall_fin_two.2 ⟨⟨m - 1, by simp; ring⟩, ⟨-m, by simp; ring⟩⟩) hs hm hΦ
  have hp := surjective_inclusionHom_sdiff hs hm
  have h1 := OddLensSpace.smul_mem_first b (m := m) 1 1
  rw [one_smul, ← e₁] at h1
  obtain ⟨χ, hχ⟩ := exists_comp_eq_of_abelianRep_mem hp (surjective_inclusionHom_left hs) h1
  refine ⟨χ.comp (inclusionHom inter_subset_left hx₀), ?_, fun j hj hjm r => ?_⟩
  · rw [← orderOf_character_firstLog b m, hχ]
    exact (orderOf_injective (MonoidHom.compHom' _)
      (fun _ _ h => (MonoidHom.cancel_right hp).1 h) _).symm
  · have h2 := OddLensSpace.isCorrectionTerm b hjm
    rw [if_neg hj.ne', OddLensSpace.character_firstLog, hχ] at h2
    refine (hb _ _).trans ?_
    first
    | exact Torus.isCorrectionTerm_iff b ⟨-1, -1, by simp⟩ ⟨-1, -1, by simp⟩ h2
    | exact LensSpace.isCorrectionTerm_iff_eq b ⟨-1, -1, by simp⟩ ⟨-1, -1, by simp⟩ h2
    | exact isCorrectionTerm_iff_eq b ⟨-1, -1, by simp⟩ ⟨-1, -1, by simp⟩ h2
    | exact ⟨fun h => Torus.isCorrectionTerm_unique b ⟨-1, -1, by simp⟩ ⟨-1, -1, by simp⟩ h h2,
        by rintro rfl; exact h2⟩
    | exact ⟨fun h => h.unique h2, by rintro rfl; exact h2⟩

end ComparisonTheorems.Walker
