/-
Walker's corrected count for splittings of genus one.
-/
import Canon.Lemmas.Walker.Assembly.CountTransport
import Canon.Lemmas.Walker.LensSpace.Model
import Canon.Lemmas.Walker.Marking.Change

/-!
# The corrected count of a lens space and the standard marking

The corrected count of a lens space, computed from any marking of the standard splitting, is also
the one that the standard marking gives.

## Main results

* `ComparisonTheorems.Walker.IsCorrectedIntersection.of_isMarking`: change of the marking.
* `ComparisonTheorems.Walker.exists_isCorrectionTerm_of_isCorrectedCount`: the count from the correction
  terms of the standard words.
-/

open Set Manifold3 Matrix SU2Rep
open Casson.IsCassonOrientation
open Published3 (lensLower lensUpper)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

section Marking

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {W₁ W₂ : Set M} {x₀ : M}
  {hx₀ : x₀ ∈ W₁ ∩ W₂} {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ}
  {hψ' : x₀ ∈ puncturedSurface W₁ W₂ ψ'} {ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ))}
  {ℓ' : C(Circle, ↥(puncturedSurface W₁ W₂ ψ'))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩)}
  {c' : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ') ⟨x₀, hψ'⟩)}
  {x₁ x₁' : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩)}
  {x₂ x₂' : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)}

/-- When every point of the surface of a splitting lies in an adapted chart, the corrected
intersection numbers of one marking are those of every other one with the same base point. -/
theorem IsCorrectedIntersection.of_isMarking
    [HasTraceCharts (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩) (6 * g - 6)]
    (hconn : IsPreconnected (W₁ ∩ W₂))
    (hcov : ∀ x ∈ W₁ ∩ W₂, ∃ χ : EuclideanSpace ℝ (Fin 3) → M, IsDiscChart o W₁ W₂ χ ∧ x ∈ range χ)
    (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    (hm' : IsMarking o W₁ W₂ x₀ hx₀ ψ' hψ' ℓ' c' x₁' x₂')
    {Φ : ℝ → Equiv.Perm
      (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hΦ : IsStratifiedIsotopy Φ) {w : ℝ}
    (h : IsCorrectedIntersection c' (inclusionHom sdiff_subset hψ')
      (inclusionHom inter_subset_left hx₀) (inclusionHom inter_subset_right hx₀) x₁' x₂' Φ w) :
    IsCorrectedIntersection c (inclusionHom sdiff_subset hψ)
      (inclusionHom inter_subset_left hx₀) (inclusionHom inter_subset_right hx₀) x₁ x₂ Φ w := by
  obtain ⟨b, hb, hbc⟩ := Casson.exists_isMarking_transport hconn hcov hm hm'
  let e := c'.repr.trans b.repr.symm
  have he : ∀ i, b i = e (c' i) := fun i =>
    congrArg b.repr.symm (c'.repr_apply_coe i).symm
  have hbc' : ∀ i, inclusionHom sdiff_subset hψ (b i) = inclusionHom sdiff_subset hψ' (c' i) := hbc
  have hp : ∀ y, inclusionHom sdiff_subset hψ (e y) = inclusionHom sdiff_subset hψ' y :=
    DFunLike.congr_fun (c'.ext_hom ((inclusionHom sdiff_subset hψ).comp e.toMonoidHom) _
      fun i => (congrArg _ (he i).symm).trans (hbc' i))
  have h' := h.of_mulEquiv (c' := b) (p' := inclusionHom sdiff_subset hψ)
    (j₁' := inclusionHom inter_subset_left hx₀) (j₂' := inclusionHom inter_subset_right hx₀)
    (x₁' := x₁') (x₂' := x₂') e (.refl _) (.refl _) (.refl _) he hp (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have hj : ∀ {H : Set M} (hH : W₁ ∩ W₂ ⊆ H), inclusionHom (sdiff_subset.trans hH) hψ =
      (inclusionHom hH hx₀).comp (inclusionHom sdiff_subset hψ) := fun hH =>
    MonoidHom.ext fun q => FundamentalGroup.map_comp_apply ⟨inclusion hH, continuous_inclusion hH⟩
      ⟨inclusion sdiff_subset, continuous_inclusion sdiff_subset⟩ ⟨x₀, hψ⟩ q
  have hpos : ∀ {b : FreeGroupBasis (Fin (2 * g))
      (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩)} {y₁ y₂},
      IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ b y₁ y₂ → IsPositiveBasis b y₁ y₂
        ((inclusionHom inter_subset_left hx₀).comp (inclusionHom sdiff_subset hψ))
        ((inclusionHom inter_subset_right hx₀).comp (inclusionHom sdiff_subset hψ)) :=
    fun h => (congrArg₂ (IsPositiveBasis _ _ _) (hj _) (hj _)).mp h.2.2.2
  exact IsCorrectedIntersection.of_isConj (Casson.isConj_commutatorWord_of_isMarking hb hm)
    (hpos hb) (hpos hm) hΦ.2.2.2.1 h'

end Marking

/-- The representations that extend to a solid torus in which the generators of the punctured torus
are powers of the core. -/
theorem movedRestrictions_eq_solidTorus {F Γ G : Type*} [Group F] [Group Γ] [Group G]
    (c : FreeGroupBasis (Fin (2 * 1)) F) {p : F →* Γ} {j : Γ →* G} (x : FreeGroupBasis (Fin 1) G)
    {n : Fin (2 * 1) → ℤ} (h : ∀ k, j (p (c k)) = x 0 ^ n k) :
    movedRestrictions p j id = Torus.solidTorus c n := range_comp_eq_solidTorus c x h

section LensSpace

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {π : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {p : ℕ} {q : ℤ} {i j : Fin 2 → ℤ}

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- The corrected count of a lens space is given by the correction terms of the standard words. -/
theorem exists_isCorrectionTerm_of_isCorrectedCount (hp : 0 < p)
    (hπ : IsLensSpaceProjection (𝓡 3) p q (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π) (hdet : i 0 * j 1 - i 1 * j 0 = p)
    (hij : ∀ k, (p : ℤ) ∣ i k + q * j k)
    (hs : IsHeegaardSplitting 1 (lensLower (π ∘ complexCoordinates))
      (lensUpper (π ∘ complexCoordinates))) {v : ℝ} (h : IsCorrectedCount o hs v) :
    ∃ (F : Type u) (_ : Group F) (c : FreeGroupBasis (Fin (2 * 1)) F) (I : (F →* Circle) → ℝ),
      (∀ χ, abelianRep χ ∈ Torus.solidTorus c i ∩ Torus.solidTorus c j →
        IsCorrectionTerm c (fun _ => Torus.solidTorus c i) (Torus.solidTorus c j) χ (I χ)) ∧
      p * v = (∑ᶠ χ ∈ {χ | abelianRep χ ∈ Torus.solidTorus c i ∩ Torus.solidTorus c j}, I χ) /
        2 := by
  obtain ⟨x₀, hx₀, ψ', hψ', ℓ', c', x₁', x₂', Φ, hm', hΦ, h⟩ := h
  obtain ⟨ψ, hψ, ℓ, c, x₁, x₂, hm, h₁, h₂⟩ := exists_isMarking_lens hp hπ ho hdet hij rfl rfl hx₀
  have := hs.hasTraceCharts_fst hx₀.1
  have := hs.hasTraceCharts_snd hx₀.2
  have := hs.hasTraceCharts_inter hx₀
  have h' := IsCorrectedIntersection.of_isMarking hs.isConnected_inter.isPreconnected
    (fun x => exists_isDiscChart_lens hp hπ ho) hm hm' hΦ h
  have hS := Casson.CliffordSplitting.isEmpty_locus
    ((isStandardGenerators_lens hp hπ rfl rfl hm.1 hx₀ hψ c).mul_comm_of_le_one le_rfl)
  have hG₁ := Casson.CliffordSplitting.isEmpty_locus (mul_comm_of_basis x₁)
  have hid : ∀ t, ⇑(Φ t) = id := fun t => funext fun ρ =>
    hΦ.2.2.2.2 t ρ fun hρ => hS.false ⟨_, ρ, rfl, hρ⟩
  have e₁ : movedRestrictions (inclusionHom sdiff_subset hψ)
      (inclusionHom inter_subset_left hx₀) id = Torus.solidTorus c i :=
    movedRestrictions_eq_solidTorus c x₁ fun k =>
      (FundamentalGroup.map_comp_apply _ _ _ _).symm.trans (h₁ k)
  have e₂ : movedRestrictions (inclusionHom sdiff_subset hψ)
      (inclusionHom inter_subset_right hx₀) id = Torus.solidTorus c j :=
    movedRestrictions_eq_solidTorus c x₂ fun k =>
      (FundamentalGroup.map_comp_apply _ _ _ _).symm.trans (h₂ k)
  obtain ⟨o₁, o₂, oS, r₁, r₂, I, -, -, -, -, -, -, hI, hw⟩ := h'
  simp only [hid] at hI hw
  rw [← firstHomologyOrder_of_projection hp hπ]
  refine ⟨_, _, c, I, ?_, ?_⟩
  · rw [← e₁, ← e₂]
    exact fun χ hχ => (hI χ hχ).2
  · rw [← e₁, ← e₂]
    exact hw.trans (sub_eq_self.2 (Int.cast_eq_zero.2 (finsum_of_isEmpty _)))

end LensSpace

end ComparisonTheorems.Walker

end
