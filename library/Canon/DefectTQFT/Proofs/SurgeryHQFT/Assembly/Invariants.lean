/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Neutral
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.SphereValue
import Canon.Lemmas.Manifold.SphereConnected

/-!
# Invariants of a theory with the values of presentations

A theory with gluing anomaly whose value on a closed connected manifold is, for every presentation
by surgery, the anomaly factor of the weight times the value of the presentation, has the surgery
invariants as soon as presentations exist; it then sends the 3-sphere to the inverse of the rank.

## Main results

* `DefectTQFT.SurgeryHQFT.neutralGaussSum_eq`: the negative Gauss sum is the same for all
  representatives.
* `DefectTQFT.SurgeryHQFT.hasSurgeryInvariants_of_presentations`: the invariants.
* `DefectTQFT.SurgeryHQFT.value_sphere`: the value of the 3-sphere.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

/-- The negative neutral Gauss sum does not depend on the representatives. -/
theorem neutralGaussSum_eq (hS : S.IsGModular) {m n : ℕ} {I : Fin m → C} {J : Fin n → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) (hJ : S.grading.IsRepresentativeSimples k 1 J) :
    neutralGaussSum S I hI.mem false = neutralGaussSum S J hJ.mem false :=
  (gaussSum_neutral hS hI).symm.trans (gaussSum_neutral hS hJ)

variable {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)

/-- **Values of presentations give surgery invariants.** -/
theorem hasSurgeryInvariants_of_presentations (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D)
    (E : ExtendedHQFT X x k)
    (hpres : ∀ (W : XCobordism.{0} X x 2) (_ : IsEmpty W.xBase₀.M) (_ : IsEmpty W.xBase₁.M),
      ConnectedSpace W.W → ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (t : Fin n → G)
        (d : ReshetikhinTuraev.Component w → G),
          IsXBraidSurgery φ w t d W.orientation.toOrientation W.charMap)
    (hval : ∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
      (h₁ : IsEmpty W.toXCobordism.xBase₁.M), ConnectedSpace W.toXCobordism.W →
      ∀ (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)) (n : ℕ)
        (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) (d : ReshetikhinTuraev.Component w → G)
        (h : IsXBraidSurgery φ w t d W.toXCobordism.orientation.toOrientation
          W.toXCobordism.charMap),
        E.value W h₀ h₁ = (D / neutralGaussSum S (R 1) (hR 1).mem false) ^ W.weight *
          xSurgeryValue k S D N R (fun a => (hR a).mem) w t d h.1) :
    E.HasSurgeryInvariants S D φ := by
  intro W h₀ h₁ hconn
  choose N R hR using hS.1.exists_simples
  obtain ⟨n, w, t, d, h⟩ := hpres W.toXCobordism h₀ h₁ hconn
  have h0 : ∀ (N' : G → ℕ) (R' : ∀ a, Fin (N' a) → C)
      (hR' : ∀ a, S.grading.IsRepresentativeSimples k a (R' a)) (n' : ℕ)
      (w' : List (Fin (n' - 1) × Bool)) (t' : Fin n' → G)
      (d' : ReshetikhinTuraev.Component w' → G)
      (h' : IsXBraidSurgery φ w' t' d' W.toXCobordism.orientation.toOrientation
        W.toXCobordism.charMap),
      E.value { W with weight := 0 } h₀ h₁ =
        xSurgeryValue k S D N' R' (fun a => (hR' a).mem) w' t' d' h'.1 :=
    fun N' R' hR' n' w' t' d' h' => by
      simpa using hval { W with weight := 0 } h₀ h₁ hconn N' R' hR' n' w' t' d' h'
  refine ⟨xSurgeryValue k S D N R (fun a => (hR a).mem) w t d h.1, fun z' => ⟨?_, fun e => ?_⟩,
    fun m I hI => ?_⟩
  · rintro ⟨N', R', hR', n', w', t', d', h', -, -, -, rfl⟩
    exact (h0 N' R' hR' n' w' t' d' h').symm.trans (h0 N R hR n w t d h)
  · exact ⟨N, R, hR, n, w, t, d, h, hS, hD, hconn, e⟩
  · rw [hval W h₀ h₁ hconn N R hR n w t d h, neutralGaussSum_eq hS hI (hR 1)]

/-- A theory with the surgery invariants sends the 3-sphere of weight zero to the inverse of the
rank, with every map. -/
theorem value_sphere (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D) {E : ExtendedHQFT X x k}
    (hE : E.HasSurgeryInvariants S D φ) (W : WeightedXCobordism X x)
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M)
    (e : W.toXCobordism.W ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hw : W.weight = 0) : E.value W h₀ h₁ = D⁻¹ := by
  have := Manifold.connectedSpace_sphere 3
  have hconn : ConnectedSpace W.toXCobordism.W :=
    e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  obtain ⟨z, hz, hv⟩ := hE W h₀ h₁ hconn
  obtain ⟨N, I, hI⟩ := hS.1.exists_simples 1
  rw [hv N I hI, hw, zpow_zero, one_mul]
  exact eq_inv_of_sphere φ hS hD e hz

end DefectTQFT.SurgeryHQFT

end
