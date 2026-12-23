/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Invariants
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Colours
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Invariance
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.TheoryAssemble
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralBraiding

/-!
# The surgery HQFT from the balls, the values and the presentations

The balls of pillows and of moves make the marked values of the neutral theory invariant, so they
give a homotopy quantum field theory with gluing anomaly; if its values on closed connected
manifolds are those of presentations and presentations exist, it has the surgery invariants, and
it comes from a theory without extension data when the Gauss sums are the rank.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_surgeryHQFT_of_balls`: the theory.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR DefectTQFT.GModular
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped Manifold ContDiff

universe w' v' v

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]

/-- **The surgery HQFT from its three ingredients**: balls of pillows and of the three patterns
of moves, the values of fillings at presentations, and the existence of presentations. -/
theorem exists_surgeryHQFT_of_balls {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X]
    {x : X} (φ : FundamentalGroup.Concat X x ≃* G) (S : BraidedGCrossed k G C) (hS : S.IsGModular)
    (D : k) (hD : IsNeutralRank S D)
    (hpillow :
      letI := neutralBraided S
      letI := S.grading.componentRigid
      letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
      ∀ (c : ∀ g, (S.grading.component g).FullSubcategory),
        (∀ g, colourDim (k := k) c g ≠ 0) → ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg,
          HasPillowBall k c (NeutralBraiding.ofCrossed S) (fun h => h) (isModular_neutral hS) σ g hg)
    (hball :
      letI := neutralBraided S
      letI := S.grading.componentRigid
      letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
      ∀ (c : ∀ g, (S.grading.component g).FullSubcategory),
        (∀ g, colourDim (k := k) c g ≠ 0) → ∀ P ∈ [({0, 1} : Finset (Fin 5)), {1, 4}, {3, 4}],
          ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg,
            HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h) (isModular_neutral hS) σ P g hg)
    (hvalue :
      letI := neutralBraided S
      letI := S.grading.componentRigid
      letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
      ∀ (Z : RTTheory k (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
        pivotalIso_naturality) D) (c : ∀ g, (S.grading.component g).FullSubcategory),
      (∀ g, colourDim (k := k) c g ≠ 0) →
      ∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
        (h₁ : IsEmpty W.toXCobordism.xBase₁.M), ConnectedSpace W.toXCobordism.W →
      ∀ (a : Mark x W.base₀.toXManifold) (b : Mark x W.base₁.toXManifold)
        (F : Filling W.toXCobordism a b)
        (v : Z.obj (markSurface φ c W.base₀ a) →ₗ[k] Z.obj (markSurface φ c W.base₁ b)),
        IsFillingValue φ c (NeutralBraiding.ofCrossed S) (fun h => h) Z.map F v →
      ∀ (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)) (n : ℕ)
        (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) (d : ReshetikhinTuraev.Component w → G)
        (h : IsXBraidSurgery φ w t d W.toXCobordism.orientation.toOrientation
          W.toXCobordism.charMap),
        markUnit φ c Z.isGraphTQFT.1 (M := W.base₁) h₁ b
            (v ((markUnit φ c Z.isGraphTQFT.1 (M := W.base₀) h₀ a).symm 1)) =
          (D / neutralGaussSum S (R 1) (hR 1).mem false) ^ W.weight *
            xSurgeryValue k S D N R (fun a => (hR a).mem) w t d h.1)
    (hpres : ∀ (W : XCobordism.{0} X x 2) (_ : IsEmpty W.xBase₀.M) (_ : IsEmpty W.xBase₁.M),
      ConnectedSpace W.W → ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (t : Fin n → G)
        (d : ReshetikhinTuraev.Component w → G),
          IsXBraidSurgery φ w t d W.orientation.toOrientation W.charMap) :
    ∃ E : ExtendedHQFT X x k, E.HasSurgeryInvariants S D φ ∧
      (∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
        (h₁ : IsEmpty W.toXCobordism.xBase₁.M),
        Nonempty (W.toXCobordism.W ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        W.weight = 0 → (∀ p, W.toXCobordism.charMap p = x) →
        E.value W h₀ h₁ = D⁻¹) ∧
      ((∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
          neutralGaussSum S I hI.mem true = D ∧ neutralGaussSum S I hI.mem false = D) →
        ∃ H : HQFT.{0} X x 2 k, (ExtendedHQFT.ofHQFT H).IsIsomorphic E) := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  obtain ⟨Z, hfin, hig⟩ := exists_neutralTheory hS hD
  have : IsSpherical C := hS.2.1
  obtain ⟨c, hdim⟩ := exists_degreeObjects (γ := S.grading) hS.1
  obtain ⟨E, hval, hH⟩ := exists_extendedHQFT φ c (NeutralBraiding.ofCrossed S) (fun h => h)
    (map := Z.map) Z.isGraphTQFT.1 hfin hdim fun W a b =>
      isChangeInvariant_triangulationValue (S := markSurface φ c W.base₀ a)
        (S' := markSurface φ c W.base₁ b) (V := cobordismBordism W.toXCobordism) Z
        (premodularDim_neutral hS hD) hdim (hpillow c hdim)
        (hball c hdim {0, 1} (by simp)) (hball c hdim {1, 4} (by simp))
        (hball c hdim {3, 4} (by simp)) W.weight
  have hE : E.HasSurgeryInvariants S D φ :=
    hasSurgeryInvariants_of_presentations φ hS hD E hpres
      fun W h₀ h₁ hconn N R hR n w t d h => by
        obtain ⟨a⟩ := nonempty_mark (x := x) W.base₀.toXManifold
        obtain ⟨b⟩ := nonempty_mark (x := x) W.base₁.toXManifold
        obtain ⟨F⟩ := nonempty_filling W.toXCobordism a b
        obtain ⟨v, hv⟩ := exists_isFillingValue φ c (NeutralBraiding.ofCrossed S) (fun h => h)
          (map := Z.map) F
        rw [hval W h₀ h₁ a b F v hv]
        exact hvalue Z c hdim W h₀ h₁ hconn a b F v hv N R hR n w t d h
  refine ⟨E, hE, fun W h₀ h₁ e hw _ => value_sphere φ hS hD hE W h₀ h₁ e.some hw, fun hΔ => ?_⟩
  obtain ⟨n, I, hI⟩ := hS.1.exists_simples 1
  obtain ⟨H, hH, -⟩ := hH (hig n I hI (hΔ n I hI).2)
  exact ⟨H, hH⟩

end DefectTQFT.SurgeryHQFT

end
