/-
The compressing slope of a torus in a filling, read in the near side of the torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.AdmissibleSlope
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CompressingSlope
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The compressing slope in the near side

A filling with cyclic group along a slope of the near side of a torus is cut by the torus into the
filled near side and the far side.  The compressing slope of the torus there is a compressing slope
of the filled one in the group of the near side, and all homomorphisms of that group to `ℤ` relate
the two.

## Main results

* `Manifold3.CyclicSurgery.IsTorusCut.exists_isCompressingFor`
* `Manifold3.CyclicSurgery.IsCompressingFor.exists_forall_hom`
-/

noncomputable section

open Set Topology Function
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

namespace Manifold3.CyclicSurgery

/-- All homomorphisms to `ℤ` send the compressing class to one multiple of the filled one. -/
theorem IsCompressingFor.exists_forall_hom {G : Type} [Group G]
    {ι : FundamentalGroup (Circle × Circle) (1, 1) →* G} {ρ : G} {c : ℤ × ℤ}
    (hc : IsCompressingFor ι ρ c) :
    ∃ w : ℤ, ∀ φ : G →* Multiplicative ℤ, φ ρ ^ w * φ (ι (slopeClass c)) = 1 := by
  let N := Subgroup.zpowers (Abelianization.of ρ)
  have h := hc.kills _ ((QuotientGroup.mk' N).comp Abelianization.of)
    ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _))
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 ((QuotientGroup.eq_one_iff _).1 h)
  refine ⟨-m, fun φ => ?_⟩
  have h1 := congrArg (Abelianization.lift φ) hm
  rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of] at h1
  rw [← h1, zpow_neg, inv_mul_cancel]

namespace IsTorusCut

variable {M : Type} [TopologicalSpace M] {e : (Circle × Circle) × ℝ → M} {A B : Set M}
  {W : Type} [TopologicalSpace W] {e' : (Circle × Circle) × ℝ → W} {A' B' : Set W}

/-- Homeomorphic far sides: injectivity of the torus passes. -/
theorem injective_map_rightTorus (hc : IsTorusCut e A B) (hc' : IsTorusCut e' A' B') (φ : B ≃ₜ B')
    (hφ : ∀ x, φ (hc.rightTorus x) = hc'.rightTorus x)
    (hB : ∀ x, Injective (FundamentalGroup.map hc.rightTorus x)) (x : Circle × Circle) :
    Injective (FundamentalGroup.map hc'.rightTorus x) := by
  let φ' : C(B, B') := φ
  have h : φ'.comp hc.rightTorus = hc'.rightTorus := ContinuousMap.ext hφ
  rw [← h]
  intro a b hab
  refine hB x ((FundamentalGroup.map_homeomorph_bijective φ (hc.rightTorus x)).1 ?_)
  exact (FundamentalGroup.map_comp_apply φ' hc.rightTorus x a).symm.trans
    (hab.trans (FundamentalGroup.map_comp_apply φ' hc.rightTorus x b))

/-- A homomorphism which kills the filled class factors through the filled near side. -/
theorem exists_leftHom (hc : IsTorusCut e A B) (hc' : IsTorusCut e' A' B') (jA : C(A, A'))
    (hjA : ∀ x, jA (hc.leftTorus x) = hc'.leftTorus x)
    (hsurj : ∀ a₀ : A, Surjective (FundamentalGroup.map jA a₀))
    (τ₀ : C(Circle × Circle, A)) (r : ℤ × ℤ)
    (hker : ∀ (a₀ : A) {G : Type} [Group G] (ψ : FundamentalGroup A a₀ →* G),
      Canon.KillsLoopsThrough ψ (τ₀.comp (circlesCurve r.1 r.2)) →
        (FundamentalGroup.map jA a₀).ker ≤ ψ.ker)
    (γ : Path (hc.leftTorus (1, 1)) (τ₀ (1, 1))) :
    ∃ J : FundamentalGroup A (hc.leftTorus (1, 1)) →* FundamentalGroup A' (hc'.leftTorus (1, 1)),
      Surjective J ∧
      (∀ P, J (FundamentalGroup.map hc.leftTorus (1, 1) P) =
        FundamentalGroup.map hc'.leftTorus (1, 1) P) ∧
      ∀ (H : Type) [Group H] (ψ : FundamentalGroup A (hc.leftTorus (1, 1)) →* H),
        ψ (fundamentalGroupMulEquivOfPath γ.symm
          (FundamentalGroup.map τ₀ (1, 1) (slopeClass r))) = 1 →
        ∃ χ : FundamentalGroup A' (hc'.leftTorus (1, 1)) →* H, χ.comp J = ψ := by
  have key : ∀ {y : A'} (hy : jA (hc.leftTorus (1, 1)) = y),
      Surjective (FundamentalGroup.mapOfEq jA hy) ∧ ∀ {H : Type} [Group H]
        (ψ : FundamentalGroup A (hc.leftTorus (1, 1)) →* H),
        Canon.KillsLoopsThrough ψ (τ₀.comp (circlesCurve r.1 r.2)) →
          (FundamentalGroup.mapOfEq jA hy).ker ≤ ψ.ker := by
    rintro _ rfl
    have he : FundamentalGroup.mapOfEq jA (rfl : jA (hc.leftTorus (1, 1)) = _) =
        FundamentalGroup.map jA (hc.leftTorus (1, 1)) := MonoidHom.ext fun a => by
      rw [FundamentalGroup.mapOfEq_apply]
      induction a using Quotient.inductionOn with
      | _ l => rfl
    rw [he]
    exact ⟨hsurj _, fun ψ h => hker _ ψ h⟩
  obtain ⟨hJ₁, hJ₂⟩ := key (hjA (1, 1))
  exact ⟨_, hJ₁, fun P => FundamentalGroup.mapOfEq_map_apply (ContinuousMap.ext hjA) _ P,
    fun H _ ψ hψ => ⟨_, MonoidHom.liftOfRightInverse_comp _ _ (surjInv_eq hJ₁)
      ⟨ψ, hJ₂ ψ (killsLoopsThrough_of_slopeClass τ₀ r γ ψ hψ)⟩⟩⟩

/-- The homeomorphism of the far sides on groups. -/
theorem exists_rightHom (hc : IsTorusCut e A B) (hc' : IsTorusCut e' A' B') (φ : B ≃ₜ B')
    (hφ : ∀ x, φ (hc.rightTorus x) = hc'.rightTorus x) :
    ∃ Φ : FundamentalGroup B' (hc'.rightTorus (1, 1)) →*
        FundamentalGroup B (hc.rightTorus (1, 1)),
      Surjective Φ ∧ ∀ P, Φ (FundamentalGroup.map hc'.rightTorus (1, 1) P) =
        FundamentalGroup.map hc.rightTorus (1, 1) P := by
  let φ' : C(B', B) := φ.symm
  have hsym : φ' (hc'.rightTorus (1, 1)) = hc.rightTorus (1, 1) :=
    φ.symm_apply_eq.2 (hφ (1, 1)).symm
  refine ⟨FundamentalGroup.mapOfEq φ' hsym, ?_, fun P =>
    FundamentalGroup.mapOfEq_map_apply (g := φ') (f := hc'.rightTorus) (k := hc.rightTorus)
      (ContinuousMap.ext fun x => φ.symm_apply_eq.2 (hφ x).symm) _ P⟩
  have key : ∀ {y : B} (hy : φ' (hc'.rightTorus (1, 1)) = y),
      Surjective (FundamentalGroup.mapOfEq φ' hy) := by
    rintro _ rfl a
    obtain ⟨b, hb⟩ := (FundamentalGroup.map_homeomorph_bijective φ.symm _).2 a
    refine ⟨b, ?_⟩
    rw [← hb, FundamentalGroup.mapOfEq_apply]
    induction b using Quotient.inductionOn with
    | _ l => rfl
  exact key _

/-- **The compressing slope in the near side.** Let the torus cut `W` into `A'` and `B'`, let
`jA : A → A'` be onto on groups and kill only the curve of coordinates `r` of the torus `τ₀`, and
let `B` be `B'` with the same torus.  If the group of `W` is cyclic and the torus is injective in
`B`, then the class `r` has a compressing slope, with the torus carrying the group of `A` after
`r` is killed or `B` with the compressing slope killed having trivial group. -/
theorem exists_isCompressingFor [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [PathConnectedSpace W]
    (hc : IsTorusCut e A B) (hB : ∀ x, Injective (FundamentalGroup.map hc.rightTorus x))
    (hc' : IsTorusCut e' A' B') (jA : C(A, A')) (φ : B ≃ₜ B')
    (hjA : ∀ x, jA (hc.leftTorus x) = hc'.leftTorus x)
    (hφ : ∀ x, φ (hc.rightTorus x) = hc'.rightTorus x)
    (hsurj : ∀ a₀ : A, Surjective (FundamentalGroup.map jA a₀))
    (τ₀ : C(Circle × Circle, A)) (r : ℤ × ℤ)
    (hker : ∀ (a₀ : A) {G : Type} [Group G] (ψ : FundamentalGroup A a₀ →* G),
      Canon.KillsLoopsThrough ψ (τ₀.comp (circlesCurve r.1 r.2)) →
        (FundamentalGroup.map jA a₀).ker ≤ ψ.ker)
    (γ : Path (hc.leftTorus (1, 1)) (τ₀ (1, 1))) (w₀ : W)
    (hW : IsCyclic (FundamentalGroup W w₀)) :
    ∃ c : ℤ × ℤ,
      IsCompressingFor (FundamentalGroup.map hc.leftTorus (1, 1))
        (fundamentalGroupMulEquivOfPath γ.symm
          (FundamentalGroup.map τ₀ (1, 1) (slopeClass r))) c ∧
      ((∀ (H : Type) [Group H] (ψ : FundamentalGroup A (hc.leftTorus (1, 1)) →* H),
          ψ (fundamentalGroupMulEquivOfPath γ.symm
            (FundamentalGroup.map τ₀ (1, 1) (slopeClass r))) = 1 →
          ψ.range ≤ (ψ.comp (FundamentalGroup.map hc.leftTorus (1, 1))).range) ∨
        ∀ (H : Type) [Group H] (ψ : FundamentalGroup B (hc.rightTorus (1, 1)) →* H),
          ψ (FundamentalGroup.map hc.rightTorus (1, 1) (slopeClass c)) = 1 → ψ = 1) := by
  have : IsCyclic (FundamentalGroup W (e' ((1, 1), 0))) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath w₀ _)).isCyclic.1 hW
  obtain ⟨p, q, c, hpq, hcE, hcA, hcyc, hdich⟩ :=
    hc'.exists_compressingSlope (hc.injective_map_rightTorus hc' φ hφ hB)
  have hcs : slopeClass (p, q) = c := (MulEquiv.symm_apply_eq _).2 hcE.symm
  obtain ⟨J, hJ, hι, hfac⟩ := hc.exists_leftHom hc' jA hjA hsurj τ₀ r hker γ
  refine ⟨(p, q), ⟨hpq, fun H _ ψ hψ => ?_, fun H _ ψ hψ hψι => ?_⟩, ?_⟩
  · obtain ⟨χ, rfl⟩ := hfac H ψ hψ
    rw [MonoidHom.comp_apply, hι, hcs, hcA, map_one]
  · obtain ⟨χ, rfl⟩ := hfac H ψ hψ
    have hr := hcyc H χ (MonoidHom.ext fun P => by
      rw [MonoidHom.comp_apply, ← hι]
      exact DFunLike.congr_fun hψι P)
    have he : (χ.comp J).range = χ.range := Subgroup.ext fun g =>
      ⟨fun ⟨a, ha⟩ => ⟨J a, ha⟩, fun ⟨a, ha⟩ => by
        obtain ⟨b, rfl⟩ := hJ a
        exact ⟨b, ha⟩⟩
    exact he ▸ hr
  rcases hdich with hs | hQ
  · refine Or.inl fun H _ ψ hψ => ?_
    obtain ⟨χ, rfl⟩ := hfac H ψ hψ
    rintro _ ⟨a, rfl⟩
    obtain ⟨P, hP⟩ := hs (J a)
    exact ⟨P, by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hι, hP]; rfl⟩
  · refine Or.inr fun H _ ψ hψ => ?_
    obtain ⟨Φ, hsurjΦ, hΦ⟩ := hc.exists_rightHom hc' φ hφ
    have h1 := hQ H (ψ.comp Φ) (by rw [MonoidHom.comp_apply, hΦ, ← hcs]; exact hψ)
    exact MonoidHom.ext fun a => by
      obtain ⟨b, rfl⟩ := hsurjΦ a
      exact DFunLike.congr_fun h1 b

end IsTorusCut

end Manifold3.CyclicSurgery
