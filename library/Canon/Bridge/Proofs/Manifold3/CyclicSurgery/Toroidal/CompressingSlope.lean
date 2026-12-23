/-
The compressing slope of a cut torus in a manifold with cyclic fundamental group.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.FreeFactor

/-!
# The compressing slope

Let a bicollared torus cut a 3-manifold without boundary with cyclic fundamental group and be
injective into the second side.  Then a primitive class of the torus dies in the first side, the
first side is cyclic after the torus is killed, and either the torus carries the group of the first
side or the second side with that class killed has trivial group.

## Main results

* `Manifold3.CyclicSurgery.IsTorusCut.exists_compressingSlope`
-/

noncomputable section

open Set Topology Function
open scoped Manifold

namespace Manifold3.CyclicSurgery.IsTorusCut

variable {W : Type} [TopologicalSpace W] {e : (Circle × Circle) × ℝ → W} {A B : Set W}

/-- **The compressing slope of a cut torus.** -/
theorem exists_compressingSlope [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [PathConnectedSpace W] (hc : IsTorusCut e A B)
    (hB : ∀ x, Injective (FundamentalGroup.map hc.rightTorus x))
    [IsCyclic (FundamentalGroup W (e ((1, 1), 0)))] :
    ∃ (p q : ℤ) (c : FundamentalGroup (Circle × Circle) (1, 1)), IsCoprime p q ∧
      FundamentalGroup.torusEquiv 1 1 c = (Multiplicative.ofAdd p, Multiplicative.ofAdd q) ∧
      FundamentalGroup.map hc.leftTorus (1, 1) c = 1 ∧
      (∀ (G : Type) [Group G] (φ : FundamentalGroup A (hc.leftTorus (1, 1)) →* G),
        φ.comp (FundamentalGroup.map hc.leftTorus (1, 1)) = 1 → IsCyclic φ.range) ∧
      (Surjective (FundamentalGroup.map hc.leftTorus (1, 1)) ∨
        ∀ (G : Type) [Group G] (φ : FundamentalGroup B (hc.rightTorus (1, 1)) →* G),
          φ (FundamentalGroup.map hc.rightTorus (1, 1) c) = 1 → φ = 1) := by
  obtain ⟨h₀, d, hd, hA, hlev, hrim⟩ := hc.exists_compressingDisc hB (1, 1)
  -- coordinates in which the rim avoids the base point
  let b : Circle := Circle.exp Real.pi
  have hb : b ≠ 1 := fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    simp [b, Complex.exp_pi_mul_I] at h'
    norm_num at h'
  let h : Circle × Circle ≃ₜ Circle × Circle :=
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.mulRight b⁻¹)).trans h₀
  have hh : ∀ ζ, h (ζ, b) = h₀ (ζ, 1) := fun ζ => by simp [h]
  have hlev' : ∀ p, d p ∈ range (fun x => e (h x, 0)) ↔ ‖p.1‖ = 1 := fun p => by
    rw [show range (fun x => e (h x, (0 : ℝ))) = range fun x => e (x, (0 : ℝ)) from
      h.surjective.range_comp fun x => e (x, (0 : ℝ))]
    exact hlev p
  let x₁ := h (1, 1)
  let γ := PathConnectedSpace.somePath x₁ ((1 : Circle), (1 : Circle))
  let j : C(Circle × Circle, W) := ⟨fun x => e (x, 0),
    hc.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have : IsCyclic (FundamentalGroup W ((fun p => e (h p.1, p.2)) ((1, 1), 0))) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map j.continuous)).isCyclic.2
      (‹IsCyclic (FundamentalGroup W (e ((1, 1), 0)))›)
  obtain ⟨hcirc, hcyc, hdich⟩ := (hc.comp_homeomorph h).groups_of_disc hd hA hlev' hb
    fun ζ => (congrArg (fun x => e (x, (0 : ℝ))) (hh ζ)).trans (hrim ζ)
  -- change of coordinates and base point
  let h' : C(Circle × Circle, Circle × Circle) := h
  let Θ : FundamentalGroup (Circle × Circle) (1, 1) ≃* FundamentalGroup (Circle × Circle) (1, 1) :=
    (MulEquiv.ofBijective (FundamentalGroup.map h' ((1 : Circle), (1 : Circle)))
      (FundamentalGroup.map_homeomorph_bijective h _)).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)
  let EA := FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map hc.leftTorus.continuous)
  let EB := FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map hc.rightTorus.continuous)
  have hEA : ∀ P, FundamentalGroup.map hc.leftTorus (1, 1) (Θ P) =
      EA (FundamentalGroup.map (hc.comp_homeomorph h).leftTorus (1, 1) P) := fun P =>
    (FundamentalGroup.map_fundamentalGroupMulEquivOfPath hc.leftTorus γ _).trans
      (congrArg EA (FundamentalGroup.map_comp_apply hc.leftTorus h' _ P).symm)
  have hEB : ∀ P, FundamentalGroup.map hc.rightTorus (1, 1) (Θ P) =
      EB (FundamentalGroup.map (hc.comp_homeomorph h).rightTorus (1, 1) P) := fun P =>
    (FundamentalGroup.map_fundamentalGroupMulEquivOfPath hc.rightTorus γ _).trans
      (congrArg EB (FundamentalGroup.map_comp_apply hc.rightTorus h' _ P).symm)
  let E := FundamentalGroup.torusEquiv (1 : Circle) 1
  obtain ⟨p, q, hpq⟩ : ∃ p q : ℤ,
      E (Θ circleClass) = (Multiplicative.ofAdd p, Multiplicative.ofAdd q) :=
    ⟨Multiplicative.toAdd (E (Θ circleClass)).1, Multiplicative.toAdd (E (Θ circleClass)).2, rfl⟩
  refine ⟨p, q, Θ circleClass, ?_, hpq,
    (hEA _).trans ((congrArg EA hcirc).trans (map_one _)), fun G _ φ hφ => ?_, ?_⟩
  · -- an automorphism of the lattice takes a primitive class to a primitive class
    let ψ : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ :=
      (MonoidHom.fst _ _).comp ((E.symm.trans (Θ.symm.trans E)).toMonoidHom)
    have h1 : ψ ((Multiplicative.ofAdd 1, 1) ^ p * ((1 : Multiplicative ℤ),
        Multiplicative.ofAdd (1 : ℤ)) ^ q) = Multiplicative.ofAdd 1 := by
      rw [show ((Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) ^ p *
          ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) ^ q) = E (Θ circleClass) by
        rw [hpq]; simp [← ofAdd_zsmul]]
      show (E (Θ.symm (E.symm (E (Θ circleClass))))).1 = _
      rw [E.symm_apply_apply, Θ.symm_apply_apply, circleClass, E.apply_symm_apply]
    rw [map_mul, map_zpow, map_zpow] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_mul, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul, toAdd_ofAdd] at h2
    exact ⟨_, _, (by linarith : Multiplicative.toAdd (ψ (Multiplicative.ofAdd 1, 1)) * p +
      Multiplicative.toAdd (ψ (1, Multiplicative.ofAdd 1)) * q = 1)⟩
  · have := hcyc G (φ.comp EA.toMonoidHom) (MonoidHom.ext fun P =>
      (congrArg φ (hEA P)).symm.trans (DFunLike.congr_fun hφ (Θ P)))
    have hr : (φ.comp EA.toMonoidHom).range = φ.range := Subgroup.ext fun g =>
      ⟨fun ⟨a, ha⟩ => ⟨EA a, ha⟩,
        fun ⟨a, ha⟩ => ⟨EA.symm a, (congrArg φ (EA.apply_symm_apply a)).trans ha⟩⟩
    exact hr ▸ this
  rcases hdich with hs | hs
  · refine Or.inl fun a => ?_
    obtain ⟨P, hP⟩ := hs (EA.symm a)
    exact ⟨Θ P, (hEA P).trans ((congrArg EA hP).trans (EA.apply_symm_apply a))⟩
  · refine Or.inr fun G _ φ hφ => MonoidHom.ext fun a => ?_
    have h1 := hs G (φ.comp EB.toMonoidHom) ((congrArg φ (hEB circleClass)).symm.trans hφ)
    exact (congrArg φ (EB.apply_symm_apply a)).symm.trans (DFunLike.congr_fun h1 (EB.symm a))

end Manifold3.CyclicSurgery.IsTorusCut
