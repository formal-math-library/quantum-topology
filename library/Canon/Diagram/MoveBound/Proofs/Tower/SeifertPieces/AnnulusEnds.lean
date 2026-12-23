/-
An annulus of a level with both ends in the class of the fibre.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandFibre
import Canon.Lemmas.Topology.CircleIsotopy
import Canon.Lemmas.Topology.CircleMaps

/-!
# Both ends of a vertical annulus

If the turns along the two ends of an annulus in a piece of space both have the class of the fibre,
they turn the same way, as the fibre has infinite order, so the annulus is parametrised by the
product with both ends as given.  Two such annuli are homeomorphic by a map prescribed on the ends.

## Main results

* `LowDimensionalTopology.Tower.IsFibreClass.exists_annulus_ends`: the parametrisation.

This file contains auxiliary lemmas only.
-/

open Set Real Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A map of the cylinder that is a bijection at every height is a homeomorphism. -/
private theorem exists_homeomorph_levels {G : I → Circle → Circle}
    (hG : Continuous fun p : I × Circle => G p.1 p.2) (hb : ∀ r, Function.Bijective (G r)) :
    ∃ Φ : Circle × I ≃ₜ Circle × I, ∀ p, Φ p = (G p.2 p.1, p.2) := by
  let f : Circle × I → Circle × I := fun p => (G p.2 p.1, p.2)
  have hf : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun p => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hpq
      simp only [f] at h₁ h₂
      rw [h₂] at h₁
      exact Prod.ext ((hb _).1 h₁) h₂
    · obtain ⟨z, hz⟩ := (hb p.2).2 p.1
      exact ⟨(z, p.2), Prod.ext hz rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((hG.comp continuous_swap).prodMk continuous_snd), fun p => rfl⟩

/-- **Both ends.**  An annulus in a piece of space whose two ends, as parametrised by `γ` and `γ'`,
turn in the class of the fibre has a parametrisation with these ends. -/
theorem IsFibreClass.exists_annulus_ends {X : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ∀ x : X, FundamentalGroup X x} (hh : IsFibreClass X h) {A : Set (EuclideanSpace ℝ (Fin 3))}
    (hAX : A ⊆ X) (e : Circle × I ≃ₜ A) {γ γ' : Circle → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ z, (e (z, 0) : EuclideanSpace ℝ (Fin 3)) = γ z) (hγc : Continuous γ')
    (hγi : Function.Injective γ')
    (hrange : range (fun z => (e (z, 1) : EuclideanSpace ℝ (Fin 3))) = range γ')
    (hcl : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = γ 1 → ∃ l : Path x x,
      (∀ s : I, (l s : EuclideanSpace ℝ (Fin 3)) = γ (Circle.exp (2 * π * (s : ℝ)))) ∧
      fromPath (qmk l) = h x)
    (hcl' : ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = γ' 1 → ∃ l : Path x x,
      (∀ s : I, (l s : EuclideanSpace ℝ (Fin 3)) = γ' (Circle.exp (2 * π * (s : ℝ)))) ∧
      fromPath (qmk l) = h x) :
    ∃ e' : Circle × I ≃ₜ A, (∀ z, (e' (z, 0) : EuclideanSpace ℝ (Fin 3)) = γ z) ∧
      (∀ z, (e' (z, 1) : EuclideanSpace ℝ (Fin 3)) = γ' z) ∧
      ∀ x, (e'.symm x).2 = (e.symm x).2 := by
  have hpc : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.2 zero_le_one⟩)
  -- the other end in the coordinates of the annulus
  have hex : ∀ z, ∃ w, (e (w, 1) : EuclideanSpace ℝ (Fin 3)) = γ' z := fun z => by
    have hz : γ' z ∈ range fun w => (e (w, 1) : EuclideanSpace ℝ (Fin 3)) :=
      hrange.symm ▸ mem_range_self z
    exact hz
  choose τ hτ using hex
  let pt : Circle → A := fun z => ⟨γ' z, hτ z ▸ (e (τ z, 1)).2⟩
  have hpt : ∀ z, e.symm (pt z) = (τ z, 1) := fun z =>
    e.symm_apply_eq.2 (Subtype.ext (hτ z).symm)
  have hτc : Continuous τ := by
    have : τ = fun z => (e.symm (pt z)).1 := funext fun z => by rw [hpt]
    rw [this]
    exact continuous_fst.comp (e.symm.continuous.comp (hγc.subtype_mk _))
  have hτi : Function.Injective τ := fun z w hzw => hγi (by rw [← hτ z, ← hτ w, hzw])
  let θ : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective τ ⟨hτi, Circle.surjective_of_continuous_of_injective hτc hτi⟩) hτc
  obtain ⟨ε, hε, G, hGc, hGb, hG0, hG1⟩ := Circle.exists_isotopy_zpow θ
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_levels (G := fun r => G (unitInterval.symm r))
    (hGc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
    fun r => hGb _
  let F : C(Circle × I, X) :=
    ⟨fun p => ⟨e (Φ p), hAX (e (Φ p)).2⟩, by fun_prop⟩
  have hF1 : ∀ z, (F (z, 1) : EuclideanSpace ℝ (Fin 3)) = γ' z := fun z => by
    show (e (Φ (z, 1)) : EuclideanSpace ℝ (Fin 3)) = γ' z
    rw [hΦ]
    show (e (G (unitInterval.symm 1) z, 1) : EuclideanSpace ℝ (Fin 3)) = γ' z
    rw [unitInterval.symm_one, hG0]
    exact hτ z
  have hF0 : ∀ z, (F (z, 0) : EuclideanSpace ℝ (Fin 3)) = γ (z ^ ε) := fun z => by
    show (e (Φ (z, 0)) : EuclideanSpace ℝ (Fin 3)) = _
    rw [hΦ]
    show (e (G (unitInterval.symm 0) z, 0) : EuclideanSpace ℝ (Fin 3)) = _
    rw [unitInterval.symm_zero, hG1, hγ]
  -- the two ends turn the same way
  have hε1 : ε = 1 := by
    refine hε.resolve_right fun hm => ?_
    obtain ⟨l₀, hl₀, hc₀⟩ := hcl' (F (1, 1)) (hF1 1)
    obtain ⟨m, hm₁, hmc⟩ := exists_turn hh.natural F l₀
      (fun s => Subtype.ext ((hl₀ s).trans (hF1 _).symm)) hc₀ 1 0
    obtain ⟨l, hl, hlc⟩ := hcl (F (1, 0)) (by rw [hF0, one_zpow])
    have hrev : m = l.symm := Path.ext (funext fun s => Subtype.ext (by
      rw [hm₁, hF0, Path.symm_apply, Function.comp_apply, hl, hm, zpow_neg_one, one_mul,
        ← Circle.exp_neg]
      refine congrArg γ (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
      rw [unitInterval.coe_symm_eq]
      push_cast
      ring))
    have hinv : h (F (1, 0)) = (h (F (1, 0)))⁻¹ := by
      conv_lhs => rw [← hmc, hrev]
      rw [← hlc]
      rfl
    exact hh.infinite (F (1, 0)) (isOfFinOrder_iff_pow_eq_one.2
      ⟨2, two_pos, by rw [pow_two]; exact mul_eq_one_iff_eq_inv.2 hinv⟩)
  refine ⟨Φ.trans e, fun z => ?_, hF1, fun x => ?_⟩
  · exact (hF0 z).trans (by rw [hε1, zpow_one])
  · show (Φ.symm (e.symm x)).2 = (e.symm x).2
    conv_rhs => rw [← Φ.apply_symm_apply (e.symm x), hΦ]

end LowDimensionalTopology.Tower
