/-
The multiplicity zero part of maps given by coefficients.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated

/-!
# The hat level

On the one level of hat a map given by coefficients is the map with their values at multiplicity
zero as entries.  So coefficients whose part of multiplicity zero induces a bijection on homology
are bijective on hat homology, and a bilinear count with a cycle in its second variable commutes
with the differentials (Ozsváth and Szabó, proof of Theorem 9.5).

## Main definitions

* `FloerAnalysis.FlavourLevels.hatLevelEquiv e`: chains on a set in bijection with the generators,
  as chains on their hat level.

## Main results

* `FloerAnalysis.FlavourLevels.levelMap_hatLevelEquiv`: the map of multiplicity zero.
* `FloerAnalysis.FlavourLevels.isHatBijective_of_hat`: the criterion.
* `FloerAnalysis.FlavourLevels.convolve_eq_of_cycle`: contraction with a cycle.
-/

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G G' K K' : Type*}

variable (R) in
/-- Chains on a set in bijection with the generators as chains on the one level of hat. -/
def hatLevelEquiv (e : G ≃ K) : (K →₀ R) ≃ₗ[R] (G × Flavour.hat.levels →₀ R) :=
  Finsupp.domLCongr
    { toFun := fun k => (e.symm k, ⟨0, rfl⟩)
      invFun := fun p => e p.1
      left_inv := fun k => e.apply_symm_apply k
      right_inv := fun ⟨x, i, hi⟩ =>
        Prod.ext (e.symm_apply_apply x) (Subtype.ext (show (i : ℤ) = 0 from hi).symm) }

/-- **The part of multiplicity zero** is the map on the level of hat. -/
theorem levelMap_hatLevelEquiv [Finite G'] {c : G → G' → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : G ≃ K) (e' : G' ≃ K')
    {f : (K →₀ R) →ₗ[R] (K' →₀ R)}
    (hf : ∀ x y, f (Finsupp.single (e x) 1) (e' y) = c x y 0) (v : K →₀ R) :
    levelMap c Flavour.hat.levels (hatLevelEquiv R e v) = hatLevelEquiv R e' (f v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single k r =>
    refine Finsupp.ext fun ⟨y, i⟩ => ?_
    have hi : (i : ℤ) = 0 := i.2
    rw [hatLevelEquiv, Finsupp.domLCongr_single, levelMap_single_apply (isSummable_hat_plus hneg).1]
    simp only [Equiv.coe_fn_mk, hi, sub_zero]
    rw [← hf, e.apply_symm_apply, show Finsupp.single k r = r • Finsupp.single k (1 : R) by simp,
      map_smul, map_smul]
    simp [hatLevelEquiv]

/-- **Bijectivity on hat homology** of coefficients whose part of multiplicity zero induces a
bijection on homology. -/
theorem isHatBijective_of_hat [Finite G] [Finite G'] {c : G → G → ℤ → ZMod 2}
    {c' : G' → G' → ℤ → ZMod 2} {f : G → G' → ℤ → ZMod 2}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hf : ∀ x y n, n < 0 → f x y n = 0)
    (e : G ≃ K) (e' : G' ≃ K') {d : (K →₀ ZMod 2) →ₗ[ZMod 2] (K →₀ ZMod 2)}
    {d' : (K' →₀ ZMod 2) →ₗ[ZMod 2] (K' →₀ ZMod 2)}
    {φ : (K →₀ ZMod 2) →ₗ[ZMod 2] (K' →₀ ZMod 2)}
    (hd : ∀ x y, d (Finsupp.single (e x) 1) (e y) = c x y 0)
    (hd' : ∀ x y, d' (Finsupp.single (e' x) 1) (e' y) = c' x y 0)
    (hφ : ∀ x y, φ (Finsupp.single (e x) 1) (e' y) = f x y 0)
    (hcomm : φ ∘ₗ d = d' ∘ₗ φ) (hbij : Function.Bijective (homologyMap φ hcomm)) :
    IsHatBijective c c' f := by
  let E := hatLevelEquiv (ZMod 2) e
  let E' := hatLevelEquiv (ZMod 2) e'
  have ec : ∀ v, levelMap c Flavour.hat.levels (E v) = E (d v) := levelMap_hatLevelEquiv hc e e hd
  have ec' : ∀ v, levelMap c' Flavour.hat.levels (E' v) = E' (d' v) :=
    levelMap_hatLevelEquiv hc' e' e' hd'
  have ef : ∀ v, levelMap f Flavour.hat.levels (E v) = E' (φ v) :=
    levelMap_hatLevelEquiv hf e e' hφ
  refine ⟨fun v hv hfv => ?_, fun w hw => ?_⟩
  · obtain ⟨u, rfl⟩ := E.surjective v
    have hu : d u = 0 := by rwa [ec, LinearEquiv.map_eq_zero_iff] at hv
    obtain ⟨t, ht⟩ := hfv
    obtain ⟨t, rfl⟩ := E'.surjective t
    rw [ec', ef] at ht
    have h0 : homologyMap φ hcomm (homologyMk d ⟨u, hu⟩) = 0 :=
      homologyMk_eq_zero_iff.2 ⟨t, E'.injective ht⟩
    obtain ⟨s, hs⟩ := homologyMk_eq_zero_iff.1 (hbij.1 (h0.trans (map_zero _).symm))
    exact ⟨E s, by rw [ec, hs]⟩
  · obtain ⟨u, rfl⟩ := E'.surjective w
    have hu : d' u = 0 := by rwa [ec', LinearEquiv.map_eq_zero_iff] at hw
    obtain ⟨a, ha⟩ := hbij.2 (homologyMk d' ⟨u, hu⟩)
    obtain ⟨v, rfl⟩ := homologyMk_surjective d a
    rw [homologyMap_homologyMk, homologyMk_eq_iff] at ha
    obtain ⟨s, hs⟩ := ha
    refine ⟨E v.1, by rw [ec, LinearMap.mem_ker.1 v.2, map_zero], E' s, ?_⟩
    rw [ec', hs, map_sub, ef]

/-- **A bilinear count with a cycle in its second variable** commutes with the differentials. -/
theorem convolve_eq_of_cycle {A B C : Type*} {N : A → B → C → ℤ → R}
    {cA : A → A → ℤ → R} {cB : B → B → ℤ → R} {cC : C → C → ℤ → R}
    (hident : ∀ x y v n, convolve (fun x v' => N x y v') cC x v n =
      convolve cA (fun x' v => N x' y v) x v n + convolve cB (fun y' v => N x y' v) y v n)
    {θ : B} (hθ : ∀ y n, cB θ y n = 0) :
    convolve (fun x v => N x θ v) cC = convolve cA fun x v => N x θ v := by
  refine funext₃ fun x v n => ?_
  rw [hident x θ v n]
  simp [convolve, hθ]

end FloerAnalysis.FlavourLevels
