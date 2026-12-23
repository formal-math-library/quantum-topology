/-
Transposes of equivalences up to a multiplicity.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Transposed coefficients

Exchanging the arguments of coefficients exchanges the factors of a convolution and replaces the
maps on hat by their transposes.  Over a field a map is bijective on homology exactly when its
transpose is, so the transpose of an equivalence up to a multiplicity is one backwards.

## Main results

* `FloerAnalysis.FlavourLevels.IsEquivUpTo.swap`: the transposed equivalence.
* `FloerAnalysis.FlavourLevels.AreEquivalentUpTo.swap`: transposed differentials are equivalent.
-/

open HeegaardFloer Set Module

noncomputable section

namespace FloerAnalysis.FlavourLevels

/-- Over a field the dual of a map that is bijective on homology is so for the dual
differentials. -/
theorem dualMap_bijective_on_homology {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (F : V →ₗ[k] W) (D : V →ₗ[k] V) (D' : W →ₗ[k] W)
    (hi : ∀ v, D v = 0 → F v ∈ LinearMap.range D' → v ∈ LinearMap.range D)
    (hs : ∀ w, D' w = 0 → ∃ v, D v = 0 ∧ F v - w ∈ LinearMap.range D') :
    (∀ u, D'.dualMap u = 0 → F.dualMap u ∈ LinearMap.range D.dualMap →
      u ∈ LinearMap.range D'.dualMap) ∧
    ∀ a, D.dualMap a = 0 →
      ∃ u, D'.dualMap u = 0 ∧ F.dualMap u - a ∈ LinearMap.range D.dualMap := by
  refine ⟨fun u hu ⟨s, hsu⟩ => ?_, fun a ha => ?_⟩
  · rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro w hw
    obtain ⟨v, hv, t, ht⟩ := hs w hw
    have e₁ : u (F v) = 0 := by simpa [hv] using (LinearMap.congr_fun hsu v).symm
    have e₂ : u (D' t) = 0 := LinearMap.congr_fun hu t
    rw [show w = F v - D' t by rw [ht]; abel, map_sub, e₁, e₂, sub_zero]
  · let L : ↥(LinearMap.ker D) × W →ₗ[k] W :=
      (F ∘ₗ (LinearMap.ker D).subtype).coprod D'
    let φ : Module.Dual k (↥(LinearMap.ker D) × W) :=
      a ∘ₗ (LinearMap.ker D).subtype ∘ₗ LinearMap.fst k _ _
    have hφ : φ ∈ (LinearMap.ker L).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      rintro ⟨⟨v, hv⟩, t⟩ h
      have h' : F v + D' t = 0 := h
      obtain ⟨r, rfl⟩ := hi v hv ⟨-t, by rw [map_neg, neg_eq_iff_add_eq_zero, add_comm, h']⟩
      exact LinearMap.congr_fun ha r
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
    obtain ⟨u, hu⟩ := hφ
    refine ⟨u, LinearMap.ext fun t => ?_, ?_⟩
    · simpa [L, φ] using LinearMap.congr_fun hu (0, t)
    · rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro v hv
      have := LinearMap.congr_fun hu (⟨v, hv⟩, 0)
      simp only [L, φ, LinearMap.dualMap_apply, LinearMap.coprod_apply, LinearMap.comp_apply,
        Submodule.coe_subtype, map_zero, add_zero, LinearMap.fst_apply] at this
      simp [this]

variable {R : Type*} [Field R] {G G' G'' : Type*} {N : ℕ}
  {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {f : G → G' → ℤ → R}

/-- Exchanged arguments exchange the factors of a convolution. -/
theorem convolve_swap (a : G → G' → ℤ → R) (b : G' → G'' → ℤ → R) (z : G'') (x : G) (n : ℤ) :
    convolve (fun z y => b y z) (fun y x => a x y) z x n = convolve a b x z n := by
  rw [convolve, convolve]
  refine finsum_congr fun y => ?_
  refine Finset.sum_bij' (fun i _ => n - i) (fun i _ => n - i)
    (fun i hi => by simp only [Finset.mem_Icc] at hi ⊢; omega)
    (fun i hi => by simp only [Finset.mem_Icc] at hi ⊢; omega)
    (fun i _ => sub_sub_cancel n i) (fun i _ => sub_sub_cancel n i) fun i _ => ?_
  rw [sub_sub_cancel]
  exact mul_comm _ _

variable [Finite G] [Finite G']

/-- Hat has one level. -/
private theorem finite_hatLevels : Finite Flavour.hat.levels :=
  haveI : Subsingleton Flavour.hat.levels :=
    ⟨fun i j => Subtype.ext ((show (i : ℤ) = 0 from i.2).trans (show (j : ℤ) = 0 from j.2).symm)⟩
  Finite.of_subsingleton

/-- Chains on hat as functionals. -/
private def hatToDual (R G : Type*) [Field R] [Finite G] :
    (G × Flavour.hat.levels →₀ R) ≃ₗ[R] Module.Dual R (G × Flavour.hat.levels →₀ R) :=
  haveI := finite_hatLevels
  open Classical in Finsupp.basisSingleOne.toDualEquiv

/-- A functional evaluated at a generator. -/
private theorem hatToDual_apply_single (u : G × Flavour.hat.levels →₀ R)
    (p : G × Flavour.hat.levels) : hatToDual R G u (Finsupp.single p 1) = u p := by
  classical
  have := finite_hatLevels
  rw [hatToDual, Module.Basis.toDualEquiv_apply,
    ← congrFun Finsupp.coe_basisSingleOne p, Module.Basis.toDual_apply_left]
  simp

/-- A generator as a functional takes the coordinate. -/
private theorem hatToDual_single_apply (u : G × Flavour.hat.levels →₀ R)
    (p : G × Flavour.hat.levels) : hatToDual R G (Finsupp.single p 1) u = u p := by
  classical
  have := finite_hatLevels
  rw [hatToDual, Module.Basis.toDualEquiv_apply,
    ← congrFun Finsupp.coe_basisSingleOne p, Module.Basis.toDual_apply_right]
  simp

/-- The map of exchanged coefficients on hat is the dual map. -/
private theorem hatToDual_levelMap {a : G → G' → ℤ → R} (u : G' × Flavour.hat.levels →₀ R) :
    hatToDual R G (levelMap (fun y x => a x y) Flavour.hat.levels u) =
      (levelMap a Flavour.hat.levels).dualMap (hatToDual R G' u) := by
  refine Finsupp.basisSingleOne.ext fun ⟨x, j⟩ => ?_
  rw [Finsupp.coe_basisSingleOne, hatToDual_apply_single, LinearMap.dualMap_apply]
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single q r =>
    obtain ⟨y, i⟩ := q
    rw [show Finsupp.single (y, i) r = r • Finsupp.single (y, i) (1 : R) by simp]
    simp only [map_smul, Finsupp.smul_apply, LinearMap.smul_apply, hatToDual_single_apply]
    rw [levelMap_hat_cut fun y x => a x y, levelMap_hat_cut a,
      levelMap_single_apply (isSummable_hat_plus (cut_neg fun y x => a x y)).1,
      levelMap_single_apply (isSummable_hat_plus (cut_neg a)).1,
      (show (i : ℤ) = 0 from i.2), (show (j : ℤ) = 0 from j.2)]

/-- **Bijectivity on hat homology transposes.** -/
theorem IsHatBijective.swap (h : IsHatBijective c c' f) :
    IsHatBijective (fun x y => c' y x) (fun x y => c y x) fun y x => f x y := by
  obtain ⟨hi, hs⟩ := dualMap_bijective_on_homology (levelMap f Flavour.hat.levels)
    (levelMap c Flavour.hat.levels) (levelMap c' Flavour.hat.levels) h.1 h.2
  refine ⟨fun v hv ⟨t, ht⟩ => ?_, fun w hw => ?_⟩
  · obtain ⟨s, hs'⟩ := hi (hatToDual R G' v) (by rw [← hatToDual_levelMap, hv, map_zero])
      ⟨hatToDual R G t, by rw [← hatToDual_levelMap, ← hatToDual_levelMap, ht]⟩
    obtain ⟨s, rfl⟩ := (hatToDual R G').surjective s
    exact ⟨s, (hatToDual R G').injective ((hatToDual_levelMap s).trans hs')⟩
  · obtain ⟨u, hu, t, ht⟩ := hs (hatToDual R G w) (by rw [← hatToDual_levelMap, hw, map_zero])
    obtain ⟨u, rfl⟩ := (hatToDual R G').surjective u
    obtain ⟨t, rfl⟩ := (hatToDual R G).surjective t
    refine ⟨u, (hatToDual R G').injective (by rw [hatToDual_levelMap, hu, map_zero]), t, ?_⟩
    apply (hatToDual R G).injective
    rw [hatToDual_levelMap, ht, map_sub, hatToDual_levelMap]

/-- **The transpose of an equivalence up to `N`** is one backwards between the transposed
differentials. -/
theorem IsEquivUpTo.swap (h : IsEquivUpTo N c c' f) :
    IsEquivUpTo N (fun x y => c' y x) (fun x y => c y x) fun y x => f x y where
  eq_zero_of_neg y x n := h.eq_zero_of_neg x y n
  comm y x n hn := by
    rw [convolve_swap c f, convolve_swap f c', h.comm x y n hn]
  isHatBijective := h.isHatBijective.swap

/-- **Transposed differentials of equivalent ones are equivalent.** -/
theorem AreEquivalentUpTo.swap (h : AreEquivalentUpTo N c c') :
    AreEquivalentUpTo N (fun x y => c y x) fun x y => c' y x := by
  obtain ⟨⟨f, hf⟩, g, hg⟩ := h
  exact ⟨⟨_, hg.swap⟩, _, hf.swap⟩

end FloerAnalysis.FlavourLevels
