/-
A diffeomorphism of the torus that keeps the class of the meridian extends over the solid torus.
-/
import Canon.Lemmas.Surface.TorusMonomial
import Canon.Lemmas.Topology.SolidTorusIsotopy
import Canon.Lemmas.Topology.TorusExponential
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusIsotopy

/-!
# Extending a diffeomorphism of the torus over the solid torus

A self-map of the torus is homotopic to the monomial map of the degrees of its coordinates on the
two axes.  By Baer's theorem a diffeomorphism homotopic to the identity is isotopic to it, and an
isotopy of the boundary torus extends over the solid torus `D² × S¹`.  So a diffeomorphism of the
torus carrying the meridian to a curve without degree around the core extends over the solid torus.

## Main results

* `Torus.exists_homotopic_monomialMap`: a self-map of the torus is homotopic to a monomial map.
* `SolidTorusExtension.exists_homeomorph_of_degree_eq_zero`: the extension.
-/

open scoped Manifold ContDiff
open Set Metric Topology Real

noncomputable section

namespace Torus

/-- A self-map of the torus is homotopic to the monomial map of the classes of the images of the
two axes. -/
theorem exists_homotopic_monomialMap (g : C(Circle × Circle, Circle × Circle)) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, g.Homotopic (monomialMap A) ∧
      A 1 0 = Circle.degree (ContinuousMap.snd.comp (g.comp loopFst)) := by
  obtain ⟨G₁, hG₁⟩ := exists_eq_zpow_mul_zpow_mul_exp (ContinuousMap.fst.comp g)
  obtain ⟨G₂, hG₂⟩ := exists_eq_zpow_mul_zpow_mul_exp (ContinuousMap.snd.comp g)
  set a := Circle.degree ((ContinuousMap.fst.comp g).comp loopFst)
  set b := Circle.degree ((ContinuousMap.fst.comp g).comp loopSnd)
  set c := Circle.degree ((ContinuousMap.snd.comp g).comp loopFst)
  set d := Circle.degree ((ContinuousMap.snd.comp g).comp loopSnd)
  refine ⟨!![a, b; c, d], ⟨ContinuousMap.Homotopy.symm
    { toFun := fun p => (p.2.1 ^ a * p.2.2 ^ b * Circle.exp ((p.1 : ℝ) * G₁ p.2),
        p.2.1 ^ c * p.2.2 ^ d * Circle.exp ((p.1 : ℝ) * G₂ p.2))
      continuous_toFun := by
        have hz : ∀ (m n : ℤ), Continuous fun p : unitInterval × (Circle × Circle) =>
            p.2.1 ^ m * p.2.2 ^ n := fun m n =>
          ((continuous_zpow m).comp (continuous_fst.comp continuous_snd)).mul
            ((continuous_zpow n).comp (continuous_snd.comp continuous_snd))
        exact ((hz a b).mul (Circle.exp.continuous.comp (by fun_prop))).prodMk
          ((hz c d).mul (Circle.exp.continuous.comp (by fun_prop)))
      map_zero_left := fun x => by simp [monomialMap_apply]
      map_one_left := fun x => by
        simp only [Icc.coe_one, one_mul]
        exact Prod.ext (hG₁ x).symm (hG₂ x).symm }⟩, rfl⟩

end Torus

namespace SolidTorusExtension

/-- An upper triangular monomial homeomorphism of the torus extends over the solid torus. -/
theorem exists_homeomorph_of_monomial {a b d : ℤ} (ha : a = 1 ∨ a = -1) (hd : d = 1 ∨ d = -1) :
    ∃ σ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle, ∀ u v : Circle,
      σ (circleToDisc u, v) = (circleToDisc (u ^ a * v ^ b), v ^ d) := by
  have hc : ∀ ρ : Circle ≃ₜ Circle, ∃ ρ' : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      ∀ u : Circle, ρ' (circleToDisc u) = circleToDisc (ρ u) := fun ρ => by
    let f : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := ρ
    refine ⟨Homeomorph.radialExtensionClosedBall f, fun u => Subtype.ext ?_⟩
    rw [Homeomorph.coe_radialExtensionClosedBall]
    exact Homeomorph.radialExtension_of_mem_sphere f ⟨(u : ℂ), u.2⟩
  have hz : ∀ e : ℤ, e = 1 ∨ e = -1 → ∃ ρ : Circle ≃ₜ Circle, ∀ u, ρ u = u ^ e := fun e he =>
    he.elim (fun h => ⟨Homeomorph.refl _, fun u => by simp [h]⟩)
      (fun h => ⟨Homeomorph.inv Circle, fun u => by simp [h]⟩)
  obtain ⟨ρ, hρ⟩ := hz a ha
  obtain ⟨δ, hδ⟩ := hz d hd
  obtain ⟨ρ', hρ'⟩ := hc ρ
  let R : Circle → closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun v w =>
    ⟨(v : ℂ) * w, by rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
                     exact mem_closedBall_zero_iff.1 w.2⟩
  have hR : ∀ v v' w, R v (R v' w) = R (v * v') w := fun v v' w =>
    Subtype.ext (by simp [R, mul_assoc])
  have hRc : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => R p.1 p.2 :=
    Continuous.subtype_mk (by fun_prop) _
  let T : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    { toFun := fun x => (R (x.2 ^ b) x.1, x.2)
      invFun := fun x => (R (x.2 ^ (-b)) x.1, x.2)
      left_inv := fun x => Prod.ext (by
        show R _ (R _ x.1) = x.1
        rw [hR, ← zpow_add, neg_add_cancel, zpow_zero]; exact Subtype.ext (by simp [R])) rfl
      right_inv := fun x => Prod.ext (by
        show R _ (R _ x.1) = x.1
        rw [hR, ← zpow_add, add_neg_cancel, zpow_zero]; exact Subtype.ext (by simp [R])) rfl
      continuous_toFun := (hRc.comp ((((continuous_zpow b).comp continuous_snd)).prodMk
        continuous_fst)).prodMk continuous_snd
      continuous_invFun := (hRc.comp ((((continuous_zpow (-b)).comp continuous_snd)).prodMk
        continuous_fst)).prodMk continuous_snd }
  refine ⟨(ρ'.prodCongr (Homeomorph.refl _)).trans (T.trans
    ((Homeomorph.refl _).prodCongr δ)), fun u v => Prod.ext (Subtype.ext ?_) (hδ v)⟩
  show (↑(v ^ b) : ℂ) * ↑(ρ' (circleToDisc u)) = ↑(u ^ a * v ^ b)
  rw [hρ', Circle.coe_mul, mul_comm, ← hρ]
  rfl

/-- **A diffeomorphism of the torus extends over the solid torus** `D² × S¹` as soon as the image
of the meridian `S¹ × {1}` has degree zero around the core. -/
theorem exists_homeomorph_of_degree_eq_zero (g : Circle × Circle ≃ₜ Circle × Circle)
    (hg : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ g)
    (hg' : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ g.symm)
    (h0 : Circle.degree
      (ContinuousMap.snd.comp ((g : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst)) = 0) :
    ∃ σ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle, ∀ u v : Circle,
      σ (circleToDisc u, v) = (circleToDisc (g (u, v)).1, (g (u, v)).2) := by
  obtain ⟨A, hA, hA10⟩ := Torus.exists_homotopic_monomialMap
    (g : C(Circle × Circle, Circle × Circle))
  obtain ⟨B, hB, -⟩ := Torus.exists_homotopic_monomialMap
    (g.symm : C(Circle × Circle, Circle × Circle))
  have hAB : A * B = 1 := Torus.monomialMap_homotopic_iff.1 (by
    rw [Torus.monomialMap_mul, Torus.monomialMap_one]
    have h := hA.comp hB
    rw [show (g : C(Circle × Circle, Circle × Circle)).comp
      (g.symm : C(Circle × Circle, Circle × Circle)) = ContinuousMap.id _ from
        ContinuousMap.ext g.apply_symm_apply] at h
    exact h.symm)
  let U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨A, B, hAB, mul_eq_one_comm.1 hAB⟩
  have h00 : A 1 0 = 0 := hA10.trans h0
  have hdet : A 0 0 * A 1 1 = 1 ∨ A 0 0 * A 1 1 = -1 := by
    have h := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one, Matrix.det_fin_two, h00, mul_zero, sub_zero] at h
    exact Int.eq_one_or_neg_one_of_mul_eq_one h
  have hu : (A 0 0 = 1 ∨ A 0 0 = -1) ∧ (A 1 1 = 1 ∨ A 1 1 = -1) := by
    rcases hdet with h | h
    · exact ⟨Int.eq_one_or_neg_one_of_mul_eq_one h,
        Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact h)⟩
    · rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2]
  obtain ⟨σL, hσL⟩ := exists_homeomorph_of_monomial (b := A 0 1) hu.1 hu.2
  -- `φ = L⁻¹ ∘ g` is homotopic to the identity
  set φ : Circle × Circle ≃ₜ Circle × Circle := g.trans (Torus.monomialHomeo U).symm with hφ
  have hsymm : (Torus.monomialHomeo U).symm = Torus.monomialHomeo U⁻¹ := by rw [map_inv]; rfl
  have hhom : (φ : C(Circle × Circle, Circle × Circle)).Homotopic
      (ContinuousMap.id (Circle × Circle)) := by
    have h := (ContinuousMap.Homotopic.refl (Torus.monomialMap B)).comp hA
    rw [← Torus.monomialMap_mul, mul_eq_one_comm.1 hAB, Torus.monomialMap_one] at h
    exact h
  obtain ⟨F, hF1, hF0, hF2⟩ := Canon.areIsotopic_refl_of_homotopic_id φ
    (by rw [hφ, hsymm]; exact (Torus.contMDiff_monomialHomeo _).comp hg)
    (by exact hg'.comp (Torus.contMDiff_monomialHomeo U)) hhom
  obtain ⟨σ, -, hσ⟩ := exists_homeomorph_of_isotopy (fun p => (F p).2)
    (continuous_snd.comp F.continuous)
    (fun t => ⟨fun x y h => congrArg Prod.snd (F.injective (Prod.ext
      ((hF1 (t, x)).trans (hF1 (t, y)).symm) h)), fun y => by
        obtain ⟨⟨s, x⟩, hx⟩ := F.surjective (t, y)
        obtain rfl : s = t := (hF1 (s, x)).symm.trans (congrArg Prod.fst hx)
        exact ⟨x, congrArg Prod.snd hx⟩⟩)
    fun x => congrArg Prod.snd (hF0 x)
  refine ⟨σ.trans σL, fun u v => ?_⟩
  have e : g (u, v) = Torus.monomialMap A (φ (u, v)) :=
    ((Torus.monomialHomeo U).apply_symm_apply _).symm
  rw [Homeomorph.trans_apply, hσ, hσL, e, Torus.monomialMap_apply, h00, zpow_zero, one_mul, hF2]

end SolidTorusExtension
