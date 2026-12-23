/-
Links that run round the axis of the annulus without turning back are closed braids.
-/
import Canon.Lemmas.Braid.AngularForm
import Canon.Lemmas.Braid.AngularStrands
import Canon.Lemmas.Homfly.Writhe.Points
import Canon.Lemmas.FurtherProofs.SkeinCount.ClosedBraidWinding
import Canon.Lemmas.FurtherProofs.SkeinCount.WindingGrading

/-!
# Closed braids in the thickened annulus

A link in the thickened annulus that carries the vertical field and runs round the axis without
turning back meets every half-plane bounded by the axis in as many points as it has turns. These
points form a loop of configurations, so the link is the closure of a braid.

## Main result

* `BareCurves.exists_closureClass_eq`: the link is the closure of a braid.
-/

noncomputable section

open Set Function Homfly Braid SkeinCount
open Braid.ClosedBraid (cyl cyl_apply_zero cyl_apply_one cyl_add_int_mul_two_pi)
open scoped ContDiff Real

namespace Homfly.AnnulusLoop

/-- The framed points of a curve do not change with an increasing change of its parameter. -/
theorem framedPointsOn_comp {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    (f : EuclideanSpace ℝ (Fin 3)) {φ φ' : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hpos : ∀ t, 0 < φ' t) (hs : Surjective φ) :
    framedPointsOn (fun t => γ (φ t)) (fun _ => f) univ = framedPointsOn γ (fun _ => f) univ := by
  have hd : ∀ t, deriv (fun t => γ (φ t)) t = φ' t • deriv γ (φ t) := fun t =>
    ((hγ _).hasDerivAt.scomp t (hφ t)).deriv
  ext q
  constructor
  · rintro ⟨t, -, a, e, b, ha, he, rfl⟩
    exact ⟨φ t, mem_univ _, a * φ' t, e, b * φ' t, mul_pos ha (hpos t), he,
      by simp only [hd, smul_smul]⟩
  · rintro ⟨s, -, a, e, b, ha, he, rfl⟩
    obtain ⟨t, rfl⟩ := hs s
    exact ⟨t, mem_univ _, a / φ' t, e, b / φ' t, div_pos ha (hpos t), he,
      by simp only [hd, smul_smul, div_mul_cancel₀ _ (hpos t).ne']⟩

/-- The distance from the vertical axis in cylindrical coordinates. -/
theorem norm_shadow_cyl {p : ℝ × ℝ} (hp : 0 < p.1) (θ : ℝ) : ‖shadow (cyl p θ)‖ = p.1 := by
  rw [Annulus.norm_shadow, cyl_apply_zero, cyl_apply_one, mul_pow, mul_pow, ← mul_add,
    Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hp.le]

/-- The inverse of the map `squash` from the positive radii to those between `1` and `2`. -/
def unsquash (r : ℝ) : ℝ :=
  (r - 1) / (2 - r)

/-- A radius below `2` is squashed back. -/
theorem squash_unsquash {r : ℝ} (hr : r < 2) : squash (unsquash r) = r := by
  have : 2 - r ≠ 0 := by linarith
  have h1 : 1 + (r - 1) / (2 - r) = 1 / (2 - r) := by field_simp; ring
  rw [squash, unsquash, h1]
  field_simp
  ring

/-- A loop of configurations with radii between `1` and `2` comes from one with positive radii. -/
theorem isConfLoop_unsquash {A : Type*} {σ : Equiv.Perm A} {r z : A → ℝ → ℝ} (h : IsConfLoop σ r z)
    (hr : ∀ a θ, 1 < r a θ ∧ r a θ < 2) : IsConfLoop σ (fun a θ => unsquash (r a θ)) z where
  contDiff_r a := ((h.contDiff_r a).sub contDiff_const).div (contDiff_const.sub (h.contDiff_r a))
    fun θ => (sub_pos.2 (hr a θ).2).ne'
  contDiff_z := h.contDiff_z
  pos a θ := div_pos (sub_pos.2 (hr a θ).1) (sub_pos.2 (hr a θ).2)
  inj θ a b hab := h.inj θ a b (by
    rw [← squash_unsquash (hr a θ).2, ← squash_unsquash (hr b θ).2, hab])
  shift_r a θ := by simp only [h.shift_r]
  shift_z := h.shift_z

end Homfly.AnnulusLoop

namespace BareCurves

open Homfly.AnnulusLoop Braid.AngularStrands

/-- A curve turns round the vertical axis in the positive direction when its shadow turns round
the origin in this direction. -/
theorem angular_pos {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Differentiable ℝ c) {t : ℝ}
    (h : 0 < (deriv (fun s => shadow (c s)) t / shadow (c t)).im) :
    0 < c t 0 * deriv c t 1 - c t 1 * deriv c t 0 := by
  let S : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1))
  have hS : deriv (fun s => shadow (c s)) t = shadow (deriv c t) :=
    (S.hasFDerivAt.comp_hasDerivAt t (hc t).hasDerivAt).deriv
  rw [hS, Complex.div_im, ← sub_div] at h
  have h1 := (div_pos_iff.1 h).resolve_right fun h => h.2.not_ge (Complex.normSq_nonneg _)
  simpa [shadow, mul_comm] using h1.1

/-- **A link with the vertical field that runs round the axis without turning back is a closed
braid**, with as many strands as it has turns. -/
theorem exists_closureClass_eq {D : ClosedLink Annulus.region}
    (hv : ∀ j t, (D.1.2.2.2 j).2 t = vertical)
    (hpos : ∀ j t, 0 < (deriv (fun s => shadow ((D.1.2.2.2 j).1 s)) t /
      shadow ((D.1.2.2.2 j).1 t)).im)
    {k : ℕ} (hk : HasWinding D k) : ∃ β : BraidGroup k, Annulus.closureClass β = Quot.mk _ D := by
  have hc : ∀ j, Differentiable ℝ (D.1.2.2.2 j).1 := fun j =>
    (D.2.2.1 j).1.differentiable (by simp)
  have hπ := Real.two_pi_pos
  have hb : IsBraided D.2.link := fun j t => by
    have h1 : deriv (D.2.link j) t = (2 * π)⁻¹ • deriv (D.1.2.2.2 j).1 (t / (2 * π)) :=
      Writhe.deriv_comp_div (hc j) t
    refine (mul_pos (inv_pos.2 hπ) (angular_pos (hc j) (hpos j (t / (2 * π))))).trans_eq ?_
    rw [h1, D.2.link_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  -- the angle as the parameter
  obtain ⟨d, ρ, ζ, ψ, hψ, hψ', hper, hd, hρ, hζ, hρp, hζp, hρ0, hform⟩ :=
    D.2.link.exists_reparam_angular_form hb
  have hcyl : ∀ i t, (D.1.2.2.2 i).1 (ψ i t / (2 * π)) = cyl (ρ i t, ζ i t) (d i * t) :=
    fun i t => by
      ext j
      fin_cases j
      exacts [(hform i t).1, (hform i t).2.1, (hform i t).2.2]
  have hmem : ∀ i t, 1 < ρ i t ∧ ρ i t < 2 := fun i t => by
    have h := Annulus.mem_thickening_region.1 (D.2.2.2.2.2.2.2.1 i (ψ i t / (2 * π)))
    rwa [hcyl, norm_shadow_cyl (hρ0 i t)] at h
  have hloop := (isConfLoop_unsquash (isConfLoop_spread d ρ ζ _ hd hρ hζ hρp hζp hρ0 hform)
    fun a θ => hmem _ _).relabel finSigmaFinEquiv
  -- each strand is the curve of its component, run through with another speed
  have hpts : D.1.points = loopPoints (fun b θ => unsquash (spread d ρ (finSigmaFinEquiv.symm b) θ))
      fun b => spread d ζ (finSigmaFinEquiv.symm b) := by
    have hsurj : ∀ i, Surjective (ψ i) := fun i y => by
      obtain ⟨t, ht⟩ := Writhe.surjective_of_period (θ := fun t => ψ i (2 * π * t) / (2 * π))
        (((hψ i).continuous.comp (continuous_const.mul continuous_id)).div_const _)
        (fun t => by rw [mul_add, mul_one, hper, add_div, div_self hπ.ne']) (y / (2 * π))
      exact ⟨2 * π * t, (div_left_inj' hπ.ne').1 ht⟩
    have hstrand : ∀ a : Σ i, Fin (d i), framedPointsOn
        (fun θ => cyl (squash (unsquash (spread d ρ a θ)), spread d ζ a θ) θ) (fun _ => vertical)
        univ = framedPointsOn (D.1.2.2.2 a.1).1 (fun _ => vertical) univ := fun a => by
      have hda : (0 : ℝ) < d a.1 := Nat.cast_pos.2 (hd a.1)
      have h1 : ∀ θ : ℝ, HasDerivAt (fun θ => ψ a.1 ((θ + 2 * π * a.2.val) / d a.1) / (2 * π))
          (deriv (ψ a.1) ((θ + 2 * π * a.2.val) / d a.1) * (1 / d a.1) / (2 * π)) θ := fun θ =>
        ((((hψ a.1).differentiable (by simp) _).hasDerivAt).comp θ
          (((hasDerivAt_id θ).add_const _).div_const _)).div_const _
      rw [← framedPointsOn_comp (hc a.1) vertical h1 (fun θ =>
        div_pos (mul_pos (hψ' _ _) (one_div_pos.2 hda)) hπ) fun y => ?_]
      · congr 1
        funext θ
        have h2 : d a.1 * ((θ + 2 * π * a.2.val) / d a.1) = θ + (a.2.val : ℤ) * (2 * π) := by
          push_cast
          field_simp
        rw [hcyl, h2, cyl_add_int_mul_two_pi, squash_unsquash (r := spread d ρ a θ) (hmem _ _).2]
        rfl
      · obtain ⟨s, hs⟩ := hsurj a.1 (2 * π * y)
        refine ⟨d a.1 * s - 2 * π * a.2.val, ?_⟩
        rw [sub_add_cancel, mul_div_cancel_left₀ _ hda.ne', hs, mul_div_cancel_left₀ _ hπ.ne']
    have hsig : Surjective fun b : Fin (∑ i, d i) => (finSigmaFinEquiv.symm b).1 := fun i =>
      ⟨finSigmaFinEquiv ⟨i, 0, hd i⟩, by simp⟩
    trans ⋃ i, framedPointsOn (D.1.2.2.2 i).1 (fun _ => vertical) univ
    · ext q
      simp only [D.2.mem_points_iff, hv, mem_iUnion, framedPointsOn, mem_univ, true_and,
        mem_ofPred_eq]
    · rw [← hsig.iUnion_comp]
      exact iUnion_congr fun b => (hstrand _).symm
  -- the loop reads a braid, and its number of strands is the number of turns
  obtain ⟨e, w, r', z', hh, hread⟩ := hloop.exists_confHomotopic_readsOn (Equiv.refl _)
  have hcls := (mk_eq_loopClass hloop hpts).trans
    ((loopClass_eq_of_readsOn (fun _ h₁ h₂ => Annulus.mem_interior_region.2 ⟨h₁, h₂⟩) hloop hh
      hread).trans (braidClass_mk _ w).symm)
  rw [← Annulus.closureClass_eq_braidClass] at hcls
  obtain ⟨D', hD', hD''⟩ := exists_hasWinding_closureClass (BraidGroup.mk _ (FreeGroup.mk w))
  obtain rfl : ∑ i, d i = k := by
    exact_mod_cast ((hasWinding_iff_of_mk_eq (hD''.symm.trans hcls.symm) _).1 hD').unique hk
  exact ⟨_, hcls.symm⟩

end BareCurves
