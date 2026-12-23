import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.Setup
import Canon.GPPV.Proofs.RadialLimit
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.KnotLabels
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Presentation
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Proofs.Value

/-!
# The GPPV formula for the series of a plumbing

Murakami's theorem on the radial limits of the series `Ẑ_b` of a negative definite plumbing tree is
written in terms of the lattice of the vertices.  Its phases are the values of the linking form of
the plumbed manifold.  So, if the labels `b` of the tree are numbered by the spinᶜ structures with
the class of `b σ` in first homology equal to `ι σ`, then the radial limits satisfy the formula of
Gukov, Pei, Putrov and Vafa.

## Main results

* `Plumbing.Graph.sum_radialLimit_eq_wrtValue`: the formula in terms of a finite group.
* `Plumbing.Graph.wrt_eq_sum_radialLimit`: the formula for the plumbed manifold.
-/

open Filter Matrix Metric
open scoped Manifold ContDiff Topology
open ConjectureProofs.GPPV (H1)

namespace Plumbing.Graph

variable {s : ℕ} {Γ : Graph s}

/-- The function of the opposite label is the same. -/
theorem zhatFunction_neg (Γ : Graph s) (b : Fin s → ℤ) (τ : ℂ) :
    Γ.zhatFunction (-b) τ = Γ.zhatFunction b τ := by
  simp only [zhatFunction, zhatCoeff_neg]

/-- The difference of the two square roots of `exp (2πi/k)` in Murakami's theorem is a sine. -/
theorem exp_sub_exp_neg_pi_div (k : ℕ) :
    Complex.exp (Real.pi * Complex.I / k) - Complex.exp (-(Real.pi * Complex.I / k)) =
      2 * Complex.I * Real.sin (Real.pi / k) := by
  rw [show (Real.pi : ℂ) * Complex.I / k = Real.pi / k * Complex.I by ring, ← neg_mul]
  push_cast
  linear_combination -Complex.I * Complex.two_sin (Real.pi / k) +
    (Complex.exp (Real.pi / k * Complex.I) - Complex.exp (-(Real.pi / k) * Complex.I)) *
      Complex.I_mul_I

/-- **Murakami's theorem in a group presented by the linking matrix.**  Let `μ` present the finite
group `G`, with the form `lk` on `G` that is `-xᵀ M⁻¹ y` modulo one, and let the labels `b e`, one
for each class, have the classes `ι e` in `G`.  If the series `Ẑ` of the labels `b e` have the
radial limits `R e` at `1/k`, then the sum of `R e`, with the Gauss sums of `lk` as coefficients,
is a multiple of the invariant of the tree. -/
theorem sum_radialLimit_eq_wrtValue {G E : Type*} [AddCommGroup G] [Fintype G] [Fintype E]
    (htree : Γ.graph.IsTree) (hneg : Γ.IsNegativeDefinite) {μ : (Fin s → ℤ) →+ G}
    (hμ : Function.Surjective μ) (hker : ∀ x, μ x = 0 ↔ ∃ n, Γ.linkingMatrix *ᵥ n = x)
    {lk : G → G → ℚ} (hlk : ∀ x y : Fin s → ℤ, (lk (μ x) (μ y) : AddCircle (1 : ℚ)) =
      ((-((fun v => (x v : ℚ)) ⬝ᵥ (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
        fun v => (y v : ℚ)) : ℚ) : AddCircle (1 : ℚ)))
    {ι : E ≃ G} {b : E → Fin s → ℤ} (hb : ∀ e, Γ.IsSpinCLabel (b e))
    (hbu : ∀ x, Γ.IsSpinCLabel x → ∃! e, Γ.SameSpinCLabel (b e) x) (hbι : ∀ e, μ (b e) = ι e)
    {k : ℕ} (hk : 2 ≤ k) {R : E → ℂ} (hR : ∀ e, Tendsto (fun t : ℝ =>
      Γ.zhatFunction (b e) (1 / (k : ℂ) + t * Complex.I)) (𝓝[>] 0) (𝓝 (R e))) :
    ∑ e, (∑ x, Complex.exp (2 * Real.pi * Complex.I *
      ((k * lk x x + lk x (ι e) : ℚ) : ℂ))) * R e =
      4 * Complex.I * Real.sin (Real.pi / k) * (√|(Γ.linkingMatrix.det : ℝ)| : ℝ) *
        Γ.wrtValue k := by
  classical
  choose a ha using hμ
  have hdiff : ∀ x y, μ x = μ y ↔ ∃ n, x - y = Γ.linkingMatrix *ᵥ n := fun x y => by
    rw [← sub_eq_zero, ← map_sub, hker]
    simp only [eq_comm]
  have ha' : Function.Injective a := fun x y h => by rw [← ha x, h, ha]
  have hb' : Function.Injective b := fun e e' h => ι.injective (by rw [← hbι, h, hbι])
  obtain ⟨S, hS, hval⟩ := (exists_tendsto_sum_zhatFunction Γ htree hneg).2.2
    (Finset.univ.image a) (Finset.univ.image b)
    (fun x => ⟨a (μ x), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (hdiff _ _).1 (ha _).symm⟩, by
        rintro y ⟨hy, hxy⟩
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
        rw [(hdiff _ _).2 hxy, ha]⟩)
    (fun x hx => by
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
      exact hb e)
    (fun x hx => by
      obtain ⟨e, he, heu⟩ := hbu x hx
      refine ⟨b e, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), he⟩, fun y hy => ?_⟩
      obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 hy.1
      rw [heu e' hy.2]) k hk
  have hphase : ∀ x e, Complex.exp (-(2 * Real.pi * Complex.I *
      (((k : ℚ) * (fun v => (a x v : ℚ)) ⬝ᵥ
          ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun v => (a x v : ℚ)) +
        (fun v => (a x v : ℚ)) ⬝ᵥ
          ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun v => (b e v : ℚ)) : ℚ) : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((k * lk x x + lk x (ι e) : ℚ) : ℂ)) := by
    intro x e
    have h1 := hlk (a x) (a x)
    have h2 := hlk (a x) (b e)
    rw [ha] at h1 h2
    rw [hbι] at h2
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h1)
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h2)
    rw [zsmul_one, eq_neg_add_iff_add_eq] at hm hn
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k * m + n, ?_⟩
    rw [eq_sub_of_add_eq hm, eq_sub_of_add_eq hn]
    push_cast
    ring
  have hlim := tendsto_finsetSum Finset.univ fun e _ => tendsto_finsetSum Finset.univ
      fun x _ => (hR e).const_mul (Complex.exp (2 * Real.pi * Complex.I *
        ((k * lk x x + lk x (ι e) : ℚ) : ℂ)))
  have hSeq : S = ∑ e, (∑ x, Complex.exp (2 * Real.pi * Complex.I *
      ((k * lk x x + lk x (ι e) : ℚ) : ℂ))) * R e := by
    simp only [Finset.sum_mul]
    refine tendsto_nhds_unique hS (hlim.congr fun t => ?_)
    rw [Finset.sum_comm, Finset.sum_image fun x _ y _ h => ha' h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_image fun x _ y _ h => hb' h]
    exact Finset.sum_congr rfl fun e _ => by rw [← hphase, zhatFunction_neg]
  rw [← hSeq, hval, exp_sub_exp_neg_pi_div]
  have hne : (Real.sin (Real.pi / k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by
      exact_mod_cast hk))).ne'
  have hdet : ((√|(Γ.linkingMatrix.det : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 (Int.cast_ne_zero.2 ?_)))
    intro h
    refine hneg.isUnit_det.ne_zero ?_
    rw [show Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) =
      (Int.castRingHom ℚ).mapMatrix Γ.linkingMatrix from rfl, ← RingHom.map_det, h, map_zero]
  field_simp
  ring

/-- **The GPPV formula for the series of a plumbing.**  Let `M` be the plumbed manifold of a
negative definite tree, `μ` a presentation of its first homology by the linking matrix, which
computes the linking form `lk`, and let the labels `b e` of the tree, one for each class, have the
classes `ι e` in first homology.  If the series `Ẑ` of the labels `b e` have the radial limits `R e`
at `1/k`, then these satisfy the formula for the invariant of level `k` of `M`. -/
theorem wrt_eq_sum_radialLimit {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} {T : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : Γ.IsPlumbingPresentation T o φ)
    (hneg : Γ.IsNegativeDefinite) [Fintype (H1 M)] {E : Type*} [Fintype E]
    {μ : (Fin s → ℤ) →+ H1 M} (hμ : Function.Surjective μ)
    (hker : ∀ x, μ x = 0 ↔ ∃ n, Γ.linkingMatrix *ᵥ n = x)
    {lk : H1 M → H1 M → ℚ} (hlk : ∀ x y : Fin s → ℤ, (lk (μ x) (μ y) : AddCircle (1 : ℚ)) =
      ((-((fun v => (x v : ℚ)) ⬝ᵥ (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
        fun v => (y v : ℚ)) : ℚ) : AddCircle (1 : ℚ)))
    {ι : E ≃ H1 M} {b : E → Fin s → ℤ} (hb : ∀ e, Γ.IsSpinCLabel (b e))
    (hbu : ∀ x, Γ.IsSpinCLabel x → ∃! e, Γ.SameSpinCLabel (b e) x) (hbι : ∀ e, μ (b e) = ι e)
    {k : ℕ} (hk : 2 ≤ k) {R : E → ℂ} (hR : ∀ e, Tendsto (fun t : ℝ =>
      Γ.zhatFunction (b e) (1 / (k : ℂ) + t * Complex.I)) (𝓝[>] 0) (𝓝 (R e)))
    {u : ℂˣ} (hu : (u : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k))) {τ : ℂ}
    (hτ : WRT.IsValue k u M o τ) :
    ((√(2 / k) * Real.sin (Real.pi / k) : ℝ) : ℂ) * τ =
      (Complex.I * (√(2 * k) : ℝ))⁻¹ * ((∑ e, (∑ x, Complex.exp (2 * Real.pi * Complex.I *
        ((k * lk x x + lk x (ι e) : ℚ) : ℂ))) * R e) /
          (2 * (√(Manifold3.firstHomologyOrder M : ℝ) : ℝ))) := by
  obtain rfl : u = WRT.wittenRoot k := Units.ext hu
  rw [(FurtherNotions.PlumbingWRT.isValue_wittenRoot_iff h hk).1 hτ,
    sum_radialLimit_eq_wrtValue h.1.1.1 hneg hμ hker hlk hb hbu hbι hk hR]
  have hs := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2 ⟨φ, h.2.2⟩
  have hdet := hs.firstHomologyOrder_eq_natAbs_det
  rw [FurtherNotions.PlumbingWRT.surgeryRelationMatrix_eq h] at hdet
  have hM : √|(Γ.linkingMatrix.det : ℝ)| = √(Manifold3.firstHomologyOrder M : ℝ) := by
    rw [hdet, Nat.cast_natAbs, Int.cast_abs]
  have hpos : 0 < √(Manifold3.firstHomologyOrder M : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.card_pos (α := H1 M)))
  have hk2 : 0 < √(2 * (k : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hsqrt : √(2 / (k : ℝ)) = 2 / √(2 * k) := by
    rw [eq_div_iff hk2.ne', ← Real.sqrt_mul (by positivity),
      show 2 / (k : ℝ) * (2 * k) = 2 ^ 2 by field_simp, Real.sqrt_sq two_pos.le]
  have hpos' := Complex.ofReal_ne_zero.2 hpos.ne'
  have hk2' := Complex.ofReal_ne_zero.2 hk2.ne'
  rw [hM, hsqrt]
  push_cast
  field_simp
  ring

end Plumbing.Graph
