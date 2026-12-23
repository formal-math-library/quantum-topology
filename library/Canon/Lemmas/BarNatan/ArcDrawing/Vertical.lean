/-
Isotopies that move points vertically.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Placing
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Vertical isotopies

A smooth map of the cylinder that moves every point vertically, by an increasing function on each
vertical line, comes from an isotopy. So surfaces in different holes of a picture may be moved up
and down independently.

## Main results

* `RefinedNotions.boundaryIsotopic_of_levelMap`: vertical maps come from isotopies.
* `RefinedNotions.ArcPicture.boundaryIsotopic_surface`: the surfaces in the holes are moved vertically.
-/

open Set Metric BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying
open scoped ContDiff

noncomputable section

namespace RefinedNotions

/-- A smooth map that moves points vertically, by an increasing function on each vertical line, has
a smooth inverse. -/
theorem exists_inverse_levelMap {g : ℂ × ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ q, 0 < fderiv ℝ g q (0, 1)) (hid : ∀ q : ℂ × ℝ, q.2 < δ ∨ 1 - δ < q.2 → g q = q.2) :
    ∃ h : ℂ × ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ z t, h (z, g (z, t)) = t) ∧
      ∀ z t, g (z, h (z, t)) = t := by
  have hz : ∀ z, ContDiff ℝ ∞ fun t => g (z, t) := fun z =>
    hg.comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ z t, HasDerivAt (fun t => g (z, t)) (fderiv ℝ g (z, t) (0, 1)) t := fun z t => by
    have h1 : HasDerivAt (fun t : ℝ => (z, t)) ((0, 1) : ℂ × ℝ) t :=
      (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
    exact (hg.differentiable (by simp) (z, t)).hasFDerivAt.comp_hasDerivAt t h1
  have hinv := fun z => Reparam.exists_inverse (hz z) (fun t => (hd z t).deriv ▸ hg' (z, t))
    (fun t ht => hid (z, t) ht) hδ
  choose h _ h1 h2 using hinv
  have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ => (q.1, g q) := contDiff_fst.prodMk hg
  have hF' : ∀ q, ∃ e : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ, HasStrictFDerivAt (fun q : ℂ × ℝ => (q.1, g q))
      (e : ℂ × ℝ →L[ℝ] ℂ × ℝ) q := fun q => by
    have h3 := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
      (hg.contDiffAt.hasStrictFDerivAt (by simp) (x := q))
    refine ⟨(LinearEquiv.ofInjectiveEndo (((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
      (fderiv ℝ g q)) : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) ?_).toContinuousLinearEquiv, ?_⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨v, s⟩ hv
      obtain ⟨rfl, hv⟩ : v = 0 ∧ fderiv ℝ g q (v, s) = 0 := Prod.ext_iff.1 hv
      have h4 : ((0, s) : ℂ × ℝ) = s • (0, 1) := by simp
      rw [h4, map_smul, smul_eq_mul, mul_eq_zero] at hv
      rw [hv.resolve_right (hg' q).ne']
      rfl
    · exact h3
  choose e he using hF'
  let E : ℂ × ℝ ≃ ℂ × ℝ :=
    { toFun := fun q => (q.1, g q)
      invFun := fun q => (q.1, h q.1 q.2)
      left_inv := fun q => Prod.ext rfl (h1 q.1 q.2)
      right_inv := fun q => Prod.ext rfl (h2 q.1 q.2) }
  let Φ : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    E.toHomeomorphOfContinuousOpen hF.continuous (isOpenMap_of_hasStrictFDerivAt_equiv he)
  exact ⟨fun q => h q.1 q.2, contDiff_snd.comp
    (Φ.contDiff_symm (f₀' := e) (fun q => (he q).hasFDerivAt) hF), h1, h2⟩

/-- **A vertical map of the cylinder**, increasing on each vertical line and the identity near the
two discs, carries a set to an isotopic one. -/
theorem boundaryIsotopic_of_levelMap {g : ℂ × ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ q, 0 < fderiv ℝ g q (0, 1)) (hid : ∀ q : ℂ × ℝ, q.2 < δ ∨ 1 - δ < q.2 → g q = q.2)
    {C C' : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder) (hC' : C' ⊆ solidCylinder)
    (h : ∀ q ∈ solidCylinder, q ∈ C ↔ (q.1, g q) ∈ C') : BoundaryIsotopic C C' := by
  set G : ℝ → ℂ × ℝ → ℝ := fun s q => q.2 + s * (g q - q.2) with hG
  have hGs : ∀ s, ContDiff ℝ ∞ (G s) := fun s =>
    contDiff_snd.add (contDiff_const.mul (hg.sub contDiff_snd))
  have hGid : ∀ s q, q.2 < δ ∨ 1 - δ < q.2 → G s q = q.2 := fun s q hq => by
    rw [hG]
    simp only [hid q hq, sub_self, mul_zero, add_zero]
  have hGd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, 0 < fderiv ℝ (G s) q (0, 1) := fun s hs q => by
    have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).add
      (((hg.differentiable (by simp) q).hasFDerivAt.sub
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).const_mul s)
    have h2 : fderiv ℝ (G s) q = _ := h1.fderiv
    rw [h2]
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
    have := hg' q
    rcases hs.2.lt_or_eq with h3 | h3
    · nlinarith [mul_nonneg hs.1 this.le]
    · rw [h3]
      linarith
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∃ K : ℂ × ℝ → ℝ, ContDiff ℝ ∞ K ∧
      (∀ z t, K (z, G s (z, t)) = t) ∧ (∀ z t, G s (z, K (z, t)) = t) ∧
      (∀ z, ∀ t ∈ Icc (0 : ℝ) 1, G s (z, t) ∈ Icc (0 : ℝ) 1) ∧
      ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, K (z, t) ∈ Icc (0 : ℝ) 1 := fun s hs => by
    obtain ⟨K, hK, h1, h2⟩ := exists_inverse_levelMap hδ (hGs s) (hGd s hs) (hGid s)
    have hmono : ∀ z, StrictMono fun t => G s (z, t) := fun z => strictMono_of_deriv_pos fun t => by
      have h3 : HasDerivAt (fun t : ℝ => (z, t)) ((0, 1) : ℂ × ℝ) t :=
        (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
      have h4 := ((hGs s).differentiable (by simp) (z, t)).hasFDerivAt.comp_hasDerivAt t h3
      exact h4.deriv ▸ hGd s hs (z, t)
    have h0 : ∀ z, G s (z, 0) = 0 := fun z => hGid s (z, 0) (Or.inl hδ)
    have h1' : ∀ z, G s (z, 1) = 1 := fun z => hGid s (z, 1) (Or.inr (by simpa using hδ))
    refine ⟨K, hK, h1, h2, fun z t ht => ⟨?_, ?_⟩, fun z t ht => ⟨?_, ?_⟩⟩
    · exact h0 z ▸ (hmono z).monotone ht.1
    · exact h1' z ▸ (hmono z).monotone ht.2
    · refine (hmono z).le_iff_le.1 ?_
      simp only [h0, h2]
      exact ht.1
    · refine (hmono z).le_iff_le.1 ?_
      simp only [h1', h2]
      exact ht.2
  refine ⟨fun s q => (q.1, G s q), δ, hδ, ?_, fun s hs => ?_, fun p hp => ?_, ?_⟩
  · exact (contDiff_snd.fst.prodMk (contDiff_snd.snd.add (contDiff_fst.mul
      ((hg.comp contDiff_snd).sub contDiff_snd.snd)))).contDiffOn
  · obtain ⟨K, hK, h1, h2, h3, h4⟩ := hmem s hs
    exact ⟨fun q => (q.1, K q), (contDiff_fst.prodMk hK).contDiffOn,
      fun p hp => ⟨hp.1, h3 p.1 p.2 hp.2⟩, fun p hp => ⟨hp.1, h4 p.1 p.2 hp.2⟩, fun p hp =>
        ⟨Prod.ext rfl (h1 p.1 p.2), Prod.ext rfl (h2 p.1 p.2), fun _ => ⟨rfl, rfl⟩,
          fun hc => Prod.ext rfl (hGid s p hc)⟩⟩
  · exact Prod.ext rfl (by simp [hG])
  · obtain ⟨K, hK, h1, h2, h3, h4⟩ := hmem 1 ⟨zero_le_one, le_rfl⟩
    have hG1 : ∀ q, G 1 q = g q := fun q => by
      rw [hG]
      ring
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have := (h p (hC hp)).1 hp
      rwa [← hG1] at this
    · intro hq
      have hqc := hC' hq
      refine ⟨(q.1, K q), (h (q.1, K q) ⟨hqc.1, h4 q.1 q.2 hqc.2⟩).2 ?_,
        Prod.ext rfl (h2 q.1 q.2)⟩
      rw [← hG1]
      have e : G 1 (q.1, K q) = q.2 := h2 q.1 q.2
      exact e ▸ hq

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)

/-- A smooth function that is one on a hole and zero away from it. -/
def holeStep (i : Fin d) (z : ℂ) : ℝ :=
  Real.smoothTransition ((9 - ‖P.coord i z‖ ^ 2) / 5)

theorem contDiff_holeStep (i : Fin d) : ContDiff ℝ ∞ (P.holeStep i) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp (P.contDiff_coord i))).div_const 5)

theorem holeStep_of_le {i : Fin d} {z : ℂ} (h : ‖P.coord i z‖ ≤ 2) : P.holeStep i z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg (P.coord i z)])

theorem holeStep_of_ge {i : Fin d} {z : ℂ} (h : 3 ≤ ‖P.coord i z‖) : P.holeStep i z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- At each point one step function at most is not zero. -/
theorem exists_holeStep_eq_zero (z : ℂ) (hd : 0 < d) : ∃ i, ∀ j, j ≠ i → P.holeStep j z = 0 := by
  by_cases h : ∃ i, ‖P.coord i z‖ ≤ 3
  · obtain ⟨i, hi⟩ := h
    refine ⟨i, fun j hj => P.holeStep_of_ge (not_lt.1 fun h => hj ?_)⟩
    refine (P.eq_of_hole_eq (w := P.coord i z) (v := P.coord j z) hi h.le ?_).symm
    rw [hole_coord, hole_coord]
  · push Not at h
    exact ⟨⟨0, hd⟩, fun j _ => P.holeStep_of_ge (h j).le⟩

/-- **Surfaces in different holes** may be moved vertically by different functions. -/
theorem boundaryIsotopic_surface {C C' : Fin d → Set (ℂ × ℝ)} {φ : Fin d → ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hφ' : ∀ i t, 0 < deriv (φ i) t)
    (hid : ∀ i t, t < δ ∨ 1 - δ < t → φ i t = t) {S S' T T' : Fin d → Set ℂ}
    (hC : ∀ i, IsCobordism (range (markedPoint (ks i))) (S' i) (S i) (C i))
    (hC' : ∀ i, IsCobordism (range (markedPoint (ks i))) (T' i) (T i) (C' i))
    (h : ∀ i, ∀ q ∈ solidCylinder, q ∈ C i ↔ (q.1, φ i q.2) ∈ C' i) :
    BoundaryIsotopic (P.surface C) (P.surface C') := by
  have hsub := fun i => (hC i).2.2.2.1
  have hsub' := fun i => (hC' i).2.2.2.1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : C = C' := funext fun i => i.elim0
    exact this ▸ .refl _
  set g : ℂ × ℝ → ℝ := fun q => q.2 + ∑ i, P.holeStep i q.1 * (φ i q.2 - q.2) with hg
  have hg1 : ∀ z i, (∀ j, j ≠ i → P.holeStep j z = 0) → ∀ t,
      g (z, t) = t + P.holeStep i z * (φ i t - t) := fun z i hi t => by
    simp only [hg]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hi j hj, zero_mul]) (by simp)]
  have hgs : ContDiff ℝ ∞ g := contDiff_snd.add (ContDiff.sum fun i _ =>
    ((P.contDiff_holeStep i).comp contDiff_fst).mul (((hφ i).comp contDiff_snd).sub contDiff_snd))
  have hgd : ∀ q, 0 < fderiv ℝ g q (0, 1) := fun q => by
    obtain ⟨i, hi⟩ := P.exists_holeStep_eq_zero q.1 hd
    have h1 : HasDerivAt (fun t : ℝ => (q.1, t)) ((0, 1) : ℂ × ℝ) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have h2 := (hgs.differentiable (by simp) (q.1, q.2)).hasFDerivAt.comp_hasDerivAt q.2 h1
    have h3 : HasDerivAt (φ i) (deriv (φ i) q.2) q.2 :=
      ((hφ i).differentiable (by simp) q.2).hasDerivAt
    have h4 := (hasDerivAt_id q.2).add
      ((h3.sub (hasDerivAt_id q.2)).const_mul (P.holeStep i q.1))
    have h5 := h2.unique (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
      hg1 q.1 i hi t))
    rw [← Prod.mk.eta (p := q), h5]
    have h6 := hφ' i q.2
    have h7 : 0 ≤ P.holeStep i q.1 := Real.smoothTransition.nonneg _
    have h8 : P.holeStep i q.1 ≤ 1 := Real.smoothTransition.le_one _
    rcases h8.lt_or_eq with h8 | h8
    · nlinarith [mul_nonneg h7 h6.le]
    · rw [h8]
      linarith
  have hgid : ∀ q : ℂ × ℝ, q.2 < δ ∨ 1 - δ < q.2 → g q = q.2 := fun q hq => by
    simp only [hg]
    rw [Finset.sum_eq_zero fun i _ => by rw [hid i _ hq, sub_self, mul_zero], add_zero]
  have hgI : ∀ z t, t ∈ Icc (0 : ℝ) 1 → g (z, t) ∈ Icc (0 : ℝ) 1 := fun z t ht => by
    have hmono : StrictMono fun t => g (z, t) := strictMono_of_deriv_pos fun t => by
      have h3 : HasDerivAt (fun t : ℝ => (z, t)) ((0, 1) : ℂ × ℝ) t :=
        (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
      exact (((hgs.differentiable (by simp) (z, t)).hasFDerivAt.comp_hasDerivAt t h3).deriv) ▸
        hgd (z, t)
    have h0 : g (z, 0) = 0 := hgid (z, 0) (Or.inl hδ)
    have h1 : g (z, 1) = 1 := hgid (z, 1) (Or.inr (by simpa using hδ))
    exact ⟨h0 ▸ hmono.monotone ht.1, h1 ▸ hmono.monotone ht.2⟩
  refine boundaryIsotopic_of_levelMap hδ hgs hgd hgid (P.surface_subset hsub)
    (P.surface_subset hsub') fun q hq => ?_
  obtain ⟨z, t⟩ := q
  by_cases hz : ∃ i, ‖P.coord i z‖ ≤ 2
  · obtain ⟨i, hi⟩ := hz
    have h1 : g (z, t) = φ i t := by
      rw [hg1 z i (fun j hj => P.holeStep_of_ge (not_lt.1 fun h => hj ?_)), P.holeStep_of_le hi]
      · ring
      · refine (P.eq_of_hole_eq (w := P.coord i z) (v := P.coord j z) (by linarith) h.le ?_).symm
        rw [hole_coord, hole_coord]
    have h2 := P.hole_mem_surface_iff hsub (fun i => (hC i).2.2.2.2.2.2.2) i
      (w := P.coord i z) (by linarith) (t := t)
    have h3 := P.hole_mem_surface_iff hsub' (fun i => (hC' i).2.2.2.2.2.2.2) i
      (w := P.coord i z) (by linarith) (t := φ i t)
    rw [hole_coord] at h2 h3
    rw [h1, h2, h3]
    exact h i (shrink (P.coord i z), t) ⟨mem_closedBall_zero_iff.2 (norm_shrink_le _), hq.2⟩
  · push Not at hz
    rw [P.mem_surface_iff hsub, P.mem_surface_iff hsub', P.mem_curve_iff_of_notMem hz,
      P.mem_curve_iff_of_notMem hz]
    exact and_congr_left fun _ => ⟨fun ht => hgI z t ht, fun _ => hq.2⟩

end ArcPicture

end RefinedNotions
