/-
Bands round circles as a structure: curves in a band and changes of band coordinates.
-/
import Canon.Lemmas.FloerAnalysis.HS.Bands
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslate
import Canon.Lemmas.FloerAnalysis.ISO.BandJump
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Band coordinates

A band is a map `G : ℝ × ℝ → S`, of period `2π` in the first variable, which on the strip
`|t| < 1` is a local diffeomorphism, injective up to the period.  Two curves that meet in a band
cross transversally exactly when their velocities in the coordinates are independent, and a
fibre-preserving change of coordinates of the plane into the strip gives a new band.

## Main results

* `FloerAnalysis.Isotopy.IsBand`, `FloerAnalysis.Isotopy.exists_isBand`: bands round disjoint
  circles, off a closed set.
* `FloerAnalysis.Isotopy.IsBand.signedArea_curveVelocity_ne_zero`: transversality in coordinates.
* `FloerAnalysis.Isotopy.IsBand.comp`: changes of coordinates.
* `FloerAnalysis.Isotopy.isBandSystem`: disjoint bands form a band system.
-/

noncomputable section

namespace FloerAnalysis

namespace Isotopy

open Set Function Filter Manifold
open scoped Topology Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The map `G` gives band coordinates `(s, t)`, `s` modulo `2π` and `|t| < 1`, on an annulus of
the surface. -/
structure IsBand (G : ℝ × ℝ → S) : Prop where
  /-- The coordinates are smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G
  /-- The first coordinate is an angle. -/
  periodic : ∀ s t, G (s + 2 * π, t) = G (s, t)
  /-- The coordinates are local diffeomorphisms on the strip. -/
  isLocalDiffeomorphAt : ∀ p : ℝ × ℝ, |p.2| < 1 →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p
  /-- The coordinates are injective on the strip up to the period. -/
  injective : ∀ p q : ℝ × ℝ, |p.2| < 1 → |q.2| < 1 → G p = G q →
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * π)

/-- Finitely many disjoint circles that miss a closed set are the middle circles of disjoint
bands that miss it. -/
theorem exists_isBand [RiemannSurface S] [SigmaCompactSpace S] {n : Type*} [Finite n]
    {γ : n → ℝ → S} (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hper : ∀ i, Periodic (γ i) (2 * π)) (hne : ∀ i s, curveVelocity (γ i) s ≠ 0)
    (hinj : ∀ i s t, γ i s = γ i t → ∃ k : ℤ, s - t = k * (2 * π))
    (hdis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    {K : Set S} (hK : IsClosed K) (hKγ : ∀ i, Disjoint (range (γ i)) K) :
    ∃ G : n → ℝ × ℝ → S, (∀ i, IsBand (G i)) ∧ (∀ i s, G i (s, 0) = γ i s) ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ K) ∧
      ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j := by
  obtain ⟨G, hG, hGp, hG0, hGl, hGi, hGd⟩ := exists_bands hγ hper hne hinj hdis hK hKγ
  exact ⟨G, fun i => ⟨hG i, hGp i, fun p hp => (hGl i p hp).2, hGi i⟩, hG0,
    fun i p hp => (hGl i p hp).1, hGd⟩

/-- Bands with disjoint images form a band system. -/
theorem isBandSystem {n : Type*} {G : n → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) :
    IsBandSystem G where
  continuous i := (hG i).contMDiff.continuous
  periodic i y := fun θ => (hG i).periodic θ y
  isOpen_image i O hO hOs := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Φ, hpΦ, hΦ⟩ := (hG i).isLocalDiffeomorphAt p (abs_lt.2 (hOs hp).2)
    have ho := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hO.inter Φ.open_source) inter_subset_right
    refine mem_of_superset (ho.mem_nhds ⟨p, ⟨hp, hpΦ⟩, (hΦ hpΦ).symm⟩) ?_
    rintro _ ⟨x, ⟨hx, hxΦ⟩, rfl⟩
    exact ⟨x, hx, hΦ hxΦ⟩
  eq_of_apply_eq i j p q hp hq h := by
    obtain rfl := hd i j p q (abs_lt.2 hp.2) (abs_lt.2 hq.2) h
    exact ⟨rfl, (hG i).injective p q (abs_lt.2 hp.2) (abs_lt.2 hq.2) h⟩

variable {G : ℝ × ℝ → S}

/-- Band coordinates do not see whole periods. -/
theorem IsBand.periodic_int (hG : IsBand G) (k : ℤ) (s t : ℝ) :
    G (s + k * (2 * π), t) = G (s, t) :=
  ((show Periodic (fun u => G (u, t)) (2 * π) from fun u => hG.periodic u t).int_mul k) s

/-- Two points of the strip less than a period apart with the same image are equal. -/
theorem IsBand.eq_of_abs_lt (hG : IsBand G) {p q : ℝ × ℝ} (hp : |p.2| < 1) (hq : |q.2| < 1)
    (h : G p = G q) (hpq : |p.1 - q.1| < 2 * π) : p = q := by
  obtain ⟨h2, k, hk⟩ := hG.injective p q hp hq h
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hpq
  have h1 : |(k : ℝ)| < 1 := by
    by_contra h1
    linarith [le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 h1)]
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact Prod.ext (sub_eq_zero.1 hk) h2

/-- The derivative of band coordinates, as a map of the plane to the complex numbers. -/
def bandDeriv (G : ℝ × ℝ → S) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p

/-- The derivative of band coordinates is injective on the strip. -/
theorem IsBand.bandDeriv_injective (hG : IsBand G) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    Injective (bandDeriv G p) :=
  ((hG.isLocalDiffeomorphAt p hp).bijective_mfderiv (by simp)).1

/-- The velocity of a curve given in band coordinates. -/
theorem IsBand.curveVelocity_eq (hG : IsBand G) {γ : ℝ → S} {q : ℝ → ℝ × ℝ} {s : ℝ} {v : ℝ × ℝ}
    (hq : HasDerivAt q v s) (hγ : γ =ᶠ[𝓝 s] G ∘ q) :
    curveVelocity γ s = bandDeriv G (q s) v := by
  have h : curveVelocity γ s = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (G ∘ q) s (1 : ℝ) := by
    rw [curveVelocity, hγ.mfderiv_eq]
    rfl
  rw [h]
  have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (G ∘ q) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (q s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q s (1 : ℝ)) :=
    mfderiv_comp_apply s (hG.contMDiff.mdifferentiableAt (by simp))
      hq.hasFDerivAt.hasMFDerivAt.mdifferentiableAt _
  rw [hq.hasFDerivAt.hasMFDerivAt.mfderiv] at hc
  exact hc.trans (congrArg (bandDeriv G (q s)) (one_smul ℝ v))

/-- The area of the image of two vectors of the plane under a linear map. -/
theorem signedArea_map (L : ℝ × ℝ →L[ℝ] ℂ) (u v : ℝ × ℝ) :
    signedArea (L u) (L v) =
      (u.1 * v.2 - u.2 * v.1) * signedArea (L (1, 0)) (L (0, 1)) := by
  have h : ∀ x : ℝ × ℝ, L x = x.1 • L (1, 0) + x.2 • L (0, 1) := fun x => by
    rw [← L.map_smul, ← L.map_smul, ← L.map_add]
    congr 1
    simp
  rw [h u, h v]
  simp [signedArea]
  ring

/-- The area of the unit square under an injective linear map does not vanish. -/
theorem signedArea_unit_ne_zero {L : ℝ × ℝ →L[ℝ] ℂ} (hL : Injective L) :
    signedArea (L (1, 0)) (L (0, 1)) ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := exists_smul_of_signedArea_eq_zero
    (fun h0 => by simpa using congrArg Prod.fst (hL (h0.trans L.map_zero.symm))) h
  rw [← L.map_smul] at hc
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg Prod.snd (hL hc))

/-- Two curves that meet in a band cross transversally when their velocities in the coordinates
are independent. -/
theorem IsBand.signedArea_curveVelocity_ne_zero (hG : IsBand G) {γ δ : ℝ → S}
    {q r : ℝ → ℝ × ℝ} {s t : ℝ} {u v : ℝ × ℝ} (hq : HasDerivAt q u s)
    (hr : HasDerivAt r v t) (hγ : γ =ᶠ[𝓝 s] G ∘ q) (hδ : δ =ᶠ[𝓝 t] G ∘ r)
    (hqr : q s = r t) (hmem : |(q s).2| < 1) (huv : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    signedArea (curveVelocity γ s) (curveVelocity δ t) ≠ 0 := by
  rw [hG.curveVelocity_eq hq hγ, hG.curveVelocity_eq hr hδ, ← hqr, signedArea_map]
  exact mul_ne_zero huv (signedArea_unit_ne_zero (hG.bandDeriv_injective hmem))

/-- **Change of band coordinates** by a fibre-preserving map of the plane into the strip. -/
theorem IsBand.comp [RiemannSurface S] (hG : IsBand G) {A : ℝ × ℝ → ℝ × ℝ}
    (hA : ContDiff ℝ ∞ A) (hb : ∀ p, |(A p).2| < 1)
    (hAp : ∀ u y, A (u + 2 * π, y) = A (u, y) + (2 * π, 0)) (hAi : Injective A)
    (hAd : ∀ p, Bijective (fderiv ℝ A p)) : IsBand (G ∘ A) where
  contMDiff := hG.contMDiff.comp hA.contMDiff
  periodic u y := by
    simp only [comp_apply, hAp u y]
    rw [show A (u, y) + (2 * π, (0 : ℝ)) = ((A (u, y)).1 + 2 * π, (A (u, y)).2) from
      Prod.ext rfl (add_zero _), hG.periodic]
  isLocalDiffeomorphAt p _ := by
    refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S ?_ (hG.isLocalDiffeomorphAt (A p) (hb p))
    exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hA.contMDiff y)
      (by rw [mfderiv_eq_fderiv]; exact hAd p)
  injective p q _ _ h := by
    obtain ⟨h2, k, hk⟩ := hG.injective (A p) (A q) (hb p) (hb q) h
    have hper : Periodic (fun u => A (u, q.2) - (u, 0)) (2 * π) := fun u => by
      show A (u + 2 * π, q.2) - (u + 2 * π, (0 : ℝ)) = A (u, q.2) - (u, 0)
      rw [hAp u]
      ext <;> simp
    have hs : A (q.1 + k * (2 * π), q.2) = A q + (k * (2 * π), 0) := by
      have : A (q.1 + k * (2 * π), q.2) - (q.1 + k * (2 * π), (0 : ℝ)) =
          A (q.1, q.2) - (q.1, 0) := hper.int_mul k q.1
      rw [← sub_eq_zero] at this ⊢
      rw [← this]
      ext <;> simp; ring
    have he : A p = A (q.1 + k * (2 * π), q.2) := by
      rw [hs]
      exact Prod.ext (by simp; linarith) (by simp [h2])
    obtain rfl := hAi he
    exact ⟨rfl, k, by simp⟩

end Isotopy

end FloerAnalysis
