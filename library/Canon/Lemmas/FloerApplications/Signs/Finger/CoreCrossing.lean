/-
Straightenings at one transverse common point of two families that may touch elsewhere.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Boxes

/-!
# A crossing among tangencies

Where one curve of a family crosses the core of a band transversally there is a straightening
with the two families as axes, however the families meet at other points.

## Main results

* `FarFloer.Signs.exists_straightening_core`: the straightening.
-/

noncomputable section

open Set Function Filter Topology Metric Complex FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.CornerChart HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real ComplexConjugate

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- **A crossing with a core.**  At a transverse common point of `a j` and the core `b i` of the
band `G i` there is a straightening in a given neighbourhood in which `a` is the real axis and the
cores are the imaginary one, both run through at constant speed. -/
theorem exists_straightening_core {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hb : IsCurveFamily b) {G : Fin d → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))
    (hGb : ∀ i u, b i (Circle.exp u) = G i (u, 0)) {j i : Fin d} {θ v : ℝ}
    (h : a j (Circle.exp θ) = G i (v, 0))
    (htr : signedArea (curveVelocity (fun s => a j (Circle.exp s)) θ)
      (curveVelocity (fun u => G i (u, 0)) v) ≠ 0)
    {U : Set S} (hU : U ∈ 𝓝 (G i (v, 0))) :
    ∃ (r σ : ℝ) (Ψ : OpenPartialHomeomorph S ℂ), 0 < r ∧ r < 1 ∧ σ ≠ 0 ∧
      IsStraightening 2 (G i (v, 0)) Ψ ∧ Ψ.source ⊆ U ∧
      (∀ x : ℝ, |x| < 1 → Ψ.symm x = a j (Circle.exp (θ + r * x))) ∧
      (∀ x : ℝ, |x| < 1 → Ψ.symm (x * I) = G i (v + σ * x, 0)) ∧
      ∀ x ∈ Ψ.source, (x ∈ circleSet a ↔ (Ψ x).im = 0) ∧
        (x ∈ circleSet b ↔ (Ψ x).re = 0) := by
  have hcore : (fun u : ℝ => b i (Circle.exp u)) = fun u => G i (u, 0) := funext (hGb i)
  have hb2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 2 fun u : ℝ => b i (Circle.exp u) := by
    rw [hcore]
    exact ((hG i).contMDiff.comp (contMDiff_id.prodMk_space contMDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have ha2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 2 fun u : ℝ => a j (Circle.exp u) :=
    (hsm j).of_le (WithTop.coe_le_coe.2 le_top)
  have hp : a j (Circle.exp θ) = b i (Circle.exp v) := h.trans (hGb i v).symm
  set κ := (conj (velocity (a j) (Circle.exp θ)) * velocity (b i) (Circle.exp v)).im with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ, ← RegionIndex.curveVelocity_comp_exp (ha.contMDiff j),
      ← RegionIndex.curveVelocity_comp_exp (hb.contMDiff i), hcore]
    intro h0
    refine htr ?_
    simp [signedArea] at h0 ⊢
    linarith
  obtain ⟨e, he, hepos⟩ : ∃ e : ℝ, |e| = 1 ∧ 0 < e * κ := by
    rcases lt_or_gt_of_ne hκ0 with hlt | hgt
    exacts [⟨-1, by simp, by linarith⟩, ⟨1, by simp, by linarith⟩]
  -- the arcs alone near the point
  have hnhds : ∀ t : ℝ, 0 < t → {x : S | ∀ k s, a k s = x → k = j ∧
        ∃ θ' ∈ Ioo (θ - t) (θ + t), s = Circle.exp θ'} ∩
      {x : S | ∀ k s, b k s = x → k = i ∧ ∃ v' ∈ Ioo (v - t) (v + t), s = Circle.exp v'} ∈
        𝓝 (a j (Circle.exp θ)) := fun t ht => by
    obtain ⟨A₁, hA₁, hm₁, h₁⟩ := exists_isOpen_arc ha j θ
      (A := Ioo (θ - t) (θ + t)) (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨A₂, hA₂, hm₂, h₂⟩ := exists_isOpen_arc hb i v
      (A := Ioo (v - t) (v + t)) (Ioo_mem_nhds (by linarith) (by linarith))
    exact inter_mem (mem_of_superset (hA₁.mem_nhds hm₁) fun x hx k s hs => h₁ k s (hs ▸ hx))
      (mem_of_superset (hA₂.mem_nhds (hp ▸ hm₂)) fun x hx k s hs => h₂ k s (hs ▸ hx))
  obtain ⟨r, ρ, hr, hrρ, hρ, Ψ, hΨ, hsub, hreal, himag, hline⟩ :=
    exists_straightening_pair (n := 2) (by simp) (p := a j (Circle.exp θ))
      (γ₁ := fun x => a j (Circle.exp (θ + 1 * x))) (γ₂ := fun x => b i (Circle.exp (v + e * x)))
      (by simp) (by simpa using hp.symm) (eventually_contDiffAt_curve ha2 θ 1)
      (by
        have := eventually_contDiffAt_curve hb2 v e
        rwa [← hp] at this)
      (hasDerivAt_curve (ha.contMDiff j) θ 1)
      (by
        have := hasDerivAt_curve (hb.contMDiff i) v e
        rwa [← hp] at this)
      (by simpa [Complex.conj_ofReal, hκ, mul_left_comm, Complex.im_ofReal_mul] using hepos)
      (fun t ht => inter_mem (by rw [h]; exact hU) (hnhds t ht)) (δ := 1 / 2) (by norm_num)
  have he0 : e ≠ 0 := fun h0 => by simp [h0] at he
  have hunit : ∀ x ∈ Ψ.source, |(Ψ x).re| < 1 ∧ |(Ψ x).im| < 1 := fun x hx => by
    have h1 := mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hx)
    exact ⟨(Complex.abs_re_le_norm _).trans_lt h1, (Complex.abs_im_le_norm _).trans_lt h1⟩
  refine ⟨r, e * r, Ψ, hr, by linarith, mul_ne_zero he0 hr.ne', h ▸ hΨ,
    fun x hx => (hsub hx).1, fun x hx => by rw [hreal x hx, one_mul],
    fun x hx => by rw [himag x hx, hGb, mul_assoc], fun x hx => ?_⟩
  obtain ⟨-, hxa, hxb⟩ := hsub hx
  constructor <;> constructor
  · intro hm
    obtain ⟨k, s, hks⟩ := mem_iUnion.1 hm
    obtain ⟨rfl, θ', hθ', rfl⟩ := hxa k s hks
    refine (hline x hx (θ' - θ) (abs_lt.2 ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩)).1 ?_
    simpa using hks
  · intro h0
    refine mem_iUnion.2 ⟨j, Circle.exp (θ + 1 * (r * (Ψ x).re)), ?_⟩
    rw [← hreal _ (hunit x hx).1,
      show ((Ψ x).re : ℂ) = Ψ x from Complex.ext rfl (by simp [h0]), Ψ.left_inv hx]
  · intro hm
    obtain ⟨k, s, hks⟩ := mem_iUnion.1 hm
    obtain ⟨rfl, v', hv', rfl⟩ := hxb k s hks
    have he2 : e * e = 1 := by rw [← abs_mul_abs_self e, he, one_mul]
    refine (hline x hx (e * (v' - v)) ?_).2 ?_
    · rw [abs_mul, he, one_mul]
      exact abs_lt.2 ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
    · rw [show v + e * (e * (v' - v)) = v' by rw [← mul_assoc, he2]; ring]
      exact hks
  · intro h0
    refine mem_iUnion.2 ⟨i, Circle.exp (v + e * (r * (Ψ x).im)), ?_⟩
    rw [← himag _ (hunit x hx).2,
      show ((Ψ x).im : ℂ) * I = Ψ x from Complex.ext (by simp [h0]) (by simp), Ψ.left_inv hx]

end FarFloer.Signs

end
