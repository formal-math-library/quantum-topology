/-
Recognition of lens space surgeries on knots on the surface of a splitting of genus two.
-/
import Canon.Knot.DoublyPrimitive.Proofs.DualExponent
import Canon.Lemmas.FloerLinks.Greene.Recognition.HandleCircleMap
import Canon.Lemmas.FloerLinks.Greene.Recognition.ThinTube
import Canon.Lemmas.FloerLinks.Greene.Recognition.ZeroFraming
import Canon.Lemmas.FloerLinks.Greene.Recognition.Mirror
import Canon.Lemmas.FloerLinks.Greene.Recognition.SurfaceSurgery
import Canon.Lemmas.FloerLinks.Greene.Recognition.SurfaceTube
import Canon.Lemmas.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FurtherProofs.LensRecognition.Proofs.SolidTorus

/-!
# Recognition

A knot on the surface of a splitting of genus two of the sphere with the facts of
`FloerLinks.Greene.IsSurfaceKnot` is doubly primitive, and its surgery along the surface slope
is the lens space of order `p` in which the dual knot has class `± w⁻¹`.

## Main results

* `FloerLinks.Greene.IsSurfaceKnot.exists_isLensRealised`: the recognition theorem.
-/

open Metric Set Topology
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FloerLinks.Greene

variable {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {p : ℕ} {w : ℤ}

/-- Two circle maps whose windings on two loops have determinant `±1` combine into one winding
`0` times on the first loop and once on the second. -/
theorem exists_circleMap_basis {X : Type*} [TopologicalSpace X] {a b c d : ℤ}
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) (φ₁ φ₂ : C(X, Circle)) :
    ∃ ψ : C(X, Circle), (∀ κ : ℝ → X, HasWinding (fun t => φ₁ (κ t)) a →
        HasWinding (fun t => φ₂ (κ t)) c → HasWinding (fun t => ψ (κ t)) 0) ∧
      ∀ δ : ℝ → X, HasWinding (fun t => φ₁ (δ t)) b →
        HasWinding (fun t => φ₂ (δ t)) d → HasWinding (fun t => ψ (δ t)) 1 := by
  obtain ⟨u, v, hu, hv⟩ : ∃ u v : ℤ, u * a + v * c = 0 ∧ u * b + v * d = 1 := by
    rcases hdet with hdet | hdet
    · exact ⟨-c, a, by ring, by linarith⟩
    · exact ⟨c, -a, by ring, by linarith⟩
  exact ⟨⟨fun y => φ₁ y ^ u * φ₂ y ^ v, by fun_prop⟩,
    fun κ e₁ e₂ => hu ▸ e₁.zpow_mul_zpow e₂ u v, fun δ e₁ e₂ => hv ▸ e₁.zpow_mul_zpow e₂ u v⟩

/-- The winding only depends on one period: the loop may be stopped outside of it. -/
theorem HasWinding.clamp {f : ℝ → Circle} {n : ℤ} (h : HasWinding f n) :
    HasWinding (fun t => f (max 0 (min t (2 * π)))) n := by
  obtain ⟨l, hl, hl1, hl2⟩ := h
  refine ⟨fun t => l (max 0 (min t (2 * π))), by fun_prop, fun t => hl1 _, ?_⟩
  simp [Real.two_pi_pos.le, hl2]

/-- Scaling a tube does not change the linking of its push-off. -/
theorem HasLinking.scale {U₀ : Knot.Tube k} {m : ℤ}
    (h : HasLinking k (fun t => U₀ 0 (t, -Complex.I)) m) {ε : ℝ} (hε : 0 < ε) :
    HasLinking k (fun t => U₀.scale ε hε.ne' 0 (t, -Complex.I)) m := by
  have h1 : ∀ x : I × ℝ, (0 : ℝ) < 1 - (x.1 : ℝ) + (x.1 : ℝ) * ε := fun x => by
    rcases eq_or_lt_of_le x.1.2.1 with h0 | h0
    · rw [← h0]; norm_num
    · have := x.1.2.2; nlinarith
  have hh := HasLinking.of_homotopy
    (F := ⟨fun x => U₀ 0 (x.2, ((1 - (x.1 : ℝ) + (x.1 : ℝ) * ε : ℝ) : ℂ) * -Complex.I),
      (U₀.contMDiff 0).continuous.comp (by fun_prop)⟩)
    (fun s => by simpa using U₀.periodic 0 0 _)
    (fun x hx => by
      obtain ⟨i, t', ht'⟩ := Set.mem_iUnion.1 hx
      exact U₀.apply_notMem_range 0 x.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 (h1 x).ne')
        (neg_ne_zero.2 Complex.I_ne_zero)) ⟨t', by fin_cases i; exact ht'⟩)
    (by simpa using h)
  simpa [Knot.Tube.scale_apply] using hh

/-- The recognition for one positive surface tube. -/
theorem IsSurfaceKnot.exists_isLensRealised_of_tube (h : IsSurfaceKnot H₁ H₂ k p w) (hp : 2 ≤ p)
    {U₀ : Knot.Tube k} (hU₀ : U₀.PreservesOrientation (Manifold.sphereOrientation 3))
    (hU₀' : IsSurfaceTube H₁ H₂ U₀)
    (hlk₀ : HasLinking k (fun t => U₀ 0 (t, -Complex.I)) p) :
    ∃ k' : ℤ, ((p : ℤ) ∣ k' * w - 1 ∨ (p : ℤ) ∣ k' * w + 1) ∧ IsLensRealised p k' := by
  obtain ⟨δ, hδper, hδH, ⟨φ₁, φ₂, a, b, c, d, hdet, hκ, hδ⟩, hδlk⟩ := h.core
  -- a thin tube
  have hAc : IsClosed (δ '' Icc 0 (2 * π)) := (isCompact_Icc.image δ.continuous).isClosed
  obtain ⟨ε, hε, hthin⟩ := exists_scale_notMem (K := k) (U := U₀) hAc
    (fun t ⟨x, _, hx⟩ => (hδH x).2 (hx ▸ Set.mem_iUnion.2 ⟨0, t, rfl⟩)) 3
  set U := U₀.scale ε hε.ne'
  have hUo : U.PreservesOrientation (Manifold.sphereOrientation 3) :=
    Knot.Tube.scale_preservesOrientation hU₀ hε
  have hUs : IsSurfaceTube H₁ H₂ U := hU₀'.scale hε
  have hlk : HasLinking k (fun t => U 0 (t, -Complex.I)) p := hlk₀.scale hε
  obtain ⟨T, hT0, hTo, hUT⟩ := exists_zeroFramed_of_hasLinking hUo hlk
  obtain ⟨M, iT, iT2, iC, iCh, iM, oM, hM⟩ :=
    FloerAnalysis.Surgery.exists_isOrientedDehnSurgery_int hTo (p : ℤ)
  have hM' :
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM := by
    rwa [show (![(p : ℤ)] : Fin 1 → ℤ) = fun _ => (p : ℤ) from funext fun i => by fin_cases i; rfl,
      show (![1] : Fin 1 → ℤ) = fun _ => (1 : ℤ) from funext fun i => by fin_cases i; rfl]
  obtain ⟨C, hC⟩ := exists_isSurgeryCore hM'
  obtain ⟨V, r, s, Φ, hV, hrs, hglue⟩ := hC
  have hC : IsSurgeryCore T p oM C := ⟨V, r, s, Φ, hV, hrs, hglue⟩
  have hglueU : ∀ (y : k.complement) (t u θ : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = U 0 (θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) →
      (Φ y : M) = V 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
    intro y t u θ hy
    refine hglue y t u θ (hy.trans ?_)
    rw [hUT, ← Complex.exp_add]
    congr 3
    have hr : (r : ℝ) = s * p - 1 := by
      have : r = s * p - 1 := by omega
      exact_mod_cast this
    rw [hr]
    push_cast
    ring
  obtain ⟨g₁, d₁, g₂, d₂, hP₁, hP₂, hcov, hint, hbd, hg₁⟩ :=
    exists_handlePieces h.splitting hUs hglueU
  obtain ⟨τ₁, hτ₁, hτ₁r, hτ₁b⟩ := FurtherProofs.LensRecognition.exists_solidTorus_of_primitive oM
    h.splitting.isSmoothHandlebody_fst h.mem_frontier h.primitive_fst h.surjective_fst
    (Or.inl fun t w => (hUs t w).1) hP₁
  have hk₂ : ∀ t, k 0 t ∈ frontier H₂ := fun t => by
    rw [← h.splitting.inter_eq_frontier_snd, h.splitting.inter_eq_frontier_fst]
    exact h.mem_frontier t
  obtain ⟨τ₂, hτ₂, hτ₂r, hτ₂b⟩ := FurtherProofs.LensRecognition.exists_solidTorus_of_primitive oM
    h.splitting.isSmoothHandlebody_snd hk₂ h.primitive_snd h.surjective_snd
    (Or.inr fun t w => (hUs t w).2) hP₂
  -- the loop δ in the first piece, and a map of the piece winding once on it
  have hann : ∀ t (x : Icc (-1 : ℝ) 1), U 0 (t, ((x : ℝ) : ℂ)) ∈ H₁ := fun t x =>
    (hUs t _).1.2 (le_of_eq (Complex.ofReal_im _))
  obtain ⟨ψ, hψk, hψδ⟩ := exists_circleMap_basis hdet φ₁ φ₂
  let κ : C(ℝ × Icc (-1 : ℝ) 1, H₁) :=
    ⟨fun p => ⟨U 0 (p.1, ((p.2 : ℝ) : ℂ)), hann p.1 p.2⟩,
      Continuous.subtype_mk ((U.contMDiff 0).continuous.comp (by fun_prop)) _⟩
  obtain ⟨Ψ, hΨ⟩ := exists_circleMap_handle hP₁ ψ κ (fun t x => rfl)
    (fun t x => Subtype.ext (U.periodic 0 t _))
    (have e := hκ (fun t => κ (t, ⟨0, by norm_num⟩)) fun t =>
        (by simp [κ, U.core] : _)
     hψk _ e.1 e.2)
  -- the loop, clamped to one period
  have hcl : ∀ t, max 0 (min t (2 * π)) ∈ Icc 0 (2 * π) := fun t =>
    ⟨le_max_left _ _, max_le Real.two_pi_pos.le (min_le_right _ _)⟩
  let δc : ℝ → k.complement := fun t => ⟨δ (max 0 (min t (2 * π))), (hδH _).2⟩
  have hδc : Continuous δc :=
    (δ.continuous.comp (continuous_const.max (continuous_id.min continuous_const))).subtype_mk _
  have hδclk : HasLinking k
      (fun t => (δc t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) w := fun U' hU' Θ hΘ γ' hγ' => by
    rw [show γ' = δc from funext fun t => Subtype.ext (hγ' t)]
    exact (hδlk U' hU' Θ hΘ (fun t => ⟨δ t, (hδH t).2⟩) fun _ => rfl).clamp
  have hval : ∀ t, (Φ (δc t) : M) = g₁ ⟨δ (max 0 (min t (2 * π))), (hδH _).1⟩ := fun t =>
    (hg₁ _ _ rfl fun x z hz e => hthin x z (hz.le.trans (by norm_num))
      ⟨_, hcl t, e.symm⟩).symm
  have hrange : ∀ t, (Φ (δc t) : M) ∈ range τ₁ := fun t => by
    rw [hτ₁r, hval]
    exact Or.inl ⟨_, rfl⟩
  let ι : C(↥(range τ₁), ↥(range g₁ ∪ range d₁)) :=
    ⟨Set.inclusion hτ₁r.le, continuous_inclusion _⟩
  have hψw : HasWinding (fun t => (Ψ.comp ι) ⟨(Φ (δc t) : M), hrange t⟩) 1 := by
    have e : (fun t => (Ψ.comp ι) ⟨(Φ (δc t) : M), hrange t⟩) =
        fun t => ψ ⟨δ (max 0 (min t (2 * π))), (hδH _).1⟩ := funext fun t => by
      rw [← hΨ]
      exact congrArg Ψ (Subtype.ext (hval t))
    rw [e]
    exact (hψδ (fun t => ⟨δ t, (hδH t).1⟩) (hδ _ fun _ => rfl).1 (hδ _ fun _ => rfl).2).clamp
  obtain ⟨a', b', e, hco, hb, hexp⟩ := exists_lensSpace_dualClass hT0 hp hM' hrs hglue hτ₁ hτ₂
    (by rw [hτ₁r, hτ₂r, hcov])
    (by rw [hτ₁r, hτ₂r, hint, hτ₁b])
    (by rw [hτ₂b, hbd, hτ₁b])
    hδc (Subtype.ext (by simp [δc, Real.two_pi_pos.le, hδper]))
    hδclk hrange hψw
  refine ⟨b', hb, k, T, M, iT, iCh, iM, oM, C, a', e, ?_, hT0, hM', hC, hco, hexp⟩
  exact ⟨H₁, H₂, k, h.splitting, Knot.Link.UnorientedEquivalent.refl k, h.primitive_fst,
    h.primitive_snd⟩

/-- **Recognition.** A knot on the surface of a splitting of genus two with these facts is
doubly primitive with a `p`-surgery a lens space of dual class `± w⁻¹`. -/
theorem IsSurfaceKnot.exists_isLensRealised (h : IsSurfaceKnot H₁ H₂ k p w) (hp : 2 ≤ p) :
    ∃ k' : ℤ, ((p : ℤ) ∣ k' * w - 1 ∨ (p : ℤ) ∣ k' * w + 1) ∧ IsLensRealised p k' := by
  have h₁ : ∀ t, k 0 t ∈ H₁ ∩ H₂ := fun t => by
    rw [h.splitting.inter_eq_frontier_fst]
    exact h.mem_frontier t
  obtain ⟨U, hUs, hUo, -⟩ := FloerLinks.Greene.exists_isSurfaceTube
    (M := ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩)
    h.splitting k (fun t => (h₁ t).1) (fun t => (h₁ t).2) isOpen_univ fun t => trivial
  obtain ⟨m, hm, hlk⟩ := h.framing U hUo hUs
  rcases Int.natAbs_eq m with hm' | hm'
  · rw [hm', hm] at hlk
    exact exists_isLensRealised_of_tube h hp hUo hUs hlk
  · rw [hm', hm] at hlk
    obtain ⟨G₁, G₂, k₁, w', hw, h', U', hU'o, hU's, hlk'⟩ := h.exists_of_neg hUo hUs hlk
    obtain ⟨k', hk', hr⟩ := exists_isLensRealised_of_tube h' hp hU'o hU's hlk'
    refine ⟨k', ?_, hr⟩
    rcases Int.natAbs_eq_natAbs_iff.1 hw with rfl | rfl
    · exact hk'
    · rcases hk' with hk' | hk'
      · right
        rw [← dvd_neg, show -(k' * w + 1) = k' * -w - 1 by ring]
        exact hk'
      · left
        rw [← dvd_neg, show -(k' * w - 1) = k' * -w + 1 by ring]
        exact hk'

end FloerLinks.Greene
