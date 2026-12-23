/-
Marking a switched crossing of a ringed diagram with a ring.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.RingTwist

/-!
# Switching a crossing for a ring

The circle of the coordinates at a switched crossing is deformed, off the rest of the link, to a
small vertical ellipse over a straight segment: the crossing becomes a marked one.

## Main definitions

* `BranchedCover.RingedDiagram.addRing`

## Main results

* `BranchedCover.RingedDiagram.exists_switch`
-/

open Function Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BranchedCover

open Canon
open Canon.Link (planeCross)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The point at `u` between two points of the plane and two heights. -/
private def blend (u : ℝ) (a b : ℝ × ℝ) (g h : ℝ) : E :=
  !₂[(1 - u) * a.1 + u * b.1, (1 - u) * a.2 + u * b.2, (1 - u) * g + u * h]

namespace RingedDiagram

variable (D : RingedDiagram)

/-- The diagram with one more marked crossing, in the direction of the difference of the
velocities of its branches. -/
def addRing (p q : Fin D.link.numComponents × ℝ) (hp : p.2 ∈ Ico (0 : ℝ) 1)
    (hq : q.2 ∈ Ico (0 : ℝ) 1) (hpq : p ≠ q)
    (hs : D.link.shadow p.1 p.2 = D.link.shadow q.1 q.2) (hnp : ∀ j b, D.visit j b ≠ p)
    (hnq : ∀ j b, D.visit j b ≠ q) : RingedDiagram where
  link := D.link
  isGeneric := D.isGeneric
  base := D.base
  lt_base := D.lt_base
  not_isDoublePoint_base := D.not_isDoublePoint_base
  numRings := D.numRings + 1
  visit := Fin.snoc D.visit fun b => if b then q else p
  visit_mem j b := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · cases b <;> simp [hp.1, hp.2, hq.1, hq.2]
    · simpa using D.visit_mem i b
  visit_injective := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    revert h
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      intro h <;> simp [uncurry] at h
    · cases a <;> cases b <;> simp [hpq, hpq.symm] at h <;> rfl
    · cases a <;> simp at h
      · exact absurd h.symm (hnp j b)
      · exact absurd h.symm (hnq j b)
    · cases b <;> simp at h
      · exact absurd h (hnp i a)
      · exact absurd h (hnq i a)
    · have := D.visit_injective (a₁ := (i, a)) (a₂ := (j, b)) h
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
  shadow_visit j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hs
    · simpa using D.shadow_visit i
  dir := Fin.snoc D.dir
    (deriv (D.link.shadow p.1) p.2 - deriv (D.link.shadow q.1) q.2)
  planeCross_dir j b := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hc := D.isGeneric.transverse p q hp hq hpq hs
      cases b
      · intro h
        refine hc ?_
        simp [planeCross] at h ⊢
        linarith
      · intro h
        refine hc ?_
        simp [planeCross] at h ⊢
        linarith
    · simpa using D.planeCross_dir i b

variable {D}
variable {p q : Fin D.link.numComponents × ℝ} {hp : p.2 ∈ Ico (0 : ℝ) 1}
  {hq : q.2 ∈ Ico (0 : ℝ) 1} {hpq : p ≠ q}
  {hs : D.link.shadow p.1 p.2 = D.link.shadow q.1 q.2} {hnp : ∀ j b, D.visit j b ≠ p}
  {hnq : ∀ j b, D.visit j b ≠ q}

/-- The old segments are segments of the larger diagram. -/
theorem segmentPoint_addRing_castSucc (j : Fin D.numRings) (s : ℝ) :
    (D.addRing p q hp hq hpq hs hnp hnq).segmentPoint (Fin.castSucc j) s = D.segmentPoint j s := by
  show D.link.shadow ((Fin.snoc D.visit (fun b => if b then q else p) :
      Fin (D.numRings + 1) → _) (Fin.castSucc j) false).1 _ + _ = _
  simp [segmentPoint, addRing]

/-- The new segment goes through the new crossing. -/
theorem segmentPoint_addRing_last (s : ℝ) :
    (D.addRing p q hp hq hpq hs hnp hnq).segmentPoint (Fin.last _) s = D.link.shadow p.1 p.2 +
      s • (deriv (D.link.shadow p.1) p.2 - deriv (D.link.shadow q.1) q.2) := by
  show D.link.shadow ((Fin.snoc D.visit (fun b => if b then q else p) :
      Fin (D.numRings + 1) → _) (Fin.last _) false).1 _ + _ = _
  simp [addRing]

/-- A small radius of the larger diagram is small for the smaller one. -/
theorem IsSmall.of_addRing {ε : ℝ} (h : (D.addRing p q hp hq hpq hs hnp hnq).IsSmall ε) :
    D.IsSmall ε :=
  ⟨h.pos, fun j s hs' k t e => h.shadow_eq (Fin.castSucc j) s hs' k t
      (e.trans (segmentPoint_addRing_castSucc j s).symm),
    fun i j s u hs' hu e => Fin.castSucc_injective _ (h.segmentPoint_eq (Fin.castSucc i)
      (Fin.castSucc j) s u hs' hu ((segmentPoint_addRing_castSucc i s).trans
        (e.trans (segmentPoint_addRing_castSucc j u).symm)))⟩

/-- A segment of curves through a crossing, with heights that separate the two branches there, is
the shadow of an isotopy of a small loop in a link. -/
theorem exists_straighten {ι : Type*} {G : SpatialFramedLink}
    (e : Option (Fin D.link.numComponents ⊕ ι) ≃ Fin G.numComponents)
    {f : Fin D.link.numComponents → ℝ → ℝ} {R : ι → ℝ → E}
    (hl : ∀ k, G.curve (e (some (.inl k))) = D.lift f k)
    (hr : ∀ j, G.curve (e (some (.inr j))) = R j)
    (hfper : ∀ k, Periodic (f k) 1)
    {α β : ℝ → ℝ × ℝ} {a b : ℝ → ℝ} {w : ℝ × ℝ} {z₀ Δ l δ : ℝ}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hΔ : Δ ≠ 0) (hfp : f p.1 p.2 = z₀ + Δ) (hfq : f q.1 q.2 = z₀) (ha0 : a 0 = z₀)
    (hb0 : b 0 = z₀ + Δ) (hl0 : l ≠ 0) (hlδ : |l| < δ)
    (hmeet : ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ s, |s| < δ → ∀ k t, D.link.shadow k t = (1 - u) • α s + u • β s →
        s = 0 ∧ (SameParam (k, t) p ∨ SameParam (k, t) q)) ∧
      ∀ s s', |s| < δ → |s'| < δ →
        (1 - u) • α s + u • β s = (1 - u) • α s' + u • β s' → s = s')
    (hR : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, |s| < δ → ∀ j t,
      (R j t 0, R j t 1) ≠ (1 - u) • α s + u • β s)
    (hα' : ∀ s, |s| < δ → ‖deriv α s - w‖ < ‖w‖) (hβ' : ∀ s, deriv β s = w)
    (hb' : ∀ s, |s| < δ → |b s - z₀ - Δ| < |Δ|)
    (hc : ∀ t, G.curve (e none) t = blend 0 (α (l * Real.sin (2 * Real.pi * t)))
      (β (l * Real.sin (2 * Real.pi * t)))
      (a (l * Real.sin (2 * Real.pi * t)) +
        (b (l * Real.sin (2 * Real.pi * t)) - z₀) * (Real.cos (2 * Real.pi * t) + 1 / 2))
      (z₀ + Δ * (Real.cos (2 * Real.pi * t) + 1 / 2))) :
    ∃ G' : SpatialFramedLink, G'.IsFennRourkeEquivalent G ∧
      ∃ e' : Option (Fin D.link.numComponents ⊕ ι) ≃ Fin G'.numComponents,
        (∀ i, G'.curve (e' (some i)) = G.curve (e (some i))) ∧
        ∀ t, G'.curve (e' none) t = !₂[(β (l * Real.sin (2 * Real.pi * t))).1,
          (β (l * Real.sin (2 * Real.pi * t))).2,
          z₀ + Δ * (Real.cos (2 * Real.pi * t) + 1 / 2)] := by
  set τ : ℝ → ℝ := fun t => l * Real.sin (2 * Real.pi * t) with hτ
  have hτb : ∀ t, |τ t| < δ := fun t =>
    lt_of_le_of_lt (by
      rw [hτ]; simp only; rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hlδ
  set C : ℝ → ℝ → E := fun u t => blend u (α (τ t)) (β (τ t))
    (a (τ t) + (b (τ t) - z₀) * (Real.cos (2 * Real.pi * t) + 1 / 2))
    (z₀ + Δ * (Real.cos (2 * Real.pi * t) + 1 / 2)) with hC
  have hC01 : ∀ u t, (C u t 0, C u t 1) = (1 - u) • α (τ t) + u • β (τ t) := fun u t => by
    ext <;> simp [hC, blend]
  have hC2 : ∀ u t, C u t 2 = (1 - u) * a (τ t) + u * z₀ +
      ((1 - u) * (b (τ t) - z₀) + u * Δ) * (Real.cos (2 * Real.pi * t) + 1 / 2) := fun u t => by
    simp [hC, blend]; ring
  have hK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, (1 - u) * (b (τ t) - z₀) + u * Δ ≠ 0 := fun u hu t h0 => by
    have hb'' := hb' _ (hτb t)
    rw [show b (τ t) - z₀ - Δ = (b (τ t) - z₀) - Δ by ring] at hb''
    have : (1 - u) * ((b (τ t) - z₀) - Δ) = -Δ := by linarith
    have h1 := congrArg abs this
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)] at h1
    nlinarith [mul_le_of_le_one_left (abs_nonneg (b (τ t) - z₀ - Δ))
      (by linarith [hu.1] : (1 : ℝ) - u ≤ 1)]
  have hsm : ContDiff ℝ ∞ fun x : ℝ × ℝ => C x.1 x.2 := by
    have hcos : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.cos (2 * Real.pi * x.2) + 1 / 2 :=
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).add contDiff_const
    have ht : ContDiff ℝ ∞ fun x : ℝ × ℝ => τ x.2 :=
      contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))
    have h1u : ContDiff ℝ ∞ fun x : ℝ × ℝ => 1 - x.1 := contDiff_const.sub contDiff_fst
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [hC, blend]
    · exact (h1u.mul (hα.comp ht).fst).add (contDiff_fst.mul (hβ.comp ht).fst)
    · exact (h1u.mul (hα.comp ht).snd).add (contDiff_fst.mul (hβ.comp ht).snd)
    · exact (h1u.mul ((ha.comp ht).add (((hb.comp ht).sub contDiff_const).mul
        ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).add contDiff_const)))).add
          (contDiff_fst.mul (contDiff_const.add (contDiff_const.mul
            ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).add contDiff_const))))
  have hperC : ∀ u, Periodic (C u) 1 := fun u t => by
    simp [hC, hτ, blend, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsin0 : ∀ t, τ t = 0 → Real.sin (2 * Real.pi * t) = 0 := fun t h =>
    (mul_eq_zero.1 h).resolve_left hl0
  have hcross : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t (i : Fin D.link.numComponents ⊕ ι) t',
      C u t ≠ G.curve (e (some i)) t' := by
    intro u hu t i t' h
    rcases i with k | j
    · rw [hl] at h
      have e0 := congrArg (fun x : E => (x 0, x 1)) h
      have hz := congrArg (fun x : E => x 2) h
      simp only [hC01] at e0
      simp only [hC2] at hz
      obtain ⟨hτ0, hk⟩ := (hmeet u hu).1 _ (hτb t) k t'
        (by rw [e0]; simp [lift, Canon.Link.shadow])
      have hfk : f k t' = z₀ + Δ ∨ f k t' = z₀ := by
        have hper : ∀ r : Fin D.link.numComponents × ℝ, SameParam (k, t') r →
            f r.1 r.2 = f k t' := fun r ⟨h₁, j, hj⟩ => by
          simp only at h₁ hj
          rw [← h₁, hj]
          simpa using (hfper k).int_mul j t'
        rcases hk with hk | hk
        · exact Or.inl ((hper p hk).symm.trans hfp)
        · exact Or.inr ((hper q hk).symm.trans hfq)
      have hsin := hsin0 t hτ0
      have hcos : Real.cos (2 * Real.pi * t) = 1 ∨ Real.cos (2 * Real.pi * t) = -1 := by
        exact Real.sin_eq_zero_iff_cos_eq.1 hsin
      rw [hτ0, ha0, hb0] at hz
      simp [lift] at hz
      rcases hcos with hc' | hc' <;> rw [hc'] at hz <;> rcases hfk with hf' | hf' <;>
        rw [hf'] at hz <;> exact hΔ (by linarith)
    · rw [hr] at h
      exact hR u hu _ (hτb t) j t' (by rw [← hC01, h])
  have hinjC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, C u s = C u t → ∃ k : ℤ, t = s + k := by
    intro u hu s t h
    have e0 := congrArg (fun x : E => (x 0, x 1)) h
    simp only [hC01] at e0
    have hst := (hmeet u hu).2 _ _ (hτb s) (hτb t) e0
    have hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) :=
      mul_left_cancel₀ hl0 hst
    have hz := congrArg (fun x : E => x 2) h
    simp only [hC2, ← hst] at hz
    have hcos : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) :=
      mul_left_cancel₀ (hK u hu s) (by linarith)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Real.Angle.cos_sin_inj hcos hsin :
        ((2 * Real.pi * s : ℝ) : Real.Angle) = ((2 * Real.pi * t : ℝ) : Real.Angle))
    refine ⟨-k, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) ?_⟩
    push_cast
    linear_combination -hk
  have hderC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (C u) t ≠ 0 := by
    intro u hu t h0
    have hd : HasDerivAt (C u) 0 t := h0 ▸
      ((hsm.comp ((contDiff_const (c := u)).prodMk contDiff_id)).differentiable (by simp)
        t).hasDerivAt
    have hc' := fun i : Fin 3 =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
    have hlin : HasDerivAt (fun v : ℝ => 2 * Real.pi * v) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hτd : HasDerivAt τ (l * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) t :=
      hlin.sin.const_mul l
    have hpair : HasDerivAt (fun v => (1 - u) • α (τ v) + u • β (τ v)) 0 t := by
      exact (((hc' 0).prodMk (hc' 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun v => (hC01 u v).symm)).congr_deriv (by simp)
    have hd2 := hpair.unique
      (((((hα.differentiable (by simp)) _).hasDerivAt.scomp t hτd).const_smul (1 - u)).add
        ((((hβ.differentiable (by simp)) _).hasDerivAt.scomp t hτd).const_smul u))
    have hX : (1 - u) • deriv α (τ t) + u • deriv β (τ t) ≠ 0 := fun hX => by
      rw [hβ'] at hX
      have : (1 - u) • (deriv α (τ t) - w) = -w := by
        have : (1 - u) • deriv α (τ t) = -(u • w) := eq_neg_of_add_eq_zero_left hX
        rw [smul_sub, this]; module
      have h1 := congrArg norm this
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)] at h1
      nlinarith [hα' _ (hτb t), mul_le_of_le_one_left (norm_nonneg (deriv α (τ t) - w))
        (by linarith [hu.1] : (1 : ℝ) - u ≤ 1)]
    rw [smul_comm (1 - u), smul_comm u, ← smul_add, eq_comm, smul_eq_zero] at hd2
    have hcos : Real.cos (2 * Real.pi * t) = 0 := by
      simpa [hl0, Real.pi_ne_zero] using hd2.resolve_right hX
    have hτ0 : HasDerivAt τ 0 t := by simpa [hcos] using hτd
    have hz : HasDerivAt (fun v => C u v 2) (((1 - u) * (b (τ t) - z₀) + u * Δ) *
        (-Real.sin (2 * Real.pi * t) * (2 * Real.pi))) t := by
      have hA := (((ha.differentiable (by simp)) (τ t)).hasDerivAt.comp t hτ0).const_mul (1 - u)
      have hB := ((((hb.differentiable (by simp)) (τ t)).hasDerivAt.comp t hτ0).sub_const
        z₀).const_mul (1 - u) |>.add_const (u * Δ)
      have hall := (hA.add_const (u * z₀)).add (hB.mul (hlin.cos.add_const (1 / 2)))
      refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_deriv ?_
      · simp only [hC2, comp_apply, Pi.add_apply, Pi.mul_apply]
      · simp
    have hz0 := (hc' 2).unique hz
    rw [map_zero, eq_comm] at hz0
    have hsin : Real.sin (2 * Real.pi * t) ≠ 0 := fun hsin => by
      simpa [hsin, hcos] using Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    simp [hK u hu t, hsin, Real.pi_ne_zero] at hz0
  let H : Option (Fin D.link.numComponents ⊕ ι) → ℝ → ℝ → E := fun i u t =>
    i.elim (C u t) fun i => G.curve (e (some i)) t
  have hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i)) := fun i => by
    cases i with
    | none => exact hsm
    | some i => exact (G.smooth _).comp contDiff_snd
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, ∃ (L : Canon.Link)
      (e' : Option (Fin D.link.numComponents ⊕ ι) ≃ Fin L.numComponents),
      ∀ i, L.curve (e' i) = H i u := fun u hu => by
    refine ⟨⟨G.numComponents, fun j t => H (e.symm j) u t,
      fun j => (hH _).comp ((contDiff_const (c := u)).prodMk contDiff_id), fun j => ?_,
      fun j t => ?_, fun j j' s t h => ?_⟩, e,
        fun i => funext fun t => congrArg (fun x => H x u t) (e.symm_apply_apply i)⟩
    · rcases e.symm j with _ | i
      · exact hperC u
      · exact G.periodic _
    · rcases e.symm j with _ | i
      · exact hderC u hu t
      · exact G.deriv_ne_zero _ t
    · obtain ⟨x, rfl⟩ := e.surjective j
      obtain ⟨y, rfl⟩ := e.surjective j'
      simp only [Equiv.symm_apply_apply] at h
      rcases x with _ | x <;> rcases y with _ | y
      · exact ⟨rfl, hinjC u hu s t h⟩
      · exact absurd h (hcross u hu s y t)
      · exact absurd h.symm (hcross u hu t x s)
      · exact G.eq_imp _ _ s t h
  obtain ⟨G', hG', e', he'⟩ := exists_framedLink_of_family G e hH (fun i => by
    cases i with
    | none => exact funext hc
    | some i => rfl) hfam
  refine ⟨G', hG', e', fun i => (he' (some i)).trans rfl, fun t => ?_⟩
  rw [he']
  show C 1 t = _
  ext i
  fin_cases i <;> simp [hC, hτ, blend]

/-- A crossing that is not marked can be switched for a ring there, keeping the manifold. -/
theorem exists_switch {G : SpatialFramedLink} {f : Fin D.link.numComponents → ℝ → ℝ} {ε : ℝ}
    {mid half : Fin D.numRings → ℝ} (hG : D.IsRealisedBy G f ε mid half)
    (hf : D.IsSeparating f) (hε : D.IsSmall ε) (henc : D.IsEncircling f mid half) :
    ∃ (f' : Fin D.link.numComponents → ℝ → ℝ) (G' : SpatialFramedLink) (ε' : ℝ)
      (mid' half' : Fin (D.numRings + 1) → ℝ),
      G'.IsFennRourkeEquivalent G ∧
      (D.addRing p q hp hq hpq hs hnp hnq).IsRealisedBy G' f' ε' mid' half' ∧
      (D.addRing p q hp hq hpq hs hnp hnq).IsSeparating f' ∧
      (D.addRing p q hp hq hpq hs hnp hnq).IsSmall ε' ∧
      (D.addRing p q hp hq hpq hs hnp hnq).IsEncircling f' mid' half' ∧
      f' p.1 p.2 = f q.1 q.2 ∧ f' q.1 q.2 = f p.1 p.2 ∧
      ∀ r r' : Fin D.link.numComponents × ℝ, ¬SameParam r r' →
        D.link.shadow r.1 r.2 = D.link.shadow r'.1 r'.2 → ¬SameParam r p → ¬SameParam r q →
          f' r.1 r.2 = f r.1 r.2 := by
  classical
  set D' := D.addRing p q hp hq hpq hs hnp hnq with hD'
  have hne : ¬SameParam p q := fun h => hpq (D.link.eq_of_sameParam_of_mem hp hq h)
  obtain ⟨ε₁, hε₁, hsmall⟩ := D'.exists_isSmall
  set w := deriv (D.link.shadow p.1) p.2 - deriv (D.link.shadow q.1) q.2 with hw
  set z₀ := f p.1 p.2 with hz₀
  set Δ := f q.1 q.2 - f p.1 p.2 with hΔ
  have hΔ0 : Δ ≠ 0 := fun h => hpq (hf.separates p q hp hq hs (by linarith))
  set α : ℝ → ℝ × ℝ := fun s =>
    D.link.shadow p.1 (p.2 + s) + D.link.shadow q.1 (q.2 - s) - D.link.shadow q.1 q.2 with hα
  set β : ℝ → ℝ × ℝ := fun s => D.link.shadow p.1 p.2 + s • w with hβ
  have hβD : ∀ s, D'.segmentPoint (Fin.last _) s = β s := fun s => segmentPoint_addRing_last s
  have hcd : ∀ k, ContDiff ℝ ∞ (D.link.shadow k) := fun k =>
    (contDiff_euclidean.1 (D.link.smooth k) 0).prodMk (contDiff_euclidean.1 (D.link.smooth k) 1)
  have hαs : ContDiff ℝ ∞ α :=
    (((hcd p.1).comp (contDiff_const.add contDiff_id)).add
      ((hcd q.1).comp (contDiff_const.sub contDiff_id))).sub contDiff_const
  have hβs : ContDiff ℝ ∞ β := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hβd : ∀ s, HasDerivAt β w s := fun s =>
    (((hasDerivAt_id s).smul_const w).const_add _).congr_deriv (one_smul ℝ w)
  have hαd : HasDerivAt α w 0 := by
    have h₁ : HasDerivAt (fun s => D.link.shadow p.1 (p.2 + s)) (deriv (D.link.shadow p.1) p.2)
        0 := by
      have := ((hcd p.1).differentiable (by simp) (p.2 + 0)).hasDerivAt.comp_const_add p.2 0
      simpa using this
    have h₂ : HasDerivAt (fun s => D.link.shadow q.1 (q.2 - s)) (-deriv (D.link.shadow q.1) q.2)
        0 := by
      have := ((hcd q.1).differentiable (by simp) (q.2 - 0)).hasDerivAt.comp_const_sub q.2 0
      simpa using this
    exact ((h₁.add h₂).sub_const _).congr_deriv (sub_eq_add_neg _ _).symm
  have hα0 : α 0 = D.link.shadow p.1 p.2 := by simp [hα]
  have hcr : planeCross w (deriv (D.link.shadow p.1) p.2) ≠ 0 ∧
      planeCross w (deriv (D.link.shadow q.1) q.2) ≠ 0 := by
    have ht := D.isGeneric.transverse p q hp hq hpq hs
    constructor <;> intro h <;> refine ht ?_ <;> simp [hw, planeCross] at h ⊢ <;> linarith
  have hw0 : w ≠ 0 := fun h => hcr.1 (by simp [h, planeCross])
  obtain ⟨δ₁, hδ₁, hmeet⟩ := exists_radius_of_crossing D.isGeneric hne hs
    ((hαs.contDiffAt.hasStrictDerivAt (by simp)).congr_deriv hαd.deriv)
    ((hβs.contDiffAt.hasStrictDerivAt (by simp)).congr_deriv (hβd 0).deriv)
    hα0 (by simp [hβ]) hcr.1 hcr.2
  -- the other segments keep away from the crossing
  set K := ⋃ j : Fin D.numRings, D.segmentPoint j '' Icc (-ε₁) ε₁ with hKdef
  have hKc : IsClosed K := (isCompact_iUnion fun j => isCompact_Icc.image (by
    unfold segmentPoint; fun_prop)).isClosed
  have hKp : D.link.shadow p.1 p.2 ∉ K := fun h => by
    obtain ⟨j, s, hs', e⟩ := mem_iUnion.1 h
    refine Fin.castSucc_ne_last j ((hsmall ε₁ ⟨hε₁, le_rfl⟩).segmentPoint_eq _ _ s 0
      (abs_le.2 hs') (by simpa using hε₁.le) ?_)
    exact (segmentPoint_addRing_castSucc j s).trans (e.trans (by rw [hβD]; simp [hβ]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hKc.isOpen_compl.mem_nhds hKp)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (dist (α s) (D.link.shadow p.1 p.2) < r ∧
      dist (β s) (D.link.shadow p.1 p.2) < r) ∧ ‖deriv α s - w‖ < ‖w‖ ∧
        |f q.1 (q.2 - s) - z₀ - Δ| < |Δ| := by
    refine ((ContinuousAt.eventually_lt ?_ continuousAt_const ?_).and
      (ContinuousAt.eventually_lt ?_ continuousAt_const ?_)).and
      ((ContinuousAt.eventually_lt ?_ continuousAt_const ?_).and
        (ContinuousAt.eventually_lt ?_ continuousAt_const ?_))
    · exact (hαs.continuous.dist continuous_const).continuousAt
    · simpa [hα0] using hr
    · exact (hβs.continuous.dist continuous_const).continuousAt
    · simpa [hβ] using hr
    · exact ((hαs.continuous_deriv (by simp)).sub continuous_const).norm.continuousAt
    · rw [hαd.deriv, sub_self, norm_zero]
      exact norm_pos_iff.2 hw0
    · exact ((((hf.smooth q.1).continuous.comp (continuous_const.sub continuous_id)).sub
        continuous_const).sub continuous_const).abs.continuousAt
    · simpa [hΔ, hz₀] using hΔ0
  obtain ⟨δ₂, hδ₂, hnear⟩ := Metric.eventually_nhds_iff.1 hev
  have hchart : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ),
      dist (D.link.crossingChart p q x) (D.link.shadow p.1 p.2) < r := by
    refine ContinuousAt.eventually_lt ?_ continuousAt_const ?_
    · have := (hcd p.1).continuous
      have := (hcd q.1).continuous
      refine Continuous.continuousAt ?_
      unfold Canon.Link.crossingChart
      fun_prop
    · simpa [Canon.Link.crossingChart] using hr
  obtain ⟨δ₃, hδ₃, hnear₃⟩ := Metric.eventually_nhds_iff.1 hchart
  set M := D.link.withHeight D.isGeneric f hf.smooth hf.periodic hf.separates with hM
  obtain ⟨c, hch, hc⟩ := ((M.eventually_isCrossingChart (a := p.1) (b := q.1)
      (Canon.Link.isGeneric_withHeight (hg := D.isGeneric)) (t₀ := p.2) (u₀ := q.2) hne
      (by rw [show M.shadow = D.link.shadow from Canon.Link.shadow_withHeight]; exact hs)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < min (min 1 ε₁) (min (min δ₁ δ₂) δ₃) / 400 by
      positivity))).exists
  have hc400 : 400 * c < min (min 1 ε₁) (min (min δ₁ δ₂) δ₃) := by linarith [hc.2]
  simp only [lt_min_iff] at hc400
  obtain ⟨⟨hc1, hcε⟩, ⟨hcδ₁, hcδ₂⟩, hcδ₃⟩ := hc400
  have hc0 : 0 < c := hc.1
  have hc8 : c / 8 ∈ Ioc (0 : ℝ) ε₁ := ⟨by linarith, by linarith⟩
  obtain ⟨G₁, hG₁, hreal⟩ := exists_transfer hG hf hε henc hf.smooth hf.periodic
    (fun _ _ _ _ _ h => h) (IsSmall.of_addRing (hsmall _ hc8)) henc
  obtain ⟨m, f', G₂, e, hm, hG₂, hl, hring, hcirc, hf', hf'p, hf'q, hf'o⟩ :=
    exists_twist (p := p) (q := q) hreal hf hs hch (by linarith) (fun y hy j s hsj heq => by
      refine hball (hnear₃ (y := (c * y 2, c * y 0)) ?_)
        (mem_iUnion.2 ⟨j, s, abs_le.1 (hsj.trans hc8.2), heq.symm⟩)
      obtain ⟨hy0, -, hy2⟩ := hy
      simp only [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_pos hc0,
        max_lt_iff]
      constructor <;> nlinarith) hc8.1.le
  set l : ℝ := c * (m : ℝ) / 8 with hl'
  have hlabs : |l| = c / 8 := by
    rcases hm with rfl | rfl <;> simp [hl', abs_div, abs_of_pos hc0]
  obtain ⟨G₃, hG₃, e₃, hsame, hcirc₃⟩ := exists_straighten (p := p) (q := q) e hl hring
    hf'.periodic (α := α) (β := β) (a := fun s => f p.1 (p.2 + s))
    (b := fun s => f q.1 (q.2 - s)) (w := w) (z₀ := z₀) (Δ := Δ) (l := l)
    (δ := min δ₁ δ₂) hαs hβs ((hf.smooth p.1).comp (contDiff_const.add contDiff_id))
    ((hf.smooth q.1).comp (contDiff_const.sub contDiff_id)) hΔ0
    (by rw [hf'p, hz₀, hΔ]; ring) (by rw [hf'q]) (by simp [hz₀]) (by simp [hz₀, hΔ])
    (fun h => by rw [h, abs_zero] at hlabs; linarith)
    (by rw [hlabs]; exact lt_min (by linarith) (by linarith))
    (fun u hu => ⟨fun s hs' => (hmeet u hu).1 s (hs'.trans_le (min_le_left _ _)),
      fun s s' h h' => (hmeet u hu).2 s s' (h.trans_le (min_le_left _ _))
        (h'.trans_le (min_le_left _ _))⟩)
    (fun u hu s hs' j t h => by
      obtain ⟨⟨hda, hdb⟩, -⟩ := hnear (y := s) (by simpa using hs'.trans_le (min_le_right _ _))
      refine hball (convex_ball _ _ hda hdb (by linarith [hu.2]) hu.1 (sub_add_cancel 1 u)) ?_
      rw [← h]
      refine mem_iUnion.2 ⟨j, c / 8 * Real.cos (2 * Real.pi * t), abs_le.1 ?_, ?_⟩
      · rw [abs_mul, abs_of_pos hc8.1]
        exact (mul_le_of_le_one_right hc8.1.le (Real.abs_cos_le_one _)).trans hc8.2
      · simp [ring])
    (fun s hs' => (hnear (y := s) (by simpa using hs'.trans_le (min_le_right _ _))).2.1)
    (fun s => (hβd s).deriv)
    (fun s hs' => (hnear (y := s) (by simpa using hs'.trans_le (min_le_right _ _))).2.2)
    fun t => by
      rw [hcirc t]
      have hτ : p.2 + c * ((m : ℝ) * Real.sin (2 * Real.pi * t) / 8) =
          p.2 + l * Real.sin (2 * Real.pi * t) := by rw [hl']; ring
      have hτ' : q.2 + -(c * ((m : ℝ) * Real.sin (2 * Real.pi * t) / 8)) =
          q.2 - l * Real.sin (2 * Real.pi * t) := by rw [hl']; ring
      ext i
      fin_cases i <;> simp [pairWindow, CrossingModel.toSlab_apply, Canon.Link.crossingLift,
        HopfPair.horizontalCircle, blend, hα, Canon.Link.withHeight, Canon.Link.shadow,
        hτ, hτ']
      ring
  -- turn the parameter of the new loop
  set r₀ : Bool := decide ((m = 1) ↔ 0 < Δ) with hr₀
  set a₀ : ℝ := if 0 < Δ then -(1 / 4) else 1 / 4 with ha₀
  obtain ⟨G₄, hG₄, e₄, he₄⟩ := exists_framedLink_reparam G₃ e₃
    (fun i => i.elim r₀ fun _ => false) (fun i => i.elim a₀ fun _ => 0)
  let eI : Fin D.link.numComponents ⊕ Fin (D.numRings + 1) ≃
      Option (Fin D.link.numComponents ⊕ Fin D.numRings) :=
    ((Equiv.refl _).sumCongr (finSuccEquiv' (Fin.last _))).trans
      ⟨fun x => x.elim (fun k => some (.inl k)) fun o => o.map .inr,
        fun o => o.elim (.inr none) fun x => x.elim .inl fun j => .inr (some j),
        fun x => by rcases x with k | _ | j <;> rfl, fun o => by rcases o with _ | k | j <;> rfl⟩
  refine ⟨f', G₄, c / 8, Fin.snoc mid (z₀ + Δ / 2), Fin.snoc half |Δ|,
    Relation.EqvGen.trans _ _ _ hG₄ (Relation.EqvGen.trans _ _ _ hG₃
      (Relation.EqvGen.trans _ _ _ hG₂ hG₁)), ?_, ⟨hf'.smooth, hf'.periodic, hf'.separates⟩,
    hsmall _ hc8, ?_, hf'p, hf'q, hf'o⟩
  · -- the new link is over the larger diagram
    refine ⟨eI.trans e₄, fun k => funext fun t => ?_, fun j => funext fun t => ?_⟩
    · show G₄.curve (e₄ (eI (.inl k))) t = D.lift f' k t
      rw [show eI (.inl k) = some (.inl k) from rfl, he₄]
      simp [hsame]
      exact congrFun (hl k) t
    · show G₄.curve (e₄ (eI (.inr j))) t = _
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [show eI (.inr (Fin.last _)) = none by simp [eI, finSuccEquiv'_at], he₄, hcirc₃]
        simp only [ring, segmentPoint_addRing_last, ← hw, Fin.snoc_last, Option.elim]
        have hcase : ∀ x : ℝ, (m : ℝ) * Real.sin (2 * Real.pi * x) = Real.cos (2 * Real.pi * t) →
            Δ * Real.cos (2 * Real.pi * x) = |Δ| * Real.sin (2 * Real.pi * t) →
            (!₂[(β (l * Real.sin (2 * Real.pi * x))).1, (β (l * Real.sin (2 * Real.pi * x))).2,
              z₀ + Δ * (Real.cos (2 * Real.pi * x) + 1 / 2)] : E) =
            !₂[(β (c / 8 * Real.cos (2 * Real.pi * t))).1,
              (β (c / 8 * Real.cos (2 * Real.pi * t))).2,
              z₀ + Δ / 2 + |Δ| * Real.sin (2 * Real.pi * t)] := fun x h1 h2 => by
          rw [show l * Real.sin (2 * Real.pi * x) = c / 8 * Real.cos (2 * Real.pi * t) by
              rw [hl', ← h1]; ring,
            show z₀ + Δ * (Real.cos (2 * Real.pi * x) + 1 / 2) =
              z₀ + Δ / 2 + |Δ| * Real.sin (2 * Real.pi * t) by linear_combination h2]
        have e₁ : ∀ s : ℝ, Real.sin (2 * Real.pi * (s + 4⁻¹)) = Real.cos (2 * Real.pi * s) ∧
            Real.cos (2 * Real.pi * (s + 4⁻¹)) = -Real.sin (2 * Real.pi * s) := fun s => by
          rw [show 2 * Real.pi * (s + 4⁻¹) = 2 * Real.pi * s + Real.pi / 2 by ring,
            Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
          exact ⟨rfl, rfl⟩
        have e₂ : ∀ s : ℝ, Real.sin (2 * Real.pi * (s + -4⁻¹)) = -Real.cos (2 * Real.pi * s) ∧
            Real.cos (2 * Real.pi * (s + -4⁻¹)) = Real.sin (2 * Real.pi * s) := fun s => by
          rw [show 2 * Real.pi * (s + -4⁻¹) = 2 * Real.pi * s - Real.pi / 2 by ring,
            Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
          exact ⟨rfl, rfl⟩
        refine hcase _ ?_ ?_ <;> rcases hm with rfl | rfl <;>
          rcases hΔ0.lt_or_gt with hd | hd <;>
          simp [hr₀, ha₀, hd, abs_of_pos, abs_of_neg, hd.not_gt, mul_neg, e₁, e₂,
            Real.sin_neg, Real.cos_neg, -neg_add_rev]
      · rw [show eI (.inr (Fin.castSucc i)) = some (.inr i) by
            simp [eI, finSuccEquiv'_below (Fin.castSucc_lt_last i)], he₄]
        simp [hsame, hring, ring, segmentPoint_addRing_castSucc]
  · intro j b
    refine Fin.lastCases ?_ (fun i => ?_) j
    · cases b <;>
        simp [addRing, hf'p, hf'q, hz₀, hΔ] <;>
        rw [abs_lt] <;> constructor <;>
        cases abs_cases Δ with
        | inl h => linarith [hΔ0.symm.lt_of_le h.2]
        | inr h => linarith
    · simp only [addRing, Fin.snoc_castSucc]
      rw [hf'o (D.visit i b) (D.visit i !b) ?_ ?_ (fun h => hnp i b
          (D.link.eq_of_sameParam_of_mem (D.visit_mem i b) hp h)) fun h => hnq i b
            (D.link.eq_of_sameParam_of_mem (D.visit_mem i b) hq h)]
      · exact henc i b
      · cases b
        exacts [D.not_sameParam_visit i, fun h => D.not_sameParam_visit i h.symm]
      · cases b
        exacts [D.shadow_visit i, (D.shadow_visit i).symm]

end RingedDiagram

end BranchedCover
