/-
Regular arcs of plane curves and segments of regular arcs.
-/
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Reidemeister.PlaneLines

/-!
# Regular arcs of plane curves

A plane curve is regular on a set of parameters if there it is an immersion whose only multiple
points are transverse double points.  This file gives the criteria by which the curves of a
segment `s ↦ (1 - t) • w₀ s + t • w₁ s` between two plane curves are seen to be regular.

## Main definitions

* `Diagram.IsRegularArc`: the plane curve `w` is regular on the set `J` of parameters.

## Main results

* `Diagram.IsRegularArc.congr`, `Diagram.isRegularArc_comp_iff`,
  `Diagram.isRegularArc_const_add_comp_iff`: regularity on an open set depends only on the curve
  there, and is preserved by the affine isomorphisms of the plane.
* `Diagram.isRegularArc_segment_of_pos`: the segment between two curves which move forward with
  respect to one linear coordinate consists of regular arcs.
* `Diagram.isRegularArc_segment_of_eqOn`: moving a part of a regular arc inside a convex set
  which the rest of the arc does not meet, as a graph over a linear coordinate.
* `Diagram.isRegularArc_segment_of_finger`, `Diagram.isRegularArc_segment_of_finger_coord`: the
  segment between two fingers with the same first coordinate and the same double points.
-/

open Set Filter Topology

namespace Diagram

/-- The plane curve `w` is **regular on the set `J`** of parameters: on `J` its velocity does not
vanish, two different parameters of `J` with the same point have linearly independent
velocities, and no three parameters of `J` have the same point. -/
def IsRegularArc (w : ℝ → EuclideanSpace ℝ (Fin 2)) (J : Set ℝ) : Prop :=
  (∀ s ∈ J, deriv w s ≠ 0) ∧
  (∀ s ∈ J, ∀ s' ∈ J, s < s' → w s = w s' → planeDet (deriv w s) (deriv w s') ≠ 0) ∧
  ∀ s ∈ J, ∀ s' ∈ J, ∀ s'' ∈ J, s < s' → s' < s'' → w s = w s' → w s' ≠ w s''

/-- An injective arc with nowhere vanishing velocity is regular. -/
theorem isRegularArc_of_injOn {w : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (hd : ∀ s ∈ J, deriv w s ≠ 0) (hinj : InjOn w J) : IsRegularArc w J :=
  ⟨hd, fun _ hs _ hs' hss' h => absurd (hinj hs hs' h) hss'.ne,
    fun _ hs _ hs' _ _ hss' _ h => absurd (hinj hs hs' h) hss'.ne⟩

/-- A linear isomorphism of the plane maps regular arcs to regular arcs. -/
theorem isRegularArc_comp_iff (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} :
    IsRegularArc (fun s => L (w s)) J ↔ IsRegularArc w J := by
  have hder : ∀ s, deriv (fun s => L (w s)) s = L (deriv w s) := by
    intro s
    change fderiv ℝ (L ∘ w) s 1 = L (fderiv ℝ w s 1)
    rw [L.comp_fderiv]
    rfl
  set κ := planeDet ((L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace.single 0 1)) ((L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace.single 1 1)) with hκ
  have hdet : ∀ u v : EuclideanSpace ℝ (Fin 2), planeDet (L u) (L v) = κ * planeDet u v :=
    fun u v => planeDet_map (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) u v
  have hκ0 : κ ≠ 0 := by
    intro h
    have h1 := hdet (L.symm (EuclideanSpace.single 0 1)) (L.symm (EuclideanSpace.single 1 1))
    rw [L.apply_symm_apply, L.apply_symm_apply, h, zero_mul] at h1
    simp [planeDet] at h1
  have hdne : ∀ s, deriv (fun s => L (w s)) s ≠ 0 ↔ deriv w s ≠ 0 := fun s => by
    rw [hder, Ne, Ne, L.map_eq_zero_iff]
  have hpd : ∀ s s', planeDet (deriv (fun s => L (w s)) s) (deriv (fun s => L (w s)) s') ≠ 0 ↔
      planeDet (deriv w s) (deriv w s') ≠ 0 := fun s s' => by
    rw [hder, hder, hdet, Ne, Ne, mul_eq_zero, or_iff_right hκ0]
  simp only [IsRegularArc, hdne, hpd, L.injective.eq_iff, Ne]

/-- Regularity on an open set of parameters depends only on the curve there. -/
theorem IsRegularArc.congr {w w' : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (h : IsRegularArc w J) (hJ : IsOpen J) (heq : ∀ s ∈ J, w' s = w s) : IsRegularArc w' J := by
  have hd : ∀ s ∈ J, deriv w' s = deriv w s := fun s hs =>
    Filter.EventuallyEq.deriv_eq (by filter_upwards [hJ.mem_nhds hs] with u hu using heq u hu)
  refine ⟨fun s hs => ?_, fun s hs s' hs' hss' hw => ?_,
    fun s hs s' hs' s'' hs'' hss' hs's'' hw => ?_⟩
  · rw [hd s hs]
    exact h.1 s hs
  · rw [hd s hs, hd s' hs']
    rw [heq s hs, heq s' hs'] at hw
    exact h.2.1 s hs s' hs' hss' hw
  · rw [heq s hs, heq s' hs'] at hw
    rw [heq s' hs', heq s'' hs'']
    exact h.2.2 s hs s' hs' s'' hs'' hss' hs's'' hw

/-- An affine isomorphism of the plane maps regular arcs to regular arcs. -/
theorem isRegularArc_const_add_comp_iff
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2))
    {w : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} :
    IsRegularArc (fun s => q + L (w s)) J ↔ IsRegularArc w J := by
  refine Iff.trans ?_ (isRegularArc_comp_iff L)
  simp only [IsRegularArc, deriv_const_add, add_right_inj, ne_eq]

/-- The velocity of a segment between two differentiable curves. -/
theorem hasDerivAt_segment {w₀ w₁ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (h₀ : DifferentiableAt ℝ w₀ s) (h₁ : DifferentiableAt ℝ w₁ s) (t : ℝ) :
    HasDerivAt (fun s => (1 - t) • w₀ s + t • w₁ s)
      ((1 - t) • deriv w₀ s + t • deriv w₁ s) s :=
  (h₀.hasDerivAt.const_smul (1 - t)).add (h₁.hasDerivAt.const_smul t)

/-- **Segments of graphs.**  Let two plane curves, differentiable on an open interval `J`, both
move forward with respect to a linear coordinate `ℓ` of the plane.  Then every curve of the
segment between them is regular on `J`: it is a graph over the coordinate `ℓ`. -/
theorem isRegularArc_segment_of_pos {ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {w₀ w₁ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} (hJ : IsOpen J) (hc : Convex ℝ J)
    (h₀ : DifferentiableOn ℝ w₀ J) (h₁ : DifferentiableOn ℝ w₁ J)
    (hp₀ : ∀ s ∈ J, 0 < ℓ (deriv w₀ s)) (hp₁ : ∀ s ∈ J, 0 < ℓ (deriv w₁ s)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsRegularArc (fun s => (1 - t) • w₀ s + t • w₁ s) J := by
  have hd : ∀ s ∈ J, HasDerivAt (fun s => (1 - t) • w₀ s + t • w₁ s)
      ((1 - t) • deriv w₀ s + t • deriv w₁ s) s := fun s hs =>
    hasDerivAt_segment ((h₀ s hs).differentiableAt (hJ.mem_nhds hs))
      ((h₁ s hs).differentiableAt (hJ.mem_nhds hs)) t
  have hpos : ∀ s ∈ J, 0 < ℓ ((1 - t) • deriv w₀ s + t • deriv w₁ s) := by
    intro s hs
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := hp₀ s hs
    have h2 := hp₁ s hs
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using h1
    · have : 0 ≤ (1 - t) * ℓ (deriv w₀ s) := mul_nonneg (by linarith [ht.2]) h1.le
      have : 0 < t * ℓ (deriv w₁ s) := mul_pos h0 h2
      linarith
  refine isRegularArc_of_injOn (fun s hs h => ?_) ?_
  · have h1 := hpos s hs
    rw [← (hd s hs).deriv, h, map_zero] at h1
    exact lt_irrefl _ h1
  · have hmono : StrictMonoOn (fun s => ℓ ((1 - t) • w₀ s + t • w₁ s)) J := by
      refine strictMonoOn_of_deriv_pos hc (fun s hs => ?_) (fun s hs => ?_)
      · exact (ℓ.continuous.continuousAt.comp (hd s hs).continuousAt).continuousWithinAt
      · have hs' : s ∈ J := interior_subset hs
        have h3 : HasDerivAt (fun s => ℓ ((1 - t) • w₀ s + t • w₁ s))
            (ℓ ((1 - t) • deriv w₀ s + t • deriv w₁ s)) s :=
          ℓ.hasFDerivAt.comp_hasDerivAt s (hd s hs')
        rw [h3.deriv]
        exact hpos s hs'
    intro s hs s' hs' h
    exact hmono.injOn hs hs' (congrArg ℓ h)

/-- **Moving a part of a regular arc.**  Let the plane curve `w₀` be regular on the open set `J`
of parameters, and let `w₁` be a second curve which differs from it only on a closed set `Z` of
parameters.  Let a linear coordinate `ℓ` of the plane have the same values along both curves,
with nonzero derivative along `w₀` on `Z`, and separate the points of `Z`; and let a convex set
`R` of the plane contain the points of both curves at the parameters of `Z` and no point of `w₀`
at the other parameters of `J`.  Then every curve of the segment between `w₀` and `w₁` is regular
on `J`: the part over `Z` moves inside `R` as a graph over the coordinate `ℓ` and the rest of the
curve stands still. -/
theorem isRegularArc_segment_of_eqOn {ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {w₀ w₁ : ℝ → EuclideanSpace ℝ (Fin 2)} {J Z : Set ℝ} {R : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : IsOpen J) (hZ : IsClosed Z) (hR : Convex ℝ R) (hreg : IsRegularArc w₀ J)
    (h₀ : DifferentiableOn ℝ w₀ J) (h₁ : DifferentiableOn ℝ w₁ J)
    (heq : ∀ s ∈ J, s ∉ Z → w₁ s = w₀ s) (hℓ : ∀ s ∈ J, ℓ (w₁ s) = ℓ (w₀ s))
    (hℓ' : ∀ s ∈ J, s ∈ Z → ℓ (deriv w₀ s) ≠ 0)
    (hinj : ∀ s ∈ J, ∀ s' ∈ J, s ∈ Z → s' ∈ Z → ℓ (w₀ s) = ℓ (w₀ s') → s = s')
    (hR₀ : ∀ s ∈ J, s ∈ Z → w₀ s ∈ R) (hR₁ : ∀ s ∈ J, s ∈ Z → w₁ s ∈ R)
    (hout : ∀ s ∈ J, s ∉ Z → w₀ s ∉ R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsRegularArc (fun s => (1 - t) • w₀ s + t • w₁ s) J := by
  set w : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => (1 - t) • w₀ s + t • w₁ s with hw
  have hd : ∀ s ∈ J, HasDerivAt w ((1 - t) • deriv w₀ s + t • deriv w₁ s) s := fun s hs =>
    hasDerivAt_segment ((h₀ s hs).differentiableAt (hJ.mem_nhds hs))
      ((h₁ s hs).differentiableAt (hJ.mem_nhds hs)) t
  -- outside `Z` the segment is the curve `w₀`
  have hwout : ∀ s ∈ J, s ∉ Z → w s = w₀ s := by
    intro s hs hsZ
    simp only [hw]
    rw [heq s hs hsZ, ← add_smul, sub_add_cancel, one_smul]
  have hdout : ∀ s ∈ J, s ∉ Z → deriv w s = deriv w₀ s := by
    intro s hs hsZ
    have hev : w =ᶠ[𝓝 s] w₀ := by
      filter_upwards [(hJ.inter hZ.isOpen_compl).mem_nhds ⟨hs, hsZ⟩] with u hu
      exact hwout u hu.1 hu.2
    exact hev.deriv_eq
  -- over `Z` the segment stays in `R` and has the values of `ℓ` of `w₀`
  have hwin : ∀ s ∈ J, s ∈ Z → w s ∈ R := fun s hs hsZ =>
    hR (hR₀ s hs hsZ) (hR₁ s hs hsZ) (by linarith [ht.2]) ht.1 (by ring)
  have hℓw : ∀ s ∈ J, ℓ (w s) = ℓ (w₀ s) := by
    intro s hs
    simp only [hw]
    rw [map_add, map_smul, map_smul, hℓ s hs, ← add_smul, sub_add_cancel, one_smul]
  have hℓd : ∀ s ∈ J, ℓ (deriv w s) = ℓ (deriv w₀ s) := by
    intro s hs
    have h1 : HasDerivAt (fun s => ℓ (w s)) (ℓ (deriv w s)) s := by
      have := ℓ.hasFDerivAt.comp_hasDerivAt s (hd s hs)
      rw [← (hd s hs).deriv] at this
      exact this
    have h2 : HasDerivAt (fun s => ℓ (w₀ s)) (ℓ (deriv w₀ s)) s :=
      ℓ.hasFDerivAt.comp_hasDerivAt s
        ((h₀ s hs).differentiableAt (hJ.mem_nhds hs)).hasDerivAt
    have hev : (fun s => ℓ (w s)) =ᶠ[𝓝 s] fun s => ℓ (w₀ s) := by
      filter_upwards [hJ.mem_nhds hs] with u hu
      exact hℓw u hu
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  -- two parameters with the same point lie outside `Z`
  have key : ∀ s ∈ J, ∀ s' ∈ J, s < s' → w s = w s' → s ∉ Z ∧ s' ∉ Z := by
    intro s hs s' hs' hss' h
    by_cases hsZ : s ∈ Z
    · by_cases hs'Z : s' ∈ Z
      · have h1 : ℓ (w₀ s) = ℓ (w₀ s') := by rw [← hℓw s hs, ← hℓw s' hs', h]
        exact absurd (hinj s hs s' hs' hsZ hs'Z h1) hss'.ne
      · have h1 := hwin s hs hsZ
        rw [h, hwout s' hs' hs'Z] at h1
        exact absurd h1 (hout s' hs' hs'Z)
    · by_cases hs'Z : s' ∈ Z
      · have h1 := hwin s' hs' hs'Z
        rw [← h, hwout s hs hsZ] at h1
        exact absurd h1 (hout s hs hsZ)
      · exact ⟨hsZ, hs'Z⟩
  refine ⟨fun s hs h => ?_, fun s hs s' hs' hss' h => ?_,
    fun s hs s' hs' s'' hs'' hss' hs's'' h h' => ?_⟩
  · by_cases hsZ : s ∈ Z
    · apply hℓ' s hs hsZ
      rw [← hℓd s hs, h, map_zero]
    · rw [hdout s hs hsZ] at h
      exact hreg.1 s hs h
  · obtain ⟨hsZ, hs'Z⟩ := key s hs s' hs' hss' h
    rw [hdout s hs hsZ, hdout s' hs' hs'Z]
    rw [hwout s hs hsZ, hwout s' hs' hs'Z] at h
    exact hreg.2.1 s hs s' hs' hss' h
  · obtain ⟨hsZ, hs'Z⟩ := key s hs s' hs' hss' h
    obtain ⟨-, hs''Z⟩ := key s' hs' s'' hs'' hs's'' h'
    rw [hwout s hs hsZ, hwout s' hs' hs'Z] at h
    rw [hwout s' hs' hs'Z, hwout s'' hs'' hs''Z] at h'
    exact hreg.2.2 s hs s' hs' s'' hs'' hss' hs's'' h h'

/-- A point of the segment between two numbers of the same sign is not zero. -/
theorem segment_ne_zero_of_mul_pos {a b t : ℝ} (hab : 0 < a * b) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * a + t * b ≠ 0 := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h1 : 0 ≤ (1 - t) * a := mul_nonneg (by linarith [ht.2]) ha.le
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using ha.ne'
    · have h2 : 0 < t * b := mul_pos h0 hb
      linarith
  · have h1 : (1 - t) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) ha.le
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using ha.ne
    · have h2 : t * b < 0 := mul_neg_of_pos_of_neg h0 hb
      linarith

/-- **Segments of fingers.**  Let two plane curves, differentiable on an open interval `J`, have
the same first coordinate, strictly decreasing before the parameter `τ` and strictly increasing
after it, so that both are fingers with their tips at `τ`.  Let the tips be run through in the
same direction; let the differences of the second coordinates at two parameters with the same
first coordinate have the same sign for the two curves, so that they have their double points
at the same parameters; and let the determinants of the velocities at the double points have the
same sign.  Then every curve of the segment between the two curves is regular on `J`. -/
theorem isRegularArc_segment_of_finger {w₀ w₁ : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}
    (hJ : IsOpen J) (hc : OrdConnected J) {τ : ℝ} (h₀ : DifferentiableOn ℝ w₀ J)
    (h₁ : DifferentiableOn ℝ w₁ J) (hx : ∀ s ∈ J, w₁ s 0 = w₀ s 0)
    (hneg : ∀ s ∈ J, s < τ → (deriv w₀ s) 0 < 0) (hpos : ∀ s ∈ J, τ < s → 0 < (deriv w₀ s) 0)
    (htip : τ ∈ J → 0 < (deriv w₀ τ) 1 * (deriv w₁ τ) 1)
    (hsign : ∀ s ∈ J, ∀ s' ∈ J, s < s' → w₀ s 0 = w₀ s' 0 →
      SignType.sign (w₀ s' 1 - w₀ s 1) = SignType.sign (w₁ s' 1 - w₁ s 1))
    (hdet : ∀ s ∈ J, ∀ s' ∈ J, s < s' → w₀ s = w₀ s' →
      0 < planeDet (deriv w₀ s) (deriv w₀ s') * planeDet (deriv w₁ s) (deriv w₁ s'))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsRegularArc (fun s => (1 - t) • w₀ s + t • w₁ s) J := by
  set w : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => (1 - t) • w₀ s + t • w₁ s with hw
  have hd₀ : ∀ s ∈ J, HasDerivAt w₀ (deriv w₀ s) s := fun s hs =>
    ((h₀ s hs).differentiableAt (hJ.mem_nhds hs)).hasDerivAt
  have hd₁ : ∀ s ∈ J, HasDerivAt w₁ (deriv w₁ s) s := fun s hs =>
    ((h₁ s hs).differentiableAt (hJ.mem_nhds hs)).hasDerivAt
  have hd : ∀ s ∈ J, deriv w s = (1 - t) • deriv w₀ s + t • deriv w₁ s := fun s hs =>
    (hasDerivAt_segment (hd₀ s hs).differentiableAt (hd₁ s hs).differentiableAt t).deriv
  -- the first coordinates
  have hcoord : ∀ {v : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} (k : Fin 2),
      HasDerivAt v (deriv v s) s → HasDerivAt (fun s => v s k) ((deriv v s) k) s :=
    fun k h => (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt _ h
  have hdx : ∀ s ∈ J, (deriv w₁ s) 0 = (deriv w₀ s) 0 := by
    intro s hs
    have hev : (fun s => w₁ s 0) =ᶠ[𝓝 s] fun s => w₀ s 0 := by
      filter_upwards [hJ.mem_nhds hs] with u hu
      exact hx u hu
    exact (hcoord 0 (hd₁ s hs)).unique ((hcoord 0 (hd₀ s hs)).congr_of_eventuallyEq hev)
  have hw0 : ∀ s ∈ J, w s 0 = w₀ s 0 := by
    intro s hs
    simp only [hw, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx s hs]
    ring
  have hw1 : ∀ s, w s 1 = (1 - t) * w₀ s 1 + t * w₁ s 1 := by
    intro s
    simp only [hw, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hdw0 : ∀ s ∈ J, (deriv w s) 0 = (deriv w₀ s) 0 := by
    intro s hs
    rw [hd s hs]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdx s hs]
    ring
  have hdw1 : ∀ s ∈ J, (deriv w s) 1 = (1 - t) * (deriv w₀ s) 1 + t * (deriv w₁ s) 1 := by
    intro s hs
    rw [hd s hs]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  -- the first coordinate is strictly monotone on each side of the tip
  have hcont : ContinuousOn (fun s => w₀ s 0) J := fun s hs =>
    (hcoord 0 (hd₀ s hs)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (fun s => w₀ s 0) (J ∩ Iic τ) := by
    refine strictAntiOn_of_deriv_neg (hc.convex.inter (convex_Iic τ))
      (hcont.mono inter_subset_left) fun s hs => ?_
    rw [interior_inter, interior_Iic] at hs
    have hsJ : s ∈ J := interior_subset hs.1
    rw [(hcoord 0 (hd₀ s hsJ)).deriv]
    exact hneg s hsJ hs.2
  have hmono : StrictMonoOn (fun s => w₀ s 0) (J ∩ Ici τ) := by
    refine strictMonoOn_of_deriv_pos (hc.convex.inter (convex_Ici τ))
      (hcont.mono inter_subset_left) fun s hs => ?_
    rw [interior_inter, interior_Ici] at hs
    have hsJ : s ∈ J := interior_subset hs.1
    rw [(hcoord 0 (hd₀ s hsJ)).deriv]
    exact hpos s hsJ hs.2
  have hsides : ∀ s ∈ J, ∀ s' ∈ J, s < s' → w₀ s 0 = w₀ s' 0 → s < τ ∧ τ < s' := by
    intro s hs s' hs' hss' h
    constructor
    · by_contra hcon
      have h1 := hmono ⟨hs, not_lt.1 hcon⟩ ⟨hs', (not_lt.1 hcon).trans hss'.le⟩ hss'
      exact absurd h h1.ne
    · by_contra hcon
      have h1 := hanti ⟨hs, hss'.le.trans (not_lt.1 hcon)⟩ ⟨hs', not_lt.1 hcon⟩ hss'
      exact absurd h h1.ne'
  -- two parameters with the same point are a common double point
  have hdouble : ∀ s ∈ J, ∀ s' ∈ J, s < s' → w s = w s' → w₀ s = w₀ s' := by
    intro s hs s' hs' hss' h
    have hx0 : w₀ s 0 = w₀ s' 0 := by rw [← hw0 s hs, ← hw0 s' hs', h]
    have h1 : (1 - t) * (w₀ s' 1 - w₀ s 1) + t * (w₁ s' 1 - w₁ s 1) = 0 := by
      have h2 : w s 1 = w s' 1 := by rw [h]
      rw [hw1, hw1] at h2
      linarith
    have hsg := hsign s hs s' hs' hss' hx0
    have h3 : w₀ s' 1 - w₀ s 1 = 0 := by
      by_contra hne
      apply segment_ne_zero_of_mul_pos _ ht h1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [sign_neg hlt] at hsg
        exact mul_pos_of_neg_of_neg hlt (sign_eq_neg_one_iff.1 hsg.symm)
      · rw [sign_pos hgt] at hsg
        exact mul_pos hgt (sign_eq_one_iff.1 hsg.symm)
    ext k
    fin_cases k
    · exact hx0
    · simpa using (sub_eq_zero.1 h3).symm
  refine ⟨fun s hs h => ?_, fun s hs s' hs' hss' h => ?_,
    fun s hs s' hs' s'' hs'' hss' hs's'' h h' => ?_⟩
  · rcases lt_trichotomy s τ with hlt | rfl | hgt
    · have h1 := hneg s hs hlt
      rw [← hdw0 s hs, h] at h1
      simp at h1
    · have h1 := segment_ne_zero_of_mul_pos (htip hs) ht
      rw [← hdw1 s hs, h] at h1
      simp at h1
    · have h1 := hpos s hs hgt
      rw [← hdw0 s hs, h] at h1
      simp at h1
  · have h0 := hdouble s hs s' hs' hss' h
    have h1 := segment_ne_zero_of_mul_pos (hdet s hs s' hs' hss' h0) ht
    have h2 : planeDet (deriv w s) (deriv w s') =
        (1 - t) * planeDet (deriv w₀ s) (deriv w₀ s') +
          t * planeDet (deriv w₁ s) (deriv w₁ s') := by
      simp only [planeDet]
      rw [hdw0 s hs, hdw0 s' hs', hdw1 s hs, hdw1 s' hs', hdx s hs, hdx s' hs']
      ring
    rw [h2]
    exact h1
  · have h1 := hsides s hs s' hs' hss' (by rw [← hw0 s hs, ← hw0 s' hs', h])
    have h2 := hsides s' hs' s'' hs'' hs's'' (by rw [← hw0 s' hs', ← hw0 s'' hs'', h'])
    exact lt_asymm h1.2 h2.1

/-- **Segments of fingers, in coordinates.**  Let `X`, `Y₀`, `Y₁` be real functions,
differentiable on an open interval `J`, with `X` strictly decreasing before the parameter `τ`
and strictly increasing after it, so that the curves `(X, Y₀)` and `(X, Y₁)` are fingers with
their tips at `τ`.  Let the tips be run through in the same direction; let the differences of
`Y₀` and of `Y₁` at two parameters with the same value of `X` have the same sign; and let the
determinants of the velocities of the two curves at the double points of the first have the same
sign.  Then every curve of the segment between the two curves is regular on `J`. -/
theorem isRegularArc_segment_of_finger_coord {X Y₀ Y₁ : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hc : OrdConnected J) {τ : ℝ} (hX : DifferentiableOn ℝ X J) (hY₀ : DifferentiableOn ℝ Y₀ J)
    (hY₁ : DifferentiableOn ℝ Y₁ J) (hneg : ∀ s ∈ J, s < τ → deriv X s < 0)
    (hpos : ∀ s ∈ J, τ < s → 0 < deriv X s) (htip : τ ∈ J → 0 < deriv Y₀ τ * deriv Y₁ τ)
    (hsign : ∀ s ∈ J, ∀ s' ∈ J, s < s' → X s = X s' →
      SignType.sign (Y₀ s' - Y₀ s) = SignType.sign (Y₁ s' - Y₁ s))
    (hdet : ∀ s ∈ J, ∀ s' ∈ J, s < s' → X s = X s' → Y₀ s = Y₀ s' →
      0 < (deriv X s * deriv Y₀ s' - deriv Y₀ s * deriv X s') *
        (deriv X s * deriv Y₁ s' - deriv Y₁ s * deriv X s'))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsRegularArc (fun s => (1 - t) • (!₂[X s, Y₀ s] : EuclideanSpace ℝ (Fin 2)) +
      t • (!₂[X s, Y₁ s] : EuclideanSpace ℝ (Fin 2))) J := by
  have hvec : ∀ {Y : ℝ → ℝ}, DifferentiableOn ℝ Y J → ∀ s ∈ J,
      HasDerivAt (fun s => (!₂[X s, Y s] : EuclideanSpace ℝ (Fin 2)))
        !₂[deriv X s, deriv Y s] s := by
    intro Y hY s hs
    have hXs := ((hX s hs).differentiableAt (hJ.mem_nhds hs)).hasDerivAt
    have hYs := ((hY s hs).differentiableAt (hJ.mem_nhds hs)).hasDerivAt
    have h : HasDerivAt (fun s => ![X s, Y s]) ![deriv X s, deriv Y s] s := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hXs
      · simpa using hYs
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      s h
  have hdv : ∀ {Y : ℝ → ℝ}, DifferentiableOn ℝ Y J → ∀ s ∈ J,
      deriv (fun s => (!₂[X s, Y s] : EuclideanSpace ℝ (Fin 2))) s =
        !₂[deriv X s, deriv Y s] := fun hY s hs => (hvec hY s hs).deriv
  refine isRegularArc_segment_of_finger hJ hc (τ := τ)
    (fun s hs => (hvec hY₀ s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hvec hY₁ s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => by simp) (fun s hs hsτ => ?_) (fun s hs hsτ => ?_) (fun hτ => ?_)
    (fun s hs s' hs' hss' h => ?_) (fun s hs s' hs' hss' h => ?_) ht
  · rw [hdv hY₀ s hs]
    simpa using hneg s hs hsτ
  · rw [hdv hY₀ s hs]
    simpa using hpos s hs hsτ
  · rw [hdv hY₀ τ hτ, hdv hY₁ τ hτ]
    simpa using htip hτ
  · simpa using hsign s hs s' hs' hss' (by simpa using h)
  · rw [hdv hY₀ s hs, hdv hY₀ s' hs', hdv hY₁ s hs, hdv hY₁ s' hs']
    have h0 : X s = X s' := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 : Y₀ s = Y₀ s' := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simpa [planeDet] using hdet s hs s' hs' hss' h0 h1

end Diagram
