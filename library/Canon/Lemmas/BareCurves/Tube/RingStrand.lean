/-
A ring around the last strand of a closed braid is a new strand.
-/
import Canon.Lemmas.BareCurves.Tube.RingTube
import Canon.Lemmas.BareCurves.Tube.ShrinkingStrand
import Canon.Lemmas.Homfly.Satellite.InnerTubes
import Canon.Lemmas.Homfly.Satellite.UprightCompanion

/-!
# A ring around a strand

A ring in the tube around the last strand of a closed braid is isotopic to a new strand that turns
once around this one.

## Main definitions

* `BareCurves.ringIndex`, `BareCurves.ringParts`: the tubes of the squeezed annulus and of the ring.
* `BareCurves.ringSlots`: the slots of the components with the new strand.

## Main results

* `BareCurves.exists_ring_strand`: the isotopy.
-/

noncomputable section

namespace BareCurves

open Homfly hiding thickening
open AnnulusLoop Braid Function Homfly.Annulus Manifold Set SkeinCount
open Braid.ClosedBraid Braid.MeridianStrand
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ}

/-- The maps onto the squeezed tube and onto the tube of the ring. -/
def ringParts (c₀ : Fin m) (l : ℝ) (T : R3 → R3) : Fin (m + 1) → R3 → R3 :=
  Fin.lastCases T (update (fun _ => id) c₀ (squeeze l))

/-- The tubes in which these parts lie. -/
def ringIndex (c₀ : Fin m) : Fin (m + 1) → Fin m :=
  Fin.lastCases c₀ id

/-- The slots of the old components and of the ring. -/
def ringSlots (f : Fin m → Fin (n + 1)) : Fin (m + 1) → Fin (n + 1 + 1) :=
  Fin.lastCases (Fin.last (n + 1)) fun c => (f c).castSucc

/-- The parts are embeddings of the thickened annulus in itself. -/
theorem isEmbeddingFamily_ringParts {c₀ : Fin m} {l R a b : ℝ} (hl : 0 < l) {hR : 0 < R}
    {ha : 0 < a} {T : R3 → R3} (hT : IsTubularFamily (ringLink hR ha b) fun _ => T)
    (hT' : MapsTo T (Homfly.thickening region) (ringRoom l)) (j : Fin (m + 1)) :
    IsEmbeddingFamily (fun _ => region) region fun _ : Fin 1 => ringParts c₀ l T j := by
  induction j using Fin.lastCases with
  | last =>
    simp only [ringParts, Fin.lastCases_last]
    exact ⟨hT.1.contDiffOn, hT.1.preservesAt, hT.1.eq_imp, fun _ p hp => (hT' hp).1⟩
  | cast c =>
    simp only [ringParts, Fin.lastCases_castSucc]
    by_cases h : c = c₀
    · subst h
      rw [update_self]
      exact isEmbeddingFamily_squeeze hl
    · rw [update_of_ne h]
      exact ⟨isEmbeddingFamily_id_univ.contDiffOn, isEmbeddingFamily_id_univ.preservesAt,
        isEmbeddingFamily_id_univ.eq_imp, fun _ _ hp => hp⟩

/-- **A ring around the last strand** of a closed braid is a new strand that turns once around this
one. -/
theorem exists_ring_strand {u : List (Fin (n + 1 - 1) × Bool)}
    (hlast : strandPerm u (Fin.last n) = Fin.last n) {f : Fin m → Fin (n + 1)}
    {L₀ : Knot.Link 𝓘(ℝ, R3) R3 m} (h₀ : IsClosedBraidFrom u f L₀) {c₀ : Fin m}
    (hc₀ : f c₀ = Fin.last n) :
    ∃ (K : Knot.FramedLink R3 m) (E : Fin m → R3 → R3), IsTubularFamily K E ∧
      K.IsotopicB (upright L₀ (IsClosedBraid.isBraided ⟨f, h₀⟩)) ∧
      ∀ {l R a b : ℝ} (_ : 0 < l) (hR : 0 < R) (ha : 0 < a) {T : R3 → R3}
        (_ : IsTubularFamily (ringLink hR ha b) fun _ => T)
        (_ : MapsTo T (Homfly.thickening region) (ringRoom l)),
        ∃ K' : Knot.FramedLink R3 (m + 1),
          IsTubularFamily K' (fun j => E (ringIndex c₀ j) ∘ ringParts c₀ l T j) ∧
          ∀ {L₁ : Knot.Link 𝓘(ℝ, R3) R3 (m + 1)}
            (h₁ : IsClosedBraidFrom (twisted u (Fin.last n) true) (ringSlots f) L₁),
            K'.IsotopicB (upright L₁ (IsClosedBraid.isBraided ⟨_, h₁⟩)) := by
  have hdip := confHomotopic_dip u true
  set r : Fin (n + 1) → ℝ → ℝ := fun a => radius u a.castSucc
  set z : Fin (n + 1) → ℝ → ℝ := fun a => height u true a.castSucc
  have hc : IsConfLoop (strandPerm u) r z := hdip.isConfLoop_right
  obtain ⟨ε₁, hε₁, hemb⟩ := exists_isEmbeddingFamily_cableTube (F := univ)
    (fun _ _ _ => by simp) hc h₀.1
  obtain ⟨ε, hε, hε6, hεε₁⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 6 ∧ ε ≤ ε₁ :=
    ⟨min (1 / 6) ε₁, lt_min (by norm_num) hε₁, min_le_left _ _, min_le_right _ _⟩
  have hE := hemb ε hε hεε₁
  set N : Fin m → ℕ := fun c => minimalPeriod (strandPerm u) (f c)
  set E : Fin m → R3 → R3 := fun c => cableTube (N c) (squashPos r z (f c)) ε
  let Ls := strandLink (strandPerm u) (squashPos r z) f h₀.1 (contDiff_squashPos hc)
    (squashPos_add_two_pi hc) (squashPos_injective hc) (squashPos_pos hc)
  have hbs : IsBraided Ls := isBraided_of_strands _ (squashPos r z)
    (contDiff_squashPos hc) (squashPos_pos hc) f Ls fun _ _ => rfl
  refine ⟨upright Ls hbs, E, isTubularFamily_cableTube hc (fun _ _ => rfl) (fun _ _ => rfl) hε hE,
    upright_isotopic_of_confHomotopic (hdip.trans (confHomotopic_squash hc)).symm f h₀.1 Ls L₀ hbs
      _ (fun _ _ => rfl) h₀.2, ?_⟩
  intro l R a b hl hR ha T hT hT'
  have hG := isEmbeddingFamily_ringParts (c₀ := c₀) hl hT hT'
  have hd : ∀ j j', ringIndex c₀ j = ringIndex c₀ j' → j ≠ j' →
      ∀ p ∈ Homfly.thickening region, ∀ q ∈ Homfly.thickening region,
        ringParts c₀ l T j p ≠ ringParts c₀ l T j' q := by
    intro j j' hjj hne p hp q hq
    induction j using Fin.lastCases with
    | last =>
      induction j' using Fin.lastCases with
      | last => exact absurd rfl hne
      | cast c =>
        simp only [ringIndex, Fin.lastCases_last, Fin.lastCases_castSucc, id] at hjj
        subst hjj
        simp only [ringParts, Fin.lastCases_last, Fin.lastCases_castSucc, update_self]
        exact fun e => squeeze_notMem_ringRoom hq (e ▸ hT' hp)
    | cast c =>
      induction j' using Fin.lastCases with
      | last =>
        simp only [ringIndex, Fin.lastCases_last, Fin.lastCases_castSucc, id] at hjj
        subst hjj
        simp only [ringParts, Fin.lastCases_last, Fin.lastCases_castSucc, update_self]
        exact fun e => squeeze_notMem_ringRoom hp (e ▸ hT' hq)
      | cast c' =>
        simp only [ringIndex, Fin.lastCases_castSucc, id] at hjj
        exact absurd (congrArg Fin.castSucc hjj) hne
  have hEG := hE.comp_inner hG hd
  obtain ⟨K', hK', hK'f⟩ := exists_framedLink_of_isEmbeddingFamily hEG
  refine ⟨K', hK', fun {L₁} h₁ => ?_⟩
  -- the closed braid with the new strand, in the squashed deformed position
  set σ := strandPerm (twisted u (Fin.last n) true) with hσ
  have hσu : σ = strandPerm (u.map liftLetter) := by
    rw [hσ, twisted, strandPerm_append, strandPerm_twist, one_mul]
  have hH := confHomotopic_radius_height u (Fin.last n) true (by simp)
  have hc₂ := hH.isConfLoop_right
  let L₂ := strandLink σ (squashPos (radius u) (height u true)) (ringSlots f) h₁.1
    (contDiff_squashPos hc₂) (squashPos_add_two_pi hc₂) (squashPos_injective hc₂)
    (squashPos_pos hc₂)
  have hb₂ : IsBraided L₂ := isBraided_of_strands _ (squashPos (radius u) (height u true))
    (contDiff_squashPos hc₂) (squashPos_pos hc₂) (ringSlots f) L₂ fun _ _ => rfl
  refine Knot.FramedLink.IsotopicB.trans ?_ (upright_isotopic_of_confHomotopic
    (hH.trans (confHomotopic_squash hc₂)).symm (ringSlots f) h₁.1 L₂ L₁ hb₂ _
    (fun _ _ => rfl) h₁.2)
  -- the components
  have hold : ∀ (c : Fin m) t, K'.toFun c.castSucc t = L₂.toFun c.castSucc t ∧
      ∃ e : ℝ, 0 < e ∧ K'.framing c.castSucc t = e • vertical := by
    intro c t
    have hN : minimalPeriod σ (ringSlots f c.castSucc) = N c := by
      rw [ringSlots, Fin.lastCases_castSucc, hσu, minimalPeriod_map_liftLetter_castSucc]
    have h1 : E c (cyl (3 / 2, 0) t) = L₂.toFun c.castSucc t := by
      have h2 := cableTube_cyl (ε := ε) (squashPos_add_period hc (f c))
        (show (0 : ℝ) < 3 / 2 by norm_num) 0 t
      refine h2.trans ?_
      show _ = cyl (squashPos (radius u) (height u true) (ringSlots f c.castSucc)
        (minimalPeriod σ (ringSlots f c.castSucc) * t))
          (minimalPeriod σ (ringSlots f c.castSucc) * t)
      rw [hN, ringSlots, Fin.lastCases_castSucc]
      simp [r, z, N, squashPos]
    have h3 : fderiv ℝ (E c) (cyl (3 / 2, 0) t) vertical = ε • vertical := by
      have h2 := fderiv_cableTube_vertical (ε := ε) (contDiff_squashPos hc (f c))
        (squashPos_add_period hc (f c)) (show (0 : ℝ) < 3 / 2 by norm_num) 0 t
      simpa using h2
    have h4 := (hK'.2 c.castSucc t).1
    have h5 := hK'f c.castSucc t
    simp only [ringIndex, ringParts, Fin.lastCases_castSucc, id] at h4 h5
    by_cases hcc : c = c₀
    · subst hcc
      rw [update_self] at h4 h5
      refine ⟨h4.symm.trans ((congrArg (E c) (squeeze_core l t)).trans h1), l * ε,
        mul_pos hl hε, ?_⟩
      have h6 := (isEmbeddingFamily_squeeze hl).differentiableAt 0 (mem_thickening_core t)
      have h7 := hE.differentiableAt c (mem_thickening_core t)
      rw [h5, fderiv_comp _ (by rwa [squeeze_core]) h6, ContinuousLinearMap.comp_apply,
        fderiv_squeeze_core hl, squeeze_core, map_smul, h3, smul_smul]
    · rw [update_of_ne hcc] at h4 h5
      exact ⟨h4.symm.trans h1, ε, hε, h5.trans h3⟩
  have hring : ∀ t, K'.toFun (Fin.last m) t =
      Knot.oval (shrinkX R ε 1) (shrinkZ R ε 1) ((1 - 1) * (7 / 4)) t ∧
      ∃ A B b' : ℝ, 0 < A ∧ K'.framing (Fin.last m) t =
        !₂[0, A, B] + b' • deriv (K'.toFun (Fin.last m)) t := by
    have hN : N c₀ = 1 := by
      simp only [N, hc₀]
      exact minimalPeriod_eq_one_iff_isFixedPt.2 hlast
    set P := squashPos r z (Fin.last n) with hP
    have hE₀ : E c₀ = cableTube 1 P ε := by simp only [E, hN, hc₀, P]
    have hPs : ContDiff ℝ ∞ P := contDiff_squashPos hc _
    have hPp : ∀ φ, P (φ + (1 : ℕ) * (2 * Real.pi)) = P φ := fun φ => by
      have := squashPos_add_period hc (f c₀) φ
      rwa [show minimalPeriod (strandPerm u) (f c₀) = 1 from hN, hc₀] at this
    have hP0 : P 0 = (5 / 3, 0) := by
      obtain ⟨h1, h2⟩ := dip_zero u true hlast
      simp only [P, squashPos, r, z, h1, h2, squash]
      norm_num
    have hP' : deriv P 0 = 0 := by
      obtain ⟨h1, h2⟩ := deriv_dip u true hlast
      have d1 : HasDerivAt (r (Fin.last n)) 0 0 :=
        ((hc.contDiff_r _).differentiable (by simp) 0).hasDerivAt.congr_deriv h1
      have d2 : HasDerivAt (z (Fin.last n)) 0 0 :=
        ((hc.contDiff_z _).differentiable (by simp) 0).hasDerivAt.congr_deriv h2
      have d3 : HasDerivAt (fun θ => squash (r (Fin.last n) θ)) 0 0 :=
        ((d1.fun_div (d1.const_add 1) (by linarith [hc.pos (Fin.last n) 0])).const_add
          1).congr_deriv (by simp)
      exact (d3.prodMk d2).deriv
    have hpt : ∀ t, (ringLink hR ha b).toFun 0 t =
        cyl ((3 + unitSlope (R * Real.cos t)) / 2, -(R * Real.sin t)) 0 := fun t => by
      rw [ringLink_toFun]
      ext i
      fin_cases i <;> simp [Knot.oval, cyl]
    have hρ : ∀ t, 1 < (3 + unitSlope (R * Real.cos t)) / 2 := fun t => by
      have := (squeezeDist_mem (R * Real.cos t) 2).1
      rwa [squeezeDist, show R * Real.cos t * (2 * 2 - 3) = R * Real.cos t by ring] at this
    have hfun : ∀ t, K'.toFun (Fin.last m) t = E c₀ ((ringLink hR ha b).toFun 0 t) := fun t => by
      have h4 := (hK'.2 (Fin.last m) t).1
      simp only [ringIndex, ringParts, Fin.lastCases_last] at h4
      exact h4.symm.trans (congrArg (E c₀) (hT.2 0 t).1)
    refine fun t => ⟨?_, ?_⟩
    · rw [hfun, hE₀, hpt, cableTube_cyl hPp (zero_lt_one.trans (hρ t))]
      ext i
      fin_cases i <;> simp [cyl, Knot.oval, shrinkX, shrinkZ, hP0, Real.arctan_neg]
      ring
    · obtain ⟨h1, e, b', he, h2⟩ := hT.2 0 t
      beta_reduce at h1 h2
      obtain ⟨A, B, hA, h3⟩ : ∃ A B : ℝ, 0 < A ∧
          fderiv ℝ (E c₀) ((ringLink hR ha b).toFun 0 t) !₂[0, a, b] = !₂[0, A, B] := by
        refine ⟨_, _, ?_, by
          rw [hE₀, hpt]; exact fderiv_cableTube_ring hPs hPp hP' (zero_lt_one.trans (hρ t)) _ a b⟩
        have := hρ t
        rw [hP0]
        exact mul_pos (div_pos ha (by linarith)) (by nlinarith)
      have hm : (ringLink hR ha b).toFun 0 t ∈ Homfly.thickening region :=
        h1 ▸ (hT' (mem_thickening_core t)).1
      have h5 := hK'f (Fin.last m) t
      simp only [ringIndex, ringParts, Fin.lastCases_last] at h5
      have h6 : deriv (K'.toFun (Fin.last m)) t =
          fderiv ℝ (E c₀) ((ringLink hR ha b).toFun 0 t)
            (deriv ((ringLink hR ha b).toFun 0) t) := by
        rw [show K'.toFun (Fin.last m) = fun t => E c₀ ((ringLink hR ha b).toFun 0 t) from
          funext hfun]
        exact hE.deriv_comp c₀ (((contMDiff_iff_contDiff.1
          ((ringLink hR ha b).contMDiff' 0)).differentiable (by simp)) t) hm
      rw [h5, fderiv_comp _ (by rw [h1]; exact hE.differentiableAt c₀ hm)
        (hT.1.differentiableAt 0 (mem_thickening_core t)), ContinuousLinearMap.comp_apply, h1, h2,
        map_add, map_smul, map_smul, ringLink_framing, h3, h6]
      refine ⟨e * A, e * B, b', mul_pos he hA, congrArg (· + _) ?_⟩
      ext i
      fin_cases i <;> simp
  have hnew : ∀ t, L₂.toFun (Fin.last m) t =
      Knot.oval (shrinkX R ε 0) (shrinkZ R ε 0) ((1 - 0) * (7 / 4)) t := by
    intro t
    have hN : minimalPeriod σ (Fin.last (n + 1)) = 1 :=
      minimalPeriod_eq_one_iff_isFixedPt.2 (strandPerm_twisted_last u _ _)
    show cyl (squashPos (radius u) (height u true) (ringSlots f (Fin.last m))
      (minimalPeriod σ (ringSlots f (Fin.last m)) * t))
        (minimalPeriod σ (ringSlots f (Fin.last m)) * t) = _
    rw [ringSlots, Fin.lastCases_last, hN]
    ext i
    fin_cases i <;>
      simp [cyl, Knot.oval, shrinkX, shrinkZ, squashPos, radius, radiusAt, height, heightAt, squash,
        sign] <;> norm_num
  -- the field along the ring is turned first
  let V : Fin (m + 1) → ℝ → R3 :=
    Fin.lastCases (fun _ => !₂[0, 1, 0]) fun _ _ => EuclideanSpace.single 2 1
  have hd₁ : ∀ t, deriv (K'.toFun (Fin.last m)) t = deriv (Knot.oval (shrinkX R ε 1)
      (shrinkZ R ε 1) ((1 - 1) * (7 / 4))) t := fun t => by
    rw [show K'.toFun (Fin.last m) = _ from funext fun t => (hring t).1]
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hnt₁ : ∀ {A B : ℝ} (t c : ℝ), 0 < A →
      (!₂[0, A, B] : R3) ≠ c • deriv (K'.toFun (Fin.last m)) t := fun t c hA => by
    rw [hd₁]
    refine Knot.ne_smul_deriv_oval (deriv_shrinkX_pos hR hε m1) (deriv_shrinkZ_pos hR hε m1) ?_ c
    rw [sub_self, zero_mul, mul_zero, add_zero]
    exact mul_pos hA (deriv_shrinkZ_pos hR hε m1 _)
  have hnt₂ : ∀ (c : Fin m) t (e : ℝ),
      EuclideanSpace.single 2 (1 : ℝ) ≠ e • deriv (K'.toFun c.castSucc) t := fun c t e => by
    rw [show K'.toFun c.castSucc = L₂.toFun c.castSucc from funext fun t => (hold c t).1]
    exact hb₂.not_tangent c.castSucc t e
  let K'' : Knot.FramedLink R3 (m + 1) := Knot.FramedLink.withFraming K'.toLink V
    (fun j => by
      induction j using Fin.lastCases <;> simp only [V, Fin.lastCases_last, Fin.lastCases_castSucc]
      exacts [contDiff_const, contDiff_const])
    (fun j t => by
      induction j using Fin.lastCases <;> simp only [V, Fin.lastCases_last, Fin.lastCases_castSucc])
    (fun j t c => by
      induction j using Fin.lastCases <;> simp only [V, Fin.lastCases_last, Fin.lastCases_castSucc]
      exacts [hnt₁ t c one_pos, hnt₂ _ t c])
  have hsv : (vertical : R3) = EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp [vertical]
  have hK₁ : K'.IsotopicB K'' := by
    refine Knot.FramedLink.isotopic_of_framing_segment K' K'' (fun _ _ => rfl)
      fun s hs j t c e => ?_
    change (1 - s) • K'.framing j t + s • V j t = _ at e
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨A, B, b', hA, hf⟩ := (hring t).2
      simp only [V, Fin.lastCases_last, hf] at e
      refine hnt₁ (A := (1 - s) * A + s) (B := (1 - s) * B) t (c - (1 - s) * b') ?_ ?_
      · rcases hs.2.lt_or_eq with h | h
        · have := mul_pos (sub_pos.2 h) hA
          linarith [hs.1]
        · rw [h]; norm_num
      · rw [sub_smul, ← e]
        ext i
        fin_cases i <;> simp <;> ring
    | cast a =>
      obtain ⟨ε', hε', hf⟩ := (hold a t).2
      simp only [V, Fin.lastCases_castSucc, hf, hsv, smul_smul, ← add_smul] at e
      have hpos : 0 < (1 - s) * ε' + s := by
        rcases hs.2.lt_or_eq with h | h
        · have := mul_pos (sub_pos.2 h) hε'
          linarith [hs.1]
        · rw [h]; norm_num
      refine hnt₂ a t (((1 - s) * ε' + s)⁻¹ * c) ?_
      rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  refine hK₁.trans (Knot.FramedLink.IsotopicB.symm ?_)
  refine Knot.FramedLink.isotopic_of_family (upright L₂ hb₂) K''
    (fun s => Fin.lastCases (Knot.oval (shrinkX R ε s) (shrinkZ R ε s) ((1 - s) * (7 / 4)))
      fun c => L₂.toFun c.castSucc)
    (fun s => Fin.lastCases (fun _ => !₂[0, s, 1 - s]) fun _ _ => EuclideanSpace.single 2 1)
    (fun j => ?_) (fun j => ?_) (fun s hs j => ?_) (fun s hs j t => ?_) (fun s hs i j t t' e => ?_)
    (fun s hs j => ?_) (fun s hs j t c => ?_) (fun j t => ?_) (fun j t => ?_) (fun j t => ?_)
    fun j t => ?_
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
      have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.1 := contDiff_const.sub contDiff_fst
      refine (contDiff_piLp 2).2 fun i => ?_
      fin_cases i
      exacts [(h1.mul (contDiff_const.mul hc)).add (contDiff_fst.mul (contDiff_const.add
          (contDiff_const.mul (contDiff_unitSlope.comp (contDiff_const.mul hc))))),
        (h1.mul contDiff_const).mul hs, ((h1.mul hs).add (contDiff_fst.mul (contDiff_const.mul
          (Real.contDiff_arctan.comp (contDiff_const.mul hs))))).neg]
    | cast a =>
      simp only [Fin.lastCases_castSucc]
      exact (L₂.contDiff a.castSucc).comp contDiff_snd
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      refine (contDiff_piLp 2).2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    | cast a =>
      simp only [Fin.lastCases_castSucc]
      exact contDiff_const
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact Knot.periodic_oval _ _ _
    | cast a =>
      simp only [Fin.lastCases_castSucc]
      exact L₂.periodic a.castSucc
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact Knot.deriv_oval_ne_zero (deriv_shrinkX_pos hR hε hs) (deriv_shrinkZ_pos hR hε hs) t
    | cast a =>
      simp only [Fin.lastCases_castSucc]
      exact L₂.deriv_ne_zero a.castSucc t
  · have hne : ∀ (a : Fin m) t t', Knot.oval (shrinkX R ε s) (shrinkZ R ε s) ((1 - s) * (7 / 4)) t ≠
        L₂.toFun a.castSucc t' := fun a t t' => by
      have h := oval_ne_strand hR hε hs hε6 u hlast (f a)
        (minimalPeriod σ (ringSlots f a.castSucc) * t') t
      rwa [show (f a).castSucc = ringSlots f a.castSucc by simp [ringSlots]] at h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last] at e
        exact ⟨rfl, Knot.oval_eq_imp (deriv_shrinkX_pos hR hε hs) (deriv_shrinkZ_pos hR hε hs) e⟩
      | cast a =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at e
        exact absurd e (hne a t t')
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at e
        exact absurd e.symm (hne a t' t)
      | cast a' =>
        simp only [Fin.lastCases_castSucc] at e
        exact L₂.injective e
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact fun _ => rfl
    | cast a =>
      simp only [Fin.lastCases_castSucc]
      exact fun _ => rfl
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      refine Knot.ne_smul_deriv_oval (deriv_shrinkX_pos hR hε hs) (deriv_shrinkZ_pos hR hε hs) ?_ c
      have h1 := deriv_shrinkZ_pos hR hε hs (Real.sin t)
      rcases hs.2.lt_or_eq with h | rfl
      · have h2 := mul_nonneg hs.1 h1.le
        have h3 := mul_pos (sub_pos.2 h) (sub_pos.2 h)
        linarith
      · simpa using h1
    | cast a =>
      simp only [Fin.lastCases_castSucc]
      exact hb₂.not_tangent a.castSucc t c
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact (hnew t).symm
    | cast a =>
      simp only [Fin.lastCases_castSucc]
      rfl
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      show _ = EuclideanSpace.single 2 1
      ext i
      fin_cases i <;> simp
    | cast a =>
      simp only [Fin.lastCases_castSucc]
      rfl
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      exact (hring t).1.symm
    | cast a =>
      simp only [Fin.lastCases_castSucc]
      exact (hold a t).1.symm
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      show _ = V (Fin.last m) t
      simp only [V, Fin.lastCases_last, sub_self]
    | cast a =>
      simp only [Fin.lastCases_castSucc]
      show _ = V a.castSucc t
      simp only [V, Fin.lastCases_castSucc]

end BareCurves
