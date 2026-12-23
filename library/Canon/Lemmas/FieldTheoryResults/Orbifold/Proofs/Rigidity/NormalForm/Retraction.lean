/-
The legs of a piece drawn back to short legs.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.PieceFacts

/-!
# Legs drawn back

A spread square with piece legs is moved to the same square with short legs.  First the framing
is turned to the one that leaves the front for the face, then the place of a leg is drawn back
along itself while its depth is kept, then the depth is turned to that of the short leg.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.isMovedTo_simpleFraming`.
-/

open Set Filter Function Metric RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- Framings with one horizontal part combine by their shares of the front. -/
theorem frameVector_combo_share (j : Fin 4) (G : ℝ × ℝ) (s a b : ℝ) :
    (1 - s) • frameVector j G a + s • frameVector j G b =
      frameVector j G ((1 - s) * a + s * b) := by
  rw [frameVector, frameVector, frameVector, ← map_smul, ← map_smul, ← map_add]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The sides of the middle sheet of the fixed horizontal directions. -/
theorem frontSide_pos (j : Fin 4) :
    0 < frontSide j ((1 : ℝ), (0 : ℝ)) ∧ 0 < frontSide j (faceDir j) := by
  fin_cases j <;> norm_num [frontSide, faceDir, side]

/-- A direction on the front side moved along the sheet turns away from the direction. -/
theorem turnFrom_add_sheetDir (j : Fin 4) (d : ℝ × ℝ) :
    turnFrom d (d + sheetDir j) = -frontSide j d ∧
      frontSide j (d + sheetDir j) = frontSide j d := by
  unfold turnFrom sheetDir frontSide
  split_ifs <;> simp <;> constructor <;> ring

variable {β : ℝ × ℝ → ℝ × ℝ × ℝ} {γ f : Fin 4 → ℝ → ℝ × ℝ × ℝ}

/-- A motion of the legs of a fixed square, given in coordinates along them, that always
descend. -/
theorem isMovedTo_of_descending (hβ : IsSpread β)
    {w φ : Fin 4 → ℝ × ℝ → ℝ × ℝ × ℝ} (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) {e : ℝ} (he : 0 < e)
    (hwhere : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      0 < (w j (s, u)).1 ∧ 0 < (w j (s, u)).2.1 ∧ (u < 1 → 0 < (w j (s, u)).2.2 ∧
        (w j (s, u)).1 < 1 - 2 * (w j (s, u)).2.2 ∧ (w j (s, u)).2.1 < 1 - 2 * (w j (s, u)).2.2))
    (hdescend : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      deriv (fun v => (w j (s, v)).2.2) u < 0)
    (hind : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![legVector j (deriv (fun v => w j (s, v)) u), φ j (s, u)])
    (hmeet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      frontView (legPoint j (w j (s, u))) = frontView (β q) →
        (u = 0 ∧ q = portPoint j) ∨ (w j (s, u)).2.2 < (legCoord j (β q)).2.2)
    (hgerm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc 0 e,
      w j (s, u) = portPath j β u ∧ φ j (s, u) = front 0)
    (hrest : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (1 - e) 1,
      w j (s, u) = w j (0, u) ∧ φ j (s, u) = φ j (0, u)) :
    IsMovedTo β (fun j u => legPoint j (w j (0, u))) (fun j u => φ j (0, u))
      β (fun j u => legPoint j (w j (1, u))) fun j u => φ j (1, u) := by
  have hγ : ∀ j, ContDiff ℝ ∞ fun z => legPoint j (w j z) := fun j =>
    (contDiff_legPoint j).comp (hw j)
  have hwd : ∀ j s, Differentiable ℝ fun v => w j (s, v) := fun j s =>
    ((hw j).comp (contDiff_prodMk_right s)).differentiable (by simp)
  refine isMovedTo_of_motion (B := fun z : ℝ × (ℝ × ℝ) => β z.2) (hβ.contDiff.comp contDiff_snd)
    (fun _ _ => hβ.mem) (fun _ _ q hq q' hq' h => hβ.injOn hq hq' (congrArg frontView h))
    (fun _ _ q hq => hβ.bijective_prism hq) hγ hφ (fun s hs j u hu => ?_)
    (fun s hs j u hu => ?_) (fun s hs j => ?_) (fun s hs j u hu => ?_)
    (fun s hs j u hu q hq h => ?_) he (fun s hs j u hu => ?_) (fun s hs j u hu => ?_)
  · simp only [legCoord_legPoint]
    exact ⟨(hwhere s hs j u hu).1, (hwhere s hs j u hu).2.1⟩
  · obtain ⟨a, b, h⟩ := hwhere s hs j u ⟨hu.1, hu.2.le⟩
    exact (legPoint_mem_openTetrahedron_iff j a b).2 (h hu.2)
  · intro u hu v hv h
    have hanti : StrictAntiOn (fun v => (w j (s, v)).2.2) (Icc 0 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (((hw j).comp (contDiff_prodMk_right s)).continuous.snd.snd.continuousOn)
        fun x hx => hdescend s hs j x (interior_subset hx)
    refine hanti.injOn hu hv ?_
    have := congrArg (fun p => (legCoord j p).2.2) h
    simpa [legCoord_legPoint] using this
  · rw [deriv_legPoint_comp j (hwd j s u)]
    exact hind s hs j u hu
  · rcases hmeet s hs j u hu q hq (congrArg frontView h) with h' | h'
    · exact h'
    · rw [← legCoord_legPoint j (w j (s, u))] at h'
      exact absurd h' (by rw [show legPoint j (w j (s, u)) = β q from h]; exact lt_irrefl _)
  · obtain ⟨h1, h2⟩ := hgerm s hs j u hu
    exact ⟨by rw [h1]; exact legPoint_legCoord j _, h2⟩
  · obtain ⟨h1, h2⟩ := hrest s hs j u hu
    refine ⟨congrArg (legPoint j) h1, ?_, h2⟩
    rw [deriv_legPoint_comp j (hwd j s u), deriv_legPoint_comp j (hwd j 0 u)]
    have hud := uniqueDiffOn_Icc (by linarith : 1 - e < 1) u hu
    rw [← (hwd j s u).derivWithin hud, ← (hwd j 0 u).derivWithin hud]
    exact congrArg _ (derivWithin_congr (fun v hv => (hrest s hs j v hv).1) h1)

/-- The framing that leaves the front for the face. -/
def simpleFraming (e : ℝ) (j : Fin 4) (u : ℝ) : ℝ × ℝ × ℝ :=
  frameVector j (faceDir j) (frontShare e u)

/-- The simple framing is smooth. -/
theorem contDiff_simpleFraming (e : ℝ) (j : Fin 4) : ContDiff ℝ ∞ (simpleFraming e j) :=
  (legVector j).contDiff.comp (((((contDiff_const.sub (contDiff_frontShare e)).mul
    contDiff_const)).prodMk (((contDiff_const.sub (contDiff_frontShare e)).mul
      contDiff_const).prodMk ((contDiff_frontShare e).mul contDiff_const))).const_smul
        (faceSide j))

/-- The coordinates of a leg along it stay inside the tetrahedron. -/
theorem IsPieceLeg.coord_mem {j : Fin 4} {γ f : ℝ → ℝ × ℝ × ℝ} (h : IsPieceLeg β j γ f) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    let w := legCoord j (γ u)
    0 < w.1 ∧ 0 < w.2.1 ∧ w.1 < 1 - 2 * w.2.2 ∧ w.2.1 < 1 - 2 * w.2.2 ∧ (u < 1 → 0 < w.2.2) := by
  obtain ⟨a, b⟩ := h.quarter u hu
  rcases lt_or_eq_of_le hu.2 with hu1 | rfl
  · have hm := h.mem u ⟨hu.1, hu1⟩
    rw [← legPoint_legCoord j (γ u), legPoint_mem_openTetrahedron_iff j a b] at hm
    exact ⟨a, b, hm.2.1, hm.2.2, fun _ => hm.1⟩
  · have h1 := (h.finish.self_of_nhdsWithin (mem_Iic.2 le_rfl)).1
    refine ⟨a, b, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩ <;>
      rw [h1, legCoord_leg j (by norm_num)] <;> norm_num

/-- The depth along a leg falls strictly. -/
theorem IsPieceLeg.strictAntiOn_depth {j : Fin 4} {γ f : ℝ → ℝ × ℝ × ℝ}
    (h : IsPieceLeg β j γ f) :
    StrictAntiOn (fun v => (legCoord j (γ v)).2.2) (Icc 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) h.contDiff_coord.continuous.snd.snd.continuousOn
    fun x hx => h.approach x (interior_subset hx)

/-- The derivative of the depth is the depth of the velocity. -/
theorem deriv_snd_snd {w : ℝ → ℝ × ℝ × ℝ} {u : ℝ} (hw : DifferentiableAt ℝ w u) :
    deriv (fun v => (w v).2.2) u = (deriv w u).2.2 :=
  (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u hw.hasDerivAt).deriv

/-- The derivative of the horizontal part is the horizontal part of the velocity. -/
theorem deriv_horizontal {w : ℝ → ℝ × ℝ × ℝ} {u : ℝ} (hw : DifferentiableAt ℝ w u) :
    deriv (fun v => horizontal (w v)) u = horizontal (deriv w u) :=
  (horizontal.hasFDerivAt.comp_hasDerivAt u hw.hasDerivAt).deriv

/-- The framing is turned. -/
theorem isMovedTo_simpleFraming (hβ : IsSpread β) (hγ : ∀ j, IsPieceLeg β j (γ j) (f j))
    {c e : ℝ}
    (hS : ∀ j, IsSmallScale β j (γ j) (f j) e c) :
    IsMovedTo β γ f β γ (simpleFraming e) := by
  obtain ⟨he, he1⟩ := (hS 0).small
  have h := isMovedTo_of_descending hβ (w := fun j z => legCoord j (γ j z.2))
    (φ := fun j z => (1 - z.1) • f j z.2 + z.1 • simpleFraming e j z.2)
    (fun j => (hγ j).contDiff_coord.comp contDiff_snd)
    (fun j => ((contDiff_const.sub contDiff_fst).smul ((hγ j).contDiff_framing.comp
      contDiff_snd)).add (contDiff_fst.smul ((contDiff_simpleFraming e j).comp contDiff_snd)))
    he (fun s _ j u hu => ?_) (fun s _ j u hu => (hγ j).approach u hu) (fun s hs j u hu => ?_)
    (fun s _ j u hu q hq h => ?_) (fun s _ j u hu => ?_) (fun s hs j u hu => ?_)
  · simpa [legPoint_legCoord] using h
  · obtain ⟨a, b, c, d, g⟩ := (hγ j).coord_mem hu
    exact ⟨a, b, fun hu => ⟨g hu, c, d⟩⟩
  · have hd := ((hγ j).contDiff_coord.differentiable (by simp) u)
    rcases le_or_gt u (2 * e) with hu2 | hu2
    · obtain ⟨-, hf, -, hside, -⟩ := (hS j).start u ⟨hu.1, hu2⟩
      obtain ⟨z0, z1⟩ := frontShare_mem e u
      show LinearIndependent ℝ ![legVector j _, (1 - s) • f j u + s • simpleFraming e j u]
      rw [hf, simpleFraming, ← frameVector_one j (faceDir j), frameVector_combo_share]
      refine linearIndependent_of_frontSide j ?_ ⟨?_, ?_⟩ (fun _ => hside) (frontSide_pos j).2
      · rw [← deriv_snd_snd hd]
        exact (hγ j).approach u hu
      · nlinarith [hs.1, hs.2]
      · nlinarith [hs.1, hs.2]
    · show LinearIndependent ℝ ![legVector j _, (1 - s) • f j u + s • simpleFraming e j u]
      rw [simpleFraming, frontShare_of_ge he (by linarith), frameVector_faceDir]
      have hi := LinearIndependent.pair_iff.1 ((hγ j).framed u hu s hs)
      rw [LinearIndependent.pair_iff]
      intro a b hab
      refine hi a b ((legVector j).injective ?_)
      rw [(hasFDerivAt_legCoord j (γ j u)).fderiv, map_zero, ← hab]
      simp
  · rw [legPoint_legCoord] at h
    exact ((hγ j).beside u hu q hq h).imp id fun h => h q hq
  · obtain ⟨h1, h2, -⟩ := (hS j).start u ⟨hu.1, by linarith [hu.2]⟩
    refine ⟨h1, ?_⟩
    simp only [h2, simpleFraming, frontShare_of_le he hu.2, frameVector_one]
    module
  · refine ⟨rfl, ?_⟩
    obtain ⟨-, h2, -⟩ := (hS j).finish u ⟨by linarith [hu.1], hu.2⟩
    simp only [h2, simpleFraming, frontShare_of_ge he (by linarith [hu.1] : 3 * e / 2 ≤ u),
      frameVector_faceDir]
    module

/-- The place is drawn back. -/
theorem isMovedTo_drawnBack (hβ : IsSpread β) (hγ : ∀ j, IsPieceLeg β j (γ j) (f j)) {c : ℝ}
    (hc : ∀ j, ∀ q ∈ unitSquare, c ≤ (legCoord j (β q)).2.2) {e : ℝ}
    (hS : ∀ j, IsSmallScale β j (γ j) (f j) e c) :
    IsMovedTo β γ (simpleFraming e) β
      (fun j u => legPoint j ((shortPlace e j β u).1, (shortPlace e j β u).2,
        (legCoord j (γ j u)).2.2)) (simpleFraming e) := by
  obtain ⟨he, he1⟩ := (hS 0).small
  set W : Fin 4 → ℝ → ℝ × ℝ × ℝ := fun j u => legCoord j (γ j u) with hWdef
  have hW : ∀ j, ContDiff ℝ ∞ (W j) := fun j => (hγ j).contDiff_coord
  set θ : ℝ × ℝ → ℝ := fun z => (1 - z.1) * z.2 + z.1 * advance e z.2 with hθdef
  have hθc : ContDiff ℝ ∞ θ :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul ((contDiff_advance e).comp contDiff_snd))
  set pl : Fin 4 → ℝ × ℝ → ℝ × ℝ := fun j z =>
    (1 - tailShare e z.2) • horizontal (W j (θ z)) + tailShare e z.2 • horizontal (W j z.2)
      with hpl
  have hplc : ∀ j, ContDiff ℝ ∞ (pl j) := fun j =>
    ((contDiff_const.sub ((contDiff_tailShare e).comp contDiff_snd)).smul
      (horizontal.contDiff.comp ((hW j).comp hθc))).add
        (((contDiff_tailShare e).comp contDiff_snd).smul
          (horizontal.contDiff.comp ((hW j).comp contDiff_snd)))
  set w : Fin 4 → ℝ × ℝ → ℝ × ℝ × ℝ := fun j z =>
    ((pl j z).1, (pl j z).2, (W j z.2).2.2) with hw
  have hwc : ∀ j, ContDiff ℝ ∞ (w j) := fun j =>
    (hplc j).fst.prodMk ((hplc j).snd.prodMk ((hW j).comp contDiff_snd).snd.snd)
  have hθm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      θ (s, u) ∈ Icc (0 : ℝ) 1 ∧ (u ≤ 2 * e → θ (s, u) ≤ 2 * e) ∧
      (2 * e ≤ u → θ (s, u) ∈ Icc (2 * e) u) ∧ (u ≤ e → θ (s, u) = u) := by
    intro s hs u hu
    obtain ⟨a0, a1⟩ := advance_mem he hu.1
    simp only [θ]
    refine ⟨⟨add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hu.1) (mul_nonneg hs.1 a0), ?_⟩,
      fun h => ?_, fun h => ?_, fun h => ?_⟩
    · nlinarith [hs.1, hs.2, hu.2, hu.1]
    · nlinarith [hs.1, hs.2]
    · rw [advance_of_ge he h]
      constructor <;> nlinarith [hs.1, hs.2]
    · rw [advance_of_le he h]
      ring
  have hplane : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      0 < (pl j (s, u)).1 ∧ 0 < (pl j (s, u)).2 ∧ (pl j (s, u)).1 < 1 - 2 * (W j u).2.2 ∧
        (pl j (s, u)).2 < 1 - 2 * (W j u).2.2 := by
    intro s hs j u hu
    obtain ⟨t1, t2, t3, t4⟩ := hθm s hs u hu
    obtain ⟨a, b, a', b', -⟩ := (hγ j).coord_mem t1
    obtain ⟨c0, d0, c', d', -⟩ := (hγ j).coord_mem hu
    obtain ⟨r0, r1⟩ := tailShare_mem e u
    have key : (W j (θ (s, u))).1 < 1 - 2 * (W j u).2.2 ∧
        (W j (θ (s, u))).2.1 < 1 - 2 * (W j u).2.2 := by
      rcases le_or_gt u (2 * e) with h | h
      · exact (hS j).slice _ ⟨t1.1, t2 h⟩ u ⟨hu.1, h⟩
      · have : (W j u).2.2 ≤ (W j (θ (s, u))).2.2 :=
          (hγ j).strictAntiOn_depth.antitoneOn t1 hu (t3 h.le).2
        constructor <;> linarith
    simp only [pl, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      horizontal_apply]
    exact ⟨convex_Ioi 0 (mem_Ioi.2 a) (mem_Ioi.2 c0) (sub_nonneg.2 r1) r0 (by ring),
      convex_Ioi 0 (mem_Ioi.2 b) (mem_Ioi.2 d0) (sub_nonneg.2 r1) r0 (by ring),
      convex_Iio _ (mem_Iio.2 key.1) (mem_Iio.2 c') (sub_nonneg.2 r1) r0 (by ring),
      convex_Iio _ (mem_Iio.2 key.2) (mem_Iio.2 d') (sub_nonneg.2 r1) r0 (by ring)⟩
  have h := isMovedTo_of_descending hβ (w := w) (φ := fun j z => simpleFraming e j z.2) hwc
    (fun j => (contDiff_simpleFraming e j).comp contDiff_snd) he (fun s hs j u hu => ?_)
    (fun s _ j u hu => (hγ j).approach u hu) (fun s hs j u hu => ?_)
    (fun s hs j u hu q hq h => ?_) (fun s hs j u hu => ?_) (fun s hs j u hu => ?_)
  · have h' : IsMovedTo β γ (simpleFraming e) β (fun j u => legPoint j (w j (1, u)))
        (simpleFraming e) := by
      have e0 : (fun j u => legPoint j (w j (0, u))) = γ := by
        funext j u
        conv_rhs => rw [← legPoint_legCoord j (γ j u)]
        refine congrArg (legPoint j) (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
          simp [w, pl, θ, W, horizontal_apply] <;> ring
      rwa [e0] at h
    refine h'.congr_right (fun j => ((contDiff_legPoint j).comp ((hwc j).comp
      (contDiff_prodMk_right 1))).differentiable (by simp)) (fun j => ?_) (fun j u hu => ?_)
      fun j u _ => rfl
    · refine ((contDiff_legPoint j).comp ?_).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hp : ContDiff ℝ ∞ (portPath j β) :=
        (contDiff_legCoord j).comp ((contDiff_prism hβ.contDiff).comp
          (by unfold portLine; fun_prop))
      have hsp : ContDiff ℝ ∞ (shortPlace e j β) :=
        ((contDiff_const.sub (contDiff_tailShare e)).smul
          (horizontal.contDiff.comp (hp.comp (contDiff_advance e)))).add
            ((contDiff_tailShare e).smul (horizontal.contDiff.comp
              ((contDiff_legCoord j).comp (contDiff_leg j))))
      exact hsp.fst.prodMk (hsp.snd.prodMk (hW j).snd.snd)
    · refine congrArg (legPoint j) ?_
      simp only [w, pl, θ, sub_self, zero_mul, zero_add, one_mul, shortPlace]
      rw [show W j (advance e u) = portPath j β (advance e u) from
        ((hS j).start _ (advance_mem he hu.1)).1]
      rcases le_or_gt u (1 - 2 * e) with h | h
      · rw [tailShare_of_le he h]
        simp
        rfl
      · rw [show horizontal (W j u) = tailPlace j u by
          rw [tailPlace, ← ((hS j).finish u ⟨h.le, hu.2⟩).1]]
  · obtain ⟨p1, p2, p3, p4⟩ := hplane s hs j u hu
    exact ⟨p1, p2, fun hu1 => ⟨((hγ j).coord_mem hu).2.2.2.2 hu1, p3, p4⟩⟩
  · have hwd : DifferentiableAt ℝ (fun v => w j (s, v)) u :=
      ((hwc j).comp (contDiff_prodMk_right s)).differentiable (by simp) u
    refine linearIndependent_of_frontSide j ?_ (frontShare_mem e u) (fun hζ => ?_)
      (frontSide_pos j).2
    · rw [← deriv_snd_snd hwd]
      exact (hγ j).approach u hu
    · have hu' : u < 3 * e / 2 := by
        by_contra! hge
        rw [frontShare_of_ge he hge] at hζ
        exact lt_irrefl _ hζ
      have ev : (fun v => horizontal (w j (s, v))) =ᶠ[𝓝 u]
          fun v => horizontal (W j (θ (s, v))) := by
        filter_upwards [Iio_mem_nhds (show u < 1 - 2 * e by linarith)] with v hv
        simp [w, pl, tailShare_of_le he (mem_Iio.1 hv).le, horizontal_apply]
      have hθd : HasDerivAt (fun v => θ (s, v)) ((1 - s) * 1 + s * deriv (advance e) u) u :=
        ((hasDerivAt_id u).const_mul (1 - s)).add
          (((contDiff_advance e).differentiable (by simp) u).hasDerivAt.const_mul s)
      have hd := (horizontal.hasFDerivAt.comp_hasDerivAt u
        (((hW j).differentiable (by simp) (θ (s, u))).hasDerivAt.scomp u hθd)).deriv
      rw [map_smul] at hd
      show 0 < frontSide j (horizontal (deriv (fun v => w j (s, v)) u))
      rw [← deriv_horizontal hwd, ev.deriv_eq]
      refine lt_of_lt_of_eq ?_ (congrArg (frontSide j) hd.symm)
      have hpos := ((hS j).start _ ⟨(hθm s hs u hu).1.1,
        (hθm s hs u hu).2.1 (by linarith)⟩).2.2.2.1
      have h' : 0 < (1 - s) * 1 + s * deriv (advance e) u := by
        have := deriv_advance_pos he (show u < 2 * e by linarith)
        rcases eq_or_lt_of_le hs.1 with h | h
        · rw [← h]; norm_num
        · nlinarith [hs.2, mul_pos h this]
      calc (0 : ℝ) < ((1 - s) * 1 + s * deriv (advance e) u) *
            frontSide j (horizontal (deriv (W j) (θ (s, u)))) +
            0 * frontSide j (0 : ℝ × ℝ) := by simpa using mul_pos h' hpos
        _ = _ := by rw [← frontSide_combo, zero_smul, add_zero]
  · obtain ⟨t1, t2, t3, -⟩ := hθm s hs u hu
    rcases le_or_gt u (1 - 2 * e) with hh | hh
    · have hv : frontView (γ j (θ (s, u))) = frontView (β q) := by
        rw [← h]
        refine horizontal_legCoord_inj j ?_
        simp only [legCoord_legPoint, w, pl, tailShare_of_le he hh]
        simp [horizontal_apply]
        exact ⟨rfl, rfl⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · left
        refine ⟨rfl, ?_⟩
        rw [(hθm s hs 0 hu).2.2.2 he.le] at hv
        have h0 : γ j 0 = β (portPoint j) := by
          rw [((hγ j).start.self_of_nhdsWithin (mem_Ici.2 le_rfl)).1]
          simp [prism, portLine, portPoint]
        exact hβ.injOn hq (portPoint_mem j) (hv.symm.trans (congrArg frontView h0))
      · rcases le_or_gt u (2 * e) with h2 | h2
        · refine absurd hv ((hS j).outside _ ⟨?_, t2 h2⟩ q hq)
          simp only [θ]
          rcases eq_or_lt_of_le hs.1 with h | h
          · rw [← h]; simpa using hu0
          · refine add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) hu.1) (mul_pos h ?_)
            rcases eq_or_lt_of_le (advance_mem he hu.1).1 with h0 | h0
            · have : advance e 0 = 0 := advance_of_le he he.le
              exact absurd (advance_injOn he (show (0 : ℝ) ≤ 2 * e by positivity) h2
                (this.trans h0)) hu0.ne
            · exact h0
        · rcases (hγ j).beside _ t1 q hq hv with ⟨h0, -⟩ | hlt
          · linarith [(t3 h2.le).1]
          · refine Or.inr (lt_of_le_of_lt ?_ (hlt q hq))
            exact (hγ j).strictAntiOn_depth.antitoneOn t1 hu (t3 h2.le).2
    · exact Or.inr (((hS j).finish u ⟨hh.le, hu.2⟩).2.2.trans_le (hc j q hq))
  · obtain ⟨h1, -⟩ := (hS j).start u ⟨hu.1, by linarith [hu.2]⟩
    refine ⟨?_, by rw [simpleFraming, frontShare_of_le he hu.2, frameVector_one]⟩
    simp only [w, pl, tailShare_of_le he (by linarith [hu.2] : u ≤ 1 - 2 * e), sub_zero, one_smul,
      zero_smul, add_zero, (hθm s hs u ⟨hu.1, by linarith [hu.2]⟩).2.2.2 hu.2, horizontal_apply]
    exact h1
  · refine ⟨?_, rfl⟩
    simp only [w, pl, tailShare_of_ge he hu.1, sub_self, zero_smul, zero_add, one_smul]

end FieldTheoryResults.Orbifold.Rigidity

end
