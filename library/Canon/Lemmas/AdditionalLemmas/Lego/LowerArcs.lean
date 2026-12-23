/-
Words in half twists which keep the arcs below the holes are trivial.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.LoopAction
import Canon.Lemmas.AdditionalLemmas.Lego.LowerHalf
import Canon.Lemmas.AdditionalLemmas.Lego.WordIsotopy

/-!
# Arcs below the holes

In the model disc with holes take arcs below the real axis from the lowest point of the outer circle
to the lowest points of the holes.  A word in the half twists of neighbouring holes and the twists
of the holes which carries them to such arcs, up to homotopy, is trivial in the framed braid group.

## Main results

* `AdditionalLemmas.Lego.framedBraid_eq_one_of_keepsLower`
-/

open Metric Set BordismPresentation.GenusZero Surface Braid Braid.Straighten MulOpposite
open scoped ComplexConjugate

noncomputable section

namespace AdditionalLemmas.Lego

variable {k : ℕ} {g : ℂ ≃ₜ ℂ} {V : ∀ a b : ℂ, Path a b → (FreeGroup (Fin k))ᵐᵒᵖ}

/-- The homeomorphism `g` carries paths below the real axis from the lowest point of the outer circle
to those of the holes to such paths, up to homotopy in the disc with holes. -/
def KeepsLower (k : ℕ) (g : ℂ ≃ₜ ℂ) : Prop :=
  ∀ j : Fin k, ∃ (p : C(unitInterval, ℂ)) (a b : modelDisc k) (q r : Path a b),
    p 0 = -nodeRadius k * Complex.I ∧ p 1 = holeCentre k j - 1 / 2 * Complex.I ∧
      (∀ t, p t ∈ lowerHalf k) ∧ (∀ t, (q t : ℂ) = g (p t)) ∧ (∀ t, (r t : ℂ).im ≤ 0) ∧
      q.Homotopic r

/-- The homotopy as a function. -/
theorem KeepsLower.exists_homotopy (h : KeepsLower k g) (j : Fin k) :
    ∃ (p : C(unitInterval, ℂ)) (F : C(unitInterval × unitInterval, ℂ)),
      p 0 = -nodeRadius k * Complex.I ∧ p 1 = holeCentre k j - 1 / 2 * Complex.I ∧
        (∀ t, p t ∈ lowerHalf k) ∧ (∀ x, F x ∈ modelDisc k) ∧ (∀ t, F (0, t) = g (p t)) ∧
        (∀ t, F (t, 0) = g (p 0)) ∧ (∀ t, F (t, 1) = g (p 1)) ∧ ∀ t, (F (1, t)).im ≤ 0 := by
  obtain ⟨p, a, b, q, r, h0, h1, hp, hq, hr, ⟨H⟩⟩ := h j
  refine ⟨p, ⟨fun x => H x, by fun_prop⟩, h0, h1, hp, fun x => (H x).2, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_⟩
  · exact (congrArg _ (H.apply_zero t)).trans (hq t)
  · exact (congrArg _ ((H.source t).trans q.source.symm)).trans (hq 0)
  · exact (congrArg _ ((H.target t).trans q.target.symm)).trans (hq 1)
  · exact (congrArg (fun z : modelDisc k => (z : ℂ).im) (H.apply_one t)).trans_le (hr t)

/-- Constant paths have trivial value. -/
theorem IsLoopValue.refl (hV : IsLoopValue V) {a : ℂ} (ha : a ∈ holedHalfPlane k) :
    V _ _ (Path.refl a) = 1 := by
  have h := hV.trans (Path.refl a) (Path.refl a) (fun _ => ha) fun _ => ha
  rwa [Path.refl_trans_refl, left_eq_mul] at h

/-- The value of a path run backwards. -/
theorem IsLoopValue.symm (hV : IsLoopValue V) {a b : ℂ} (p : Path a b)
    (hp : ∀ t, p t ∈ holedHalfPlane k) : V _ _ p.symm = (V _ _ p)⁻¹ := by
  let H := Path.Homotopy.reflTransSymm p
  have h := hV.homotopy (Path.refl a) (p.trans p.symm) H.toContinuousMap (fun x => hp _)
    H.apply_zero H.apply_one H.source H.target
  rw [hV.refl (p.source ▸ hp 0), hV.trans p p.symm hp fun t => hp _] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

theorem nodeRadius_le_self (k : ℕ) : nodeRadius k ≤ k :=
  sub_le_self _ (by positivity)

/-- The model disc lies in the half plane without the centres. -/
theorem modelDisc_subset_holedHalfPlane : modelDisc k ⊆ holedHalfPlane k := by
  refine fun z hz => ⟨?_, fun i hi e => ?_⟩
  · have h1 : ‖z‖ ≤ nodeRadius k := mem_closedBall_zero_iff.1 hz.1
    linarith [Complex.re_le_norm z, nodeRadius_le_self k]
  · refine hz.2 (mem_biUnion (mem_holeCentres.2 ⟨i, hi, rfl⟩) ?_)
    rw [← e]
    exact mem_ball_self (by norm_num)

/-- The first point of loops is joined to the lowest point of the outer circle outside the disc. -/
theorem exists_outerPath (hk : 2 ≤ k) :
    ∃ p : Path (outerBase k) (-nodeRadius k * Complex.I), ∀ t, nodeRadius k ≤ ‖p t‖ ∧
      p t ∈ holedHalfPlane k ∧ (p t).im ≤ 0 := by
  have hR : 0 < nodeRadius k := nodeRadius_pos (by omega)
  have hRk := nodeRadius_le_self k
  let D : Set ℂ := {z | nodeRadius k ≤ ‖z‖ ∧ z ∈ holedHalfPlane k ∧ z.im ≤ 0}
  have hD {z : ℂ} (h : nodeRadius k ≤ ‖z‖) (h1 : z.re < k + 1) (h2 : z.im ≤ 0) : z ∈ D := by
    refine ⟨h, ⟨h1, fun i hi e => ?_⟩, h2⟩
    have := norm_holeCentre_le hi
    rw [e] at this
    linarith [sub_le_nodeRadius hk]
  let m : ℂ := ⟨k + 1 / 2, -nodeRadius k⟩
  have hb : (outerBase k).re = k + 1 / 2 := by
    have h := congrArg Complex.re ((pageScale k).apply_symm_apply (base k))
    rw [pageScale_apply] at h
    have : (base k).re = k - 1 / 4 := rfl
    simp [this] at h
    rw [outerBase]
    linarith
  have hm : m.re = k + 1 / 2 ∧ m.im = -nodeRadius k := ⟨rfl, rfl⟩
  have h1 : JoinedIn D (outerBase k) m := by
    have hc : Convex ℝ {z : ℂ | (nodeRadius k ≤ z.re ∧ z.re < k + 1) ∧ z.im ≤ 0} :=
      ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_lt _)).inter
        (convex_halfSpace_im_le _)
    have hm' : (nodeRadius k ≤ m.re ∧ m.re < k + 1) ∧ m.im ≤ 0 := by
      rw [hm.1, hm.2]
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    have hb' : (nodeRadius k ≤ (outerBase k).re ∧ (outerBase k).re < k + 1) ∧
        (outerBase k).im ≤ 0 := by
      rw [hb, outerBase_im]
      exact ⟨⟨by linarith, by linarith⟩, by norm_num⟩
    exact ((hc.isPathConnected ⟨m, hm'⟩).joinedIn _ hb' _ hm').mono fun z hz =>
      hD (hz.1.1.trans (Complex.re_le_norm z)) hz.1.2 hz.2
  have h2 : JoinedIn D m (-nodeRadius k * Complex.I) := by
    have hc : Convex ℝ {z : ℂ | z.im ≤ -nodeRadius k ∧ z.re < k + 1} :=
      (convex_halfSpace_im_le _).inter (convex_halfSpace_re_lt _)
    have hm' : m.im ≤ -nodeRadius k ∧ m.re < k + 1 := by
      rw [hm.1, hm.2]
      exact ⟨le_rfl, by linarith⟩
    have hO : (-nodeRadius k * Complex.I).im ≤ -nodeRadius k ∧
        (-nodeRadius k * Complex.I).re < k + 1 := by
      simp
      positivity
    refine ((hc.isPathConnected ⟨m, hm'⟩).joinedIn _ hm' _ hO).mono fun z hz =>
      hD ?_ hz.2 (hz.1.trans (by linarith))
    have := (abs_le.1 (Complex.abs_im_le_norm z)).1
    have h3 : z.im ≤ -nodeRadius k := hz.1
    linarith
  obtain ⟨p, hp⟩ := h1.trans h2
  exact ⟨p, hp⟩

/-- A word which keeps the arcs below the holes permutes the generators of the free group. -/
theorem artinRepresentation_of_keepsLower (hk : 2 ≤ k) {w : FreeGroup (Fin (k - 1) ⊕ Fin k)}
    (h : KeepsLower k (wordHomeo k w)) (j : Fin k) :
    artinRepresentation k (BraidGroup.mirror k (framedBraid k w).right) (FreeGroup.of j) =
      FreeGroup.of (BraidGroup.toPerm k (framedBraid k w).right j) := by
  obtain ⟨V, hV⟩ := exists_loopValue k
  obtain ⟨φ, -, hφ⟩ := exists_braidGroup_hom_bijective k
  have hW := isFramedBraidOf_wordHomeo hk hφ w
  set g := wordHomeo k w
  set π := BraidGroup.toPerm k (framedBraid k w).right
  have hg : g ∈ loopGroup k := wordHomeo_mem_loopGroup w
  have hout : ∀ z, nodeRadius k ≤ ‖z‖ → g z = z := (wordHomeo_mem hk w).1
  obtain ⟨p, F, hp0, hp1, hp, hF, hF0, hFa, hFb, hF1⟩ := h.exists_homotopy j
  have hc (i : Fin k) (z : ℂ) (hz : ‖z - holeCentre k i‖ ≤ 1 / 2) (h0 : z ≠ holeCentre k i) :
      z ∈ holedHalfPlane k := by
    refine ⟨?_, fun l hl e => ?_⟩
    · have h1 := norm_holeCentre_le i.2
      have h2 := norm_sub_norm_le z (holeCentre k i)
      linarith [Complex.re_le_norm z]
    · have h1 : l ≠ i := fun e' => h0 (by rw [← e, e'])
      have h2 := two_le_norm_holeCentre_sub (k := k) h1
      rw [e] at h2
      linarith
  -- paths with trivial value, before and after
  let Good {a b : ℂ} (q : Path a b) : Prop := (∀ t, q t ∈ holedHalfPlane k) ∧ V _ _ q = 1 ∧
    V _ _ (q.map g.continuous) = 1
  have hmap {a b : ℂ} {q : Path a b} (hq : ∀ t, q t ∈ holedHalfPlane k) (t) :
      q.map g.continuous t ∈ holedHalfPlane k := (mem_holedHalfPlane_iff hg.1).2 (hq t)
  have htrans {a b c : ℂ} {q : Path a b} {r : Path b c} (hq : Good q) (hr : Good r) :
      Good (q.trans r) := by
    have hmem : ∀ t, q.trans r t ∈ holedHalfPlane k := fun t => by
      rw [Path.trans_apply]
      split_ifs
      exacts [hq.1 _, hr.1 _]
    refine ⟨hmem, by rw [hV.trans _ _ hq.1 hr.1, hq.2.1, hr.2.1, mul_one], ?_⟩
    rw [Path.map_trans, hV.trans _ _ (hmap hq.1) (hmap hr.1), hq.2.2, hr.2.2, mul_one]
  obtain ⟨q, hq⟩ := exists_outerPath hk
  have hq' : Good q := by
    refine ⟨fun t => (hq t).2.1, hV.lower _ (fun t => (hq t).2.1) fun t => (hq t).2.2,
      hV.lower _ (hmap fun t => (hq t).2.1) fun t => ?_⟩
    show (g (q t)).im ≤ 0
    rw [hout _ (hq t).1]
    exact (hq t).2.2
  have hp' : Good (⟨p, hp0, hp1⟩ : Path _ _) := by
    have hmem (t) : p t ∈ holedHalfPlane k := modelDisc_subset_holedHalfPlane (hp t).1
    let Q : Path (g (-nodeRadius k * Complex.I)) (g (holeCentre k j - 1 / 2 * Complex.I)) :=
      ⟨⟨fun t => F (1, t), by fun_prop⟩, (hFa 1).trans (congrArg g hp0),
        (hFb 1).trans (congrArg g hp1)⟩
    refine ⟨hmem, hV.lower _ hmem fun t => (hp t).2, ?_⟩
    refine (hV.homotopy _ Q F (fun x => modelDisc_subset_holedHalfPlane (hF x)) hF0 (fun t => rfl)
      (fun t => (hFa t).trans (congrArg g hp0)) fun t => (hFb t).trans (congrArg g hp1)).trans
      (hV.lower _ (fun t => modelDisc_subset_holedHalfPlane (hF _)) hF1)
  have hs (i : Fin k) (u : ℂ) : (pageScale k).symm (i + u) = holeCentre k i + 2 * u := by
    rw [Homeomorph.symm_apply_eq, pageScale_apply, holeCentre]
    push_cast
    ring
  -- the way from the circle of the hole to a smaller circle
  let a : ℂ := (pageScale k).symm (j - (1 / 8 : ℝ) * Complex.I)
  have ha : a = holeCentre k j - 1 / 4 * Complex.I := by
    rw [show a = (pageScale k).symm (j + -((1 / 8 : ℝ) * Complex.I)) by rw [← sub_eq_add_neg], hs]
    push_cast
    ring
  let S : Path (holeCentre k j - 1 / 2 * Complex.I) a :=
    ⟨⟨fun t => holeCentre k j - ((1 / 2 - t / 4 : ℝ) : ℂ) * Complex.I, by fun_prop⟩, by simp, by
      rw [ha]
      push_cast
      norm_num⟩
  have hS' (i : Fin k) (t : unitInterval) :
      holeCentre k i - ((1 / 2 - t / 4 : ℝ) : ℂ) * Complex.I ∈ holedHalfPlane k ∧
        (holeCentre k i - ((1 / 2 - t / 4 : ℝ) : ℂ) * Complex.I).im ≤ 0 ∧
          ‖holeCentre k i - ((1 / 2 - t / 4 : ℝ) : ℂ) * Complex.I - holeCentre k i‖ ≤ 1 / 2 := by
    have h0 : (0 : ℝ) < 1 / 2 - t / 4 := by linarith [t.2.2]
    have h1 : ((1 / 2 - t / 4 : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 h0.ne') Complex.I_ne_zero
    have h2 : ‖holeCentre k i - ((1 / 2 - t / 4 : ℝ) : ℂ) * Complex.I - holeCentre k i‖ ≤
        1 / 2 := by
      rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos h0]
      linarith [t.2.1]
    refine ⟨hc i _ h2 (by simpa using h1), ?_, h2⟩
    · rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im,
        show (holeCentre k i).im = 0 from Complex.ofReal_im _]
      linarith
  have htr {z : ℂ} (hz : ‖z - holeCentre k j‖ ≤ 1 / 2) :
      g z = z + (holeCentre k (π j) - holeCentre k j) := hW.translate j z hz
  have hS : Good S := by
    refine ⟨fun t => (hS' j t).1, hV.lower _ (fun t => (hS' j t).1) fun t => (hS' j t).2.1, ?_⟩
    have e (t) : S.map g.continuous t =
        holeCentre k (π j) - ((1 / 2 - t / 4 : ℝ) : ℂ) * Complex.I :=
      (htr (hS' j t).2.2).trans (by ring)
    exact hV.lower _ (fun t => e t ▸ (hS' (π j) t).1) fun t => e t ▸ (hS' (π j) t).2.1
  let C : Path a a := (slotCircle j (1 / 8)).map (pageScale k).symm.continuous
  have hC := hV.circle j C fun t => rfl
  have hu (t : unitInterval) : ∃ u : ℂ, ‖u‖ = 1 / 8 ∧
      ∀ i : Fin k, (pageScale k).symm (slotCircle i (1 / 8) t) = holeCentre k i + 2 * u := by
    refine ⟨-((1 / 8 : ℝ) * Complex.I * Complex.exp (2 * Real.pi * t * Complex.I)), ?_, fun i => ?_⟩
    · rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        show (2 : ℂ) * Real.pi * t = ((2 * Real.pi * t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      norm_num
    · rw [slotCircle_apply, sub_eq_add_neg, hs]
  have hu' {u : ℂ} (h : ‖u‖ = 1 / 8) : ‖holeCentre k j + 2 * u - holeCentre k j‖ ≤ 1 / 2 := by
    rw [add_sub_cancel_left, norm_mul, h]
    norm_num
  have hC' : V _ _ (C.map g.continuous) = op (FreeGroup.of (π j)) := by
    refine hV.circle (π j) _ fun t => ?_
    obtain ⟨u, h1, h2⟩ := hu t
    rw [h2, show C.map g.continuous t = g (holeCentre k j + 2 * u) from congrArg g (h2 j),
      htr (hu' h1)]
    ring
  have hCm (t) : C t ∈ holedHalfPlane k := by
    obtain ⟨u, h1, h2⟩ := hu t
    have h0 : u ≠ 0 := fun h => by simp [h] at h1
    exact (show C t = _ from h2 j) ▸ hc j _ (hu' h1) (by simpa using h0)
  obtain ⟨A, hA⟩ : ∃ A : Path (outerBase k) a, Good A := ⟨_, htrans hq' (htrans hp' hS)⟩
  have hAs (t) : A.symm t ∈ holedHalfPlane k := hA.1 _
  have hl (t) : C.trans A.symm t ∈ holedHalfPlane k := by
    rw [Path.trans_apply]
    split_ifs
    exacts [hCm _, hAs _]
  have hb : g (outerBase k) = outerBase k := hg.2 _ rfl
  have h1 := hV.word w (A.trans (C.trans A.symm))
    (((A.trans (C.trans A.symm)).map g.continuous).cast hb.symm hb.symm) (fun t => by
      rw [Path.trans_apply]
      split_ifs
      exacts [hA.1 _, hl _]) fun t => rfl
  have hl' (t) : (C.map g.continuous).trans (A.map g.continuous).symm t ∈ holedHalfPlane k := by
    rw [Path.trans_apply]
    split_ifs
    exacts [hmap hCm _, hmap hA.1 _]
  rw [value_cast V, Path.map_trans, Path.map_trans, ← Path.map_symm, hV.trans _ _ hA.1 hl,
    hV.trans _ _ hCm hAs, hV.symm _ hA.1, hA.2.1, hC, hV.trans _ _ (hmap hA.1) hl',
    hV.trans _ _ (hmap hCm) fun t => hmap hA.1 _, hV.symm _ (hmap hA.1), hA.2.2, hC', inv_one,
    one_mul, one_mul, mul_one, mul_one, MulOpposite.unop_op] at h1
  exact (op_injective h1).symm

/-- A braid which permutes the generators of the free group is trivial. -/
theorem eq_one_of_artinRepresentation {b : BraidGroup k} {π : Equiv.Perm (Fin k)}
    (h : ∀ j, artinRepresentation k b (FreeGroup.of j) = FreeGroup.of (π j)) : b = 1 := by
  by_contra hb
  refine BraidGroup.pow_ne_one hb (orderOf_pos π).ne' (artinRepresentation_injective
    (ρ := artinRepresentation k) (fun i x => ?_) ?_)
  · rw [artinRepresentation, BraidGroup.lift_σ]
    rfl
  · have key (n : ℕ) (j : Fin k) :
        artinRepresentation k (b ^ n) (FreeGroup.of j) = FreeGroup.of ((π ^ n) j) := by
      induction n generalizing j with
      | zero => simp
      | succ n ih => rw [pow_succ, map_mul, MulAut.mul_apply, h, ih, pow_succ, Equiv.Perm.mul_apply]
    rw [map_one]
    refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun j => ?_)
    exact (key _ j).trans (by rw [pow_orderOf_eq_one]; rfl)

/-- A word which keeps the arcs below the holes is trivial as a braid. -/
theorem right_eq_one_of_keepsLower (hk : 2 ≤ k) {w : FreeGroup (Fin (k - 1) ⊕ Fin k)}
    (h : KeepsLower k (wordHomeo k w)) : (framedBraid k w).right = 1 := by
  have h1 := congrArg (BraidGroup.mirror k)
    (eq_one_of_artinRepresentation (artinRepresentation_of_keepsLower hk h))
  rwa [BraidGroup.mirror_mirror, map_one] at h1

/-- The turning along a path. -/
theorem turning_path {f : ℂ → ℂ} {C : ℝ} (hf : Continuous f) (hinj : Function.Injective f)
    (hC : ∀ z, ‖f z - z‖ ≤ C) {x : ℂ} {y : unitInterval → ℂ} (hy : Continuous y)
    (hxy : ∀ s, x ≠ y s) :
    turning f x (y 0) + Complex.logChange (fun s => f x - f (y s)) =
      Complex.logChange (fun s => x - y s) + turning f x (y 1) := by
  have cf : Continuous fun q : ℝ × ℂ => scaled f q.1 q.2 :=
    (continuous_scaled (A := Unit) (K := fun _ => f) (by fun_prop) fun _ => hC).comp
      ((continuous_const (y := ())).prodMk continuous_id)
  have h1 := Complex.logChange_boundary (G := fun p => scaled f p.1 x - scaled f p.1 (y p.2))
    ((cf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)).sub
      (cf.comp ((continuous_subtype_val.comp continuous_fst).prodMk (hy.comp continuous_snd))))
    fun p => sub_ne_zero.2 fun e => hxy _ (scaled_injective hinj _ e)
  simp only [Icc.coe_zero, Icc.coe_one, scaled_zero, scaled_one] at h1
  exact h1

/-- Along a curve in a closed half plane without the origin, the change of the logarithm depends on
the ends only. -/
theorem logChange_eq_of_halfPlane {γ δ : unitInterval → ℂ} (hγ : Continuous γ) (hδ : Continuous δ)
    {c : ℂ} (hγ0 : ∀ s, γ s ≠ 0) (hδ0 : ∀ s, δ s ≠ 0) (hc : c ≠ 0) (hγc : ∀ s, 0 ≤ (c * γ s).re)
    (hδc : ∀ s, 0 ≤ (c * δ s).re) (h0 : γ 0 = δ 0) (h1 : γ 1 = δ 1) :
    Complex.logChange γ = Complex.logChange δ := by
  have key {z : ℂ} (hz : z ≠ 0) (h : 0 ≤ (c * z).re) : c * z ∈ Complex.slitPlane := by
    rcases h.lt_or_eq with h | h
    · exact .inl h
    · exact .inr fun h' => mul_ne_zero hc hz (Complex.ext h.symm h')
  rw [← Complex.logChange_const_mul hc hγ hγ0, ← Complex.logChange_const_mul hc hδ hδ0,
    Complex.logChange_of_mem_slitPlane (by fun_prop) fun s => key (hγ0 s) (hγc s),
    Complex.logChange_of_mem_slitPlane (by fun_prop) fun s => key (hδ0 s) (hδc s), h0, h1]

/-- Seen from outside, a fixed point is not turned. -/
theorem turning_eq_zero {R : ℝ} (hg : ∀ z, R ≤ ‖z‖ → g z = z) {x y : ℂ} (hx : ‖x‖ < R) (hy : R ≤ ‖y‖)
    (hgx : g x = x) : turning g x y = 0 := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx.le
  have hC := norm_sub_le_of_fixed hR hg
  have hxy : x ≠ y := fun h => (h ▸ hx).not_ge hy
  have hgn (z : ℂ) (hz : ‖z‖ ≤ R) : ‖g z‖ ≤ R := by
    by_contra h
    have h' := g.injective (hg _ (not_le.1 h).le)
    rw [h'] at h
    exact h hz
  have hs (s : unitInterval) : scaled g s y = y ∧ ‖scaled g s x‖ ≤ ‖y‖ := by
    rcases eq_or_ne (s : ℝ) 0 with h | h
    · rw [h, scaled_zero, scaled_zero]
      exact ⟨rfl, hx.le.trans hy⟩
    · have h0 : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 h.symm
      have h0' : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
      have hn (z : ℂ) : ‖((s : ℝ) : ℂ)⁻¹ * z‖ = (s : ℝ)⁻¹ * ‖z‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
      have h1 : 1 ≤ (s : ℝ)⁻¹ := (one_le_inv₀ h0).2 s.2.2
      rw [scaled_of_ne g h, scaled_of_ne g h, hg (((s : ℝ) : ℂ)⁻¹ * y) (by
        rw [hn]
        nlinarith [norm_nonneg y]), mul_inv_cancel_left₀ h0']
      refine ⟨rfl, ?_⟩
      rcases le_or_gt R ‖((s : ℝ) : ℂ)⁻¹ * x‖ with h2 | h2
      · rw [hg _ h2, mul_inv_cancel_left₀ h0']
        exact hx.le.trans hy
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
        nlinarith [hgn _ h2.le, s.2.2, norm_nonneg (g (((s : ℝ) : ℂ)⁻¹ * x))]
  have hhalf {z : ℂ} (hz : ‖z‖ ≤ ‖y‖) : 0 ≤ (-conj y * (z - y)).re := by
    have h1 : (conj y * z).re ≤ ‖y‖ * ‖z‖ := by
      simpa using Complex.re_le_norm (conj y * z)
    have h2 : (conj y * y).re = ‖y‖ ^ 2 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [neg_mul, mul_sub, Complex.neg_re, Complex.sub_re, h2]
    nlinarith [norm_nonneg y]
  have cs : Continuous fun s : unitInterval => scaled g s x :=
    (continuous_scaled (A := Unit) (K := fun _ => g) (by fun_prop) fun _ => hC).comp
      ((continuous_const (y := ())).prodMk (continuous_subtype_val.prodMk continuous_const))
  have hy0 : y ≠ 0 := fun h => by
    rw [h, norm_zero] at hy
    linarith [norm_nonneg x]
  have h1 := logChange_eq_of_halfPlane (γ := fun s => scaled g s x - scaled g s y)
    (δ := fun _ => x - y) (c := -conj y)
    (by
      simp only [(hs _).1]
      exact cs.sub continuous_const) continuous_const
    (fun s => sub_ne_zero.2 fun e => hxy (scaled_injective g.injective _ e))
    (fun _ => sub_ne_zero.2 hxy) (by simpa using hy0)
    (fun s => by rw [(hs s).1]; exact hhalf (hs s).2) (fun s => hhalf (hx.le.trans hy))
    (by simp [scaled_zero]) (by
      show scaled g (1 : ℝ) x - scaled g (1 : ℝ) y = _
      rw [scaled_one, scaled_one, hgx, hg y hy])
  exact h1.trans (Complex.logChange_const (sub_ne_zero.2 hxy))

/-- **Words which keep the arcs below the holes are trivial** in the framed braid group. -/
theorem framedBraid_eq_one_of_keepsLower (hk : 2 ≤ k) {w : FreeGroup (Fin (k - 1) ⊕ Fin k)}
    (h : KeepsLower k (wordHomeo k w)) : framedBraid k w = 1 := by
  obtain ⟨φ, -, hφ⟩ := exists_braidGroup_hom_bijective k
  have hW := isFramedBraidOf_wordHomeo hk hφ w
  have hr := right_eq_one_of_keepsLower hk h
  have hfix : ∀ z, nodeRadius k ≤ ‖z‖ → wordHomeo k w z = z := (wordHomeo_mem hk w).1
  have hR : 0 < nodeRadius k := nodeRadius_pos (by omega)
  refine SemidirectProduct.ext (funext fun j => ?_) hr
  have hπ (j) : BraidGroup.toPerm k (framedBraid k w).right j = j := by rw [hr, map_one]; rfl
  have ht := hW.turning_eq j
  have htr := hW.translate j
  rw [hπ] at ht htr
  simp only [sub_self, add_zero] at htr
  set g := wordHomeo k w
  set c := holeCentre k j
  have hC := norm_sub_le_of_fixed hR.le hfix
  have hgc : g c = c := htr c (by simp)
  obtain ⟨p, F, hp0, hp1, hp, hF, hF0, hFa, hFb, hF1⟩ := h.exists_homotopy j
  have hne {z : ℂ} (hz : z ∈ modelDisc k) : c ≠ z := fun e =>
    (modelDisc_subset_holedHalfPlane hz).2 j j.2 e
  -- along the arc nothing turns
  have h1 := turning_path g.continuous g.injective hC (x := c) p.continuous fun s => hne (hp s).1
  have hn0 : nodeRadius k ≤ ‖p 0‖ := by
    rw [hp0, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real]
    exact le_abs_self _
  have h2 : turning g c (p 0) = 0 := turning_eq_zero hfix ((norm_holeCentre_le j.2).trans_lt
    (by linarith [sub_le_nodeRadius hk])) hn0 hgc
  have h3 : Complex.logChange (fun s => g c - g (p s)) = Complex.logChange fun s => c - p s := by
    have hb := Complex.logChange_boundary (G := fun x => c - F x) (by fun_prop)
      fun x => sub_ne_zero.2 (hne (hF x))
    simp only [hFa, hFb, hF0, Complex.logChange_const (sub_ne_zero.2 (hF0 _ ▸ hne (hF _))),
      zero_add, add_zero] at hb
    rw [hgc, ← hb]
    have him {z : ℂ} (hz : z.im ≤ 0) : 0 ≤ (-Complex.I * (c - z)).re := by
      have : c.im = 0 := Complex.ofReal_im _
      simp [this]
      exact hz
    refine logChange_eq_of_halfPlane (c := -Complex.I) (by fun_prop) (by fun_prop)
      (fun s => sub_ne_zero.2 (hne (hF _))) (fun s => sub_ne_zero.2 (hne (hp s).1)) (by simp)
      (fun s => him (hF1 s)) (fun s => him (hp s).2) ?_ ?_
    · exact congrArg (c - ·) ((hFa 1).trans (hfix _ hn0))
    · refine congrArg (c - ·) ((hFb 1).trans (htr _ ?_))
      rw [hp1, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I]
      norm_num
  -- and along the circle neither
  have h4 : turning g c (c - 1 / 2 * Complex.I) = turning g c (c + 1 / 2) := by
    let y (s : unitInterval) : ℂ :=
      c + 1 / 2 * Complex.exp ((-(Real.pi / 2) * (1 - s) : ℝ) * Complex.I)
    have hy (s) : ‖y s - c‖ = 1 / 2 := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I]
      norm_num
    have h := turning_path g.continuous g.injective hC (x := c) (y := y) (by fun_prop) fun s e => by
      have := hy s
      rw [← e, sub_self, norm_zero] at this
      norm_num at this
    rw [hgc, funext fun s => congrArg (c - ·) (htr (y s) (hy s).le), add_comm, add_right_inj] at h
    convert h using 2
    · simp [y, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, sub_eq_add_neg]
    · simp [y]
  rw [h2, zero_add, h3, left_eq_add, hp1, h4, ht] at h1
  have h5 : (((framedBraid k w).left j).toAdd : ℂ) = 0 :=
    (mul_eq_zero.1 h1).resolve_right Complex.two_pi_I_ne_zero
  exact Multiplicative.toAdd.injective (by exact_mod_cast h5)

end AdditionalLemmas.Lego
