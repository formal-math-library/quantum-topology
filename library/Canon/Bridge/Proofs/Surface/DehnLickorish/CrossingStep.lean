/-
A pushed loop gives the loop of a curve crossing it once.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainPushes
import Canon.Bridge.Proofs.Surface.DehnLickorish.TwistAction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.OpenBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FibredBands
import Canon.Other.Proofs.Skein.Torus.Orientation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# One step along a chain

Let a closed path `A` run once through a band along a fibre and be fixed by a twist `T` of the
band elsewhere. If `T` lies in the group and `A`, tied to the base point by a path fixed by `T`,
is a push, then so is the core of the band, tied by that path and the arc of `A` up to it.

## Main results

* `Surface.DehnLickorish.crossing_mem_pushes`: the statement for an abstract band.
* `Surface.DehnLickorish.next_mem_pushes`: the statement for two curves on a surface without a
  point.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)
open FundamentalGroup (fromPath)

noncomputable section

namespace Surface.DehnLickorish

variable {Y : Type*} [TopologicalSpace Y]

/-- A straight segment of the parameters of a map, as a path between named ends. -/
def arc {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousSMul ℝ V] (F : C(V, Y)) (u v : V) {a b : Y} (hu : F u = a) (hv : F v = b) :
    Path a b :=
  ((Path.segment u v).map F.continuous).cast hu.symm hv.symm

/-- Two paths with lifts of the same ends to a simply connected space have one class. -/
theorem mk_eq_of_lift {W : Type*} [TopologicalSpace W] [SimplyConnectedSpace W] (F : C(W, Y))
    {a b : Y} {p q : Path a b} {u v : W} (P Q : Path u v) (hp : ∀ t, p t = F (P t))
    (hq : ∀ t, q t = F (Q t)) : mk p = mk q := by
  refine Quotient.sound ?_
  have h := ((SimplyConnectedSpace.paths_homotopic P Q).map F).pathCast
    (show a = F u by rw [← p.source, hp, P.source]) (show b = F v by rw [← p.target, hp, P.target])
  rwa [show p = (P.map F.continuous).cast _ _ from Path.ext (funext hp),
    show q = (Q.map F.continuous).cast _ _ from Path.ext (funext hq)]

/-- A composite is lifted by the composite of lifts. -/
theorem trans_apply_of_lift {W : Type*} [TopologicalSpace W] (F : C(W, Y)) {a b c : Y}
    {p : Path a b} {q : Path b c} {u v w : W} {P : Path u v} {Q : Path v w}
    (hp : ∀ t, p t = F (P t)) (hq : ∀ t, q t = F (Q t)) (t : I) :
    p.trans q t = F (P.trans Q t) := by
  simp only [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- The segment is the lift of an arc. -/
theorem arc_apply {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousSMul ℝ V] (F : C(V, Y)) {u v : V} {a b : Y} (hu : F u = a) (hv : F v = b) (t : I) :
    arc F u v hu hv t = F (Path.segment u v t) := rfl

/-- Arcs of a line compose. -/
theorem mk_arc_trans (F : C(ℝ, Y)) {u v w : ℝ} {a b c : Y} (hu : F u = a) (hv : F v = b)
    (hw : F w = c) :
    (mk (arc F u v hu hv)).trans (mk (arc F v w hv hw)) = mk (arc F u w hu hw) :=
  (Quotient.mk_trans _ _).symm.trans <| mk_eq_of_lift F _ _
    (trans_apply_of_lift F (arc_apply F hu hv) (arc_apply F hv hw)) (arc_apply F hu hw)

variable {Γ : Subgroup (Y ≃ₜ Y)} {x : Y}

/-- **The step.** `B` is the band, `T` its twist, `A` crosses it along the fibre `B (0, ·)`, in
the parameters `κ s`, and is fixed by `T` outside; the base point and its tie to `A ρ` are fixed.
If the loop `A` is a push, so is the core of the band, tied through `A`. -/
theorem crossing_mem_pushes {T : Y ≃ₜ Y} (hT : T ∈ Γ) (A : C(ℝ, Y)) (hA : ∀ t, A (t + 1) = A t)
    (B : C(ℝ × ℝ, Y)) (hB : ∀ s, B (1, s) = B (0, s))
    (hTB : ∀ u s, T (B (u, s)) = B (u + Canon.Band.step s, s))
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hκ0 : κ 0 = 0) (hAB : ∀ s, A (κ s) = B (0, s))
    {ρ : ℝ} (hρ : κ 1 ≤ ρ) (hρ' : ρ - 1 ≤ κ (-1))
    (hfix : ∀ t, (t ∈ Icc (ρ - 1) (κ (-1)) ∨ t ∈ Icc (κ 1) ρ) → T (A t) = A t)
    (τ : Path x (A ρ)) (hτ : ∀ t, T (τ t) = τ t) {z : Y} (hz : A 0 = z)
    (h : tied (mk τ) (mk (arc A (ρ - 1) ρ ((hA (ρ - 1)).symm.trans (by rw [sub_add_cancel])) rfl)) ∈
      pushes Γ x) :
    tied ((mk τ).trans (mk (arc A (ρ - 1) 0
        ((hA (ρ - 1)).symm.trans (by rw [sub_add_cancel])) hz)))
      (mk (arc B (0, 0) (1, 0) (by rw [← hAB, hκ0, hz]) (by rw [hB, ← hAB, hκ0, hz]))) ∈
      pushes Γ x := by
  have hz₀ : A (ρ - 1) = A ρ := (hA (ρ - 1)).symm.trans (by rw [sub_add_cancel])
  have hx : T x = x := by simpa using hτ 0
  set out := arc A (ρ - 1) (κ (-1)) hz₀ rfl
  set mid := arc A (κ (-1)) (κ 1) rfl rfl
  set back := arc A (κ 1) ρ rfl rfl
  set a₁ := arc A (ρ - 1) 0 hz₀ hz
  set a₂ := arc A 0 ρ hz rfl
  set m₁ := arc A (κ (-1)) 0 rfl hz
  set m₂ := arc A 0 (κ 1) hz rfl
  set d := arc B (0, 0) (1, 0) (show B (0, 0) = z by rw [← hAB, hκ0, hz])
    (show B (1, 0) = z by rw [hB, ← hAB, hκ0, hz])
  -- the twist on the middle piece
  have hTm : T (A (κ (-1))) = A (κ (-1)) ∧ T (A (κ 1)) = A (κ 1) :=
    ⟨hfix _ (Or.inl (right_mem_Icc.2 hρ')), hfix _ (Or.inr (left_mem_Icc.2 hρ))⟩
  let m' : Path (A (κ (-1))) (A (κ 1)) := (mid.map T.continuous).cast hTm.1.symm hTm.2.symm
  let K : C(ℝ, ℝ × ℝ) := ⟨fun s => ((0 : ℝ), s), by fun_prop⟩
  let K' : C(ℝ, ℝ × ℝ) := ⟨fun s => ((1 : ℝ), s), by fun_prop⟩
  let Kκ : C(ℝ, ℝ) := ⟨κ, hκ⟩
  have hstep : Canon.Band.step 1 = 1 ∧ Canon.Band.step (-1) = 0 :=
    ⟨Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.zero_of_nonpos (by norm_num)⟩
  have hmid : mk m' = ((mk m₁).trans (mk d)).trans (mk m₂) := by
    let μ : Path (A (κ (-1))) (A (κ 1)) := arc (A.comp Kκ) (-1) 1 rfl rfl
    have e₀ : mk mid = mk μ :=
      mk_eq_of_lift A (Path.segment (κ (-1)) (κ 1))
        ((Path.segment (-1 : ℝ) 1).map hκ) (fun _ => rfl) fun _ => rfl
    let μ' : Path (A (κ (-1))) (A (κ 1)) := (μ.map T.continuous).cast hTm.1.symm hTm.2.symm
    have e₁ : mk m' = mk μ' := by
      change mk ((mid.map T.continuous).cast _ _) = mk ((μ.map T.continuous).cast _ _)
      rw [Quotient.mk_cast, Quotient.mk_cast]
      exact congrArg (fun P => Path.Homotopic.Quotient.cast P _ _)
        (by rw [Quotient.mk_map mid (T : C(Y, Y)), Quotient.mk_map μ (T : C(Y, Y)), e₀])
    have e₂ : mk m₁ = mk (arc (A.comp Kκ) (-1) 0 rfl
        (show A (κ 0) = z by rw [hκ0, hz])) :=
      mk_eq_of_lift A (Path.segment (κ (-1)) 0)
        (((Path.segment (-1 : ℝ) 0).map hκ).cast rfl hκ0.symm) (fun _ => rfl) fun _ => rfl
    have e₃ : mk m₂ = mk (arc (A.comp Kκ) 0 1 (show A (κ 0) = z by rw [hκ0, hz]) rfl) :=
      mk_eq_of_lift A (Path.segment 0 (κ 1))
        (((Path.segment (0 : ℝ) 1).map hκ).cast hκ0.symm rfl) (fun _ => rfl) fun _ => rfl
    rw [e₁, e₂, e₃, ← Quotient.mk_trans, ← Quotient.mk_trans]
    let R : Path ((0 : ℝ), (-1 : ℝ)) ((1 : ℝ), (1 : ℝ)) :=
      { toFun := fun t => (Canon.Band.step (Path.segment (-1 : ℝ) 1 t), Path.segment (-1 : ℝ) 1 t)
        continuous_toFun :=
          (Canon.Band.contDiff_step.continuous.comp (Path.continuous _)).prodMk (Path.continuous _)
        source' := by rw [Path.source, hstep.2]
        target' := by rw [Path.target, hstep.1] }
    refine mk_eq_of_lift B R ((((Path.segment (-1 : ℝ) 0).map K.continuous).trans
      (Path.segment ((0 : ℝ), (0 : ℝ)) (1, 0))).trans ((Path.segment (0 : ℝ) 1).map K'.continuous))
      (fun t => ?_) (trans_apply_of_lift B (trans_apply_of_lift B (fun t => ?_) fun _ => rfl)
        fun t => ?_)
    · change T (A (κ (Path.segment (-1 : ℝ) 1 t))) = _
      rw [hAB, hTB, zero_add]
      rfl
    · exact hAB _
    · exact (hAB _).trans (hB _).symm
  -- the twist on the whole loop
  let ℓ : Path x x := τ.trans (((out.trans mid).trans back).trans τ.symm)
  let ℓ' : Path x x := τ.trans (((out.trans m').trans back).trans τ.symm)
  have hseg : ∀ {u v : ℝ}, u ≤ v → ∀ t : I, Path.segment u v t ∈ Icc u v := fun {u v} huv t => by
    rw [← segment_eq_Icc huv, ← Path.range_segment]
    exact mem_range_self t
  have hℓ : (ℓ.map T.continuous).cast hx.symm hx.symm = ℓ' := by
    refine Path.ext (funext fun t => ?_)
    simp only [ℓ, ℓ', Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs
    all_goals first
      | exact hτ _
      | rfl
      | exact hfix _ (Or.inl (hseg hρ' _))
      | exact hfix _ (Or.inr (hseg hρ _))
  have hloop : mk ℓ = ((mk τ).trans (mk a₁)).trans ((mk a₂).trans (mk τ).symm) := by
    simp only [ℓ, Quotient.mk_trans, Quotient.mk_symm, out, mid, back, a₁, a₂, mk_arc_trans,
      Quotient.trans_assoc]
    rw [← Quotient.trans_assoc (mk (arc A (ρ - 1) 0 hz₀ hz)), mk_arc_trans]
  refine insert_mem_pushes hT hx (v := (mk a₂).trans (mk τ).symm) ?_ ?_
  · convert h using 1
    rw [tied, Quotient.trans_assoc, ← Quotient.trans_assoc (mk a₁), mk_arc_trans,
      ← Quotient.trans_assoc]
  · rw [FundamentalGroup.mapOfEq_apply, ← hloop, ← Quotient.mk_map, ← Quotient.mk_cast]
    change fromPath (mk ((ℓ.map T.continuous).cast hx.symm hx.symm)) = _
    rw [hℓ]
    have h₁ : (mk out).trans (mk m₁) = mk a₁ := mk_arc_trans A _ _ _
    have h₂ : (mk m₂).trans (mk back) = mk a₂ := mk_arc_trans A _ _ _
    simp only [ℓ', Quotient.mk_trans, Quotient.mk_symm, hmid, ← h₁, ← h₂, Quotient.trans_assoc]

section Curves

open Canon Canon.Skein.Torus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The twist along a band missing `q`, without `q`, read in the band. -/
theorem coe_puncture_twist {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b) {q : M}
    (hf : Band.twistHomeomorph hb 1 ∈ Homeomorph.fixing ({q} : Set M)) (u s : ℝ)
    (h : b (u, s) ∈ puncturedAt q) :
    (puncture q ⟨_, hf⟩ ⟨b (u, s), h⟩ : M) = b (u + Band.step s, s) := by
  rw [coe_puncture_apply]
  change Band.twist b 1 (b (u, s)) = _
  rw [Band.twist_apply hb]
  simp [Band.shear]

/-- **Along a chain, the next curve is pushed.** The curves `a` and `c` cross once, at parameter
zero, both in the complement of `q`; the group holds the positive twists along the bands about `c`
in an open set `U` missing `q`. If `a`, based at `a ρ` and tied to `y` by a path missing `c`, is a
push, then so is `c`, based at the crossing and tied by that path and the arc of `a`. -/
theorem next_mem_pushes (o : ManifoldOrientation (𝓡 2) M) {Γ : Subgroup (M ≃ₜ M)} {q : M}
    {U : Set M} (hU : IsOpen U) (hqU : q ∉ U) {a c : SimpleClosedCurve (𝓡 2) M} (hcU : c.range ⊆ U)
    (haq : q ∉ a.range) (h0 : a 0 = c 0) (ht : a.IsTransverse c)
    (h1 : ∀ s t, a s = c t → ∃ m : ℤ, s = m)
    (hΓ : ∀ (b : ℝ × ℝ → M) (hb : IsAnnularBand (𝓡 2) b),
      IsOrientationPreserving planeManifoldOrientation o b → range b ⊆ U →
        (range fun u : ℝ => b (u, 0)) = c.range → Band.twistHomeomorph hb 1 ∈ Γ)
    {y z w : puncturedAt q} {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (τ : Path y w)
    (hτ : ∀ t, (τ t : M) ∉ c.range) (hz : (z : M) = a 0) (ℓ : Path w w)
    (hℓ : ∀ t : I, (ℓ t : M) = a (ρ - 1 + t)) (α : Path w z)
    (hα : ∀ t : I, (α t : M) = a ((ρ - 1) * (1 - t))) (δ : Path z z)
    (hδ : ∀ t : I, (δ t : M) = c t) (h : tied (mk τ) (mk ℓ) ∈ pushes (punctureGroup q Γ) y) :
    tied ((mk τ).trans (mk α)) (mk δ) ∈ pushes (punctureGroup q Γ) y := by
  set C : Set M := range fun t => (τ t : M)
  have hC : IsClosed C :=
    (isCompact_range (continuous_subtype_val.comp τ.continuous)).isClosed
  obtain ⟨e, w₀, -, hfb, hcore, heV⟩ := exists_isFibredBand o h0 ht h1 (hU.sdiff hC)
    (b := c) fun x hx => ⟨hcU hx, by rintro ⟨t, rfl⟩; exact hτ t hx⟩
  obtain ⟨r, hr, hrw, hr₁, hr₂⟩ : ∃ r, 0 < r ∧ r < w₀ ∧ r < ρ ∧ r < 1 - ρ := by
    have := hfb.band.pos
    exact ⟨min (min w₀ ρ) (1 - ρ) / 2, by
      have := hρ.1; have := hρ.2; have : 0 < 1 - ρ := by linarith
      positivity, by linarith [min_le_left (min w₀ ρ) (1 - ρ), min_le_left w₀ ρ],
      by linarith [min_le_left (min w₀ ρ) (1 - ρ), min_le_right w₀ ρ, hρ.1],
      by linarith [min_le_right (min w₀ ρ) (1 - ρ), hρ.2]⟩
  set κ := squeezeLine r with hκdef
  have hκ0 : κ 0 = 0 := squeezeLine_zero r
  have hκ1 : κ 1 = r / 2 := by
    simp only [hκdef, squeezeLine, Real.arctan_one]
    field_simp
    ring
  have hκn : κ (-1) = -(r / 2) := by rw [hκdef, squeezeLine_neg, ← hκdef, hκ1]
  have hκlt : ∀ s, |κ s| < r := abs_squeezeLine_lt hr
  have hκmid : ∀ s, |s| < 1 / 2 → |κ s| < r / 2 := fun s hs => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hs
    have hm := strictMono_squeezeLine hr
    rw [abs_lt, ← hκn, ← hκ1]
    exact ⟨hm (by linarith), hm (by linarith)⟩
  obtain ⟨hb, hbr⟩ := (hfb.band.mono hr hrw.le).isBand_squeezeLine
  set b := fun u : ℝ × ℝ => e (u.1, κ u.2) with hbdef
  have hbV : range b ⊆ U \ C := fun x hx => heV (image_mono
    (fun u hu => lt_trans (show |u.2| < r from hu) hrw) (hbr ▸ hx))
  have hb0 : ∀ t, b (t, 0) = c t := fun t => by simp [hbdef, hκ0, hcore]
  -- the twist lies in the group
  have hT : Band.twistHomeomorph hb 1 ∈ Γ := by
    have hcr : (range fun u : ℝ => b (u, 0)) = c.range := by
      simp only [hb0]
      rfl
    rcases preservesOrientationAt_or_neg (o := planeManifoldOrientation) (o' := o)
        (hb.bijective_mfderiv 0) with ho | ho
    · exact hΓ b hb (fun u => ho.of_isPreconnected isPreconnected_univ
        (fun x _ => hb.contMDiff.contMDiffAt.of_le (by simp)) (fun x _ => hb.bijective_mfderiv x)
        (mem_univ _) (mem_univ u)) (fun x hx => (hbV hx).1) hcr
    · have hpos := hb.isOrientationPreserving_exchange_sides (o := o) fun u =>
        ho.of_isPreconnected isPreconnected_univ
          (fun x _ => hb.contMDiff.contMDiffAt.of_le (by simp)) (fun x _ => hb.bijective_mfderiv x)
          (mem_univ _) (mem_univ u)
      have hmem := hΓ _ (Band.isAnnularBand_exchange_sides hb) hpos
        (range_subset_iff.2 fun u => (hbV (mem_range_self _)).1) (by simpa using hcr)
      have e : Band.twistHomeomorph (Band.isAnnularBand_exchange_sides hb) 1 =
          (Band.twistHomeomorph hb 1)⁻¹ :=
        Homeomorph.ext fun x => congrFun (Band.twist_exchange_sides hb 1) x
      rw [e] at hmem
      exact inv_mem_iff.1 hmem
  have hTq : Band.twistHomeomorph hb 1 ∈ Homeomorph.fixing ({q} : Set M) := by
    rintro x rfl
    exact Band.twist_of_notMem (fun hx => hqU (hbV hx).1) 1
  set T := puncture q ⟨_, hTq⟩
  have haq' : ∀ t, a t ∈ puncturedAt q := fun t => fun hc => haq ⟨t, hc⟩
  have hbq : ∀ u, b u ∈ puncturedAt q := fun u => fun hc =>
    hqU (by rw [← hc]; exact (hbV (mem_range_self u)).1)
  let A : C(ℝ, puncturedAt q) := ⟨fun t => ⟨a t, haq' t⟩, a.contMDiff_toFun.continuous.subtype_mk _⟩
  let B : C(ℝ × ℝ, puncturedAt q) := ⟨fun u => ⟨b u, hbq u⟩, hb.contMDiff.continuous.subtype_mk _⟩
  have hwv : A ρ = w := Subtype.ext (by
    change a ρ = (w : M)
    rw [← ℓ.target, hℓ]
    simp)
  subst hwv
  have hfix : ∀ t, (t ∈ Icc (ρ - 1) (κ (-1)) ∨ t ∈ Icc (κ 1) ρ) → T (A t) = A t := by
    intro t ht'
    obtain ⟨t', ht'', he⟩ : ∃ t', t' ∈ Icc (r / 2) (1 - r / 2) ∧ a t' = a t := by
      rw [hκn, hκ1] at ht'
      rcases ht' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨t + 1, ⟨by linarith, by linarith⟩, a.periodic t⟩
      · exact ⟨t, ⟨h₁, by linarith⟩, rfl⟩
    refine Subtype.ext (Band.twist_apply_of_forall_ne hb 1 fun u s hs hfeq => ?_)
    replace hfeq : e (u, κ s) = a t' := hfeq.trans he.symm
    have hmem : a t' ∈ e '' strip w₀ := hfeq ▸ mem_image_of_mem e ((hκlt s).trans hrw)
    have near : ∀ v, a v = a t' → |v| < w₀ → r / 2 ≤ |v| → False := fun v hv h₁ h₂ => by
      have := (hfb.band.injective_mod (u, κ s) ((hκlt s).trans hrw) (0, v)
        h₁ (by rw [hfeq, hfb.fibre v h₁, hv])).1
      simp only at this
      have h := hκmid s hs
      rw [this] at h
      linarith
    rcases lt_or_ge t' w₀ with h | h
    · exact near t' rfl (by rw [abs_of_pos] <;> linarith [ht''.1]) (by
        rw [abs_of_pos] <;> linarith [ht''.1])
    rcases le_or_gt t' (1 - w₀) with h' | h'
    · exact hfb.avoid t' ⟨h, h'⟩ hmem
    · refine near (t' - 1) (a.periodic.sub_eq t') ?_ ?_ <;>
        rw [abs_of_neg (by linarith [ht''.2] : t' - 1 < 0)] <;> linarith [ht''.2]
  have hTmem : T ∈ punctureGroup q Γ := Subgroup.mem_map.2 ⟨⟨_, hTq⟩, hT, rfl⟩
  have hτT : ∀ t, T (τ t) = τ t := fun t => Subtype.ext
    (Band.twist_of_notMem (fun hx => (hbV hx).2 ⟨t, rfl⟩) 1)
  have hAper : ∀ t, A (t + 1) = A t := fun t => Subtype.ext (a.periodic t)
  have hz' : A 0 = z := Subtype.ext hz.symm
  have hw₀ : A (ρ - 1) = A ρ := (hAper (ρ - 1)).symm.trans (by rw [sub_add_cancel])
  have hBA : ∀ s, A (κ s) = B (0, s) := fun s =>
    Subtype.ext (hfb.fibre _ ((hκlt s).trans hrw)).symm
  have hper : ∀ s, B (1, s) = B (0, s) := fun s =>
    Subtype.ext (show b (1, s) = b (0, s) by simpa using hb.periodic 0 s)
  have eℓ : ℓ = arc A (ρ - 1) ρ hw₀ rfl := by
    refine Path.ext (funext fun t => Subtype.ext ((hℓ t).trans ?_))
    simp [A, arc_apply, AffineMap.lineMap_apply_module]
    ring_nf
  have eα : α = arc A (ρ - 1) 0 hw₀ hz' := by
    refine Path.ext (funext fun t => Subtype.ext ((hα t).trans ?_))
    simp [A, arc_apply, AffineMap.lineMap_apply_module]
    ring_nf
  have eδ : δ = arc B (0, 0) (1, 0) (by rw [← hBA, hκ0, hz'])
      (by rw [hper, ← hBA, hκ0, hz']) := by
    refine Path.ext (funext fun t => Subtype.ext ((hδ t).trans ?_))
    simp [B, arc_apply, AffineMap.lineMap_apply_module, hb0]
  rw [eα, eδ]
  rw [eℓ] at h
  exact crossing_mem_pushes hTmem A hAper B hper
    (fun u s => Subtype.ext (coe_puncture_twist hb hTq u s (hbq _)))
    (contDiff_squeezeLine r).continuous hκ0 hBA
    (by linarith : κ 1 ≤ ρ) (by linarith : ρ - 1 ≤ κ (-1)) hfix τ hτT hz' h

end Curves

end Surface.DehnLickorish
