import Canon.Bridge.Proofs.CGP.Exists.Loose
import Canon.Bridge.Proofs.CGP.Graph.Shear
import Canon.Lemmas.RibbonGraph.EvalLaws.Image
import Canon.Lemmas.RibbonGraph.TangleBridge.Param

/-!
# Paths of loose data on one ribbon graph

Loose data on one coloured graph are joined by a path when a smooth family of loose data begins
with the values of the one on the parameter domains and ends with those of the other. Paths can be
put one after the other, a change of framings and of horizontal parameters of the squares is a
path, and a path from the data of one diagram to those of another gives a deformation.

## Main definitions

* `RibbonGraphB.Exists.Data`, `RibbonGraphB.Exists.LoosePath`.

## Main results

* `RibbonGraphB.Exists.LoosePath.trans`, `RibbonGraphB.Exists.loosePath_adjust`,
  `RibbonGraphB.Exists.LoosePath.isDeformableTo`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace Exists

/-- Curves, framings and squares on a ribbon graph. -/
structure Data (Γ : RibbonGraphB) where
  /-- The core curves. -/
  strand : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ
  /-- The framings. -/
  framing : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ
  /-- The squares. -/
  plaque : Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ

variable {Γ : RibbonGraphB}

/-- Two data with the same values on the parameter domains. -/
structure EqDom (d d' : Data Γ) : Prop where
  strand : ∀ r, EqOn (d.strand r) (d'.strand r) (Icc (0 : ℝ) 1)
  framing : ∀ r, EqOn (d.framing r) (d'.framing r) (Icc (0 : ℝ) 1)
  plaque : ∀ c, EqOn (d.plaque c) (d'.plaque c) unitSquare

theorem EqDom.refl (d : Data Γ) : EqDom d d :=
  ⟨fun _ => eqOn_refl _ _, fun _ => eqOn_refl _ _, fun _ => eqOn_refl _ _⟩

theorem EqDom.symm {d d' : Data Γ} (h : EqDom d d') : EqDom d' d :=
  ⟨fun r => (h.strand r).symm, fun r => (h.framing r).symm, fun c => (h.plaque c).symm⟩

theorem EqDom.trans {d d' d'' : Data Γ} (h : EqDom d d') (h' : EqDom d' d'') : EqDom d d'' :=
  ⟨fun r => (h.strand r).trans (h'.strand r), fun r => (h.framing r).trans (h'.framing r),
    fun c => (h.plaque c).trans (h'.plaque c)⟩

/-- Differentiable curves that agree on the interval have one velocity there. -/
theorem deriv_eq_of_eqOn_Icc {f g : ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (h : EqOn f g (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv f s = deriv g s := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc zero_lt_one s hs
  rw [← (hf s).derivWithin hu, ← (hg s).derivWithin hu]
  exact derivWithin_congr h (h hs)

/-- The derivative of a square after a change of its parameters. -/
theorem fderiv_square_comp {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {f : ℝ × ℝ → ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hf : ContDiff ℝ ∞ f) (q v : ℝ × ℝ) :
    fderiv ℝ (fun q => κ (f q)) q v = fderiv ℝ κ (f q) (fderiv ℝ f q v) := by
  rw [fderiv_fun_comp q (hκ.differentiable (by simp) _) (hf.differentiable (by simp) q)]
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Data with a colouring, as a shape. -/
abbrev Data.shape (d : Data Γ) (col : Γ.Colouring C) : Shape C :=
  ⟨Γ, col, d.strand, d.framing, d.plaque⟩

/-- Smooth data that agree on the domains with loose data, and are periodic on annuli, are
loose. -/
theorem isLoose_congr {col : Γ.Colouring C} {d d' : Data Γ} (h : (d.shape col).IsLoose)
    (hS : ∀ r, ContDiff ℝ ∞ (d'.strand r)) (hN : ∀ r, ContDiff ℝ ∞ (d'.framing r))
    (hK : ∀ c, ContDiff ℝ ∞ (d'.plaque c))
    (hper : ∀ r, Γ.annular r = true →
      Function.Periodic (d'.strand r) 1 ∧ Function.Periodic (d'.framing r) 1)
    (e : EqDom d d') : (d'.shape col).IsLoose where
  closed := h.closed
  strand_contDiff := hS
  framing_contDiff := hN
  plaque_contDiff := hK
  framing_independent r s hs := by
    show LinearIndependent ℝ ![deriv (d'.strand r) s, d'.framing r s]
    rw [← deriv_eq_of_eqOn_Icc ((h.strand_contDiff r).differentiable (by simp))
      ((hS r).differentiable (by simp)) (e.strand r) hs, ← e.framing r hs]
    exact h.framing_independent r s hs
  plaque_immersion c q hq := by
    show Function.Injective (fderiv ℝ (d'.plaque c) q)
    rw [← fderiv_eq_of_eqOn_square ((h.plaque_contDiff c).differentiable (by simp))
      ((hK c).differentiable (by simp)) (e.plaque c) hq]
    exact h.plaque_immersion c q hq
  annular_periodic := hper
  strand_injective r r' s hs s' hs' he :=
    h.strand_injective r r' s hs s' hs'
      ((e.strand r hs).trans (he.trans (e.strand r' hs').symm))
  plaque_injective c c' q hq q' hq' he :=
    h.plaque_injective c c' q hq q' hq'
      ((e.plaque c hq).trans (he.trans (e.plaque c' hq').symm))
  strand_plaque r c s hs q hq he :=
    h.strand_plaque r c s hs q hq ((e.strand r hs).trans (he.trans (e.plaque c hq).symm))
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := h.legs_attached c top
    refine ⟨xs, h1, h2, List.forall₂_iff_zip.2 ⟨(List.forall₂_iff_zip.1 h3).1, fun {b x} hbx => ?_⟩⟩
    obtain ⟨g1, g2, g3⟩ := (List.forall₂_iff_zip.1 h3).2 hbx
    have hx := h2 x (List.of_mem_zip hbx).2
    have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self hx, level_mem_Icc top⟩
    have hl := level_mem_Icc b.2
    have es : d.strand b.1 (level b.2) = d'.strand b.1 (level b.2) := e.strand b.1 hl
    have ed : deriv (d.strand b.1) (level b.2) = deriv (d'.strand b.1) (level b.2) :=
      deriv_eq_of_eqOn_Icc ((h.strand_contDiff b.1).differentiable (by simp))
        ((hS b.1).differentiable (by simp)) (e.strand b.1) hl
    have ek : fderiv ℝ (d.plaque c) (x, level top) = fderiv ℝ (d'.plaque c) (x, level top) :=
      fderiv_eq_of_eqOn_square ((h.plaque_contDiff c).differentiable (by simp))
        ((hK c).differentiable (by simp)) (e.plaque c) hq
    refine ⟨?_, ?_, ?_⟩
    · exact es.symm.trans (g1.trans (e.plaque c hq))
    · show ∃ a : ℝ, ∃ w > 0, -outward b.2 • deriv (d'.strand b.1) (level b.2) = _
      rw [← ed, ← ek]
      exact g2
    · show 0 < det3 _ _ (d'.framing b.1 (level b.2))
      rw [← ek, ← e.framing b.1 hl]
      exact g3

/-- The data of a family at a time. -/
def sliceData (S N : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ)
    (K : Fin Γ.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (t : ℝ) : Data Γ :=
  ⟨fun r s => S r (t, s), fun r s => N r (t, s), fun c q => K c (t, q)⟩

/-- A smooth family of loose data from the values of `d` on the domains to those of `d'`. -/
def LoosePath (col : Γ.Colouring C) (d d' : Data Γ) : Prop :=
  ∃ (S N : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ) (K : Fin Γ.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
    (∀ r, ContDiff ℝ ∞ (S r)) ∧ (∀ r, ContDiff ℝ ∞ (N r)) ∧ (∀ c, ContDiff ℝ ∞ (K c)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ((sliceData S N K t).shape col).IsLoose) ∧
      EqDom (sliceData S N K 0) d ∧ EqDom (sliceData S N K 1) d'

variable {col : Γ.Colouring C} {d d' d'' : Data Γ}

theorem LoosePath.congr_right (h : LoosePath col d d') (e : EqDom d' d'') :
    LoosePath col d d'' := by
  obtain ⟨S, N, K, hS, hN, hK, hl, h0, h1⟩ := h
  exact ⟨S, N, K, hS, hN, hK, hl, h0, h1.trans e⟩

theorem LoosePath.symm (h : LoosePath col d d') : LoosePath col d' d := by
  obtain ⟨S, N, K, hS, hN, hK, hl, h0, h1⟩ := h
  have ha : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
      ContDiff ℝ ∞ fun p : ℝ × Y => (1 - p.1, p.2) := fun {Y} _ _ =>
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨fun r p => S r (1 - p.1, p.2), fun r p => N r (1 - p.1, p.2),
    fun c p => K c (1 - p.1, p.2), fun r => (hS r).comp ha, fun r => (hN r).comp ha,
    fun c => (hK c).comp ha, fun t ht => hl (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    ?_, ?_⟩
  · simpa [sliceData] using h1
  · simpa [sliceData] using h0

theorem LoosePath.trans (h : LoosePath col d d') (h' : LoosePath col d' d'') :
    LoosePath col d d'' := by
  obtain ⟨S, N, K, hS, hN, hK, hl, h0, h1⟩ := h
  obtain ⟨S', N', K', hS', hN', hK', hl', h0', h1'⟩ := h'
  have e := h1.trans h0'.symm
  set θ := Real.smoothTransition with hθ
  have hθd : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  have hθm : ∀ x, θ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  let glue : ∀ {Y : Type}, (ℝ × Y → ℝ × ℝ × ℝ) → (ℝ × Y → ℝ × ℝ × ℝ) → ℝ × Y → ℝ × ℝ × ℝ :=
    fun f g p => f (θ (2 * p.1), p.2) + g (θ (2 * p.1 - 1), p.2) - f (1, p.2)
  have hglue : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {f g : ℝ × Y → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ (glue f g) :=
    fun {Y} _ _ {f g} hf hg =>
      ((hf.comp ((hθd.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)).add
        (hg.comp ((hθd.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
          contDiff_snd))).sub (hf.comp (contDiff_const.prodMk contDiff_snd))
  have hfirst : ∀ {t : ℝ}, 2 * t ≤ 1 → EqDom (sliceData S N K (θ (2 * t)))
      (sliceData (fun r => glue (S r) (S' r)) (fun r => glue (N r) (N' r))
        (fun c => glue (K c) (K' c)) t) := fun {t} ht => by
    have e0 : θ (2 * t - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    refine ⟨fun r x hx => ?_, fun r x hx => ?_, fun c x hx => ?_⟩
    · simp only [sliceData, glue, e0]
      rw [show S r (1, x) = S' r (0, x) from e.strand r hx, add_sub_cancel_right]
    · simp only [sliceData, glue, e0]
      rw [show N r (1, x) = N' r (0, x) from e.framing r hx, add_sub_cancel_right]
    · simp only [sliceData, glue, e0]
      rw [show K c (1, x) = K' c (0, x) from e.plaque c hx, add_sub_cancel_right]
  have hsecond : ∀ {t : ℝ}, 1 ≤ 2 * t → EqDom (sliceData S' N' K' (θ (2 * t - 1)))
      (sliceData (fun r => glue (S r) (S' r)) (fun r => glue (N r) (N' r))
        (fun c => glue (K c) (K' c)) t) := fun {t} ht => by
    have e1 : θ (2 * t) = 1 := Real.smoothTransition.one_of_one_le ht
    exact ⟨fun r x _ => by simp only [sliceData, glue, e1, add_sub_cancel_left],
      fun r x _ => by simp only [sliceData, glue, e1, add_sub_cancel_left],
      fun c x _ => by simp only [sliceData, glue, e1, add_sub_cancel_left]⟩
  refine ⟨fun r => glue (S r) (S' r), fun r => glue (N r) (N' r), fun c => glue (K c) (K' c),
    fun r => hglue (hS r) (hS' r), fun r => hglue (hN r) (hN' r),
    fun c => hglue (hK c) (hK' c), fun t ht => ?_, ?_, ?_⟩
  · have hper : ∀ r, Γ.annular r = true →
        Function.Periodic (fun s => glue (S r) (S' r) (t, s)) 1 ∧
          Function.Periodic (fun s => glue (N r) (N' r) (t, s)) 1 := fun r hr =>
      ⟨fun s => by
        have a1 := ((hl _ (hθm (2 * t))).annular_periodic r hr).1 s
        have a2 := ((hl' _ (hθm (2 * t - 1))).annular_periodic r hr).1 s
        have a3 := ((hl 1 (right_mem_Icc.2 zero_le_one)).annular_periodic r hr).1 s
        simp only [sliceData, Shape.strand] at a1 a2 a3
        simp only [glue, a1, a2, a3],
      fun s => by
        have a1 := ((hl _ (hθm (2 * t))).annular_periodic r hr).2 s
        have a2 := ((hl' _ (hθm (2 * t - 1))).annular_periodic r hr).2 s
        have a3 := ((hl 1 (right_mem_Icc.2 zero_le_one)).annular_periodic r hr).2 s
        simp only [sliceData, Shape.framing] at a1 a2 a3
        simp only [glue, a1, a2, a3]⟩
    have hs : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × Y → ℝ × ℝ × ℝ},
        ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun y => f (t, y) := fun {Y} _ _ {f} hf =>
      hf.comp (contDiff_const.prodMk contDiff_id)
    rcases le_total (2 * t) 1 with h2 | h2
    · exact isLoose_congr (hl _ (hθm _)) (fun r => hs (hglue (hS r) (hS' r)))
        (fun r => hs (hglue (hN r) (hN' r))) (fun c => hs (hglue (hK c) (hK' c))) hper (hfirst h2)
    · exact isLoose_congr (hl' _ (hθm _)) (fun r => hs (hglue (hS r) (hS' r)))
        (fun r => hs (hglue (hN r) (hN' r))) (fun c => hs (hglue (hK c) (hK' c))) hper
        (hsecond h2)
  · have h := (hfirst (t := 0) (by norm_num)).symm
    rw [show θ (2 * 0) = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num)] at h
    exact h.trans h0
  · have h := (hsecond (t := 1) (by norm_num)).symm
    rw [show θ (2 * 1 - 1) = 1 from Real.smoothTransition.one_of_one_le (by norm_num)] at h
    exact h.trans h1'

/-- **Changing framings and horizontal parameters of squares is a path.** -/
theorem loosePath_adjust (h : (d.shape col).IsLoose) {g : Fin Γ.coupons → ℝ × ℝ → ℝ}
    (hg : ∀ c, ContDiff ℝ ∞ (g c)) (hside : ∀ c v, g c (0, v) = 0 ∧ g c (1, v) = 1)
    (hpos : ∀ c, ∀ p ∈ unitSquare, 0 < fderiv ℝ (g c) p (1, 0))
    {n' W : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} (hn : ∀ r, ContDiff ℝ ∞ (n' r))
    (hnp : ∀ r, Γ.annular r = true → Function.Periodic (n' r) 1)
    (hW : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      0 < det3 (outward (Γ.dir r) • deriv (d.strand r) s) (W r s) (d.framing r s) ∧
        0 < det3 (outward (Γ.dir r) • deriv (d.strand r) s) (W r s) (n' r s))
    (hleg : ∀ c top (b : Fin Γ.ribbons × Bool), b ∈ Γ.legs c top → ∀ x ∈ Ioo (0 : ℝ) 1,
      d.strand b.1 (level b.2) = d.plaque c (x, level top) →
        0 < det3 (fderiv ℝ (d.plaque c) (x, level top) (1, 0))
          (fderiv ℝ (d.plaque c) (x, level top) (0, 1)) (n' b.1 (level b.2))) :
    LoosePath col d ⟨d.strand, n', fun c q => d.plaque c (shear (g c) q)⟩ := by
  let G : Fin Γ.coupons → ℝ → ℝ × ℝ → ℝ := fun c t q => (1 - t) * q.1 + t * g c q
  have hG : ∀ c, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G c p.1 p.2 := fun c =>
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd.fst).add
      (contDiff_fst.mul ((hg c).comp contDiff_snd))
  refine ⟨fun r p => d.strand r p.2,
    fun r p => (1 - p.1) • d.framing r p.2 + p.1 • n' r p.2,
    fun c p => d.plaque c (shear (G c p.1) p.2), fun r => (h.strand_contDiff r).comp contDiff_snd,
    fun r => ((contDiff_const.sub contDiff_fst).smul ((h.framing_contDiff r).comp contDiff_snd)).add
      (contDiff_fst.smul ((hn r).comp contDiff_snd)),
    fun c => (h.plaque_contDiff c).comp ((hG c).prodMk contDiff_snd.snd), fun t ht => ?_,
    ⟨fun r x _ => rfl, fun r x _ => by simp [sliceData], fun c x _ => by
      simp [sliceData, G, shear]⟩,
    ⟨fun r x _ => rfl, fun r x _ => by simp [sliceData], fun c x _ => by
      simp [sliceData, G, shear]⟩⟩
  have hGt : ∀ c, ContDiff ℝ ∞ (G c t) := fun c =>
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul (hg c))
  have hGside : ∀ c v, G c t (0, v) = 0 ∧ G c t (1, v) = 1 := fun c v => by
    simp [G, hside c v]
  have hGpos : ∀ c, ∀ p ∈ unitSquare, 0 < fderiv ℝ (G c t) p (1, 0) := fun c p hp => by
    have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (1 - t)).add
      (((hg c).differentiable (by simp) p).hasFDerivAt.const_mul t)
    rw [show fderiv ℝ (G c t) p = _ from hd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · nlinarith [mul_pos ht0 (hpos c p hp), ht.2]
  have hbij := fun c => bijOn_shear (hGt c) (hGside c) (hGpos c)
  have hKd : ∀ c q v, fderiv ℝ (fun q => d.plaque c (shear (G c t) q)) q v =
      fderiv ℝ (G c t) q v • fderiv ℝ (d.plaque c) (shear (G c t) q) (1, 0) +
        v.2 • fderiv ℝ (d.plaque c) (shear (G c t) q) (0, 1) := fun c q v => by
    rw [fderiv_square_comp (h.plaque_contDiff c) (contDiff_shear (hGt c)),
      fderiv_shear_apply (hGt c), ← map_smul, ← map_smul, ← map_add]
    simp
  have hN : ∀ r s, (sliceData (fun r p => d.strand r p.2)
      (fun r p => (1 - p.1) • d.framing r p.2 + p.1 • n' r p.2)
      (fun c p => d.plaque c (shear (G c p.1) p.2)) t).framing r s =
        (1 - t) • d.framing r s + t • n' r s := fun r s => rfl
  refine ⟨h.closed, h.strand_contDiff, fun r => ?_, fun c => (h.plaque_contDiff c).comp
    (contDiff_shear (hGt c)), fun r s hs => ?_, fun c q hq => ?_, fun r hr => ?_,
    h.strand_injective, fun c c' q hq q' hq' e => ?_, fun r c s hs q hq e => ?_, fun c top => ?_⟩
  · exact ((h.framing_contDiff r).const_smul (1 - t)).add ((hn r).const_smul t)
  · show LinearIndependent ℝ ![deriv (d.strand r) s, (1 - t) • d.framing r s + t • n' r s]
    obtain ⟨a1, a2⟩ := hW r s hs
    have hpos : 0 < det3 (outward (Γ.dir r) • deriv (d.strand r) s) (W r s)
        ((1 - t) • d.framing r s + t • n' r s) := by
      rw [det3_add_right, det3_smul_right, det3_smul_right]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using a1
      · nlinarith [mul_pos ht0 a2, ht.2]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have e := congrArg (det3Last (outward (Γ.dir r) • deriv (d.strand r) s) (W r s)) hab
    have hz : det3 (outward (Γ.dir r) • deriv (d.strand r) s) (W r s) (deriv (d.strand r) s) = 0 := by
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    simp only [map_add, map_smul, det3Last_apply, hz, map_zero, smul_eq_mul, mul_zero,
      zero_add] at e
    simp only [det3_add_right, det3_smul_right] at hpos
    have hb : b = 0 := (mul_eq_zero.1 e).resolve_right hpos.ne'
    rw [hb, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right
      ((h.framing_independent r s hs).ne_zero 0), hb⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    change fderiv ℝ (fun q => d.plaque c (shear (G c t) q)) q v = 0 at hv
    rw [fderiv_square_comp (h.plaque_contDiff c) (contDiff_shear (hGt c))] at hv
    exact (injective_iff_map_eq_zero _).1 (injective_fderiv_shear (hGt c) (hGpos c q hq)) v
      ((injective_iff_map_eq_zero _).1 (h.plaque_immersion c _ ((hbij c).mapsTo hq)) _ hv)
  · refine ⟨(h.annular_periodic r hr).1, fun s => ?_⟩
    show (1 - t) • d.framing r (s + 1) + t • n' r (s + 1) = (1 - t) • d.framing r s + t • n' r s
    rw [show d.framing r (s + 1) = d.framing r s from (h.annular_periodic r hr).2 s, hnp r hr s]
  · obtain ⟨rfl, e'⟩ := h.plaque_injective c c' _ ((hbij c).mapsTo hq) _ ((hbij c').mapsTo hq') e
    exact ⟨rfl, (hbij c).injOn hq hq' e'⟩
  · obtain ⟨b, top, hb, hs', hv⟩ := h.strand_plaque r c s hs _ ((hbij c).mapsTo hq) e
    exact ⟨b, top, hb, hs', hv⟩
  · obtain ⟨xs, h1, h2, h3⟩ := h.legs_attached c top
    have hinv : ∀ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, G c t (y, level top) = x := fun x hx => by
      obtain ⟨p, hp, hp'⟩ := (hbij c).surjOn
        (show ((x, level top) : ℝ × ℝ) ∈ unitSquare from ⟨hx, level_mem_Icc top⟩)
      have hv : p.2 = level top := congrArg Prod.snd hp'
      refine ⟨p.1, hp.1, ?_⟩
      rw [← hv]
      exact congrArg Prod.fst hp'
    classical
    let inv : ℝ → ℝ := fun x => if hx : x ∈ Icc (0 : ℝ) 1 then (hinv x hx).choose else 0
    have hinv' : ∀ x ∈ Ioo (0 : ℝ) 1, inv x ∈ Ioo (0 : ℝ) 1 ∧ G c t (inv x, level top) = x := by
      intro x hx
      have hx' := Ioo_subset_Icc_self hx
      obtain ⟨hy, hy'⟩ := (hinv x hx').choose_spec
      simp only [inv, dif_pos hx']
      refine ⟨⟨hy.1.lt_of_ne fun e => ?_, hy.2.lt_of_ne fun e => ?_⟩, hy'⟩
      · rw [← e, (hGside c _).1] at hy'
        exact hx.1.ne hy'
      · rw [e, (hGside c _).2] at hy'
        exact hx.2.ne hy'.symm
    have hmono : StrictMonoOn (fun y => G c t (y, level top)) (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        ((hGt c).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn fun y hy => ?_
      have hy' : y ∈ Icc (0 : ℝ) 1 := interior_subset hy
      have e : HasDerivAt (fun y => G c t (y, level top))
          (fderiv ℝ (G c t) (y, level top) (1, 0)) y :=
        HasFDerivAt.comp_hasDerivAt (l := G c t) (f := fun y => (y, level top)) y
          ((hGt c).differentiable (by simp) _).hasFDerivAt
          ((hasDerivAt_id y).prodMk (hasDerivAt_const y (level top)))
      rw [e.deriv]
      exact hGpos c _ ⟨hy', level_mem_Icc top⟩
    refine ⟨xs.map inv, ?_, fun y hy => ?_, ?_⟩
    · refine List.Pairwise.sortedLT (List.pairwise_map.2 (h1.pairwise.imp_of_mem fun {a b} ha hb hab => ?_))
      refine (hmono.lt_iff_lt (Ioo_subset_Icc_self (hinv' a (h2 a ha)).1)
        (Ioo_subset_Icc_self (hinv' b (h2 b hb)).1)).1 ?_
      simpa only [(hinv' a (h2 a ha)).2, (hinv' b (h2 b hb)).2] using hab
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (hinv' x (h2 x hx)).1
    · rw [List.forall₂_map_right_iff]
      refine List.forall₂_iff_zip.2 ⟨(List.forall₂_iff_zip.1 h3).1, fun {b x} hbx => ?_⟩
      obtain ⟨g1, ⟨a, w, hw, g2⟩, g3⟩ := (List.forall₂_iff_zip.1 h3).2 hbx
      obtain ⟨hy, hy'⟩ := hinv' x (h2 x (List.of_mem_zip hbx).2)
      have hsh : shear (G c t) (inv x, level top) = (x, level top) := Prod.ext hy' rfl
      have hgu := hGpos c (inv x, level top) ⟨Ioo_subset_Icc_self hy, level_mem_Icc top⟩
      refine ⟨?_, ?_, ?_⟩
      · show d.strand b.1 _ = d.plaque c (shear (G c t) (inv x, level top))
        rw [hsh]
        exact g1
      · refine ⟨(a - (w * outward top) * fderiv ℝ (G c t) (inv x, level top) (0, 1)) /
          fderiv ℝ (G c t) (inv x, level top) (1, 0), w, hw, ?_⟩
        show -outward b.2 • deriv (d.strand b.1) (level b.2) =
          _ • fderiv ℝ (fun q => d.plaque c (shear (G c t) q)) (inv x, level top) (1, 0) +
            _ • fderiv ℝ (fun q => d.plaque c (shear (G c t) q)) (inv x, level top) (0, 1)
        rw [hKd, hKd, hsh, show -outward b.2 • deriv (d.strand b.1) (level b.2) = _ from g2]
        simp only [one_smul, zero_smul, add_zero, smul_add, smul_smul, div_mul_cancel₀ _ hgu.ne',
          sub_smul]
        abel
      · show 0 < det3 (fderiv ℝ (fun q => d.plaque c (shear (G c t) q)) (inv x, level top) (1, 0))
          (fderiv ℝ (fun q => d.plaque c (shear (G c t) q)) (inv x, level top) (0, 1))
          ((1 - t) • d.framing b.1 (level b.2) + t • n' b.1 (level b.2))
        rw [hKd, hKd, hsh]
        have g3' := hleg c top b (List.of_mem_zip hbx).1 x (h2 x (List.of_mem_zip hbx).2) g1
        set U := fderiv ℝ (d.plaque c) (x, level top) (1, 0) with hU
        set V := fderiv ℝ (d.plaque c) (x, level top) (0, 1) with hV
        have e : ∀ z, det3 (fderiv ℝ (G c t) (inv x, level top) (1, 0) • U + (0 : ℝ) • V)
            (fderiv ℝ (G c t) (inv x, level top) (0, 1) • U + (1 : ℝ) • V) z =
              fderiv ℝ (G c t) (inv x, level top) (1, 0) * det3 U V z := fun z => by
          simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [e, det3_add_right, det3_smul_right, det3_smul_right]
        refine mul_pos hgu ?_
        have g3'' : 0 < det3 U V (d.framing b.1 (level b.2)) := g3
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simpa using g3''
        · nlinarith [mul_pos ht0 g3', ht.2]

/-- Diagrams whose pieces correspond have one figure. -/
theorem figure_eq_of_correspondence {A B A' B' : Boundary C} (D : Diagram A B)
    (D' : Diagram A' B') (eR : Fin D.graph.ribbons ≃ Fin D'.graph.ribbons)
    (eC : Fin D.graph.coupons ≃ Fin D'.graph.coupons)
    (hcol : ∀ r, D'.colouring.ribbon (eR r) = D.colouring.ribbon r)
    (harr : ∀ c, Arrow.mk (D'.colouring.coupon (eC c)) = Arrow.mk (D.colouring.coupon c))
    (hS : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s =
      D'.strand (eR r) (dirParam (D'.graph.dir (eR r)) (dirParam (D.graph.dir r) s)))
    (hN : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.framing r s =
      D'.framing (eR r) (dirParam (D'.graph.dir (eR r)) (dirParam (D.graph.dir r) s)))
    (hK : ∀ c, EqOn (D.plaque c) (D'.plaque (eC c)) unitSquare) : D.figure = D'.figure := by
  have hd : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, outward (D.graph.dir r) • deriv (D.strand r) s =
      outward (D'.graph.dir (eR r)) • deriv (D'.strand (eR r))
        (dirParam (D'.graph.dir (eR r)) (dirParam (D.graph.dir r) s)) := fun r s hs => by
    have h1 : Differentiable ℝ (D'.strand (eR r)) :=
      (D'.strand_contDiff _).differentiable (by simp)
    have h2 : Differentiable ℝ fun t => D'.strand (eR r) (dirParam (D'.graph.dir (eR r)) t) :=
      h1.comp ((contDiff_dirParam _).differentiable (by simp))
    rw [deriv_eq_of_eqOn_Icc ((D.strand_contDiff r).differentiable (by simp))
      (h2.comp ((contDiff_dirParam (D.graph.dir r)).differentiable (by simp))) (hS r) hs]
    rw [show deriv ((fun t => D'.strand (eR r) (dirParam (D'.graph.dir (eR r)) t)) ∘
        dirParam (D.graph.dir r)) s = outward (D.graph.dir r) •
          deriv (fun t => D'.strand (eR r) (dirParam (D'.graph.dir (eR r)) t))
            (dirParam (D.graph.dir r) s) from deriv_comp_dirParam h2 _ _,
      deriv_comp_dirParam h1, smul_smul, smul_smul]
    congr 1
    cases D.graph.dir r <;> simp [outward]
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨eR r, dirParam (D'.graph.dir (eR r)) (dirParam (D.graph.dir r) s),
        dirParam_mem_Icc (dirParam_mem_Icc hs), a, ha, b, hb,
        c * outward (D.graph.dir r) * outward (D'.graph.dir (eR r)), ?_⟩
      have e1 : deriv (D.strand r) s = (outward (D.graph.dir r) * outward (D'.graph.dir (eR r))) •
          deriv (D'.strand (eR r))
            (dirParam (D'.graph.dir (eR r)) (dirParam (D.graph.dir r) s)) := by
        rw [mul_smul, ← hd r s hs, smul_smul]
        cases D.graph.dir r <;> simp [outward]
      rw [← hS r s hs, ← hN r s hs, hcol, mul_smul a, mul_smul a, ← hd r s hs]
      congr 4
      rw [e1, smul_smul]
      congr 1
      ring
    · rintro ⟨r', s', hs', a, ha, b, hb, c, rfl⟩
      obtain ⟨r, rfl⟩ := eR.surjective r'
      set s := dirParam (D.graph.dir r) (dirParam (D'.graph.dir (eR r)) s') with hsdef
      have hs : s ∈ Icc (0 : ℝ) 1 := dirParam_mem_Icc (dirParam_mem_Icc hs')
      have es : dirParam (D'.graph.dir (eR r)) (dirParam (D.graph.dir r) s) = s' := by
        simp [hsdef]
      refine ⟨r, s, hs, a, ha, b, hb,
        c * outward (D'.graph.dir (eR r)) * outward (D.graph.dir r), ?_⟩
      have e1 : deriv (D'.strand (eR r)) s' = (outward (D'.graph.dir (eR r)) *
          outward (D.graph.dir r)) • deriv (D.strand r) s := by
        rw [mul_smul, hd r s hs, es, smul_smul]
        cases D'.graph.dir (eR r) <;> simp [outward]
      rw [hS r s hs, hN r s hs, es, hcol, mul_smul a, mul_smul a, hd r s hs, es]
      congr 4
      rw [e1, smul_smul]
      congr 1
      ring
  · ext w
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨eC c, Prod.ext (funext fun q => (hK c q.2).symm) (harr c)⟩
    · rintro ⟨c', rfl⟩
      obtain ⟨c, rfl⟩ := eC.surjective c'
      exact ⟨c, Prod.ext (funext fun q => hK c q.2) (harr c).symm⟩

/-- **A path between the data of two diagrams gives a deformation.** -/
theorem LoosePath.isDeformableTo
    {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty} {e : Data D.graph}
    (h : LoosePath D.colouring ⟨D.strand, D.framing, D.plaque⟩ e)
    (eR : Fin D.graph.ribbons ≃ Fin D'.graph.ribbons)
    (eC : Fin D.graph.coupons ≃ Fin D'.graph.coupons)
    (hcol : ∀ r, D'.colouring.ribbon (eR r) = D.colouring.ribbon r)
    (harr : ∀ c, Arrow.mk (D'.colouring.coupon (eC c)) = Arrow.mk (D.colouring.coupon c))
    (hS : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, e.strand r s =
      D'.strand (eR r) (dirParam (D'.graph.dir (eR r)) (dirParam (D.graph.dir r) s)))
    (hN : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, e.framing r s =
      D'.framing (eR r) (dirParam (D'.graph.dir (eR r)) (dirParam (D.graph.dir r) s)))
    (hK : ∀ c, EqOn (e.plaque c) (D'.plaque (eC c)) unitSquare) : D.IsDeformableTo D' := by
  obtain ⟨S, N, K, hSs, hNs, hKs, hl, h0, h1⟩ := h
  let F : LooseFamily C := ⟨D.graph, D.colouring, S, N, K, hSs, hNs, hKs, hl⟩
  have hK1 : ∀ c, EqOn (fun q => K c ((1 : ℝ), q)) (D'.plaque (eC c)) unitSquare := fun c =>
    (h1.plaque c).trans (hK c)
  have hd : ∀ c (t : ℝ), Differentiable ℝ fun q => K c (t, q) := fun c t =>
    ((hKs c).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let D₀ := (hl 0 (left_mem_Icc.2 zero_le_one)).toDiagram
    (fun c => IsUpright.congr (D.plaque_upward c) (hd c 0)
      ((D.plaque_contDiff c).differentiable (by simp)) (h0.plaque c))
    (fun r s hs => by
      rw [show ((sliceData S N K 0).shape D.colouring).strand r s = D.strand r s from
        h0.strand r hs]
      exact D.strand_mem_openCube r s hs fun b hb => absurd hb (D.isLoose_shape.closed _))
    (fun c q hq => by
      rw [show ((sliceData S N K 0).shape D.colouring).plaque c q = D.plaque c q from
        h0.plaque c hq]
      exact D.plaque_mem_openCube c q hq)
  let D₁ := (hl 1 h01).toDiagram
    (fun c => IsUpright.congr (D'.plaque_upward (eC c)) (hd c 1)
      ((D'.plaque_contDiff (eC c)).differentiable (by simp)) (hK1 c))
    (fun r s hs => by
      rw [show ((sliceData S N K 1).shape D.colouring).strand r s = _ from
        (h1.strand r hs).trans (hS r s hs)]
      exact D'.strand_mem_openCube _ _ (dirParam_mem_Icc (dirParam_mem_Icc hs))
        fun b hb => absurd hb (D'.isLoose_shape.closed _))
    (fun c q hq => by
      rw [show ((sliceData S N K 1).shape D.colouring).plaque c q = _ from hK1 c hq]
      exact D'.plaque_mem_openCube _ q hq)
  have e₀ : D.figure = D₀.figure := (figure_eq_of_correspondence D₀ D (Equiv.refl _) (Equiv.refl _)
    (fun _ => rfl) (fun _ => rfl)
    (fun r s hs => (h0.strand r hs).trans (by
      show D.strand r s = D.strand r (dirParam (D.graph.dir r) (dirParam (D.graph.dir r) s))
      rw [dirParam_dirParam]))
    (fun r s hs => (h0.framing r hs).trans (by
      show D.framing r s = D.framing r (dirParam (D.graph.dir r) (dirParam (D.graph.dir r) s))
      rw [dirParam_dirParam]))
    h0.plaque).symm
  have e₁ : D₁.figure = D'.figure := figure_eq_of_correspondence D₁ D' eR eC hcol harr
    (fun r s hs => (h1.strand r hs).trans (hS r s hs))
    (fun r s hs => (h1.framing r hs).trans (hN r s hs)) hK1
  exact (((Diagram.isDeformableTo_of_figure_eq e₀).trans
    (LooseFamily.isDeformableTo F (D₀ := D₀) (D₁ := D₁) rfl rfl)).trans
      (Diagram.isDeformableTo_of_figure_eq e₁))

end Exists

end RibbonGraphB

end
