/-
Embedded squares of the plane made small upright rectangles by isotopies.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Clasper.TreeSurgery.Carry
import Canon.RibbonGraph.Diagram
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Separation.Hausdorff

/-!
# Straightening squares in the plane

A positively embedded square of the plane is carried, by an isotopy with compact support in any
open set around it and fixing any closed set off it, onto a small upright rectangle inside it,
point by point with affine parameters.  The motion scales the square at its centre, turns it into
its linear part there, and turns and stretches that into the upright one.

## Main results

* `DefectTQFT.FRS.exists_isotopy_upright`: the isotopy.
-/

open Set Filter Function RibbonGraphB Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The signed area of two vectors of `ℝ × ℝ`. -/
def planeArea (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- A linear map of the plane with positive area is injective. -/
theorem injective_of_planeArea_pos {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h : 0 < planeArea (L (1, 0)) (L (0, 1))) : Injective L := by
  refine (injective_iff_map_eq_zero L).2 fun q hq => ?_
  have e : q = q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ) := by simp
  rw [e, map_add, map_smul, map_smul] at hq
  simp only [planeArea] at h
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at hq
  have h1 : q.1 * ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) = 0 := by
    linear_combination (L (0, 1)).2 * hq.1 - (L (0, 1)).1 * hq.2
  have h2 : q.2 * ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) = 0 := by
    linear_combination (L (1, 0)).1 * hq.2 - (L (1, 0)).2 * hq.1
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_right h.ne') ((mul_eq_zero.1 h2).resolve_right h.ne')

/-- A smooth map which embeds the square embeds an open square around it, as small as desired. -/
theorem exists_box_embedding {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G)
    (hinj : InjOn G unitSquare)
    (hdet : ∀ q ∈ unitSquare, 0 < planeArea (fderiv ℝ G q (1, 0)) (fderiv ℝ G q (0, 1)))
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hSW : unitSquare ⊆ W) :
    ∃ η > 0, InjOn G (Ioo (-η) (1 + η) ×ˢ Ioo (-η) (1 + η)) ∧
      (∀ q ∈ Ioo (-η) (1 + η) ×ˢ Ioo (-η) (1 + η),
        0 < planeArea (fderiv ℝ G q (1, 0)) (fderiv ℝ G q (0, 1))) ∧
      Ioo (-η) (1 + η) ×ˢ Ioo (-η) (1 + η) ⊆ W := by
  have hS : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hpos : IsOpen {q : ℝ × ℝ | 0 < planeArea (fderiv ℝ G q (1, 0)) (fderiv ℝ G q (0, 1))} := by
    have hc : Continuous fun q => fderiv ℝ G q := hG.continuous_fderiv (by simp)
    exact isOpen_lt continuous_const (by simp only [planeArea]; fun_prop)
  have hloc : ∀ q ∈ unitSquare, ∃ u ∈ 𝓝 q, InjOn G u := fun q hq => by
    have hq' : 0 < planeArea (fderiv ℝ G q (1, 0)) (fderiv ℝ G q (0, 1)) := by
      exact hdet q hq
    have hb : Bijective (fderiv ℝ G q) :=
      ⟨injective_of_planeArea_pos hq', (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ G q).toLinearMap)).1 (injective_of_planeArea_pos hq')⟩
    have hs : HasFDerivAt G
        ((ContinuousLinearEquiv.ofBijective (fderiv ℝ G q)
          (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2) :
            (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q := by
      rw [ContinuousLinearEquiv.coe_ofBijective]
      exact (hG.differentiable (by simp) q).hasFDerivAt
    exact ⟨_, (hG.contDiffAt.toOpenPartialHomeomorph G hs (by simp)).open_source.mem_nhds
      (hG.contDiffAt.mem_toOpenPartialHomeomorph_source hs (by simp)),
      (hG.contDiffAt.toOpenPartialHomeomorph G hs (by simp)).injOn⟩
  obtain ⟨u, hu, hSu, huinj⟩ := hinj.exists_isOpen_superset hS
    (fun q _ => hG.continuous.continuousAt) hloc
  obtain ⟨η, hη, hsub⟩ := hS.exists_thickening_subset_open
    ((hu.inter hpos).inter hW) (subset_inter (subset_inter hSu hdet) hSW)
  have hbox : Ioo (-η) (1 + η) ×ˢ Ioo (-η) (1 + η) ⊆ thickening η unitSquare := by
    rintro q ⟨⟨h1, h2⟩, h3, h4⟩
    refine mem_thickening_iff.2 ⟨(max 0 (min q.1 1), max 0 (min q.2 1)),
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
        le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩
    have key : ∀ x : ℝ, -η < x → x < 1 + η → |x - max 0 (min x 1)| < η := fun x a b => by
      rw [abs_lt]
      rcases le_total x 0 with hx | hx
      · rw [min_eq_left (hx.trans zero_le_one), max_eq_left hx]
        constructor <;> linarith
      rcases le_total x 1 with hx' | hx'
      · rw [min_eq_left hx', max_eq_right hx]
        constructor <;> linarith
      · rw [min_eq_right hx', max_eq_right zero_le_one]
        constructor <;> linarith
    rw [dist_eq_norm, Prod.norm_def]
    exact max_lt (key q.1 h1 h2) (key q.2 h3 h4)
  exact ⟨η, hη, huinj.mono fun q hq => (hsub (hbox hq)).1.1,
    fun q hq => (hsub (hbox hq)).1.2, fun q hq => (hsub (hbox hq)).2⟩

/-- On the square the derivatives of an extension are those of the square. -/
theorem fderiv_eq_of_eqOn_square {G g : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G)
    (hGg : EqOn G g unitSquare) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    fderiv ℝ G q = fderivWithin ℝ g unitSquare q := by
  rw [← fderivWithin_congr hGg (hGg hq),
    ((hG.differentiable (by simp)) q).fderivWithin
      (show UniqueDiffWithinAt ℝ unitSquare q from
        ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq)]

/-- A smoothly embedded square is the restriction of a smooth map which is an embedding of an open
square around it. -/
theorem exists_square_extension {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiffOn ℝ ∞ g unitSquare)
    (hinj : InjOn g unitSquare)
    (hdet : ∀ q ∈ unitSquare, 0 < planeArea (fderivWithin ℝ g unitSquare q (1, 0))
      (fderivWithin ℝ g unitSquare q (0, 1))) :
    ∃ (G : ℝ × ℝ → ℝ × ℝ) (η : ℝ), ContDiff ℝ ∞ G ∧ 0 < η ∧ EqOn G g unitSquare ∧
      InjOn G (Ioo (-η) (1 + η) ×ˢ Ioo (-η) (1 + η)) ∧
      ∀ q ∈ Ioo (-η) (1 + η) ×ˢ Ioo (-η) (1 + η),
        0 < planeArea (fderiv ℝ G q (1, 0)) (fderiv ℝ G q (0, 1)) := by
  obtain ⟨f, hf, hfe⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn
    (fun q : ℝ × ℝ => g (q.1, (q.2 + 1) / 2))
    (hg.comp (by fun_prop) fun q hq => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩)
  set G : ℝ × ℝ → ℝ × ℝ := fun q => f (q.1, 2 * q.2 - 1)
  have hG : ContDiff ℝ ∞ G := hf.comp (by fun_prop)
  have hGg : EqOn G g unitSquare := fun q hq => by
    show f _ = g q
    rw [hfe (q.1, 2 * q.2 - 1) ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩]
    congr 1
    exact Prod.ext rfl (by ring)
  obtain ⟨η, hη, hinj', hdet', -⟩ := exists_box_embedding hG (hinj.congr hGg.symm)
    (fun q hq => by rw [fderiv_eq_of_eqOn_square hG hGg hq]; exact hdet q hq)
    isOpen_univ (subset_univ _)
  exact ⟨G, η, hG, hη, hGg, hinj', hdet'⟩

/-- Three phases run one after the other form one smooth family. -/
def inTurn (F₁ F₂ F₃ : ℝ → ℝ × ℝ → ℝ × ℝ) (v : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  F₁ (Real.smoothTransition (3 * v)) q + F₂ (Real.smoothTransition (3 * v - 1)) q +
    F₃ (Real.smoothTransition (3 * v - 2)) q - F₁ 1 q - F₂ 1 q

/-- At every time the family is one member of one phase, at the time `0` the first, at the time `1`
the last. -/
theorem inTurn_cases {F₁ F₂ F₃ : ℝ → ℝ × ℝ → ℝ × ℝ} (h₁ : ∀ q, F₂ 0 q = F₁ 1 q)
    (h₂ : ∀ q, F₃ 0 q = F₂ 1 q) :
    inTurn F₁ F₂ F₃ 0 = F₁ 0 ∧ inTurn F₁ F₂ F₃ 1 = F₃ 1 ∧
      ∀ v, ∃ u ∈ Icc (0 : ℝ) 1, inTurn F₁ F₂ F₃ v = F₁ u ∨ inTurn F₁ F₂ F₃ v = F₂ u ∨
        inTurn F₁ F₂ F₃ v = F₃ u := by
  have z : ∀ x : ℝ, x ≤ 0 → Real.smoothTransition x = 0 := fun _ h =>
    Real.smoothTransition.zero_of_nonpos h
  have o : ∀ x : ℝ, 1 ≤ x → Real.smoothTransition x = 1 := fun _ h =>
    Real.smoothTransition.one_of_one_le h
  refine ⟨funext fun q => ?_, funext fun q => ?_, fun v => ?_⟩
  · simp only [inTurn, z (3 * 0) (by norm_num), z (3 * 0 - 1) (by norm_num),
      z (3 * 0 - 2) (by norm_num), h₁, h₂]
    abel
  · simp only [inTurn, o (3 * 1) (by norm_num), o (3 * 1 - 1) (by norm_num),
      o (3 * 1 - 2) (by norm_num)]
    abel
  · rcases le_total v (1 / 3) with h | h
    · refine ⟨_, ⟨Real.smoothTransition.nonneg (3 * v), Real.smoothTransition.le_one _⟩,
        .inl (funext fun q => ?_)⟩
      simp only [inTurn, z (3 * v - 1) (by linarith), z (3 * v - 2) (by linarith), h₁, h₂]
      abel
    rcases le_total v (2 / 3) with h' | h'
    · refine ⟨_, ⟨Real.smoothTransition.nonneg (3 * v - 1), Real.smoothTransition.le_one _⟩,
        .inr (.inl (funext fun q => ?_))⟩
      simp only [inTurn, o (3 * v) (by linarith), z (3 * v - 2) (by linarith), h₂]
      abel
    · refine ⟨_, ⟨Real.smoothTransition.nonneg (3 * v - 2), Real.smoothTransition.le_one _⟩,
        .inr (.inr (funext fun q => ?_))⟩
      simp only [inTurn, o (3 * v) (by linarith), o (3 * v - 1) (by linarith)]
      abel

/-- The rotation of the plane by the angle `φ`. -/
def turn (φ : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos φ * w.1 - Real.sin φ * w.2, Real.sin φ * w.1 + Real.cos φ * w.2)

/-- A positive linear map of the plane is a turn after an upper triangular one with positive
diagonal. -/
theorem exists_turn_triangular {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h : 0 < planeArea (L (1, 0)) (L (0, 1))) :
    ∃ φ a b d : ℝ, 0 < a ∧ 0 < d ∧ ∀ w : ℝ × ℝ, L w = turn φ (a * w.1 + b * w.2, d * w.2) := by
  set z : ℂ := ⟨(L (1, 0)).1, (L (1, 0)).2⟩
  have hz : z ≠ 0 := fun e => by
    have e1 : (L (1, 0)).1 = 0 := congrArg Complex.re e
    have e2 : (L (1, 0)).2 = 0 := congrArg Complex.im e
    simp [planeArea, e1, e2] at h
  have ha : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hc : Real.cos z.arg = (L (1, 0)).1 / ‖z‖ := Complex.cos_arg hz
  have hs : Real.sin z.arg = (L (1, 0)).2 / ‖z‖ := Complex.sin_arg z
  have hcs : Real.sin z.arg ^ 2 + Real.cos z.arg ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  refine ⟨z.arg, ‖z‖, Real.cos z.arg * (L (0, 1)).1 + Real.sin z.arg * (L (0, 1)).2,
    -Real.sin z.arg * (L (0, 1)).1 + Real.cos z.arg * (L (0, 1)).2, ha, ?_, fun w => ?_⟩
  · rw [hc, hs]
    have : -((L (1, 0)).2 / ‖z‖) * (L (0, 1)).1 + (L (1, 0)).1 / ‖z‖ * (L (0, 1)).2 =
        planeArea (L (1, 0)) (L (0, 1)) / ‖z‖ := by
      simp only [planeArea]; ring
    rw [this]
    positivity
  · have e : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by simp
    conv_lhs => rw [e, map_add, map_smul, map_smul]
    have e1 : ‖z‖ * Real.cos z.arg = (L (1, 0)).1 := by rw [hc]; field_simp
    have e2 : ‖z‖ * Real.sin z.arg = (L (1, 0)).2 := by rw [hs]; field_simp
    simp only [turn, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    constructor
    · linear_combination -w.1 * e1 - w.2 * (L (0, 1)).1 * hcs
    · linear_combination -w.1 * e2 - w.2 * (L (0, 1)).2 * hcs

/-- A map whose derivatives on a convex open set are near one injective linear map is injective
there, with injective derivatives. -/
theorem injOn_of_fderiv_close {f : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} {m : ℝ}
    (hm : ∀ w, m * ‖w‖ ≤ ‖L w‖) (hm0 : 0 < m) {O : Set (ℝ × ℝ)} (hO : Convex ℝ O)
    (hf : ∀ q ∈ O, DifferentiableAt ℝ f q) (hclose : ∀ q ∈ O, ‖fderiv ℝ f q - L‖ ≤ m / 2) :
    InjOn f O ∧ ∀ q ∈ O, Injective (fderiv ℝ f q) := by
  refine ⟨fun x hx y hy e => ?_, fun q hq => (injective_iff_map_eq_zero _).2 fun w hw => ?_⟩
  · have h := hO.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) hf hclose hx hy
    rw [show f y - f x - L (y - x) = -L (y - x) by rw [e]; abel, norm_neg] at h
    have := hm (y - x)
    have h0 : ‖y - x‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
  · have h : ‖(fderiv ℝ f q - L) w‖ ≤ m / 2 * ‖w‖ :=
      ((fderiv ℝ f q - L).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hclose q hq) (norm_nonneg _))
    rw [sub_apply, hw, zero_sub, norm_neg] at h
    have := hm w
    exact norm_eq_zero.1 (le_antisymm (by nlinarith) (norm_nonneg _))

/-- The points lie alike with respect to the vertical line at `ℓ`. -/
def SameSide (ℓ : ℝ) (x y : ℝ × ℝ) : Prop :=
  (x.1 < ℓ ↔ y.1 < ℓ) ∧ (x.1 = ℓ ↔ y.1 = ℓ)

/-- A point moved towards one which lies alike stays alike. -/
theorem SameSide.add_smul {ℓ : ℝ} {x y : ℝ × ℝ} (h : SameSide ℓ y x) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : SameSide ℓ (x + r • (y - x)) x := by
  have he : (x + r • (y - x)).1 = (1 - r) * x.1 + r * y.1 := by simp; ring
  rw [SameSide, he]
  have hcases : (x.1 < ℓ → (1 - r) * x.1 + r * y.1 < ℓ) ∧
      (ℓ < x.1 → ℓ < (1 - r) * x.1 + r * y.1) ∧
      (x.1 = ℓ → (1 - r) * x.1 + r * y.1 = ℓ) := by
    refine ⟨fun hx => ?_, fun hx => ?_, fun hx => by rw [hx, h.2.2 hx]; ring⟩
    · have := h.1.2 hx
      rcases hr.1.eq_or_lt with e | e
      · rw [← e]; linarith
      · nlinarith [hr.2]
    · have : ℓ < y.1 :=
        lt_of_le_of_ne (not_lt.1 (mt h.1.1 hx.not_gt)) (Ne.symm (mt h.2.1 hx.ne'))
      rcases hr.1.eq_or_lt with e | e
      · rw [← e]; linarith
      · nlinarith [hr.2]
  obtain ⟨c1, c2, c3⟩ := hcases
  rcases lt_trichotomy x.1 ℓ with hx | hx | hx
  · exact ⟨iff_of_true (c1 hx) hx, iff_of_false (c1 hx).ne hx.ne⟩
  · exact ⟨iff_of_false (c3 hx).not_lt hx.not_lt, iff_of_true (c3 hx) hx⟩
  · exact ⟨iff_of_false (c2 hx).not_gt hx.not_gt, iff_of_false (c2 hx).ne' hx.ne'⟩

/-- A family of embeddings of an open set is followed on a compact part by an isotopy supported
where that part moves, fixing a closed set that it avoids and keeping each vertical line and its
sides when the family keeps them. -/
theorem exists_isotopy_of_family {H : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => H z.1 z.2) {O S B V : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hS : IsCompact S) (hSO : S ⊆ O) (hB : IsClosed B) (hV : IsOpen V)
    (hemb : ∀ v, InjOn (H v) O ∧ ∀ q ∈ O, Injective (fderiv ℝ (H v) q))
    (himg : ∀ v, ∀ q ∈ S, H v q ∈ V ∧ H v q ∉ B) :
    ∃ ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), ψ.support ⊆ V ∧
      (∀ u, ∀ x ∈ B, ψ.toFun u x = x) ∧
      (∀ ℓ, (∀ u v, ∀ q ∈ O, SameSide ℓ (H u q) (H v q)) →
        ∀ t x, SameSide ℓ (ψ.toFun t x) x) ∧
      ∀ q ∈ S, ψ.toFun 1 (H 1 q) = H 0 q := by
  set T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (z.1, H z.1 z.2) with hTdef
  have hT : ContDiff ℝ ∞ T := contDiff_fst.prodMk hH
  have hUO : IsOpen (univ ×ˢ O : Set (ℝ × ℝ × ℝ)) := isOpen_univ.prod hO
  have hTinj : InjOn T (univ ×ˢ O) := fun x hx y hy e => by
    obtain ⟨e1, e2⟩ := Prod.mk.injEq _ _ _ _ ▸ e
    exact Prod.ext e1 ((hemb y.1).1 hx.2 hy.2 (by simpa only [e1] using e2))
  have hTbij : ∀ z ∈ univ ×ˢ O, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) T z) := by
    rintro ⟨v, x⟩ hz
    have hdz : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => H z.1 z.2) (v, x) :=
      hH.differentiable (by simp) _
    have hF := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (v, x))).prodMk
      hdz.hasFDerivAt
    rw [mfderiv_eq_fderiv, show fderiv ℝ T (v, x) = _ from hF.fderiv]
    have hker : Injective ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (fderiv ℝ (fun z : ℝ × ℝ × ℝ => H z.1 z.2) (v, x))) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      obtain ⟨s, w⟩ := w
      obtain ⟨h1, h2⟩ : s = 0 ∧ fderiv ℝ (fun z : ℝ × ℝ × ℝ => H z.1 z.2) (v, x) (s, w) = 0 := by
        simpa using hw
      subst h1
      have h3 : HasFDerivAt (H v) ((fderiv ℝ (fun z : ℝ × ℝ × ℝ => H z.1 z.2) (v, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) x :=
        hdz.hasFDerivAt.comp x (hasFDerivAt_prodMk_right v x)
      have h4 : fderiv ℝ (H v) x w = 0 := by rw [h3.fderiv]; simpa using h2
      exact Prod.ext rfl ((injective_iff_map_eq_zero _).1 ((hemb v).2 _ hz.2) _ h4)
    exact ⟨hker, (LinearMap.injective_iff_surjective
      (f := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (fderiv ℝ (fun z : ℝ × ℝ × ℝ => H z.1 z.2) (v, x))).toLinearMap)).1 hker⟩
  have hint : univ ×ˢ O ⊆ 𝓘(ℝ, ℝ × ℝ × ℝ).interior (ℝ × ℝ × ℝ) := fun _ _ =>
    BoundarylessManifold.isInteriorPoint
  have hTO : IsOpen (T '' (univ ×ˢ O)) :=
    (Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv hUO hint
      hT.contMDiff.contMDiffOn hTbij).1
  -- the parameter of a moved point
  set ι : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => (invFunOn T (univ ×ˢ O) z).2 with hιdef
  have hι : ∀ z ∈ T '' (univ ×ˢ O), ι z ∈ O ∧ H z.1 (ι z) = z.2 ∧ ContDiffAt ℝ ∞ ι z := by
    rintro _ ⟨z, hz, rfl⟩
    have h : invFunOn T (univ ×ˢ O) (T z) = z := hTinj.leftInvOn_invFunOn hz
    refine ⟨?_, ?_, ?_⟩
    · simp only [hιdef, h]; exact hz.2
    · simp only [hιdef, h]; rfl
    · exact (Clasper.SupportedIsotopy.contMDiffAt_invFunOn hUO hint hT.contMDiff.contMDiffOn
        hTinj hTbij hz).contDiffAt.snd
  have hιH : ∀ v, ∀ q ∈ O, ι (v, H v q) = q := fun v q hq =>
    congrArg Prod.snd (hTinj.leftInvOn_invFunOn (show (v, q) ∈ univ ×ˢ O from ⟨mem_univ v, hq⟩))
  -- a cut-off on the way of the compact part
  have hC : IsCompact (T '' (Icc (0 : ℝ) 1 ×ˢ S)) :=
    (isCompact_Icc.prod hS).image hT.continuous
  obtain ⟨L₀, hL₀, hCL, hLU⟩ := exists_compact_between hC
    (hTO.inter (isOpen_univ.prod (hV.inter hB.isOpen_compl))) (by
      rintro _ ⟨⟨v, q⟩, ⟨-, hq⟩, rfl⟩
      exact ⟨⟨(v, q), ⟨mem_univ v, hSO hq⟩, rfl⟩, mem_univ v, himg v q hq⟩)
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, ℝ × ℝ × ℝ) (isOpen_interior (s := L₀)).isClosed_compl hC.isClosed
    (disjoint_compl_left_iff_subset.2 hCL)
  have hχs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
  have hχout : ∀ z ∉ L₀, χ z = 0 := fun z hz => hχ0 fun h => hz (interior_subset h)
  set L : Set (ℝ × ℝ) := Prod.snd '' L₀ with hLdef
  have hL : IsCompact L := hL₀.image continuous_snd
  have hLVB : ∀ y ∈ L, y ∈ V ∧ y ∉ B := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hLU hz).2.2
  -- the displacement from one time to another
  set G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
    fun p => χ (p.1.1, p.2) • (H p.1.2 (ι (p.1.1, p.2)) - p.2) with hGdef
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    have hq : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1, p.2)) p :=
      ((contDiff_fst.fst).prodMk contDiff_snd).contDiffAt
    by_cases hp : (p.1.1, p.2) ∈ T '' (univ ×ˢ O)
    · have h1 : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ι (p.1.1, p.2)) p :=
        ContDiffAt.comp p (g := ι) (hι _ hp).2.2 hq
      exact (hχs.contDiffAt.comp p hq).smul ((ContDiffAt.comp p
        (g := fun z : ℝ × ℝ × ℝ => H z.1 z.2) hH.contDiffAt
        (contDiff_fst.snd.contDiffAt.prodMk h1)).sub contDiffAt_snd)
    · refine contDiffAt_const (c := (0 : ℝ × ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hq.continuousAt.preimage_mem_nhds
        (hL₀.isClosed.isOpen_compl.mem_nhds fun h => hp (hLU h).1)] with p' hp'
      simp [hGdef, hχout _ hp']
  have hG0 : ∀ v y, G ((v, v), y) = 0 := fun v y => by
    by_cases h : (v, y) ∈ T '' (univ ×ˢ O)
    · simp [hGdef, (hι _ h).2.1]
    · simp [hGdef, hχout _ fun h' => h (hLU h').1]
  have hGout : ∀ w, ∀ y ∉ L, G (w, y) = 0 := fun w y hy => by
    simp [hGdef, hχout (w.1, y) fun h => hy (mem_image_of_mem Prod.snd h)]
  -- short steps are contractions
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ > 0, ∀ v ∈ Icc (0 : ℝ) 1, ∀ d, |d| < δ → ∀ y,
      ‖fderiv ℝ (fun y => G ((v, v + d), y)) y‖ ≤ 1 / 2 := by
    set D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) with hDdef
    have hD : ∀ w y, fderiv ℝ (fun y => G (w, y)) y = D (w, y) := fun w y =>
      ((hG.differentiable (by simp) (w, y)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right w y)).fderiv
    have hDc : Continuous D := (hG.continuous_fderiv (by simp)).clm_comp continuous_const
    have hev : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ L,
        ‖D ((w.1, w.1 + d), w.2)‖ < 1 / 2 := by
      refine (isCompact_Icc.prod hL).eventually_forall_of_forall_eventually fun w _ => ?_
      refine ((hDc.comp (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
        ((z.2.1, z.2.1 + z.1), z.2.2))).norm.continuousAt).eventually (gt_mem_nhds ?_)
      show ‖D ((w.1, w.1 + 0), w.2)‖ < 1 / 2
      rw [add_zero, ← hD, funext (hG0 w.1)]
      simp
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun v hv d hd y => ?_⟩
    by_cases hy : y ∈ L
    · rw [hD]
      exact (hsub (y := d) (by simpa using hd) (v, y) ⟨hv, hy⟩).le
    · have : (fun y => G ((v, v + d), y)) =ᶠ[𝓝 y] fun _ => (0 : ℝ × ℝ) := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hy] with z hz using hGout _ z hz
      rw [this.fderiv_eq]
      simp
  -- one step after the other
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0 : ℝ) < n := (div_pos one_pos hδ).trans hn
  set τ : ℕ → ℝ := fun i => 1 - (i : ℝ) / n with hτ
  have hτI : ∀ i ≤ n, τ i ∈ Icc (0 : ℝ) 1 := fun i hi => by
    have h1 : (i : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hi)
    have h2 : (0 : ℝ) ≤ i / n := by positivity
    exact ⟨by simp [hτ]; linarith, by simp [hτ]; linarith⟩
  have key : ∀ i ≤ n, ∃ ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), ψ.support ⊆ V ∧
      (∀ u, ∀ x ∈ B, ψ.toFun u x = x) ∧
      (∀ ℓ, (∀ u v, ∀ q ∈ O, SameSide ℓ (H u q) (H v q)) →
        ∀ t x, SameSide ℓ (ψ.toFun t x) x) ∧
      ∀ q ∈ S, ψ.toFun 1 (H 1 q) = H (τ i) q := by
    intro i hi
    induction i with
    | zero =>
      exact ⟨Clasper.SupportedIsotopy.refl, empty_subset _, fun _ _ _ => rfl,
        fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩, fun q _ => by simp [hτ]; rfl⟩
    | succ i ih =>
      obtain ⟨ψ, hψV, hψB, hψℓ, hψ⟩ := ih (Nat.le_of_succ_le hi)
      set v := τ i
      set d : ℝ → ℝ := fun t => Real.smoothTransition t * (-1 / n) with hd
      have hdδ : ∀ t, |d t| < δ := fun t => by
        rw [hd, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t), abs_div, abs_neg, abs_one,
          Nat.abs_cast]
        refine (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one t)).trans_lt ?_
        rw [div_lt_iff₀ hn0, ← div_lt_iff₀' hδ]
        exact hn
      have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G ((v, v + d p.1), p.2) :=
        hG.comp ((contDiff_const.prodMk (contDiff_const.add ((Real.smoothTransition.contDiff.comp
          contDiff_fst).mul contDiff_const))).prodMk contDiff_snd)
      obtain ⟨φ, hφS, hφ⟩ := Clasper.SupportedIsotopy.exists_ofDisplacement hg hL
        (fun x => by simp [hd, Real.smoothTransition.zero_of_nonpos le_rfl, hG0])
        (fun t x hx => hGout _ x hx) fun t x => hδD v (hτI i (Nat.le_of_succ_le hi)) _ (hdδ t) x
      refine ⟨ψ.trans φ, union_subset hψV (hφS ▸ fun y hy => (hLVB y hy).1), fun u x hx => ?_,
        fun ℓ hℓ t x => ?_, fun q hq => ?_⟩
      · rw [Clasper.SupportedIsotopy.trans_toFun, hψB u x hx, hφ,
          hGout _ x fun h => (hLVB x h).2 hx, add_zero]
      · rw [Clasper.SupportedIsotopy.trans_toFun]
        set x' := ψ.toFun t x
        suffices h : SameSide ℓ (φ.toFun t x') x' from
          ⟨h.1.trans (hψℓ ℓ hℓ t x).1, h.2.trans (hψℓ ℓ hℓ t x).2⟩
        rw [hφ]
        by_cases h : (v, x') ∈ T '' (univ ×ˢ O)
        · obtain ⟨hO', he, -⟩ := hι _ h
          refine SameSide.add_smul ?_ (hχI _)
          have := hℓ (v + d t) v _ hO'
          rwa [show H v (ι (v, x')) = x' from he] at this
        · simp [hGdef, hχout _ fun h' => h (hLU h').1, SameSide]
      · rw [Clasper.SupportedIsotopy.trans_toFun, hψ q hq, hφ]
        have h1 : χ (v, H v q) = 1 :=
          hχ1 ⟨(v, q), ⟨hτI i (Nat.le_of_succ_le hi), hq⟩, rfl⟩
        have h2 : v + d 1 = τ (i + 1) := by
          simp [hd, hτ, v, Real.smoothTransition.one_of_one_le le_rfl]
          ring
        simp [hGdef, h1, h2, hιH v q (hSO hq)]
  obtain ⟨ψ, h1, h2, h3, h4⟩ := key n le_rfl
  exact ⟨ψ, h1, h2, h3, fun q hq => by rw [h4 q hq]; simp [hτ, hn0.ne']⟩

/-- The linear map with the given images of the unit vectors. -/
def imageMap (v w : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w

/-- The images of a vector. -/
theorem imageMap_apply (v w q : ℝ × ℝ) : imageMap v w q = q.1 • v + q.2 • w := rfl

/-- The linear map is smooth in the images. -/
theorem contDiff_imageMap {f g : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun u => imageMap (f u) (g u) :=
  ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (ℝ × ℝ)
    (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp hf).add
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (ℝ × ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp hg)

/-- **A square is scaled at an inner point.**  A square embedded with its neighbourhood is carried,
by an isotopy supported in an open set around it which fixes a closed set off it, onto an upright
copy of itself inside it, scaled at the image of an inner point by a factor as small as desired.
The motion goes through a given path from the identity to the derivative at that point, and keeps
the vertical through its image, with its sides, if the square and the path do. -/
theorem exists_isotopy_scaled {G : ℝ × ℝ → ℝ × ℝ} {η : ℝ} (hG : ContDiff ℝ ∞ G) (hη : 0 < η)
    (hGinj : InjOn G (Ioo (-η) (1 + η) ×ˢ Ioo (-η) (1 + η)))
    (hGdet : ∀ q ∈ Ioo (-η) (1 + η) ×ˢ Ioo (-η) (1 + η),
      0 < planeArea (fderiv ℝ G q (1, 0)) (fderiv ℝ G q (0, 1)))
    {c : ℝ × ℝ} (hcS : c ∈ interior unitSquare) {P : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hP : ContDiff ℝ ∞ P) (hP0 : ∀ w, P 0 w = w) (hP1 : P 1 = fderiv ℝ G c)
    (hPinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective (P u)) {B V : Set (ℝ × ℝ)} (hB : IsClosed B)
    (hV : IsOpen V) (hGV : G '' unitSquare ⊆ V) (hGB : Disjoint (G '' unitSquare) B) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (lam : ℝ), 0 < lam ∧ lam ≤ δ ∧
      ψ.support ⊆ V ∧ (∀ u, ∀ x ∈ B, ψ.toFun u x = x) ∧
      Icc ((G c).1 - lam * c.1) ((G c).1 + lam * (1 - c.1)) ×ˢ
        Icc ((G c).2 - lam * c.2) ((G c).2 + lam * (1 - c.2)) ⊆ G '' unitSquare ∧
      (∀ q ∈ unitSquare, ψ.toFun 1 (G q) = G c + lam • (q - c)) ∧
      ((∀ q ∈ Ioo (-η) (1 + η) ×ˢ Ioo (-η) (1 + η),
          ((G q).1 < (G c).1 ↔ q.1 < c.1) ∧ ((G q).1 = (G c).1 ↔ q.1 = c.1)) →
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ w, ((P u w).1 < 0 ↔ w.1 < 0) ∧ ((P u w).1 = 0 ↔ w.1 = 0)) →
        ∀ t x, SameSide (G c).1 (ψ.toFun t x) x) := by
  set O : Set (ℝ × ℝ) := Ioo (-η) (1 + η) ×ˢ Ioo (-η) (1 + η) with hOdef
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hOc : Convex ℝ O := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hSO : unitSquare ⊆ O := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hcS' : c ∈ unitSquare := interior_subset hcS
  have hcO : c ∈ O := hSO hcS'
  set p := G c with hp
  set Lin := fderiv ℝ G c with hLindef
  have hLin : Injective Lin := injective_of_planeArea_pos (hGdet c hcO)
  obtain ⟨K, hK, hKa⟩ := Lin.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hLin)
  have hlow : ∀ w, (K : ℝ)⁻¹ * ‖w‖ ≤ ‖Lin w‖ := fun w => by
    have := hKa.le_mul_dist w 0
    rw [map_zero, dist_zero_right, dist_zero_right] at this
    rw [inv_mul_le_iff₀ (NNReal.coe_pos.2 hK)]
    exact this
  have hm : (0 : ℝ) < (K : ℝ)⁻¹ := inv_pos.2 (NNReal.coe_pos.2 hK)
  -- the scale
  have hpV : p ∈ V ∩ Bᶜ := ⟨hGV (mem_image_of_mem G hcS'),
    hGB.notMem_of_mem_left (mem_image_of_mem G hcS')⟩
  obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 (hV.inter hB.isOpen_compl) p hpV
  have hGopen : G '' interior unitSquare ∈ 𝓝 p := by
    have hb : Bijective Lin :=
      ⟨hLin, (LinearMap.injective_iff_surjective (f := Lin.toLinearMap)).1 hLin⟩
    have h1 : (𝓝 c).map G = 𝓝 p :=
      HasStrictFDerivAt.map_nhds_eq_of_surj
        (hG.contDiffAt.hasStrictFDerivAt (by simp)) (LinearMap.range_eq_top.2 hb.2)
    rw [← h1]
    exact image_mem_map (isOpen_interior.mem_nhds hcS)
  obtain ⟨τ, hτ, hτsub⟩ := Metric.mem_nhds_iff.1 hGopen
  have hnear : ∀ᶠ z in 𝓝 c, ‖fderiv ℝ G z - Lin‖ ≤ (K : ℝ)⁻¹ / 2 ∧ dist (G z) p < ρ / 2 := by
    have h1 : ContinuousAt (fun z => ‖fderiv ℝ G z - Lin‖) c :=
      (((hG.continuous_fderiv (by simp)).sub continuous_const).norm).continuousAt
    refine (h1.eventually (Iic_mem_nhds ?_)).and
      (hG.continuous.continuousAt.eventually (ball_mem_nhds _ (half_pos hρ)))
    show ‖Lin - Lin‖ < (K : ℝ)⁻¹ / 2
    rw [sub_self, norm_zero]
    positivity
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hnear
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hP.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨lam, hlam0, hlamδ, hlamε, hlamρ, hlamτ, hlam1⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ≤ δ ∧
      lam * (1 + 2 * η) < ε ∧ lam * M < ρ / 2 ∧ lam < τ ∧ lam ≤ 1 := by
    have h := Filter.Eventually.and (Iic_mem_nhds hδ)
      ((((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul (1 + 2 * η))
      ).eventually (gt_mem_nhds hε)).and
      ((((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul M)
      ).eventually (gt_mem_nhds (half_pos hρ))).and
      ((gt_mem_nhds hτ).and (Iic_mem_nhds zero_lt_one))))
    obtain ⟨lam, ⟨h0', h1, h2, h3, h4⟩, h0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ))).exists
    exact ⟨lam, h0, h0', h1, h2, h3, h4⟩
  -- the phases
  let F₁ : ℝ → ℝ × ℝ → ℝ × ℝ := fun u q => p + lam • P u (q - c)
  let F₂ : ℝ → ℝ × ℝ → ℝ × ℝ := fun u q =>
    (1 - u) • (p + lam • Lin (q - c)) + u • G (c + lam • (q - c))
  let F₃ : ℝ → ℝ × ℝ → ℝ × ℝ := fun u q => G (c + ((1 - u) * lam + u) • (q - c))
  have h₁ : ∀ q, F₂ 0 q = F₁ 1 q := fun q => by simp [F₁, F₂, hP1, hLindef]
  have h₂ : ∀ q, F₃ 0 q = F₂ 1 q := fun q => by simp [F₂, F₃]
  obtain ⟨hH0, hH1, hHcases⟩ := inTurn_cases h₁ h₂
  set H := inTurn F₁ F₂ F₃
  have hscale : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ O, c + s • (q - c) ∈ O := fun s hs q hq =>
    hOc.add_smul_sub_mem hcO hq hs
  have hnorm : ∀ q ∈ O, ‖q - c‖ ≤ 1 + η := fun q hq => by
    simp only [hOdef, mem_prod, mem_Ioo] at hq
    rw [Prod.norm_def]
    refine max_le ?_ ?_ <;> simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_le] <;>
      constructor <;> linarith [hcS'.1.1, hcS'.1.2, hcS'.2.1, hcS'.2.2]
  have hgood : ∀ q ∈ O, ‖fderiv ℝ G (c + lam • (q - c)) - Lin‖ ≤ (K : ℝ)⁻¹ / 2 ∧
      dist (G (c + lam • (q - c))) p < ρ / 2 := fun q hq => by
    refine hεsub ?_
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hlam0.le]
    refine lt_of_le_of_lt ?_ hlamε
    exact mul_le_mul_of_nonneg_left ((hnorm q hq).trans (by linarith)) hlam0.le
  -- every member is an embedding of the box
  have hemb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ F ∈ ({F₁ u, F₂ u, F₃ u} : Set (ℝ × ℝ → ℝ × ℝ)),
      InjOn F O ∧ ∀ q ∈ O, Injective (fderiv ℝ F q) := by
    intro u hu F hF
    rcases hF with rfl | rfl | rfl
    · refine ⟨fun x _ y _ e => ?_, fun q _ => ?_⟩
      · exact sub_left_injective (hPinj u hu (smul_right_injective _ hlam0.ne' (add_left_cancel e)))
      · have hd : HasFDerivAt (F₁ u) (lam • P u) q :=
          ((((P u).hasFDerivAt).comp q ((hasFDerivAt_id q).sub_const c)).const_smul lam).const_add p
        rw [hd.fderiv]
        exact fun x y e => hPinj u hu (smul_right_injective _ hlam0.ne' e)
    · have hd : ∀ q, HasFDerivAt (F₂ u)
          ((1 - u) • lam • Lin + u • lam • fderiv ℝ G (c + lam • (q - c))) q := fun q => by
        have h1 : HasFDerivAt (fun q : ℝ × ℝ => c + lam • (q - c))
            (lam • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
          ((hasFDerivAt_id q).sub_const c).const_smul lam |>.const_add c
        have h2 := ((hG.differentiable (by simp) _).hasFDerivAt.comp q h1).const_smul u
        have h3 : HasFDerivAt (fun q : ℝ × ℝ => (1 - u) • (p + lam • Lin (q - c)))
            ((1 - u) • lam • Lin) q :=
          (((Lin.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const c)).const_smul lam).const_add
            p).const_smul (1 - u)
        refine (h3.add h2).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun w => ?_
        simp
      refine injOn_of_fderiv_close (L := lam • Lin) (m := lam * (K : ℝ)⁻¹) (fun w => ?_)
        (mul_pos hlam0 hm) hOc (fun q _ => (hd q).differentiableAt) fun q hq => ?_
      · rw [smul_apply, norm_smul, Real.norm_of_nonneg hlam0.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hlow w) hlam0.le
      · rw [(hd q).fderiv,
          show (1 - u) • lam • Lin + u • lam • fderiv ℝ G (c + lam • (q - c)) - lam • Lin =
            (u * lam) • (fderiv ℝ G (c + lam • (q - c)) - Lin) by module,
          norm_smul, Real.norm_of_nonneg (mul_nonneg hu.1 hlam0.le), mul_div_assoc]
        exact mul_le_mul (mul_le_of_le_one_left hlam0.le hu.2) (hgood q hq).1 (norm_nonneg _)
          hlam0.le
    · set s := (1 - u) * lam + u
      have hs : 0 < s := by rcases hu.1.eq_or_lt with e | e <;> nlinarith [hu.2]
      have hs1 : s ≤ 1 := by nlinarith [hu.1, hu.2]
      refine ⟨fun x hx y hy e => ?_, fun q hq => ?_⟩
      · have := hGinj (hscale s ⟨hs.le, hs1⟩ x hx) (hscale s ⟨hs.le, hs1⟩ y hy) e
        exact sub_left_injective (smul_right_injective _ hs.ne' (add_left_cancel this))
      · have h1 : HasFDerivAt (fun q : ℝ × ℝ => c + s • (q - c))
            (s • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
          ((hasFDerivAt_id q).sub_const c).const_smul s |>.const_add c
        have h2 : HasFDerivAt (F₃ u) ((fderiv ℝ G (c + s • (q - c))).comp
            (s • ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
          (hG.differentiable (by simp) _).hasFDerivAt.comp q h1
        rw [h2.fderiv]
        exact fun x y e => smul_right_injective _ hs.ne'
          (injective_of_planeArea_pos (hGdet _ (hscale s ⟨hs.le, hs1⟩ q hq)) e)
  have hHemb : ∀ v, InjOn (H v) O ∧ ∀ q ∈ O, Injective (fderiv ℝ (H v) q) := fun v => by
    obtain ⟨u, hu, e | e | e⟩ := hHcases v <;> rw [e] <;> exact hemb u hu _ (by simp)
  -- the images stay off `B` and in `V`
  have himg : ∀ v, ∀ q ∈ unitSquare, H v q ∈ V ∧ H v q ∉ B := by
    intro v q hq
    have hqc : ‖q - c‖ ≤ 1 := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_ <;> simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_le] <;>
        constructor <;>
        linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2, hcS'.1.1, hcS'.1.2, hcS'.2.1, hcS'.2.2]
    have hsmall : ∀ u ∈ Icc (0 : ℝ) 1, lam * ‖P u (q - c)‖ < ρ / 2 := fun u hu => by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hlam0.le) hlamρ
      refine ((P u).le_opNorm _).trans ?_
      exact (mul_le_mul (hM u hu) hqc (norm_nonneg _) hM0).trans (mul_one M).le
    have hball : ∀ x, dist x p < ρ → x ∈ V ∧ x ∉ B := fun x hx => hρV hx
    obtain ⟨u, hu, e | e | e⟩ := hHcases v <;> rw [e]
    · refine hball _ ?_
      simp only [F₁, dist_self_add_left, norm_smul, Real.norm_of_nonneg hlam0.le]
      linarith [hsmall u hu]
    · refine hball _ ?_
      have h2 := (hgood q (hSO hq)).2
      have h3 : lam * ‖Lin (q - c)‖ < ρ / 2 := hP1 ▸ hsmall 1 (right_mem_Icc.2 zero_le_one)
      rw [dist_eq_norm] at h2 ⊢
      simp only [F₂]
      rw [show (1 - u) • (p + lam • Lin (q - c)) + u • G (c + lam • (q - c)) - p =
        (1 - u) • (lam • Lin (q - c)) + u • (G (c + lam • (q - c)) - p) by module]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2),
        Real.norm_of_nonneg hlam0.le, Real.norm_of_nonneg hu.1]
      have k1 := mul_le_of_le_one_left (mul_nonneg hlam0.le (norm_nonneg (Lin (q - c))))
        (sub_le_self 1 hu.1)
      have k2 := mul_le_of_le_one_left (norm_nonneg (G (c + lam • (q - c)) - p)) hu.2
      linarith
    · have hs : (1 - u) * lam + u ∈ Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
      have hS : c + ((1 - u) * lam + u) • (q - c) ∈ unitSquare :=
        ((convex_Icc _ _).prod (convex_Icc _ _)).add_smul_sub_mem hcS' hq hs
      exact ⟨hGV (mem_image_of_mem G hS), hGB.notMem_of_mem_left (mem_image_of_mem G hS)⟩
  have hHc : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => H z.1 z.2 := by
    have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have hFs : ∀ {τ : ℝ → ℝ}, ContDiff ℝ ∞ τ →
        ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => F₁ (τ z.1) z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => F₂ (τ z.1) z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => F₃ (τ z.1) z.2) := fun {τ} hτ' => by
      simp only [F₁, F₂, F₃]
      refine ⟨contDiff_const.add (((hP.comp (hτ'.comp contDiff_fst)).clm_apply
        (contDiff_snd.sub contDiff_const)).const_smul lam), ?_, ?_⟩ <;> fun_prop
    exact ((((hFs (hst.comp (contDiff_const.mul contDiff_id))).1.add
      (hFs (hst.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).2.1).add
      (hFs (hst.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).2.2).sub
      (hFs contDiff_const).1).sub (hFs contDiff_const).2.1
  obtain ⟨ψ, hψV, hψB, hψℓ, hψ⟩ := exists_isotopy_of_family hHc hO
    (isCompact_Icc.prod isCompact_Icc) hSO hB hV hHemb himg
  refine ⟨ψ, lam, hlam0, hlamδ, hψV, hψB, ?_, fun q hq => ?_, fun hside hPside => hψℓ p.1 ?_⟩
  · rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    have k : ∀ a : ℝ, a ∈ Icc (0 : ℝ) 1 → 0 ≤ lam * a ∧ lam * a ≤ lam := fun a ha =>
      ⟨mul_nonneg hlam0.le ha.1, mul_le_of_le_one_right hlam0.le ha.2⟩
    obtain ⟨k1, k1'⟩ := k c.1 hcS'.1
    obtain ⟨k2, k2'⟩ := k c.2 hcS'.2
    obtain ⟨k3, k3'⟩ := k (1 - c.1) ⟨by linarith [hcS'.1.2], by linarith [hcS'.1.1]⟩
    obtain ⟨k4, k4'⟩ := k (1 - c.2) ⟨by linarith [hcS'.2.2], by linarith [hcS'.2.1]⟩
    have hx : x ∈ ball p τ := by
      rw [mem_ball, dist_eq_norm, Prod.norm_def]
      refine max_lt ?_ ?_ <;> simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_lt] <;>
        constructor <;> linarith
    exact image_mono interior_subset (hτsub hx)
  · have e' : H 1 q = G q := by simp [hH1, F₃]
    rw [← e', hψ q hq, hH0]
    simp [F₁, hP0]
  -- the family keeps the sides
  intro u v q hq
  have key : ∀ w, ((H w q).1 < p.1 ↔ q.1 < c.1) ∧ ((H w q).1 = p.1 ↔ q.1 = c.1) := by
    intro w
    have hlin : ∀ u ∈ Icc (0 : ℝ) 1, ((p + lam • P u (q - c)).1 < p.1 ↔ q.1 < c.1) ∧
        ((p + lam • P u (q - c)).1 = p.1 ↔ q.1 = c.1) := fun u hu => by
      obtain ⟨a1, a2⟩ := hPside u hu (q - c)
      simp only [Prod.fst_sub, sub_neg, sub_eq_zero] at a1 a2
      rw [← a1, ← a2, Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_lt_iff_neg_left, add_eq_left]
      exact ⟨smul_neg_iff_of_pos_left hlam0, smul_eq_zero_iff_right hlam0.ne'⟩
    have hG' : ∀ s ∈ Ioc (0 : ℝ) 1, ((G (c + s • (q - c))).1 < p.1 ↔ q.1 < c.1) ∧
        ((G (c + s • (q - c))).1 = p.1 ↔ q.1 = c.1) := fun s hs => by
      obtain ⟨a1, a2⟩ := hside _ (hscale s ⟨hs.1.le, hs.2⟩ q hq)
      rw [a1, a2]
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      exact ⟨⟨fun h => by nlinarith [hs.1], fun h => by nlinarith [hs.1]⟩,
        ⟨fun h => by nlinarith [hs.1], fun h => by rw [h]; ring⟩⟩
    obtain ⟨u, hu, e | e | e⟩ := hHcases w <;> rw [e]
    · exact hlin u hu
    · obtain ⟨a1, a2⟩ := hlin 1 (right_mem_Icc.2 zero_le_one)
      rw [hP1] at a1 a2
      obtain ⟨b1, b2⟩ := hG' lam ⟨hlam0, hlam1⟩
      simp only [F₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at a1 a2 ⊢
      rcases lt_trichotomy q.1 c.1 with h | h | h
      · have := a1.2 h
        have := b1.2 h
        have : (1 - u) * (p.1 + lam * (Lin (q - c)).1) +
            u * (G (c + lam • (q - c))).1 < p.1 := by
          rcases hu.1.eq_or_lt with e | e
          · subst e; linarith
          · nlinarith [hu.2]
        exact ⟨iff_of_true this h, iff_of_false this.ne h.ne⟩
      · rw [a2.2 h, b2.2 h]
        exact ⟨iff_of_false (by linarith) h.not_lt, iff_of_true (by ring) h⟩
      · have := lt_of_le_of_ne (not_lt.1 (mt a1.1 h.not_gt)) (Ne.symm (mt a2.1 h.ne'))
        have := lt_of_le_of_ne (not_lt.1 (mt b1.1 h.not_gt)) (Ne.symm (mt b2.1 h.ne'))
        have : p.1 < (1 - u) * (p.1 + lam * (Lin (q - c)).1) +
            u * (G (c + lam • (q - c))).1 := by
          rcases hu.1.eq_or_lt with e | e
          · subst e; linarith
          · nlinarith [hu.2]
        exact ⟨iff_of_false this.not_gt h.not_gt, iff_of_false this.ne' h.ne'⟩
    · exact hG' _ ⟨by rcases hu.1.eq_or_lt with e | e <;> nlinarith [hu.2],
        by nlinarith [hu.1, hu.2]⟩
  exact ⟨(key u).1.trans (key v).1.symm, (key u).2.trans (key v).2.symm⟩

/-- **A square is straightened.**  A positively embedded square inside an open set is carried, by
an isotopy supported there which fixes a closed set off the square, onto an upright rectangle
inside the square, its parameters becoming affine. -/
theorem exists_isotopy_upright {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiffOn ℝ ∞ g unitSquare)
    (hinj : InjOn g unitSquare)
    (hdet : ∀ q ∈ unitSquare, 0 < planeArea (fderivWithin ℝ g unitSquare q (1, 0))
      (fderivWithin ℝ g unitSquare q (0, 1)))
    {B V : Set (ℝ × ℝ)} (hB : IsClosed B) (hV : IsOpen V) (hgV : g '' unitSquare ⊆ V)
    (hgB : Disjoint (g '' unitSquare) B) :
    ∃ (ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (l r b t : ℝ), ψ.support ⊆ V ∧
      (∀ u, ∀ x ∈ B, ψ.toFun u x = x) ∧ l < r ∧ b < t ∧ Icc l r ×ˢ Icc b t ⊆ g '' unitSquare ∧
      ∀ q ∈ unitSquare, ψ.toFun 1 (g q) = (l + (r - l) * q.1, b + (t - b) * q.2) := by
  obtain ⟨G, η, hG, hη, hGg, hGinj, hGdet⟩ := exists_square_extension hg hinj hdet
  set c : ℝ × ℝ := (1 / 2, 1 / 2) with hc
  have hcS : c ∈ interior unitSquare := by
    rw [unitSquare, interior_prod_eq, interior_Icc]
    simp only [hc, mem_prod, mem_Ioo]
    norm_num
  obtain ⟨φ, a, b, d, ha, hd, htri⟩ := exists_turn_triangular (hGdet c
    (by simp only [hc, mem_prod, mem_Ioo]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith))
  set P : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun u =>
    imageMap (turn (u * φ) ((1 - u) + u * a, 0)) (turn (u * φ) (u * b, (1 - u) + u * d)) with hP
  have hPc : ContDiff ℝ ∞ P := contDiff_imageMap (by simp only [turn]; fun_prop)
    (by simp only [turn]; fun_prop)
  have hgsq : G '' unitSquare = g '' unitSquare := image_congr hGg
  obtain ⟨ψ, lam, hlam, -, hψV, hψB, hrect, hψ, -⟩ := exists_isotopy_scaled hG hη hGinj hGdet hcS
    hPc (fun w => by simp [hP, turn, imageMap_apply])
    (ContinuousLinearMap.ext fun w => by
      simp only [hP, imageMap_apply, htri, turn, one_mul, sub_self, zero_add]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring)
    (fun u hu => injective_of_planeArea_pos (by
      have hpa : 0 < (1 - u) + u * a := by rcases hu.1.eq_or_lt with e | e <;> nlinarith [hu.2]
      have hpd : 0 < (1 - u) + u * d := by rcases hu.1.eq_or_lt with e | e <;> nlinarith [hu.2]
      simp only [planeArea, hP, imageMap_apply, turn, one_smul, zero_smul, add_zero, zero_add,
        mul_zero, sub_zero]
      nlinarith [Real.sin_sq_add_cos_sq (u * φ), mul_pos hpa hpd]))
    hB hV (hgsq ▸ hgV) (hgsq ▸ hgB) zero_lt_one
  refine ⟨ψ, (G c).1 - lam * c.1, (G c).1 + lam * (1 - c.1), (G c).2 - lam * c.2,
    (G c).2 + lam * (1 - c.2), hψV, hψB, by nlinarith, by nlinarith, hgsq ▸ hrect,
    fun q hq => ?_⟩
  rw [← hGg hq, hψ q hq]
  ext <;> simp <;> ring

end DefectTQFT.FRS

end
