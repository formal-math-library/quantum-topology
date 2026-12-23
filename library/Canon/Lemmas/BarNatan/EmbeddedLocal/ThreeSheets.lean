/-
The relation `4Tu` for three sheets of a surface.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.ArchHandle
import Canon.Lemmas.BarNatan.EmbeddedLocal.FourTubeWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.MovingLines
import Canon.Lemmas.BarNatan.EmbeddedLocal.SheetBox
import Canon.Lemmas.BarNatan.EmbeddedLocal.TeeMap

/-!
# The relation `4Tu` with three sheets

In a window, let a surface consist of the two planes `re z = 1` and `re z = 2` above the plane
`im z = 0`, and of the plane `im z = 0` near the point `3 / 2`.  A line from the first plane to the
third one and a line from there to the second one have together the line sum of a line above the
third plane from the first one to the second one.

## Main results

* `RefinedNotions.EmbeddedLocal.TubeTheory.lineSum_eq_add_of_tee`: the relation.
-/

open Set Function Filter Metric Topology FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {F f f' : ℂ × ℝ → ℂ × ℝ} {m m' : ℕ} {a b κ : ℝ}

/-- Two sheets, the planes `re z = 1` and `re z = 2`, above a third one, the plane `im z = 0`. -/
structure IsTee (κ : ℝ) (S : Set (ℂ × ℝ)) : Prop where
  above : ∀ q : ℂ × ℝ, 0 < q.1.im → q.1.im ≤ 1 → |q.2| ≤ 1 → (q ∈ S ↔ q.1.re = 1 ∨ q.1.re = 2)
  beneath : ∀ q : ℂ × ℝ, |q.1.re - 3 / 2| ≤ κ → |q.1.im| ≤ 1 → |q.2| ≤ 1 → (q ∈ S ↔ q.1.im = 0)

/-- The window along a curve in a window. -/
theorem CrossesAt.image (hF : IsWindow Ω F) {v q : ℂ × ℝ} (h : CrossesAt (F ⁻¹' U) v q) :
    CrossesAt U (fderiv ℝ F q v) (F q) := by
  obtain ⟨V, g, hV, hqV, hg, hgU, hd⟩ := h
  obtain ⟨hro, G, hG, hGF, -⟩ := hF.exists_inverse
  have hV' : IsOpen (range F ∩ G ⁻¹' V) := hG.continuousOn.isOpen_inter_preimage hro hV
  have hqV' : F q ∈ range F ∩ G ⁻¹' V := ⟨mem_range_self q, by rwa [mem_preimage, hGF]⟩
  have hgG : ContDiffOn ℝ ∞ (g ∘ G) (range F ∩ G ⁻¹' V) :=
    hg.comp (hG.mono inter_subset_left) fun p hp => hp.2
  refine ⟨_, g ∘ G, hV', hqV', hgG, ?_, ?_⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    rw [mem_preimage, hGF] at hx
    rw [comp_apply, hGF, ← hgU x hx, mem_preimage]
  · have h1 := (((hgG.contDiffAt (hV'.mem_nhds hqV')).differentiableAt (by simp)).hasFDerivAt.comp q
      (hF.contDiff.differentiable (by simp) q).hasFDerivAt).fderiv
    rw [show (g ∘ G) ∘ F = g from funext fun x => congrArg g (hGF x)] at h1
    rwa [h1] at hd

/-- The window along a curve in a window. -/
theorem AlongOn.image (hF : IsWindow Ω F) {γ : ℝ → ℂ × ℝ} (h : AlongOn univ (F ⁻¹' U) γ a b f m) :
    AlongOn Ω U (fun t => F (γ t)) a b (F ∘ f) m := by
  obtain ⟨φ, hφ, h1, hm, hf⟩ := h.exists_param
  refine ⟨ComparisonTheorems.WehrliEmbedded.isWindow_comp h.isWindow isOpen_univ hF.contDiff.contDiffOn
    hF.injective.injOn (fun q _ => hF.bijective_fderiv q) fun q _ => hF.range_subset ⟨q, rfl⟩,
    h.preimage_eq, φ, hφ, h1, hm, ?_⟩
  filter_upwards [hf] with x hx using congrArg F hx

/-- The vectors that cross a tee. -/
theorem IsTee.crossesAt {S : Set (ℂ × ℝ)} (hS : IsTee κ S) {z v : ℂ} (hz : ((z, 0) : ℂ × ℝ) ∈ S)
    (h : (0 < z.im ∧ z.im < 1 ∧ v.re ≠ 0) ∨ (z.im = 0 ∧ |z.re - 3 / 2| < κ ∧ v.im ≠ 0)) :
    CrossesAt S (v, 0) (z, 0) := by
  have hre : Continuous fun q : ℂ × ℝ => q.1.re := Complex.continuous_re.comp continuous_fst
  have him : Continuous fun q : ℂ × ℝ => q.1.im := Complex.continuous_im.comp continuous_fst
  let R : ℂ × ℝ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let J : ℂ × ℝ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  rcases h with ⟨h0, h1, hv⟩ | ⟨h0, h1, hv⟩
  · refine ⟨{q | q.1.im ∈ Ioo (0 : ℝ) 1 ∧ |q.2| < 1}, fun q => (R q - 1) * (R q - 2),
      (isOpen_Ioo.preimage him).inter (isOpen_lt continuous_snd.abs continuous_const),
      ⟨⟨h0, h1⟩, by simp⟩,
      ((R.contDiff.sub contDiff_const).mul (R.contDiff.sub contDiff_const)).contDiffOn,
      fun q hq => ?_, ?_⟩
    · rw [hS.above q hq.1.1 hq.1.2.le hq.2.le, mul_eq_zero, sub_eq_zero, sub_eq_zero]
      rfl
    · have h2 : fderiv ℝ (fun q => (R q - 1) * (R q - 2)) (z, 0) =
          (z.re - 1) • R + (z.re - 2) • R := (((R.hasFDerivAt (x := (z, 0))).sub_const 1).mul
        ((R.hasFDerivAt (x := (z, 0))).sub_const 2)).fderiv
      have h3 : fderiv ℝ (fun q => (R q - 1) * (R q - 2)) (z, 0) (v, 0) =
          (z.re - 1) * v.re + (z.re - 2) * v.re := by rw [h2]; rfl
      have h4 : z.re = 1 ∨ z.re = 2 := (hS.above (z, 0) h0 h1.le (by simp)).1 hz
      rw [h3]
      rcases h4 with h4 | h4 <;> norm_num [h4, hv]
  · refine ⟨{q | |q.1.re - 3 / 2| < κ ∧ |q.1.im| < 1 ∧ |q.2| < 1}, J, ?_,
      ⟨h1, by simp [h0], by simp⟩, J.contDiff.contDiffOn,
      fun q hq => hS.beneath q hq.1.le hq.2.1.le hq.2.2.le, ?_⟩
    · exact (isOpen_lt (hre.sub continuous_const).abs continuous_const).inter
        ((isOpen_lt him.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const))
    · rw [J.fderiv]
      exact hv

variable {V : Type*} [AddCommGroup V] {c c' : ℝ → ℂ}

/-- **Moving a curve in a window.**  The curves between two plane curves in a window have the same
line sum if they cross the surface. -/
theorem TubeTheory.lineSum_eq_of_segment (L : TubeTheory Ω V) (hU : L.IsSurface U)
    (hF : IsWindow Ω F) (hc : ContDiff ℝ ∞ c) (hc' : ContDiff ℝ ∞ c') (hab : a < b) {θ : ℂ →L[ℝ] ℝ}
    (hθ : ∀ y, 0 < θ (deriv c y)) (hθ' : ∀ y, 0 < θ (deriv c' y))
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc a b, ((c y + s • (c' y - c y), 0) : ℂ × ℝ) ∈ F ⁻¹' U →
      CrossesAt (F ⁻¹' U) (deriv c y + s • (deriv c' y - deriv c y), 0)
        (c y + s • (c' y - c y), 0))
    (ha : ∀ s ∈ Ioo (0 : ℝ) 1, F (c a + s • (c' a - c a), 0) ∈ U)
    (hb : ∀ s ∈ Ioo (0 : ℝ) 1, F (c b + s • (c' b - c b), 0) ∈ U)
    (hf : AlongOn Ω U (fun y => F (c y, 0)) a b f m)
    (hf' : AlongOn Ω U (fun y => F (c' y, 0)) a b f' m') : L.lineSum f U m = L.lineSum f' U m' := by
  have hκ : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.2 + p.1 • (c' p.2 - c p.2) :=
    (hc.comp contDiff_snd).add (contDiff_fst.smul ((hc'.comp contDiff_snd).sub
      (hc.comp contDiff_snd)))
  have hd : ∀ s y : ℝ, HasDerivAt (fun y => ((c y + s • (c' y - c y), 0) : ℂ × ℝ))
      (deriv c y + s • (deriv c' y - deriv c y), 0) y := fun s y =>
    have h1 := (hc.differentiable (by simp) y).hasDerivAt
    (h1.add (((hc'.differentiable (by simp) y).hasDerivAt.sub h1).const_smul s)).prodMk
      (hasDerivAt_const y _)
  let l : ℂ × ℝ →L[ℝ] ℝ := θ.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
      0 < l (deriv (fun y => ((c y + s • (c' y - c y), 0) : ℂ × ℝ)) y) := fun s hs y => by
    rw [(hd s y).deriv]
    show 0 < θ (deriv c y + s • (deriv c' y - deriv c y))
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa using hθ y
    · nlinarith [mul_pos h0 (hθ' y), mul_nonneg (sub_nonneg.2 hs.2) (hθ y).le]
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, Injective fun y => ((c y + s • (c' y - c y), 0) : ℂ × ℝ) :=
    fun s hs => Injective.of_comp (f := l) (strictMono_of_deriv_pos fun y => by
      rw [(l.hasFDerivAt.comp_hasDerivAt y (hd s y)).deriv, ← (hd s y).deriv]
      exact hl s hs y).injective
  refine L.lineSum_eq_of_family hU (γ := fun s y => F (c y + s • (c' y - c y), 0))
    (hF.contDiff.comp (hκ.prodMk contDiff_const)) hab
    (fun s hs => (hF.injective.comp (hinj s hs)).injOn) (fun s hs y _ h0 => (hl s hs y).ne' ?_)
    (fun s hs => ?_) (by simpa using hf) (by simpa using hf')
  · have h1 := ((hF.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
      (hd s y)).deriv.symm.trans h0
    rw [(hd s y).deriv, (hF.bijective_fderiv _).1 (h1.trans (map_zero _).symm), map_zero]
  rcases hs.1.eq_or_lt with rfl | hs0
  · exact ⟨f, m, by simpa using hf⟩
  rcases hs.2.eq_or_lt with rfl | hs1
  · exact ⟨f', m', by simpa using hf'⟩
  have hcs : ContDiff ℝ ∞ fun y => ((c y + s • (c' y - c y), 0) : ℂ × ℝ) :=
    (hκ.comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_const
  have hopen : IsOpen (univ \ F ⁻¹' U) := by
    rw [← compl_eq_univ_sdiff]
    exact ((L.isClosed hU).preimage hF.contDiff.continuous).isOpen_compl
  obtain ⟨g, n, hg⟩ := exists_alongOn_of_deriv_pos isOpen_univ hopen hcs (hl s hs) hab.le
    (fun _ _ => mem_univ _) (fun y hy hyU => (hd s y).deriv ▸ h s ⟨hs0, hs1⟩ y hy hyU)
    (ha s ⟨hs0, hs1⟩) (hb s ⟨hs0, hs1⟩)
  exact ⟨_, n, hg.image hF⟩

/-- A line between one of the two upper sheets of a tee and the lower one may be moved. -/
theorem TubeTheory.lineSum_eq_of_side_tee (L : TubeTheory Ω V) (hU : L.IsSurface U)
    (hF : IsWindow Ω F) (hT : IsTee κ (F ⁻¹' U)) {ε C : ℝ} (hε : ε = 1 ∨ ε = -1)
    {β ξ η : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβC : ∀ x, |deriv β x| ≤ C) (hβ0 : β (3 / 2) = 0)
    (hβ1 : 0 ≤ ε * deriv β (3 / 2))
    (hβI : ∀ x ∈ Icc (5 / 4 + ε / 4) (7 / 4 + ε / 4), 0 ≤ β x ∧ β x < 1) (hξ : ContDiff ℝ ∞ ξ)
    (hη : ContDiff ℝ ∞ η) (hd : ∀ y, 0 ≤ deriv ξ y ∧ 0 < deriv η y ∧ η y ≤ 1)
    (hξ1 : ξ (1 / 2) = 1 / 2) (hξ0 : |ξ (-1 / 2)| < κ) (hη0 : η (-1 / 2) = 0)
    (hf : AlongOn Ω U (fun x => F (x + β x * Complex.I, 0)) (5 / 4 + ε / 4) (7 / 4 + ε / 4) f m)
    (hf' : AlongOn Ω U (fun y => F ((3 / 2 + ε * ξ (ε * y) : ℝ) + η (ε * y) * Complex.I, 0))
      (-1 / 2) (1 / 2) f' m') : L.lineSum f U m = L.lineSum f' U m' := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  let ψ : ℝ → ℝ := fun y => 3 / 2 + ε / 4 + 1 / 2 * y
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hψd : ∀ y, HasDerivAt ψ (1 / 2) y := fun y =>
    (((hasDerivAt_id y).const_mul (1 / 2 : ℝ)).const_add _).congr_deriv (mul_one _)
  have hf1 : AlongOn Ω U (fun y => F (ψ y + β (ψ y) * Complex.I, 0)) (-1 / 2) (1 / 2) f m := by
    refine AlongOn.comp (γ := fun x => F (x + β x * Complex.I, 0))
      (strictMono_of_deriv_pos fun y => by rw [(hψd y).deriv]; norm_num)
      (fun x => ⟨2 * (x - (3 / 2 + ε / 4)), by simp only [ψ]; ring⟩) ?_
    convert hf using 1 <;> simp only [ψ] <;> ring
  have hof : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  have hεy : ContDiff ℝ ∞ fun y : ℝ => ε * y := contDiff_const.mul contDiff_id
  have hεd : ∀ y, HasDerivAt (fun y : ℝ => ε * y) ε y := fun y =>
    ((hasDerivAt_id y).const_mul ε).congr_deriv (mul_one ε)
  set c : ℝ → ℂ := fun y => ψ y + β (ψ y) * Complex.I with hc
  set c' : ℝ → ℂ := fun y => (3 / 2 + ε * ξ (ε * y) : ℝ) + η (ε * y) * Complex.I with hc'
  have hcc : ContDiff ℝ ∞ c := (hof.comp hψ).add ((hof.comp (hβ.comp hψ)).mul contDiff_const)
  have hcc' : ContDiff ℝ ∞ c' := (hof.comp (contDiff_const.add (contDiff_const.mul
    (hξ.comp hεy)))).add ((hof.comp (hη.comp hεy)).mul contDiff_const)
  have hcd : ∀ y, deriv c y = (1 / 2 : ℝ) + (deriv β (ψ y) * (1 / 2) : ℝ) * Complex.I := fun y =>
    ((hψd y).ofReal_comp.add ((HasDerivAt.comp y (hβ.differentiable (by simp) (ψ y)).hasDerivAt
      (hψd y)).ofReal_comp.mul_const Complex.I)).deriv
  have hcd' : ∀ y, deriv c' y = (deriv ξ (ε * y) : ℝ) + (ε * deriv η (ε * y) : ℝ) * Complex.I := by
    intro y
    have h1 := ((HasDerivAt.comp y (hξ.differentiable (by simp) (ε * y)).hasDerivAt
      (hεd y)).const_mul ε).const_add (3 / 2)
    have h2 := HasDerivAt.comp y (hη.differentiable (by simp) (ε * y)).hasDerivAt (hεd y)
    refine (h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).deriv.trans ?_
    rw [mul_left_comm, hεε, mul_one, mul_comm (deriv η (ε * y))]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hβC 0)
  let θ : ℂ →L[ℝ] ℝ := Complex.reCLM + (ε * (C + 1)⁻¹) • Complex.imCLM
  have hθ : ∀ x y : ℝ, θ (x + y * Complex.I) = x + ε * (C + 1)⁻¹ * y := fun x y => by simp [θ]
  have hηm : StrictMono η := strictMono_of_deriv_pos fun y => (hd y).2.1
  have hzre : ∀ s y : ℝ, (c y + s • (c' y - c y)).re =
      ψ y + s * (3 / 2 + ε * ξ (ε * y) - ψ y) := fun s y => by simp [c, c']
  have hzim : ∀ s y : ℝ, (c y + s • (c' y - c y)).im = β (ψ y) + s * (η (ε * y) - β (ψ y)) :=
    fun s y => by simp [c, c']
  -- the positions of the curves between the two
  have hup : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), -1 / 2 < ε * y →
      0 < (c y + s • (c' y - c y)).im ∧ (c y + s • (c' y - c y)).im < 1 := fun s hs y hy hy' => by
    have h1 : 0 < η (ε * y) := by rw [← hη0]; exact hηm hy'
    have h2 := hβI (ψ y) (by constructor <;> simp only [ψ] <;> linarith [hy.1, hy.2])
    have h3 := (hd (ε * y)).2.2
    rw [hzim]
    constructor <;> nlinarith [hs.1, hs.2, mul_pos hs.1 h1]
  have hψ0 : ∀ y, ε * y = -1 / 2 → ψ y = 3 / 2 := fun y hy => by
    have h1 : y = -ε / 2 := by linear_combination ε * hy - y * hεε
    simp only [ψ, h1]
    ring
  have hlow : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ y, ε * y = -1 / 2 → (c y + s • (c' y - c y)).im = 0 ∧
      |(c y + s • (c' y - c y)).re - 3 / 2| < κ := fun s hs y hy => by
    rw [hzim, hzre, hψ0 y hy, hy, hη0, hβ0, sub_self, mul_zero, add_zero, add_sub_cancel_left,
      add_sub_cancel_left, abs_mul, abs_mul, hεa, one_mul, abs_of_pos hs.1]
    exact ⟨rfl, (mul_le_of_le_one_left (abs_nonneg _) hs.2.le).trans_lt hξ0⟩
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), ε * y = 1 / 2 ∨ ε * y = -1 / 2 →
      F (c y + s • (c' y - c y), 0) ∈ U := fun s hs y hyI hy => by
    rcases hy with hy | hy
    · have h1 := hup s hs y hyI (by rw [hy]; norm_num)
      have h2 : y = ε / 2 := by linear_combination ε * hy - y * hεε
      refine (hT.above _ h1.1 h1.2.le (by simp)).2 ?_
      rw [hzre, hy, hξ1]
      simp only [ψ, h2]
      rcases hε with rfl | rfl
      · exact Or.inr (by ring)
      · exact Or.inl (by ring)
    · have h1 := hlow s hs y hy
      exact (hT.beneath _ h1.2.le ((abs_nonpos_iff.2 h1.1).trans zero_le_one) (by simp)).2 h1.1
  refine L.lineSum_eq_of_segment hU hF hcc hcc' (by norm_num) (θ := θ) (fun y => ?_) (fun y => ?_)
    (fun s hs y hy hz => hT.crossesAt hz ?_) (fun s hs => hmem s hs _ (by norm_num) ?_)
      (fun s hs => hmem s hs _ (by norm_num) ?_) hf1 hf'
  · have h1 := abs_le.1 (hβC (ψ y))
    have h2 : 0 < 1 + ε * ((C + 1)⁻¹ * deriv β (ψ y)) := by
      have h3 : 0 < (C + 1)⁻¹ := by positivity
      have h4 : (C + 1)⁻¹ * C = 1 - (C + 1)⁻¹ := by
        field_simp
        ring
      rcases hε with rfl | rfl <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 h3.le,
        mul_le_mul_of_nonneg_left h1.2 h3.le]
    rw [hcd, hθ]
    linarith
  · rw [hcd', hθ, show ε * (C + 1)⁻¹ * (ε * deriv η (ε * y)) = (ε * ε) * ((C + 1)⁻¹ *
      deriv η (ε * y)) by ring, hεε, one_mul]
    exact add_pos_of_nonneg_of_pos (hd _).1 (mul_pos (by positivity) (hd _).2.1)
  · rw [hcd, hcd']
    have hy' : -1 / 2 ≤ ε * y := by rcases hε with rfl | rfl <;> linarith [hy.1, hy.2]
    rcases hy'.eq_or_lt with h | h
    · have h1 := hlow s hs y h.symm
      have h3 : 0 < (1 - s) * (ε * deriv β (3 / 2) * (1 / 2)) + s * (ε * ε * deriv η (-1 / 2)) := by
        rw [hεε, one_mul]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2.le)
          (mul_nonneg hβ1 (by norm_num))) (mul_pos hs.1 (hd _).2.1)
      refine Or.inr ⟨h1.1, h1.2, fun h4 => h3.ne' ?_⟩
      simp only [← h, hψ0 y h.symm, Complex.add_im, Complex.smul_im, Complex.sub_im,
        Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, smul_eq_mul] at h4
      linear_combination ε * h4
    · have h1 := hup s hs y hy h
      have h2 : 0 < (1 - s) * (1 / 2) + s * deriv ξ (ε * y) :=
        add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hs.2) (by norm_num))
          (mul_nonneg hs.1.le (hd _).1)
      refine Or.inl ⟨h1.1, h1.2, fun h4 => h2.ne' ?_⟩
      simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, Complex.ofReal_re,
        Complex.re_ofReal_mul, Complex.I_re, smul_eq_mul] at h4
      linear_combination h4
  · rcases hε with rfl | rfl <;> norm_num
  · rcases hε with rfl | rfl <;> norm_num

/-- A line between the two upper sheets of a tee may be moved. -/
theorem TubeTheory.lineSum_eq_of_top_tee (L : TubeTheory Ω V) (hU : L.IsSurface U)
    (hF : IsWindow Ω F) (hT : IsTee κ (F ⁻¹' U)) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβI : ∀ x ∈ Icc (1 : ℝ) 2, 0 ≤ β x ∧ β x < 1) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    (hf : AlongOn Ω U (fun x => F (x + β x * Complex.I, 0)) 1 2 f m)
    (hf' : AlongOn Ω U (fun x => F (x + h * Complex.I, 0)) 1 2 f' m') :
    L.lineSum f U m = L.lineSum f' U m' := by
  have hof : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  have hd : ∀ x, deriv (fun x : ℝ => (x : ℂ) + β x * Complex.I) x = (1 : ℝ) +
      (deriv β x : ℝ) * Complex.I := fun x => ((hasDerivAt_id x).ofReal_comp.add
    ((hβ.differentiable (by simp) x).hasDerivAt.ofReal_comp.mul_const Complex.I)).deriv
  have hd' : ∀ x, deriv (fun x : ℝ => (x : ℂ) + h * Complex.I) x = (1 : ℝ) := fun x =>
    ((hasDerivAt_id x).ofReal_comp.add_const (h * Complex.I)).deriv
  have hz : ∀ s x : ℝ, ((x : ℂ) + β x * Complex.I + s • ((x : ℂ) + h * Complex.I -
      (x + β x * Complex.I))).re = x ∧ ((x : ℂ) + β x * Complex.I + s • ((x : ℂ) + h * Complex.I -
      (x + β x * Complex.I))).im = β x + s * (h - β x) := fun s x => by simp
  have him : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc (1 : ℝ) 2, 0 < β x + s * (h - β x) ∧
      β x + s * (h - β x) < 1 := fun s hs x hx => by
    have h2 := hβI x hx
    constructor <;> nlinarith [hs.1, hs.2, mul_pos hs.1 h0]
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc (1 : ℝ) 2, x = 1 ∨ x = 2 → F ((x : ℂ) +
      β x * Complex.I + s • ((x : ℂ) + h * Complex.I - (x + β x * Complex.I)), 0) ∈ U := by
    intro s hs x hx h2
    refine (hT.above _ ?_ ?_ (by simp)).2 ?_
    · exact (him s hs x hx).1.trans_eq (hz s x).2.symm
    · exact (hz s x).2.trans_le (him s hs x hx).2.le
    · exact (hz s x).1.symm ▸ h2
  refine L.lineSum_eq_of_segment hU hF (c := fun x => x + β x * Complex.I)
    (c' := fun x => x + h * Complex.I) (hof.add ((hof.comp hβ).mul contDiff_const))
    (hof.add contDiff_const) one_lt_two (θ := Complex.reCLM) (fun y => ?_) (fun y => ?_)
    (fun s hs x hx hz' => hT.crossesAt hz' (Or.inl ?_))
    (fun s hs => hmem s hs 1 (by norm_num) (by simp))
    (fun s hs => hmem s hs 2 (by norm_num) (by simp)) hf hf'
  · rw [hd]
    simp
  · rw [hd']
    simp
  · rw [hd, hd', (hz s x).2]
    exact ⟨(him s hs x hx).1, (him s hs x hx).2, by simp⟩

/-- Handles on one component of the surface give the same class. -/
theorem TubeTheory.cls_handledPlanes_eq (L : TubeTheory Ω V) (hU : L.IsSurface U) {i i' : ℕ}
    (hf : IsWindow Ω f) (h : f ⁻¹' U = planes m) (hi : i < m) (hf' : IsWindow Ω f')
    (h' : f' ⁻¹' U = planes m') (hi' : i' < m')
    (hc : f' (i' + 1, 0) ∈ connectedComponentIn (U ∩ Ω) (f (i + 1, 0))) :
    L.cls (implant f U (handledPlanes m i)) = L.cls (implant f' U (handledPlanes m' i')) := by
  obtain ⟨e, he, he0, heU, heH⟩ := exists_planeWindow_handledPlanes hf h hi
  obtain ⟨e', he', he0', heU', heH'⟩ := exists_planeWindow_handledPlanes hf' h' hi'
  rw [← heH, ← heH']
  exact L.cls_eq_of_isotopicIn (L.isSurface_implant_handle hU he heU)
    (L.isSurface_implant_handle hU he' heU') (isotopicIn_implant_handle L.isOpen
      (L.isSurfaceAt hU) he he' heU heU' (by rwa [he0, he0']))

/-- The window of two planes, seen from the other end. -/
theorem exists_reverse (hf : IsWindow Ω f) (h : f ⁻¹' U = planes 2) :
    ∃ g, IsWindow Ω g ∧ g ⁻¹' U = planes 2 ∧ (∀ x : ℝ, g (x, 0) = f ((3 - x : ℝ), 0)) ∧
      implant g U (tubedPlanes 2 0) = implant f U (tubedPlanes 2 0) := by
  let r : ℂ × ℝ → ℂ × ℝ := fun q => (3 - q.1, q.2)
  have hr : ContDiff ℝ ∞ r := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hrr : ∀ q, r (r q) = q := fun q => by simp [r]
  refine ⟨f ∘ r, hf.comp_of_inverse hr hr hrr hrr, ?_, fun x => by simp [r], ?_⟩
  · rw [preimage_comp, h]
    ext q
    simp only [planes, mem_preimage, mem_ofPred_eq, r, Fin.exists_fin_two, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one, Complex.sub_re, Complex.re_ofNat]
    constructor <;> rintro (h | h) <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  · refine implant_restrict hf.injective (LeftInverse.injective hrr) (fun q => ?_)
      fun q hq => absurd ⟨r q, hrr q⟩ hq
    simp only [tubedPlanes_two_zero, tube, mem_ofPred_eq, r, Complex.sub_re, Complex.sub_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_sub, neg_sq]
    rw [show (3 - q.1.re - 1) * (3 - q.1.re - 2) = (q.1.re - 1) * (q.1.re - 2) by ring]

/-- **The relation `4Tu` for three sheets.**  A line from the first upper sheet of a tee down to the
lower one and a line from there up to the second upper sheet have together the line sum of a line
between the two upper sheets. -/
theorem TubeTheory.lineSum_eq_add_of_tee (L : TubeTheory Ω V) (hU : L.IsSurface U)
    (hF : IsWindow Ω F) (hκ : 0 < κ) (hT : IsTee κ (F ⁻¹' U)) {β β' : ℝ → ℝ} {C : ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβC : ∀ x, |deriv β x| ≤ C) (hβ0 : β (3 / 2) = 0)
    (hβ1 : 0 ≤ deriv β (3 / 2)) (hβI : ∀ x ∈ Icc (1 : ℝ) 2, 0 ≤ (x - 3 / 2) * β x ∧ |β x| < 1)
    (hβ' : ContDiff ℝ ∞ β') (hβI' : ∀ x ∈ Icc (1 : ℝ) 2, 0 ≤ β' x ∧ β' x < 1)
    {f₁ f₂ f₃ : ℂ × ℝ → ℂ × ℝ} {m₁ m₂ m₃ : ℕ}
    (h₁ : AlongOn Ω U (fun x => F (x - β x * Complex.I, 0)) 1 (3 / 2) f₁ m₁)
    (h₂ : AlongOn Ω U (fun x => F (x + β x * Complex.I, 0)) (3 / 2) 2 f₂ m₂)
    (h₃ : AlongOn Ω U (fun x => F (x + β' x * Complex.I, 0)) 1 2 f₃ m₃) :
    L.lineSum f₃ U m₃ = L.lineSum f₁ U m₁ + L.lineSum f₂ U m₂ := by
  obtain ⟨W, h, σ, ξ, η, b, hW, hWT, ⟨h0, h1, hWh⟩, ⟨hσ, hσκ, hb, hWb⟩, hξ, hη, hWe, hd, hξ0,
    hξ1, hη0⟩ := exists_teeMap hκ
  have he : IsWindow Ω (F ∘ W) := ComparisonTheorems.WehrliEmbedded.isWindow_comp hW isOpen_univ
    hF.contDiff.contDiffOn hF.injective.injOn (fun q _ => hF.bijective_fderiv q)
      fun q _ => hF.range_subset ⟨q, rfl⟩
  have heU := hWT _ hT.above hT.beneath
  obtain ⟨g, hg, hsum⟩ := L.exists_fourTube hU he heU
  obtain ⟨g₁, hg₁, hgU₁, hgx₁, hgt₁⟩ := exists_reverse (hg 1).1 (hg 1).2.1
  obtain ⟨g₃, hg₃, hgU₃, hgx₃, hgt₃⟩ := exists_reverse (hg 3).1 (hg 3).2.1
  have hnear : ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 ((1 : ℕ) + 1)), |x - 3 / 2| ≤ 5 / 8 := by
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    have h2 : |x - 3 / 2| < 5 / 8 := by
      rw [Nat.cast_one] at hx
      rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt (x := x)).eventually_lt
      continuousAt_const h2] with y hy using hy.le
  -- the two windows at the lower sheet
  have arm : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → ∀ {G f : ℂ × ℝ → ℂ × ℝ} {m : ℕ}, IsWindow Ω G →
      G ⁻¹' U = planes 2 → (∀ x : ℝ, |x - 3 / 2| ≤ 5 / 8 →
        G (x, 0) = F (W (2 * ε + (ε * (x - 3 / 2) : ℝ) * Complex.I, 0))) →
      AlongOn Ω U (fun x => F (x + (ε * β x : ℝ) * Complex.I, 0)) (5 / 4 + ε / 4) (7 / 4 + ε / 4)
        f m → L.lineSum f U m = L.lineSum G U 1 := by
    intro ε hε G f m hG hGU hGx hf
    have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    have hdε : ∀ x, deriv (fun x => ε * β x) x = ε * deriv β x := fun x =>
      deriv_const_mul ε (hβ.differentiable (by simp) x)
    refine L.lineSum_eq_of_side_tee hU hF hT (C := C) hε (contDiff_const.mul hβ) (fun x => ?_) ?_ ?_
      (fun x hx => ?_) hξ hη (fun y => ⟨(hd y).1, (hd y).2.1, (hd y).2.2.2⟩) hξ1 ?_ hη0 hf
      ⟨hG, hGU, fun x => x - 3 / 2, fun x y h => sub_lt_sub_right h _, by norm_num, by norm_num, ?_⟩
    · rw [hdε, abs_mul, hεa, one_mul]
      exact hβC x
    · rw [hβ0, mul_zero]
    · rw [hdε, ← mul_assoc, hεε, one_mul]
      exact hβ1
    · have hx' : x ∈ Icc (1 : ℝ) 2 := by
        rcases hε with rfl | rfl <;> constructor <;> linarith [hx.1, hx.2]
      refine ⟨?_, (le_abs_self _).trans_lt (by rw [abs_mul, hεa, one_mul]; exact (hβI x hx').2)⟩
      rcases eq_or_ne x (3 / 2) with rfl | h2
      · rw [hβ0, mul_zero]
      · have h3 : 0 < ε * (x - 3 / 2) := by
          refine lt_of_le_of_ne ?_
            (mul_ne_zero (by rintro rfl; simp at hεa) (sub_ne_zero.2 h2)).symm
          rcases hε with rfl | rfl <;> linarith [hx.1, hx.2]
        refine (mul_nonneg_iff_of_pos_left h3).1 ?_
        rw [mul_mul_mul_comm, hεε, one_mul]
        exact (hβI x hx').1
    · rw [abs_of_pos (hd _).2.2.1]
      exact (hξ0 _ (by norm_num)).trans_lt (half_lt_self hκ)
    · filter_upwards [hnear] with x hx
      rw [hGx x hx]
      rcases hε with rfl | rfl
      · rw [Complex.ofReal_one, mul_one, (hWe _).1, one_mul, one_mul]
      · rw [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, (hWe _).2, neg_one_mul (ξ _),
          ← sub_eq_add_neg]
  have e₁ : L.lineSum f₁ U m₁ = L.lineSum g₁ U 1 := by
    refine arm (Or.inr rfl) hg₁ hgU₁ (fun x hx => ?_) ?_
    · rw [hgx₁, (hg 1).2.2 _ (by rwa [← abs_neg, show -(3 - x - 3 / 2) = x - 3 / 2 by ring]),
        comp_apply]
      refine congrArg (fun z => F (W (z, 0))) (Complex.ext ?_ ?_) <;> simp
      ring
    · have h2 : (fun x : ℝ => F (x + (-1 * β x : ℝ) * Complex.I, 0)) =
          fun x => F (x - β x * Complex.I, 0) := funext fun x => by simp [sub_eq_add_neg]
      rw [h2]
      convert h₁ using 1 <;> norm_num
  have e₂ : L.lineSum f₂ U m₂ = L.lineSum g₃ U 1 := by
    refine arm (Or.inl rfl) hg₃ hgU₃ (fun x hx => ?_) ?_
    · rw [hgx₃, (hg 3).2.2 _ (by rwa [← abs_neg, show -(3 - x - 3 / 2) = x - 3 / 2 by ring]),
        comp_apply]
      refine congrArg (fun z => F (W (z, 0))) (Complex.ext ?_ ?_) <;> simp [Complex.I_pow_three]
      ring
    · simp only [one_mul]
      convert h₂ using 1 <;> norm_num
  have e₃ : L.lineSum f₃ U m₃ = L.lineSum (g 0) U 1 := by
    refine L.lineSum_eq_of_top_tee hU hF hT hβ' hβI' h0 h1 h₃ ⟨(hg 0).1, (hg 0).2.1, id,
      strictMono_id, rfl, by norm_num, ?_⟩
    filter_upwards [hnear] with x hx
    rw [(hg 0).2.2 x hx, pow_zero, one_mul, comp_apply, hWh x]
    rfl
  -- the handles on the sheets
  have path : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → (F ∘ W) ((⟨ε / 2, -2 * ε⟩ : ℂ), 0) ∈
      connectedComponentIn (U ∩ Ω) ((F ∘ W) ((⟨2 * ε, -ε / 2⟩ : ℂ), 0)) := by
    intro ε hε
    let P : ℝ → ℂ × ℝ := fun x => ((ε * x : ℝ) + (-ε / x : ℝ) * Complex.I, 0)
    have hP : ContinuousOn P (Icc (1 / 2) 2) := by
      have h2 : ContinuousOn (fun x : ℝ => -ε / x) (Icc (1 / 2) 2) :=
        continuousOn_const.div continuousOn_id fun x hx => by linarith [hx.1]
      have h3 : Continuous fun x : ℝ => ((ε * x : ℝ) : ℂ) := by fun_prop
      exact (h3.continuousOn.add ((Complex.continuous_ofReal.comp_continuousOn h2).mul
        continuousOn_const)).prodMk continuousOn_const
    have hPU : (F ∘ W) '' (P '' Icc (1 / 2) 2) ⊆ U ∩ Ω := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx0 : 0 < x := by linarith [hx.1]
      have hεε : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hre : (P x).1.re = ε * x := by simp [P]
      have him : (P x).1.im = -ε / x := by simp [P]
      refine ⟨(heU (P x) ?_).2 ?_, he.range_subset (mem_range_self _)⟩
      · have hx1 : |ε / x| ≤ 2 := by
          rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
          rcases hε with rfl | rfl <;> simp <;> linarith [hx.1]
        have hx2 : |ε * x| ≤ 2 := by
          rw [abs_mul, abs_of_pos hx0]
          rcases hε with rfl | rfl <;> simp [hx.2]
        rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff]
        refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, by simp [P]⟩
        rw [hre, him, neg_div, abs_neg]
        linarith
      · rw [hre, him, show ε * x * (-ε / x) = -ε ^ 2 by field_simp, hεε]
        norm_num
    have h2 := ((isPreconnected_Icc.image P hP).image _
      he.contDiff.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_image_of_mem P (show (2 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 by norm_num))) hPU
        (mem_image_of_mem _ (mem_image_of_mem P
          (show (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 by norm_num)))
    have h3 : P (1 / 2) = ((⟨ε / 2, -2 * ε⟩ : ℂ), 0) := by
      refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [P] <;> ring
    have h4 : P 2 = ((⟨2 * ε, -ε / 2⟩ : ℂ), 0) := by
      refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [P]
      ring
    rwa [h3, h4] at h2
  have hA : L.cls (implant g₁ U (handledPlanes 2 0)) =
      L.cls (implant (g 0) U (handledPlanes 2 0)) := by
    refine L.cls_handledPlanes_eq hU hg₁ hgU₁ two_pos (hg 0).1 (hg 0).2.1 two_pos ?_
    have h2 := (hg 0).2.2 1 (by norm_num [abs_le])
    have h3 := (hgx₁ 1).trans ((hg 1).2.2 (3 - 1) (by norm_num [abs_le]))
    rw [Complex.ofReal_one] at h2 h3
    rw [Nat.cast_zero, zero_add, h2, h3]
    convert path (Or.inr rfl) using 5 <;> simp <;> norm_num
  have hD : L.cls (implant g₃ U (handledPlanes 2 0)) =
      L.cls (implant (g 2) U (handledPlanes 2 0)) := by
    refine L.cls_handledPlanes_eq hU hg₃ hgU₃ two_pos (hg 2).1 (hg 2).2.1 two_pos ?_
    have h2 := (hg 2).2.2 1 (by norm_num [abs_le])
    have h3 := (hgx₃ 1).trans ((hg 3).2.2 (3 - 1) (by norm_num [abs_le]))
    rw [Complex.ofReal_one] at h2 h3
    rw [Nat.cast_zero, zero_add, h2, h3]
    convert path (Or.inl rfl) using 5 <;> simp [Complex.I_pow_three] <;> norm_num
  have hB : L.cls (implant (g 2) U (tubedPlanes 2 0)) =
      L.cls (implant (g 2) U (handledPlanes 2 0)) := by
    let D : ℂ × ℝ → ℂ × ℝ := fun q => ((3 / 2 + κ * q.1.im : ℝ) + q.2 * Complex.I, q.1.re)
    let D' : ℂ × ℝ → ℂ × ℝ := fun q => (q.2 + ((q.1.re - 3 / 2) / κ : ℝ) * Complex.I, q.1.im)
    have hof : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
    have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    have hFD : IsWindow Ω (F ∘ D) := hF.comp_of_inverse (g := D')
      (((hof.comp (contDiff_const.add (contDiff_const.mul him))).add
        ((hof.comp contDiff_snd).mul contDiff_const)).prodMk hre)
      (((hof.comp contDiff_snd).add ((hof.comp ((hre.sub contDiff_const).div_const κ)).mul
        contDiff_const)).prodMk him)
      (fun q => Prod.ext (Complex.ext (by simp [D, D']) (by simp [D, D', hκ.ne']))
        (by simp [D, D']))
      (fun q => Prod.ext (Complex.ext (by simp [D, D', mul_div_cancel₀ _ hκ.ne'])
        (by simp [D, D'])) (by simp [D, D']))
    obtain ⟨s, hs, hsU, hsF⟩ := exists_sheetWindow (U := U) (Ω := Ω) ⟨hFD.contDiff, hFD.injective,
      hFD.bijective_fderiv, subset_univ _⟩ one_pos fun q hq => by
        rw [mem_ball_zero_iff, Prod.norm_def, sup_lt_iff, Real.norm_eq_abs] at hq
        have h2 : (D q).1.re = 3 / 2 + κ * q.1.im := by simp [D]
        have h3 : (D q).1.im = q.2 := by simp [D]
        refine ⟨hFD.range_subset (mem_range_self q), (hT.beneath (D q) ?_ ?_ ?_).trans (by rw [h3])⟩
        · rw [h2, add_sub_cancel_left, abs_mul, abs_of_pos hκ]
          exact mul_le_of_le_one_right hκ.le ((Complex.abs_im_le_norm _).trans hq.1.le)
        · rw [h3]
          exact hq.2.le
        · exact (Complex.abs_re_le_norm _).trans hq.1.le
    refine L.cls_eq_of_isotopicIn
      (L.isSurface_implant_tubedPlanes hU (hg 2).1 (hg 2).2.1 (by norm_num))
      (L.isSurface_implant_handledPlanes hU (hg 2).1 (hg 2).2.1 (by norm_num))
      (isotopicIn_arch (m := 1) (i := 0) hs hsU (hg 2).1 (hg 2).2.1 one_pos
        (a := fun _ => 0) (b := fun y => b (2 * κ / σ * y)) contDiff_const
          (hb.comp (contDiff_const.mul contDiff_id)) ?_)
    have hnear' : ∀ᶠ x : ℝ in 𝓝ˢ (Icc ((0 : ℕ) + 1) ((0 : ℕ) + 2)), |x - 3 / 2| ≤ 5 / 8 := by
      convert hnear using 3 <;> norm_num
    filter_upwards [hnear'] with x hx
    obtain ⟨y, hy⟩ : ∃ y, κ * y = σ * (3 / 2 - x) / 2 := ⟨σ * (3 / 2 - x) / 2 / κ, by field_simp⟩
    have h2 : 2 * κ / σ * y = 3 / 2 - x := by
      rw [div_mul_eq_mul_div, mul_assoc, hy]
      field_simp
    have h3 : Complex.I ^ 2 * ((x - 3 / 2 : ℝ) + 2 * Complex.I) =
        ((3 / 2 - x : ℝ) : ℂ) - 2 * Complex.I := by
      rw [Complex.I_sq]
      push_cast
      ring
    have h4 : |y| ≤ 1 / 2 := by
      have h5 : κ * |y| ≤ κ * (1 / 2) := by
        rw [← abs_of_pos hκ, ← abs_mul, hy, abs_of_pos hκ, abs_div, abs_mul, abs_of_pos hσ, abs_two,
          ← abs_neg (3 / 2 - x), neg_sub]
        nlinarith
      exact le_of_mul_le_mul_left h5 hκ
    refine ⟨y, ?_⟩
    rw [h2, hsF _ ?_, (hg 2).2.2 x hx, comp_apply, h3, (hWb _).2, comp_apply]
    · refine congrArg F (Prod.ext (Complex.ext ?_ ?_) ?_) <;> simp [D, hy]
    · rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff]
      exact ⟨by simpa using h4, (hWb _).1⟩
  rw [e₁, e₂, e₃]
  simp only [TubeTheory.lineSum, Finset.sum_range_one, one_add_one_eq_two, hgt₁, hgt₃, hA, hD, ← hB]
  rw [sub_add_sub_comm, ← hsum]
  abel

end RefinedNotions.EmbeddedLocal
