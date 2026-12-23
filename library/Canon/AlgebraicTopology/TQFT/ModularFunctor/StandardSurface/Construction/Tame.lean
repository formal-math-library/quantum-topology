import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Circle
import Mathlib.Algebra.Order.Star.Real

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction
open StandardSurfaceConstruction.Circle

namespace Tame

variable {V ι : Type} [Fintype V] {K : Tri V ι} {Y : ExtendedSurface}

/-- the vector with barycentric weights w -/
def vec (R : Rz K Y) (w : V → ℝ) : EuclideanSpace ℝ (Fin Y.pl.N) := ∑ v, w v • R.vtx v

/-- weights of the point Σ xᵢ f i -/
def wf (f : Fin 3 → V) (x : Fin 3 → ℝ) (v : V) : ℝ := ∑ i, if f i = v then x i else 0

/-- w is a weight vector supported on a positive triangle -/
def Valid (K : Tri V ι) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧ ∃ f, K.pos f ∧ ∀ v, v ∉ range f → w v = 0

lemma vec_wf (R : Rz K Y) (f : Fin 3 → V) (x : Fin 3 → ℝ) :
    vec R (wf f x) = ∑ i, x i • R.vtx (f i) := by
  simp only [vec, wf, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_smul]

lemma sum_wf (f : Fin 3 → V) (x : Fin 3 → ℝ) : ∑ v, wf f x v = ∑ i, x i := by
  simp only [wf]; rw [Finset.sum_comm]; simp

lemma valid_wf {f : Fin 3 → V} (hf : K.pos f) (x : stdPLTriangle) :
    Valid K (wf f (x : Fin 3 → ℝ)) := by
  refine ⟨fun v => Finset.sum_nonneg fun i _ => ?_, by rw [sum_wf]; exact x.2.2, f, hf, ?_⟩
  · split_ifs
    · exact x.2.1 i
    · exact le_refl _
  · intro v hv; refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; rintro rfl; exact hv ⟨i, rfl⟩

lemma circ_coord (z : stdPLCircle) (j : Fin 3) :
    0 ≤ (z : Fin 3 →₀ ℝ) j ∧ (z : Fin 3 →₀ ℝ) j ≤ 1 := by
  obtain ⟨t, ht, hz⟩ := Set.mem_iUnion₂.1 z.2
  obtain ⟨s, -, rfl⟩ := ht
  refine (convexHull_min ?_ ?_ hz : z.1 ∈ {y : Fin 3 →₀ ℝ | 0 ≤ y j ∧ y j ≤ 1})
  · intro y hy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨i, -, rfl⟩ := hy
    simp only [Set.mem_ofPred_eq, Finsupp.single_apply]; split_ifs <;> norm_num
  · intro a ha b hb μ ν hμ hν hμν
    simp only [Set.mem_ofPred_eq, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at ha hb ⊢
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

lemma ang_mem (z : stdPLCircle) : 0 ≤ ang z ∧ ang z ≤ 3 := by
  have h0 := circ_coord z 0; have h1 := circ_coord z 1
  have h2 := circ_coord z 2
  unfold ang; split_ifs <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

lemma exists_m (A : ℝ) (h0 : 0 ≤ A) (h4 : A ≤ 4) :
    ∃ m : Fin 4, ((m : ℕ) : ℝ) ≤ A ∧ A ≤ (m : ℕ) + 1 := by
  by_cases h1 : A ≤ 1
  · exact ⟨0, by simp; linarith, by simp; linarith⟩
  by_cases h2 : A ≤ 2
  · exact ⟨1, by simp; linarith, by simp; linarith⟩
  by_cases h3 : A ≤ 3
  · exact ⟨2, by simp; linarith, by norm_num; linarith⟩
  · exact ⟨3, by norm_num; linarith, by norm_num; linarith⟩

variable (hRF : RealFacts) (R : Rz K Y) (hK : K.Good)
include hRF hK

lemma mem_space {w : V → ℝ} (hw : Valid K w) : vec R w ∈ Y.pl.complex.space := by
  obtain ⟨x, hx⟩ := (hRF V ι K Y R hK).2.1 w hw.2.2.choose hw.1 hw.2.1 hw.2.2.choose_spec.1
    hw.2.2.choose_spec.2
  rw [vec, ← hx.2.2]; exact (Y.pl.homeo.symm x).2

omit hRF hK in
lemma eq_of_vec {x y : Y.carrier}
    (h : (Y.pl.homeo.symm x : EuclideanSpace ℝ (Fin Y.pl.N)) = Y.pl.homeo.symm y) : x = y :=
  Y.pl.homeo.symm.injective (Subtype.ext h)

/-- the point with weights w -/
def pt {w : V → ℝ} (hw : Valid K w) : Y.carrier := Y.pl.homeo ⟨vec R w, mem_space hRF R hK hw⟩

lemma isPt_pt {w : V → ℝ} (hw : Valid K w) : R.IsPt (pt hRF R hK hw) w := by
  refine ⟨hw.1, hw.2.1, ?_⟩; simp [pt, vec]

/-- the chart of a positive triangle f -/
def chart {f : Fin 3 → V} (hf : K.pos f) : C(stdPLTriangle, Y.carrier) where
  toFun x := pt hRF R hK (valid_wf hf x)
  continuous_toFun := by
    refine Y.pl.homeo.continuous.comp (Continuous.subtype_mk ?_ _)
    simp only [vec, wf]
    refine continuous_finsetSum _ fun v _ => ?_
    refine Continuous.smul (f := fun x : stdPLTriangle =>
      ∑ i, if f i = v then (x : Fin 3 → ℝ) i else 0) ?_ continuous_const
    refine continuous_finsetSum _ fun i _ => ?_
    split_ifs
    · exact (continuous_apply i).comp continuous_subtype_val
    · exact continuous_const

lemma chart_vec {f : Fin 3 → V} (hf : K.pos f) (x : stdPLTriangle) :
    (Y.pl.homeo.symm (chart hRF R hK hf x) : EuclideanSpace ℝ (Fin Y.pl.N)) =
      ∑ i, (x : Fin 3 → ℝ) i • R.vtx (f i) := by
  simp [chart, pt, vec_wf]

lemma chart_pos {f : Fin 3 → V} (hf : K.pos f) : Y.IsPositiveChart (chart hRF R hK hf) :=
  ((hRF V ι K Y R hK).2.2.2.2.1 _).2 ⟨f, hf, chart_vec hRF R hK hf⟩

lemma isPt_chart {f : Fin 3 → V} (hf : K.pos f) (x : stdPLTriangle) :
    R.IsPt (chart hRF R hK hf x) (wf f (x : Fin 3 → ℝ)) := isPt_pt hRF R hK (valid_wf hf x)

omit hRF hK in
lemma bd_pt (x : Y.carrier) (hx : x ∉ intr Y) : ∃ (i : ι) (m : Fin 4) (w : V → ℝ), R.IsPt x w ∧
    ∀ v, v ≠ K.bd i m → v ≠ K.bd i (m + 1) → w v = 0 := by
  simp only [intr, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_range] at hx
  obtain ⟨j, z, rfl⟩ := hx
  obtain ⟨i, rfl⟩ := R.idx.surjective j
  have ha := ang_mem z
  obtain ⟨m, hm1, hm2⟩ := exists_m (4 * ang z / 3) (by linarith) (by linarith)
  have hp := R.param i z m hm1 hm2
  refine ⟨i, m, fun v => (if v = K.bd i m then (m : ℕ) + 1 - 4 * ang z / 3 else 0) +
    (if v = K.bd i (m + 1) then 4 * ang z / 3 - (m : ℕ) else 0), ⟨fun v => ?_, ?_, ?_⟩, ?_⟩
  · apply add_nonneg <;> split_ifs <;> linarith
  · rw [Finset.sum_add_distrib]; simp
  · rw [hp]; simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]; simp
  · intro v h1 h2; simp [h1, h2]

lemma supp_bd {x : Y.carrier} {w : V → ℝ} (hw : R.IsPt x w) (hx : x ∉ intr Y) :
    ∃ (i : ι) (m : Fin 4), ∀ v, v ≠ K.bd i m → v ≠ K.bd i (m + 1) → w v = 0 := by
  obtain ⟨i, m, w', hw', h⟩ := bd_pt R x hx
  have := (hRF V ι K Y R hK).2.2.2.1 x w w' hw hw'
  exact ⟨i, m, this ▸ h⟩

lemma intr_of_tri {x : Y.carrier} {w : V → ℝ} (hw : R.IsPt x w) {f : Fin 3 → V} (hf : K.pos f)
    (hpos : ∀ j, 0 < w (f j)) : x ∈ intr Y := by
  by_contra hx
  obtain ⟨i, m, h⟩ := supp_bd hRF R hK hw hx
  have hin := hK.inj f hf
  have key : ∀ j, f j = K.bd i m ∨ f j = K.bd i (m + 1) := by
    intro j; by_contra hc; push Not at hc; exact (hpos j).ne' (h _ hc.1 hc.2)
  rcases key 0 with h0 | h0 <;> rcases key 1 with h1 | h1 <;> rcases key 2 with h2 | h2 <;>
  first
  | exact absurd (hin (h0.trans h1.symm)) (by decide)
  | exact absurd (hin (h0.trans h2.symm)) (by decide)
  | exact absurd (hin (h1.trans h2.symm)) (by decide)

lemma intr_of_edge {x : Y.carrier} {w : V → ℝ} (hw : R.IsPt x w) {a b p q : V}
    (ha : K.pos ![a, p, q]) (hb : K.pos ![b, q, p]) (hp : 0 < w p) (hq : 0 < w q) :
    x ∈ intr Y := by
  by_contra hx
  obtain ⟨i, m, h⟩ := supp_bd hRF R hK hw hx
  have hpq : p ≠ q := fun e => by
    have := hK.inj _ ha (a₁ := 1) (a₂ := 2) (by simpa using e); exact absurd this (by decide)
  have kp : p = K.bd i m ∨ p = K.bd i (m + 1) := by
    by_contra hc; push Not at hc; exact hp.ne' (h _ hc.1 hc.2)
  have kq : q = K.bd i m ∨ q = K.bd i (m + 1) := by
    by_contra hc; push Not at hc; exact hq.ne' (h _ hc.1 hc.2)
  have hbe := (hK.bd_edge i m).2
  rcases kp with rfl | rfl <;> rcases kq with rfl | rfl
  · exact hpq rfl
  · exact hbe b hb
  · exact hbe a ha
  · exact hpq rfl

lemma isoStep_of [T2Space Y.carrier] (U : Set Y.carrier) (c c' : C(stdPLTriangle, Y.carrier))
    (W : unitInterval → stdPLTriangle → V → ℝ)
    (hcont : ∀ v, Continuous fun q : unitInterval × stdPLTriangle => W q.1 q.2 v)
    (hval : ∀ t x, Valid K (W t x)) (hinj : ∀ t x y, W t x = W t y → x = y)
    (hU : ∀ t x, pt hRF R hK (hval t x) ∈ U)
    (h0 : ∀ x, R.IsPt (c x) (W 0 x)) (h1 : ∀ x, R.IsPt (c' x) (W 1 x)) : IsoStep U c c' := by
  have hc : Continuous fun q : unitInterval × stdPLTriangle => pt hRF R hK (hval q.1 q.2) := by
    refine Y.pl.homeo.continuous.comp (Continuous.subtype_mk ?_ _)
    simp only [vec]
    exact continuous_finsetSum _ fun v _ => (hcont v).smul continuous_const
  have RF := hRF V ι K Y R hK
  refine ⟨⟨_, hc⟩, fun t => ?_, fun x => ?_, fun x => ?_, fun t x => hU t x⟩
  · haveI : CompactSpace stdPLTriangle :=
      isCompact_iff_compactSpace.mp (isCompact_stdSimplex _ _)
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact hc.comp (Continuous.prodMk_right t)
    · intro x y hxy
      simp only [ContinuousMap.coe_mk] at hxy
      have hy := isPt_pt hRF R hK (hval t y)
      rw [← hxy] at hy
      exact hinj t x y (RF.2.2.2.1 _ _ _ (isPt_pt hRF R hK (hval t x)) hy)
  · exact RF.2.2.1 _ _ _ (isPt_pt hRF R hK (hval 0 x)) (h0 x)
  · exact RF.2.2.1 _ _ _ (isPt_pt hRF R hK (hval 1 x)) (h1 x)

omit hRF hK in
lemma wf_inj {f : Fin 3 → V} (hf : Function.Injective f) {x y : Fin 3 → ℝ}
    (h : wf f x = wf f y) : x = y := by
  funext i
  have := congrFun h (f i)
  simpa [wf, hf.eq_iff] using this

omit hRF hK in
lemma valid_wf' {f : Fin 3 → V} (hf : K.pos f) {y : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ y i)
    (h1 : ∑ i, y i = 1) : Valid K (wf f y) := valid_wf (f := f) hf ⟨y, h0, h1⟩

/-- a positive chart is the chart of a positive triangle -/
lemma chart_of_pos {c₀ : C(stdPLTriangle, Y.carrier)} (h : Y.IsPositiveChart c₀) :
    ∃ f, ∃ hf : K.pos f, c₀ = chart hRF R hK hf := by
  obtain ⟨f, hf, hc⟩ := ((hRF V ι K Y R hK).2.2.2.2.1 c₀).1 h
  refine ⟨f, hf, ContinuousMap.ext fun x => eq_of_vec ?_⟩
  rw [hc, chart_vec]

omit hRF hK [Fintype V] in
lemma s3 (y : Fin (2 + 1) → ℝ) : ∑ i, y i = y 0 + y 1 + y 2 := Fin.sum_univ_three y

omit hRF hK [Fintype V] in
@[simp] lemma coe_mk' (f : Fin (2 + 1) → ℝ) (h : f ∈ stdSimplex ℝ (Fin (2 + 1))) :
    ⇑(⟨f, h⟩ : stdPLTriangle) = f := rfl

omit hRF hK [Fintype V] in
@[simp] lemma coe_mk3 (f : Fin 3 → ℝ) (h : f ∈ stdSimplex ℝ (Fin 3)) :
    ⇑(⟨f, h⟩ : stdSimplex ℝ (Fin 3)) = f := rfl

omit hRF hK [Fintype V] in
lemma det3 (M : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) : M.det =
    M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
      M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 :=
  Matrix.det_fin_three M

omit hRF hK [Fintype V] in
lemma aff_mem (P : Fin 3 → stdPLTriangle) (x : stdPLTriangle) :
    (∑ i, (x : Fin 3 → ℝ) i • (P i : Fin 3 → ℝ)) ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun j => ?_, ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (x.2.1 i) ((P i).2.1 j)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hP : ∀ i, ∑ j, (P i : Fin 3 → ℝ) j = 1 := fun i => (P i).2.2
    simp only [← Finset.mul_sum, hP, mul_one]
    exact x.2.2

/-- the affine self-map of Δ² with vertices P i -/
def aff (P : Fin 3 → stdPLTriangle) : C(stdPLTriangle, stdPLTriangle) where
  toFun x := ⟨∑ i, (x : Fin 3 → ℝ) i • (P i : Fin 3 → ℝ), aff_mem P x⟩
  continuous_toFun := Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _

/-- P spans a positively oriented triangle in the open simplex -/
def GoodP (P : Fin 3 → stdPLTriangle) : Prop :=
  (∀ i j, 0 < (P i : Fin 3 → ℝ) j) ∧ 0 < Matrix.det (fun i j => (P i : Fin 3 → ℝ) j)

/-- the affine subchart of the chart of f with vertices P -/
def sub {f : Fin 3 → V} (hf : K.pos f) (P : Fin 3 → stdPLTriangle) :
    C(stdPLTriangle, Y.carrier) := (chart hRF R hK hf).comp (aff P)

lemma iso_same (hAI : AffIso) {f : Fin 3 → V} (hf : K.pos f) {P P' : Fin 3 → stdPLTriangle}
    (hP : GoodP P) (hP' : GoodP P') : IsoIn (intr Y) (sub hRF R hK hf P) (sub hRF R hK hf P') :=
  hAI Y (chart hRF R hK hf) _ _ P P' (chart_pos hRF R hK hf) hP.1 hP'.1 hP.2 hP'.2
    (fun x y hy => by simp only [sub, ContinuousMap.comp_apply]; congr 1; exact Subtype.ext hy.symm)
    (fun x y hy => by simp only [sub, ContinuousMap.comp_apply]; congr 1; exact Subtype.ext hy.symm)

/-- the vertices of the homothety (1 - t/2) h(p, s) + t/2 b at t = 1 -/
def hP (p : stdPLTriangle) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) : Fin 3 → stdPLTriangle :=
  fun i => ⟨fun j => 1 / 2 * ((1 - s) * (p : Fin 3 → ℝ) j + s * (if i = j then 1 else 0)) + 1 / 6,
    fun j => by
      have := stdSimplex.zero_le p j
      have : 0 ≤ (1 - s) * (p : Fin 3 → ℝ) j := mul_nonneg (by linarith) this
      beta_reduce; split_ifs <;> nlinarith,
    by
      have := stdSimplex.sum_eq_one p; simp only [s3] at this ⊢
      fin_cases i <;> simp <;> linear_combination (1 / 2 * (1 - s)) * this⟩

omit hRF hK [Fintype V] in
lemma goodP_hP (p : stdPLTriangle) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    GoodP (hP p s hs0 hs1) := by
  refine ⟨fun i j => ?_, ?_⟩
  · have := stdSimplex.zero_le p j
    have : 0 ≤ (1 - s) * (p : Fin 3 → ℝ) j := mul_nonneg (by linarith) this
    show 0 < 1 / 2 * ((1 - s) * (p : Fin 3 → ℝ) j + s * (if i = j then 1 else 0)) + 1 / 6
    split_ifs <;> nlinarith
  · have h := stdSimplex.sum_eq_one p; simp only [s3] at h
    have : Matrix.det (fun i j => (hP p s hs0 hs1 i : Fin 3 → ℝ) j) = s ^ 2 / 4 := by
      refine (det3 _).trans ?_; simp only [hP]; simp
      have h2 : (p : Fin 3 → ℝ) 2 = 1 - (p : Fin 3 → ℝ) 0 - (p : Fin 3 → ℝ) 1 := by linarith
      rw [h2]; ring
    rw [this]; positivity

omit hRF hK [Fintype V] in
lemma hom_mem (p x : stdPLTriangle) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ((1 - s) • ⇑p + s • ⇑x) ∈ stdSimplex ℝ (Fin (2 + 1)) := by
  refine ⟨fun j => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := stdSimplex.zero_le p j; have := stdSimplex.zero_le x j; nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, stdSimplex.sum_eq_one]; ring

/-- the homothety h(p, s) of Δ² -/
def hom (p : stdPLTriangle) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    C(stdPLTriangle, stdPLTriangle) where
  toFun x := ⟨(1 - s) • ⇑p + s • ⇑x, hom_mem p x s hs0 hs1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.add (Continuous.const_smul (g := fun x : stdPLTriangle =>
      (x : Fin (2 + 1) → ℝ)) continuous_subtype_val s)

lemma sub_hom {f : Fin 3 → V} (hf : K.pos f) (p : stdPLTriangle) (s : ℝ) (hs0 : 0 < s)
    (hs1 : s ≤ 1) : Y.IsPositiveSubchart ((chart hRF R hK hf).comp (hom p s hs0 hs1)) :=
  ⟨chart hRF R hK hf, chart_pos hRF R hK hf, p, s, hs0, hs1, fun x y hy => by
    simp only [ContinuousMap.comp_apply]; congr 1; exact stdSimplex.ext (by rw [hy]; rfl)⟩

omit hRF hK [Fintype V] in
lemma isoIn_end {X : Type} [TopologicalSpace X] {U : Set X} {c c' : C(stdPLTriangle, X)}
    (h : IsoIn U c c') : c = c' ∨ range c' ⊆ U := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs _ =>
    obtain ⟨H, -, -, h1, hU⟩ := hs
    exact Or.inr (by rintro _ ⟨x, rfl⟩; rw [← h1]; exact hU _ _)

omit hRF hK in
lemma exists_xi {w : V → ℝ} {f : Fin 3 → V} (hf : Function.Injective f) (h0 : ∀ v, 0 ≤ w v)
    (h1 : ∑ v, w v = 1) (hs : ∀ v, v ∉ range f → w v = 0) :
    ∃ ξ : stdPLTriangle, wf f ξ = w := by
  have hsum : ∑ i, w (f i) = 1 := by
    rw [← h1, ← Finset.sum_image (fun i _ j _ h => hf h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hs v ?_
    rintro ⟨i, rfl⟩; exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨⟨fun i => w (f i), fun i => h0 _, hsum⟩, funext fun v => ?_⟩
  by_cases hv : v ∈ range f
  · obtain ⟨k, rfl⟩ := hv
    simp [wf, hf.eq_iff]
    try rfl
  · rw [hs v hv]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; rintro rfl; exact hv ⟨i, rfl⟩

include R in
theorem dense (hSh : Shrink) : ChartsDense Y := by
  have RF := hRF V ι K Y R hK
  rintro U hU ⟨x, hx⟩
  obtain ⟨w, f, hw, hf, hs⟩ := RF.1 x
  obtain ⟨ξ, hξ⟩ := exists_xi (hK.inj f hf) hw.1 hw.2.1 hs
  have hcx : chart hRF R hK hf ξ = x := RF.2.2.1 _ _ _ (hξ ▸ isPt_chart hRF R hK hf ξ) hw
  have ho : IsOpen (chart hRF R hK hf ⁻¹' U) := hU.preimage (chart hRF R hK hf).continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho ξ (by simpa [hcx] using hx)
  set s := min (r / 2) 1 with hsdef
  have hs0 : 0 < s := lt_min (by linarith) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  set c := (chart hRF R hK hf).comp (hom ξ s hs0 hs1)
  have hcU : range c ⊆ U := by
    rintro _ ⟨y, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq]
    refine lt_of_le_of_lt ((dist_pi_le_iff hs0.le).2 fun j => ?_) (lt_of_le_of_lt
      (min_le_left _ _) (by linarith))
    simp only [hom, Real.dist_eq]
    have h1 := stdSimplex.zero_le ξ j; have h2 := stdSimplex.le_one ξ j
    have h3 := stdSimplex.zero_le y j; have h4 := stdSimplex.le_one y j
    change |((1 - s) • ⇑ξ + s • ⇑y) j - ξ j| ≤ s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨c', hc', hci, hiso⟩ := (hSh Y).2.1 c (sub_hom hRF R hK hf ξ s hs0 hs1)
  refine ⟨c', hc', fun y hy => ⟨?_, hci hy⟩⟩
  rcases isoIn_end hiso with rfl | h
  · exact hcU hy
  · exact hcU (h hy)

/-- subcharts in the open simplices of f and g are joined -/
def Rel (f g : Fin 3 → V) : Prop := ∃ hf : K.pos f, ∃ hg : K.pos g, ∀ P P', GoodP P → GoodP P' →
  IsoIn (intr Y) (sub hRF R hK hf P) (sub hRF R hK hg P')

omit hRF hK [Fintype V] in
lemma goodP_ex : ∃ P, GoodP P :=
  ⟨_, goodP_hP ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩ 1 one_pos le_rfl⟩

lemma rel_of (hAI : AffIso) {f g : Fin 3 → V} (hf : K.pos f) (hg : K.pos g) {P P'}
    (hP : GoodP P) (hP' : GoodP P')
    (h : IsoIn (intr Y) (sub hRF R hK hf P) (sub hRF R hK hg P')) : Rel hRF R hK f g :=
  ⟨hf, hg, fun Q Q' hQ hQ' => ((iso_same hRF R hK hAI hf hQ hP).trans h).trans
    (iso_same hRF R hK hAI hg hP' hQ')⟩

lemma rel_refl (hAI : AffIso) {f : Fin 3 → V} (hf : K.pos f) : Rel hRF R hK f f :=
  ⟨hf, hf, fun _ _ hQ hQ' => iso_same hRF R hK hAI hf hQ hQ'⟩

lemma rel_symm (hIL : IsoLaws) {f g : Fin 3 → V} (h : Rel hRF R hK f g) : Rel hRF R hK g f := by
  obtain ⟨hf, hg, h⟩ := h
  exact ⟨hg, hf, fun P P' hP hP' => ((hIL.1 _ _ _ _ (h P' P hP' hP)).1)⟩

lemma rel_trans {f g k : Fin 3 → V} (h1 : Rel hRF R hK f g) (h2 : Rel hRF R hK g k) :
    Rel hRF R hK f k := by
  obtain ⟨hf, hg, h1⟩ := h1
  obtain ⟨_hg', hk, h2⟩ := h2
  obtain ⟨Q, hQ⟩ := goodP_ex
  exact ⟨hf, hk, fun P P' hP hP' => (h1 P Q hP hQ).trans (h2 Q P' hQ hP')⟩

/-- cyclically permuted vertices -/
def Prot (P : Fin 3 → stdPLTriangle) : Fin 3 → stdPLTriangle := fun i =>
  ⟨![P i 2, P i 0, P i 1], fun j => by fin_cases j <;> simp, by
    have := stdSimplex.sum_eq_one (P i); rw [s3] at this ⊢; simp; linarith⟩

omit hRF hK [Fintype V] in
@[simp] lemma prot_apply (P : Fin 3 → stdPLTriangle) (i : Fin 3) (j : Fin (2 + 1)) :
    (Prot P i : Fin (2 + 1) → ℝ) j = ![P i 2, P i 0, P i 1] j := rfl

omit hRF hK [Fintype V] in
lemma goodP_rot {P : Fin 3 → stdPLTriangle} (hP : GoodP P) : GoodP (Prot P) := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases j <;> simp [Prot] <;> exact hP.1 _ _
  · have h := hP.2
    have e1 : Matrix.det (fun i j => (P i : Fin 3 → ℝ) j) = _ := det3 _
    have e2 : Matrix.det (fun i j => (Prot P i : Fin 3 → ℝ) j) = _ := det3 _
    show 0 < Matrix.det (fun i j => (Prot P i : Fin 3 → ℝ) j)
    rw [e2]; rw [e1] at h; simp only [prot_apply]; simp; linarith

lemma sub_rot {f : Fin 3 → V} (hf : K.pos f) (hfr : K.pos (f ∘ finRotate 3))
    (P : Fin 3 → stdPLTriangle) : sub hRF R hK hfr P = sub hRF R hK hf (Prot P) := by
  ext x; apply eq_of_vec
  simp only [sub, ContinuousMap.comp_apply, chart_vec]
  simp [aff, prot_apply, Fin.sum_univ_succ]
  module

omit hRF hK in
lemma wf_self {f : Fin 3 → V} (hf : Function.Injective f) (z : Fin 3 → ℝ) (j : Fin 3) :
    wf f z (f j) = z j := by
  simp [wf, hf.eq_iff]

lemma stepA [T2Space Y.carrier] {c : C(stdPLTriangle, Y.carrier)} (hc : Y.IsPositiveSubchart c)
    (hr : range c ⊆ intr Y) :
    ∃ f, ∃ hf : K.pos f, ∃ P, GoodP P ∧ IsoIn (intr Y) c (sub hRF R hK hf P) := by
  have RF := hRF V ι K Y R hK
  obtain ⟨c₀, hc₀, p, s, hs0, hs1, hcx⟩ := hc
  obtain ⟨f, hf, rfl⟩ := chart_of_pos hRF R hK hc₀
  have hfi := hK.inj f hf
  refine ⟨f, hf, hP p s hs0 hs1, goodP_hP p s hs0 hs1, Relation.ReflTransGen.single ?_⟩
  let y : unitInterval → stdPLTriangle → Fin 3 → ℝ := fun t x j =>
    (1 - (t : ℝ) / 2) * ((1 - s) * p j + s * x j) + (t : ℝ) / 2 * (1 / 3)
  have hy0 : ∀ t x j, 0 ≤ y t x j := by
    intro t x j
    have := stdSimplex.zero_le p j; have := stdSimplex.zero_le x j
    have := t.2.1; have := t.2.2
    have : 0 ≤ (1 - s) * p j := mul_nonneg (by linarith) (by assumption)
    show 0 ≤ (1 - (t : ℝ) / 2) * ((1 - s) * p j + s * x j) + (t : ℝ) / 2 * (1 / 3)
    have : 0 ≤ (1 - s) * p j + s * x j := by nlinarith
    have : 0 ≤ 1 - (t : ℝ) / 2 := by linarith
    positivity
  have hy1 : ∀ t x, ∑ j, y t x j = 1 := by
    intro t x
    have h1 := stdSimplex.sum_eq_one p; have h2 := stdSimplex.sum_eq_one x
    rw [s3] at h1 h2; simp only [y, Fin.sum_univ_three]
    linear_combination (1 - (t : ℝ) / 2) * (1 - s) * h1 + (1 - (t : ℝ) / 2) * s * h2
  have hc0 : ∀ x, R.IsPt (c x) (wf f (y 0 x)) := by
    intro x
    rw [hcx x (hom p s hs0 hs1 x) rfl]
    convert isPt_chart hRF R hK hf (hom p s hs0 hs1 x) using 2
    funext j; simp [y, hom]
  refine isoStep_of hRF R hK (intr Y) c _ (fun t x => wf f (y t x)) (fun v => ?_)
    (fun t x => valid_wf' hf (hy0 t x) (hy1 t x)) (fun t x x' h => ?_) (fun t x => ?_) hc0
    (fun x => ?_)
  · have ht : Continuous fun q : unitInterval × stdPLTriangle => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hx : ∀ j, Continuous fun q : unitInterval × stdPLTriangle => (q.2 : Fin 3 → ℝ) j :=
      fun j => (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    simp only [wf]
    refine continuous_finsetSum _ fun i _ => ?_
    split_ifs
    · exact ((continuous_const.sub (ht.div_const 2)).mul (continuous_const.add
        (continuous_const.mul (hx i)))).add ((ht.div_const 2).mul continuous_const)
    · exact continuous_const
  · have e := wf_inj hfi h
    apply stdSimplex.ext; funext j
    have e' := congrFun e j
    simp only [y] at e'
    have ht := t.2.2
    have : (1 - (t : ℝ) / 2) * s * (x j - x' j) = 0 := by linear_combination e'
    rcases mul_eq_zero.1 this with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · linarith
      · linarith
    · linarith
  · by_cases ht : (t : ℝ) = 0
    · have : t = 0 := Subtype.ext ht
      subst this
      rw [RF.2.2.1 _ _ _ (isPt_pt hRF R hK _) (hc0 x)]
      exact hr ⟨x, rfl⟩
    · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      refine intr_of_tri hRF R hK (isPt_pt hRF R hK _) hf fun j => ?_
      rw [wf_self hfi]
      have := hy0 0 x j
      show 0 < (1 - (t : ℝ) / 2) * ((1 - s) * p j + s * x j) + (t : ℝ) / 2 * (1 / 3)
      have h1 : 0 ≤ (1 - s) * p j + s * x j := by simpa [y] using this
      have := t.2.2
      have : 0 ≤ 1 - (t : ℝ) / 2 := by linarith
      positivity
  · show R.IsPt (chart hRF R hK hf (aff (hP p s hs0 hs1) x)) _
    convert isPt_chart hRF R hK hf (aff (hP p s hs0 hs1) x) using 2
    funext j
    have h2 := stdSimplex.sum_eq_one x; rw [s3] at h2
    show y 1 x j = (∑ i, (x : Fin 3 → ℝ) i • (hP p s hs0 hs1 i : Fin 3 → ℝ)) j
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Set.Icc.coe_one]
    simp only [hP, coe_mk3, coe_mk']
    simp only [s3]; fin_cases j <;> simp
    · linear_combination (-(1 / 2 * (1 - s) * (p : Fin 3 → ℝ) 0 + 1 / 6)) * h2
    · linear_combination (-(1 / 2 * (1 - s) * (p : Fin 3 → ℝ) 1 + 1 / 6)) * h2
    · linear_combination (-(1 / 2 * (1 - s) * (p : Fin 3 → ℝ) 2 + 1 / 6)) * h2

/-- Step C: subcharts of two triangles sharing an interior edge are joined -/
def EdgeJ : Prop := ∀ a b p q : V, K.pos ![a, p, q] → K.pos ![b, q, p] →
  Rel hRF R hK ![a, p, q] ![b, q, p]

omit hRF hK [Fintype V] in
lemma rot3 (a b c : V) : (![a, b, c] ∘ finRotate 3) = ![b, c, a] := by
  funext i; fin_cases i <;> rfl

omit hRF hK [Fintype V] in
lemma eta3 (f : Fin 3 → V) : f = ![f 0, f 1, f 2] := by
  funext i; fin_cases i <;> rfl

lemma rel_rot (hAI : AffIso) {a b c : V} (h : K.pos ![a, b, c]) :
    Rel hRF R hK ![a, b, c] ![b, c, a] := by
  have hr := hK.cyc _ h
  rw [rot3] at hr
  obtain ⟨Q, hQ⟩ := goodP_ex
  refine rel_of hRF R hK hAI h hr (goodP_rot hQ) hQ ?_
  have := sub_rot hRF R hK h (by rw [rot3]; exact hr) Q
  rw [← this]
  exact Relation.ReflTransGen.refl

/-- a positive triangle at v containing p -/
def TriAt (K : Tri V ι) (v p : V) (f : Fin 3 → V) : Prop :=
  K.pos f ∧ ∃ x, f = ![v, p, x] ∨ f = ![v, x, p]

omit hRF hK [Fintype V] in
lemma cyc2 (hK : K.Good) {a b c : V} (h : K.pos ![a, b, c]) : K.pos ![c, a, b] := by
  have := hK.cyc _ (hK.cyc _ h); rwa [rot3, rot3] at this

omit hRF hK [Fintype V] in
lemma cyc1 (hK : K.Good) {a b c : V} (h : K.pos ![a, b, c]) : K.pos ![b, c, a] := by
  have := hK.cyc _ h; rwa [rot3] at this

lemma tri_rel (hAI : AffIso) (hIL : IsoLaws) (hE : EdgeJ hRF R hK) {v p : V} {f g : Fin 3 → V}
    (hf : TriAt K v p f) (hg : TriAt K v p g) : Rel hRF R hK f g := by
  have key : ∀ x x', K.pos ![v, p, x] → K.pos ![v, x', p] →
      Rel hRF R hK ![v, p, x] ![v, x', p] := by
    intro x x' h1 h2
    have e1 := rel_symm hRF R hK hIL (rel_rot hRF R hK hAI (cyc2 hK h1))
    have e2 := hE x x' v p (cyc2 hK h1) (cyc1 hK h2)
    have e3 := rel_rot hRF R hK hAI (cyc1 hK (cyc1 hK h2))
    have e4 := rel_rot hRF R hK hAI (cyc1 hK h2)
    exact rel_trans hRF R hK e1 (rel_trans hRF R hK e2 (rel_trans hRF R hK e4 e3))
  obtain ⟨hf, x, rfl | rfl⟩ := hf <;> obtain ⟨hg, x', rfl | rfl⟩ := hg
  · have := hK.opp _ _ _ _ (cyc2 hK hf) (cyc2 hK hg); subst this
    exact rel_refl hRF R hK hAI hf
  · exact key x x' hf hg
  · exact rel_symm hRF R hK hIL (key x' x hg hf)
  · have := hK.opp _ _ _ _ (cyc1 hK hf) (cyc1 hK hg); subst this
    exact rel_refl hRF R hK hAI hf

lemma link_rel (hAI : AffIso) (hIL : IsoLaws) (hE : EdgeJ hRF R hK) (v : V) {p q : V}
    (h : Relation.EqvGen (fun p q => K.pos ![v, p, q]) p q) :
    ((∃ f, TriAt K v p f) ∨ (∃ g, TriAt K v q g)) → (∃ f, TriAt K v p f) ∧ (∃ g, TriAt K v q g) ∧
      ∀ f g, TriAt K v p f → TriAt K v q g → Rel hRF R hK f g := by
  induction h with
  | rel p q h =>
    intro _
    have t1 : TriAt K v p ![v, p, q] := ⟨h, q, Or.inl rfl⟩
    have t2 : TriAt K v q ![v, p, q] := ⟨h, p, Or.inr rfl⟩
    exact ⟨⟨_, t1⟩, ⟨_, t2⟩, fun f g hf hg => rel_trans hRF R hK
      (tri_rel hRF R hK hAI hIL hE hf t1) (tri_rel hRF R hK hAI hIL hE t2 hg)⟩
  | refl p =>
    intro h; have h' : ∃ f, TriAt K v p f := h.elim id id
    exact ⟨h', h', fun f g hf hg => tri_rel hRF R hK hAI hIL hE hf hg⟩
  | symm p q _ ih =>
    intro h
    obtain ⟨a1, a2, a3⟩ := ih h.symm
    exact ⟨a2, a1, fun f g hf hg => rel_symm hRF R hK hIL (a3 g f hg hf)⟩
  | trans p q r _ _ ih1 ih2 =>
    intro h
    rcases h with h | h
    · obtain ⟨a1, a2, a3⟩ := ih1 (Or.inl h)
      obtain ⟨_, b2, b3⟩ := ih2 (Or.inl a2)
      obtain ⟨k, hk⟩ := a2
      exact ⟨a1, b2, fun f g hf hg => rel_trans hRF R hK (a3 f k hf hk) (b3 k g hk hg)⟩
    · obtain ⟨b1, b2, b3⟩ := ih2 (Or.inr h)
      obtain ⟨a1, _, a3⟩ := ih1 (Or.inr b1)
      obtain ⟨k, hk⟩ := b1
      exact ⟨a1, b2, fun f g hf hg => rel_trans hRF R hK (a3 f k hf hk) (b3 k g hk hg)⟩

lemma vert_rel (hAI : AffIso) (hIL : IsoLaws) (hE : EdgeJ hRF R hK) {f g : Fin 3 → V}
    (hf : K.pos f) (hg : K.pos g) (h0 : f 0 = g 0) : Rel hRF R hK f g := by
  rw [eta3 f] at hf ⊢; rw [eta3 g] at hg ⊢
  rw [h0] at hf ⊢
  have hl := hK.link (g 0) (f 1) (g 1) ⟨f 2, Or.inl hf⟩ ⟨g 2, Or.inl hg⟩
  exact (link_rel hRF R hK hAI hIL hE (g 0) hl (Or.inl ⟨_, hf, f 2, Or.inl rfl⟩)).2.2 _ _
    ⟨hf, f 2, Or.inl rfl⟩ ⟨hg, g 2, Or.inl rfl⟩

lemma all_rel (hAI : AffIso) (hIL : IsoLaws) (hE : EdgeJ hRF R hK) (hC : K.Conn)
    {f g : Fin 3 → V} (hf : K.pos f) (hg : K.pos g) : Rel hRF R hK f g := by
  let T : V → Fin 3 → V := fun u => ![u, (hK.cover u).choose, (hK.cover u).choose_spec.choose]
  have hT : ∀ u, K.pos (T u) := fun u => (hK.cover u).choose_spec.choose_spec
  have hT0 : ∀ u, T u 0 = u := fun u => rfl
  have key : ∀ u v, Rel hRF R hK (T u) (T v) := by
    intro u v
    induction hC u v with
    | rel u v h =>
      obtain ⟨x, hx⟩ := h
      exact rel_trans hRF R hK (vert_rel hRF R hK hAI hIL hE (hT u) hx rfl)
        (rel_trans hRF R hK (rel_rot hRF R hK hAI hx)
          (vert_rel hRF R hK hAI hIL hE (cyc1 hK hx) (hT v) rfl))
    | refl u => exact rel_refl hRF R hK hAI (hT u)
    | symm u v _ ih => exact rel_symm hRF R hK hIL ih
    | trans u v w _ _ ih1 ih2 => exact rel_trans hRF R hK ih1 ih2
  exact rel_trans hRF R hK (vert_rel hRF R hK hAI hIL hE hf (hT (f 0)) (hT0 _).symm)
    (rel_trans hRF R hK (key (f 0) (g 0)) (vert_rel hRF R hK hAI hIL hE (hT (g 0)) hg (hT0 _)))

include R in
theorem intConn (hAI : AffIso) (hIL : IsoLaws) (hE : EdgeJ hRF R hK) (hC : K.Conn) :
    IntConn Y := by
  have : T2Space Y.carrier := (hIL.2.2.2 Y).2
  intro c c' hc hc' hr hr'
  obtain ⟨f, hf, P, hP, h1⟩ := stepA hRF R hK hc hr
  obtain ⟨g, hg, P', hP', h2⟩ := stepA hRF R hK hc' hr'
  obtain ⟨_, _, h⟩ := all_rel hRF R hK hAI hIL hE hC hf hg
  exact (h1.trans (h P P' hP hP')).trans (hIL.1 _ _ _ _ h2).1

omit hRF hK [Fintype V] in
lemma swap_eq (a b c : V) : (![a, b, c] ∘ Equiv.swap 0 1) = ![b, a, c] := by
  funext i; fin_cases i <;> rfl

omit hRF [Fintype V] in
lemma distinct {a b p q : V} (ha : K.pos ![a, p, q]) (hb : K.pos ![b, q, p]) :
    a ≠ p ∧ a ≠ q ∧ p ≠ q ∧ b ≠ p ∧ b ≠ q ∧ a ≠ b := by
  have i1 := hK.inj _ ha; have i2 := hK.inj _ hb
  refine ⟨fun e => absurd (@i1 0 1 (by simpa using e)) (by decide),
    fun e => absurd (@i1 0 2 (by simpa using e)) (by decide),
    fun e => absurd (@i1 1 2 (by simpa using e)) (by decide),
    fun e => absurd (@i2 0 2 (by simpa using e)) (by decide),
    fun e => absurd (@i2 0 1 (by simpa using e)) (by decide), ?_⟩
  rintro rfl
  have h1 := cyc1 hK ha
  have h2 := cyc1 hK hb
  have := hK.asym _ h1
  rw [swap_eq] at this
  exact this h2

/-- the edge coordinate t of the moving triangle -/
def tt (u : ℝ) (x : Fin 3 → ℝ) : ℝ := (1 - 2 * u) / 4 + (x 0 - x 1 - x 2) / 16
/-- the edge coordinate η of the moving triangle -/
def et (x : Fin 3 → ℝ) : ℝ := (x 2 - x 1) / 16
/-- the weights of the moving triangle -/
def WW (a b p q : V) (u : ℝ) (x : Fin 3 → ℝ) (v : V) : ℝ :=
  (if v = a then max (tt u x) 0 else 0) + (if v = b then max (-tt u x) 0 else 0) +
    (if v = p then 1 / 2 - et x - |tt u x| / 2 else 0) +
    (if v = q then 1 / 2 + et x - |tt u x| / 2 else 0)

omit hRF hK [Fintype V] in
lemma bounds (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (x : stdPLTriangle) :
    |et x| ≤ 1 / 16 ∧ |tt u x| ≤ 5 / 16 := by
  have h0 := stdSimplex.zero_le x 0; have h1 := stdSimplex.zero_le x 1
  have h2 := stdSimplex.zero_le x 2
  have hs := stdSimplex.sum_eq_one x; rw [s3] at hs
  constructor <;> rw [abs_le] <;> constructor <;> simp only [et, tt] <;> linarith

omit hRF in
lemma valid_WW {a b p q : V} (ha : K.pos ![a, p, q]) (hb : K.pos ![b, q, p]) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (x : stdPLTriangle) : Valid K (WW a b p q u x) := by
  obtain ⟨h1, h2⟩ := bounds u hu0 hu1 x
  have e1 := abs_le.1 h1; have e2 := abs_le.1 h2
  have ab := abs_nonneg (tt u x)
  refine ⟨fun v => ?_, ?_, ?_⟩
  · simp only [WW]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> split_ifs <;>
      first | exact le_max_right _ _ | exact le_refl 0 | linarith
  · simp only [WW, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have := max_zero_add_max_neg_zero_eq_abs_self (tt u x)
    linarith
  · by_cases ht : 0 ≤ tt u x
    · refine ⟨_, ha, fun v hv => ?_⟩
      have hva : v ≠ a := fun e => hv ⟨0, e.symm⟩
      have hvp : v ≠ p := fun e => hv ⟨1, e.symm⟩
      have hvq : v ≠ q := fun e => hv ⟨2, e.symm⟩
      simp only [WW, hva, hvp, hvq, if_false]
      split_ifs
      · simp [max_eq_right (neg_nonpos.2 ht)]
      · simp
    · refine ⟨_, hb, fun v hv => ?_⟩
      have hvb : v ≠ b := fun e => hv ⟨0, e.symm⟩
      have hvq : v ≠ q := fun e => hv ⟨1, e.symm⟩
      have hvp : v ≠ p := fun e => hv ⟨2, e.symm⟩
      simp only [WW, hvb, hvp, hvq, if_false]
      split_ifs
      · simp [max_eq_right (le_of_lt (not_le.1 ht))]
      · simp

omit hRF in
lemma inj_WW {a b p q : V} (ha : K.pos ![a, p, q]) (hb : K.pos ![b, q, p]) (u : ℝ)
    (x y : stdPLTriangle) (h : WW a b p q u x = WW a b p q u y) : x = y := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := distinct hK ha hb
  have ea := congrFun h a; have eb := congrFun h b
  have ep := congrFun h p; have eq := congrFun h q
  simp only [WW, ↓reduceIte, d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm,
    d5.symm, d6.symm, if_false, if_true, add_zero, zero_add] at ea eb ep eq
  have ht : tt u x = tt u y := by
    rw [← max_zero_sub_max_neg_zero_eq_self (tt u x), ← max_zero_sub_max_neg_zero_eq_self (tt u y),
      ea, eb]
  have he : et x = et y := by rw [ht] at ep; linarith
  have hx := stdSimplex.sum_eq_one x; have hy := stdSimplex.sum_eq_one y
  rw [s3] at hx hy
  simp only [tt, et] at ht he
  apply stdSimplex.ext; funext j
  fin_cases j <;> simp <;> linarith

/-- the vertices of the moving triangle at u = 0, in the simplex (a, p, q) -/
def M0 : Fin 3 → Fin 3 → ℝ := ![![10 / 32, 11 / 32, 11 / 32], ![6 / 32, 15 / 32, 11 / 32],
  ![6 / 32, 11 / 32, 15 / 32]]
/-- the vertices of the moving triangle at u = 1, in the simplex (b, q, p) -/
def M1 : Fin 3 → Fin 3 → ℝ := ![![6 / 32, 13 / 32, 13 / 32], ![10 / 32, 9 / 32, 13 / 32],
  ![10 / 32, 13 / 32, 9 / 32]]

omit hRF hK [Fintype V] in
lemma goodP_M (M : Fin 3 → Fin 3 → ℝ) (h0 : ∀ i j, 0 < M i j) (h1 : ∀ i, ∑ j, M i j = 1)
    (hd : 0 < Matrix.det (fun i j => M i j)) :
    ∃ P : Fin 3 → stdPLTriangle, GoodP P ∧ ∀ i j, (P i : Fin 3 → ℝ) j = M i j :=
  ⟨fun i => ⟨M i, fun j => (h0 i j).le, h1 i⟩, ⟨fun i j => h0 i j, hd⟩, fun _ _ => rfl⟩

omit hRF hK [Fintype V] in
lemma M0_good :
    ∃ P : Fin 3 → stdPLTriangle, GoodP P ∧ ∀ i j, (P i : Fin 3 → ℝ) j = M0 i j := by
  refine goodP_M M0 (fun i j => ?_) (fun i => ?_) ?_
  · fin_cases i <;> fin_cases j <;> norm_num [M0]
  · fin_cases i <;> simp [M0, Fin.sum_univ_three] <;> norm_num
  · refine lt_of_lt_of_eq ?_ (det3 _).symm; simp [M0]; norm_num

omit hRF hK [Fintype V] in
lemma M1_good :
    ∃ P : Fin 3 → stdPLTriangle, GoodP P ∧ ∀ i j, (P i : Fin 3 → ℝ) j = M1 i j := by
  refine goodP_M M1 (fun i j => ?_) (fun i => ?_) ?_
  · fin_cases i <;> fin_cases j <;> norm_num [M1]
  · fin_cases i <;> simp [M1, Fin.sum_univ_three] <;> norm_num
  · refine lt_of_lt_of_eq ?_ (det3 _).symm; simp [M1]; norm_num

omit hRF hK in
lemma cont_WW (a b p q v : V) : Continuous fun q' : unitInterval × stdPLTriangle =>
    WW a b p q (q'.1 : ℝ) (q'.2 : Fin 3 → ℝ) v := by
  have ht : Continuous fun q' : unitInterval × stdPLTriangle =>
      tt (q'.1 : ℝ) (q'.2 : Fin 3 → ℝ) := by
    have hu : Continuous fun q' : unitInterval × stdPLTriangle => (q'.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hx : ∀ j, Continuous fun q' : unitInterval × stdPLTriangle => (q'.2 : Fin 3 → ℝ) j :=
      fun j => (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    simp only [tt]
    exact ((continuous_const.sub (continuous_const.mul hu)).div_const 4).add
      ((((hx 0).sub (hx 1)).sub (hx 2)).div_const 16)
  have he : Continuous fun q' : unitInterval × stdPLTriangle => et (q'.2 : Fin 3 → ℝ) := by
    have hx : ∀ j, Continuous fun q' : unitInterval × stdPLTriangle => (q'.2 : Fin 3 → ℝ) j :=
      fun j => (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    simp only [et]; exact ((hx 2).sub (hx 1)).div_const 16
  simp only [WW]
  refine Continuous.add (Continuous.add (Continuous.add ?_ ?_) ?_) ?_ <;> split_ifs
  · exact ht.max continuous_const
  · exact continuous_const
  · exact ht.neg.max continuous_const
  · exact continuous_const
  · exact (continuous_const.sub he).sub (ht.abs.div_const 2)
  · exact continuous_const
  · exact (continuous_const.add he).sub (ht.abs.div_const 2)
  · exact continuous_const

lemma edge (hAI : AffIso) [T2Space Y.carrier] : EdgeJ hRF R hK := by
  intro a b p q ha hb
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := distinct hK ha hb
  obtain ⟨P0, hP0, e0⟩ := M0_good; obtain ⟨P1, hP1, e1⟩ := M1_good
  refine rel_of hRF R hK hAI ha hb hP0 hP1 (Relation.ReflTransGen.single ?_)
  refine isoStep_of hRF R hK (intr Y) _ _ (fun u x => WW a b p q u x) (cont_WW a b p q)
    (fun u x => valid_WW hK ha hb u u.2.1 u.2.2 x) (fun u x y h => inj_WW hK ha hb u x y h)
    (fun u x => ?_) (fun x => ?_) (fun x => ?_)
  · obtain ⟨h1, h2⟩ := bounds u u.2.1 u.2.2 x; have := abs_le.1 h1
    refine intr_of_edge hRF R hK (isPt_pt hRF R hK _) ha hb ?_ ?_ <;>
      simp [WW, d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm,
        d6.symm] <;> linarith
  · show R.IsPt (chart hRF R hK ha (aff P0 x)) _
    convert isPt_chart hRF R hK ha (aff P0 x) using 2
    have hs := stdSimplex.sum_eq_one x; rw [s3] at hs
    have hx0 := stdSimplex.zero_le x 0; have hx1 := stdSimplex.zero_le x 1
    have hx2 := stdSimplex.zero_le x 2
    have ht : 0 < tt 0 x := by simp only [tt]; linarith
    have hc : ∀ j, (aff P0 x : Fin 3 → ℝ) j = ∑ i, (x : Fin 3 → ℝ) i * M0 i j := by
      intro j; show (∑ i, (x : Fin 3 → ℝ) i • (P0 i : Fin 3 → ℝ)) j = _
      simp [Finset.sum_apply, e0]
    funext v
    simp only [wf, Fin.sum_univ_three, hc, WW, Set.Icc.coe_zero, max_eq_left ht.le,
      abs_of_pos ht]
    by_cases hva : v = a
    · subst hva; simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm,
      d6.symm, s3,
      M0, tt, et]; linarith
    by_cases hvp : v = p
    · subst hvp; simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm,
      d6.symm, s3,
      M0, tt, et]; linarith
    by_cases hvq : v = q
    · subst hvq; simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm,
      d6.symm, s3,
      M0, tt, et]; linarith
    by_cases hvb : v = b
    · subst hvb; simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm,
      d6.symm, s3,
      max_eq_right (neg_nonpos.2 ht.le)]
    · simp [hva, hvp, hvq, hvb, Ne.symm hva, Ne.symm hvp, Ne.symm hvq]
  · show R.IsPt (chart hRF R hK hb (aff P1 x)) _
    convert isPt_chart hRF R hK hb (aff P1 x) using 2
    have hs := stdSimplex.sum_eq_one x; rw [s3] at hs
    have hx0 := stdSimplex.zero_le x 0; have hx1 := stdSimplex.zero_le x 1
    have hx2 := stdSimplex.zero_le x 2
    have ht : tt 1 x < 0 := by simp only [tt]; linarith
    have hc : ∀ j, (aff P1 x : Fin 3 → ℝ) j = ∑ i, (x : Fin 3 → ℝ) i * M1 i j := by
      intro j; show (∑ i, (x : Fin 3 → ℝ) i • (P1 i : Fin 3 → ℝ)) j = _
      simp [Finset.sum_apply, e1]
    funext v
    simp only [wf, Fin.sum_univ_three, hc, WW, Set.Icc.coe_one, abs_of_neg ht,
      max_eq_right ht.le, max_eq_left (neg_nonneg.2 ht.le)]
    by_cases hvb : v = b
    · subst hvb; simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm,
      d6.symm, s3,
      M1, tt, et]; linarith
    by_cases hvp : v = p
    · subst hvp; simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm,
      d6.symm, s3,
      M1, tt, et]; linarith
    by_cases hvq : v = q
    · subst hvq; simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm,
      d6.symm, s3,
      M1, tt, et]; linarith
    by_cases hva : v = a
    · subst hva; simp [d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm,
      d4.symm, d5.symm, d6.symm,
      s3]
    · simp [hva, hvp, hvq, hvb, Ne.symm hva, Ne.symm hvp, Ne.symm hvq, Ne.symm hvb]

end Tame

theorem tameEx : RealFacts → IsoLaws → Shrink → AffIso → TameEx := by
  intro hRF hIL hSh hAI V ι _ K Y R hK
  have : T2Space Y.carrier := (hIL.2.2.2 Y).2
  exact ⟨fun hC => Tame.intConn hRF R hK hAI hIL (Tame.edge hRF R hK hAI) hC,
    Tame.dense hRF R hK hSh⟩

end StandardSurfaceConstruction

end
