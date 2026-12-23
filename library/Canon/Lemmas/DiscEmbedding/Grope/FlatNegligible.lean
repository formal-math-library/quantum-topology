import Canon.Lemmas.DiscEmbedding.Grope.Negligible
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.SimplyConnectedFour.Position.PlaneRemoval
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Locally flat surfaces with null-homotopic meridians are negligible

A set `C` is flat at a point when a chart of the ambient space with values in `ℂ × ℂ` carries it
onto `0 × ℂ`.  All small loops round a flat surface near one point are powers of one meridian, so
whether they die in the complement is constant on connected parts of the surface.  When they die
everywhere the surface is negligible.  No smoothness is used: stages with corners qualify.

## Main results

* `DiscEmbedding.hasNullMeridianAt_of_circle`: one null-homotopic small circle suffices at a point.
* `DiscEmbedding.isPathConnected_diff_of_isFlatAt`: flat sets do not disconnect.
* `DiscEmbedding.hasNullMeridianAt_of_isPreconnected`: the property spreads along connected sets.
* `DiscEmbedding.isNegligible_of_hasNullMeridianAt`: null meridians everywhere give negligibility.
-/

open Set Topology Metric Complex SimplyConnectedFour
open scoped unitInterval
open FundamentalGroup (RepresentsLoop fromPath)

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M]

/-- The set `C` is flat at `y`: a chart about `y` carries it onto `0 × ℂ`. -/
def IsFlatAt (C : Set M) (y : M) : Prop :=
  ∃ e : OpenPartialHomeomorph (ℂ × ℂ) M, y ∈ e.target ∧ ∀ q ∈ e.source, e q ∈ C ↔ q.1 = 0

/-- A box of `C` in `W`: an open embedding of `ℂ × ℂ` into `W` carrying `0 × ℂ` onto `C`. -/
def IsPlaneBox (W C : Set M) (b : ℂ × ℂ → M) : Prop :=
  IsOpenEmbedding b ∧ ∀ q, b q ∈ W ∧ (b q ∈ C ↔ q.1 = 0)

/-- The small loops round `C` about `y` are null-homotopic in `W \ C`. -/
def HasNullMeridianAt (W C : Set M) (y : M) : Prop :=
  ∃ V ∈ 𝓝 y, ∀ γ : C(Circle, ↥(W \ C)), (∀ z, (γ z : M) ∈ V) → γ.Nullhomotopic

/-- A chart carrying `0 × ℂ` onto `C` restricts to boxes whose unit circle is any small one. -/
theorem exists_planeBox_of_chart {W C : Set M} (e : OpenPartialHomeomorph (ℂ × ℂ) M)
    (he : ∀ q ∈ e.source, e q ∈ C ↔ q.1 = 0) {w : ℂ} (hw : ((0 : ℂ), w) ∈ e.source)
    (hW : IsOpen W) (hwW : e (0, w) ∈ W) {r : ℝ} (hr : 0 < r) :
    ∃ (b : ℂ × ℂ → M) (k : ℝ), IsPlaneBox W C b ∧ b (0, 0) = e (0, w) ∧ 0 < k ∧ k ≤ r ∧
      ∀ z : ℂ, ‖z‖ = 1 → b (z, 0) = e ((k : ℂ) * z, w) := by
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1
    (e.continuousOn.isOpen_inter_preimage e.open_source hW) (0, w) ⟨hw, hwW⟩
  set δ := min η r
  have hδ : 0 < δ := lt_min hη hr
  set φ := (OpenPartialHomeomorph.univBall (0 : ℂ) δ).prod
    (OpenPartialHomeomorph.univBall w δ) with hφ
  have hφs : φ.source = univ := by simp [hφ]
  have hφmem : ∀ q, φ q ∈ e.source ∩ e ⁻¹' W := fun q => hsub <| by
    have h1 := (OpenPartialHomeomorph.univBall (0 : ℂ) δ).map_source (x := q.1) (by simp)
    have h2 := (OpenPartialHomeomorph.univBall w δ).map_source (x := q.2) (by simp)
    rw [OpenPartialHomeomorph.univBall_target _ hδ] at h1 h2
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_left _ _) h1, ball_subset_ball (min_le_left _ _) h2⟩
  have hψ : (φ.trans e).source = univ := eq_univ_of_forall fun q =>
    ⟨show q ∈ φ.source by rw [hφs]; trivial, (hφmem q).1⟩
  refine ⟨fun q => e (φ q), δ * (√(1 + 1 ^ 2))⁻¹,
    ⟨(φ.trans e).isOpenEmbedding hψ, fun q => ⟨(hφmem q).2, ?_⟩⟩, ?_, by positivity, ?_,
    fun z hz => ?_⟩
  · rw [he _ (hφmem q).1]
    show OpenPartialHomeomorph.univBall (0 : ℂ) δ q.1 = 0 ↔ _
    refine ⟨fun h0 => ?_, fun h0 => by rw [h0]; exact OpenPartialHomeomorph.univBall_apply_zero _ _⟩
    exact (OpenPartialHomeomorph.univBall (0 : ℂ) δ).injOn (by simp) (by simp)
      (h0.trans (OpenPartialHomeomorph.univBall_apply_zero _ _).symm)
  · show e (OpenPartialHomeomorph.univBall (0 : ℂ) δ 0, OpenPartialHomeomorph.univBall w δ 0) = _
    rw [OpenPartialHomeomorph.univBall_apply_zero, OpenPartialHomeomorph.univBall_apply_zero]
  · exact (mul_le_of_le_one_right hδ.le (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num)))).trans
      (min_le_right _ _)
  · show e (OpenPartialHomeomorph.univBall (0 : ℂ) δ z, OpenPartialHomeomorph.univBall w δ 0) = _
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    simp [OpenPartialHomeomorph.univBall, dif_pos hδ, OpenPartialHomeomorph.unitBallBall,
      OpenPartialHomeomorph.univUnitBall, Complex.real_smul, hz]
    ring_nf

/-- A flat point has a box in any open set about it. -/
theorem IsFlatAt.exists_planeBox {W C : Set M} {y : M} (h : IsFlatAt C y) (hW : IsOpen W)
    (hy : y ∈ W) (hyC : y ∈ C) : ∃ b, IsPlaneBox W C b ∧ b (0, 0) = y := by
  obtain ⟨e, hye, he⟩ := h
  have hp : e.symm y = (0, (e.symm y).2) := Prod.ext
    ((he _ (e.map_target hye)).1 ((e.right_inv hye).symm ▸ hyC)) rfl
  have hyp : e (0, (e.symm y).2) = y := by rw [← hp]; exact e.right_inv hye
  obtain ⟨b, k, hb, hb0, -⟩ := exists_planeBox_of_chart e he (hp ▸ e.map_target hye) hW
    (hyp.symm ▸ hy) one_pos
  exact ⟨b, hb, hb0.trans hyp⟩

variable {W C : Set M} {b : ℂ × ℂ → M}

/-- The circle of radius `r` round `0 × ℂ` at height `e`, read in a box. -/
def IsPlaneBox.circle (hb : IsPlaneBox W C b) {r : ℝ} (hr : r ≠ 0) (e : ℂ) :
    C(Circle, ↥(W \ C)) :=
  ⟨fun z => ⟨b ((r : ℂ) * z, e), (hb.2 _).1, fun h => by
      simpa [hr] using (hb.2 _).2.1 h⟩,
    Continuous.subtype_mk (hb.1.continuous.comp (by fun_prop)) _⟩

/-- The circles round `0 × ℂ` in a box are freely homotopic. -/
theorem IsPlaneBox.circle_homotopic (hb : IsPlaneBox W C b) {r : ℝ} (hr : 0 < r) (e : ℂ) :
    (hb.circle hr.ne' e).Homotopic (hb.circle one_ne_zero 0) := by
  refine ⟨{ toFun := fun p => ⟨b ((((1 - (p.1 : ℝ)) * r + p.1 : ℝ) : ℂ) * p.2,
                ((1 - (p.1 : ℝ) : ℝ) : ℂ) * e), (hb.2 _).1, fun h => ?_⟩
            continuous_toFun := Continuous.subtype_mk (hb.1.continuous.comp (by fun_prop)) _
            map_zero_left := fun z => Subtype.ext (by simp [circle])
            map_one_left := fun z => Subtype.ext (by simp [circle]) }⟩
  have h0 := (hb.2 _).2.1 h
  simp only [mul_eq_zero, ofReal_eq_zero, Circle.coe_ne_zero, or_false] at h0
  have hpos : 0 < (1 - (p.1 : ℝ)) * r + p.1 := by
    rcases eq_or_lt_of_le p.1.2.2 with h1 | h1
    · simp [h1]
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hr) p.1.2.1
  exact hpos.ne' h0

/-- If the unit circle of a box is null-homotopic off `C`, so is every loop in the box off `C`. -/
theorem IsPlaneBox.nullhomotopic (hb : IsPlaneBox W C b)
    (hnull : (hb.circle one_ne_zero 0).Nullhomotopic) (γ : C(Circle, ↥(W \ C)))
    (hγ : ∀ z, (γ z : M) ∈ range b) : γ.Nullhomotopic := by
  set B : (ℂ × ℂ) ≃ₜ range b := hb.1.isEmbedding.toHomeomorph
  set q : Circle → ℂ × ℂ := fun z => B.symm ⟨γ z, hγ z⟩ with hq_def
  have hq : ∀ z, b (q z) = γ z := fun z => congrArg Subtype.val (B.apply_symm_apply ⟨γ z, hγ z⟩)
  have hqc : Continuous q := B.symm.continuous.comp
    ((continuous_subtype_val.comp γ.continuous).subtype_mk _)
  have hq0 : ∀ z, (q z).1 ≠ 0 := fun z h => (γ z).2.2 (hq z ▸ (hb.2 _).2.2 h)
  have hu : ∀ z, (q z).1 / (‖(q z).1‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun z => by
    rw [Submonoid.unitSphere, ← SetLike.mem_coe]
    simp [norm_ne_zero_iff.2 (hq0 z)]
  let u : C(Circle, Circle) := ⟨fun z => ⟨(q z).1 / (‖(q z).1‖ : ℂ), hu z⟩,
    Continuous.subtype_mk ((continuous_fst.comp hqc).div₀
      (continuous_ofReal.comp (continuous_fst.comp hqc).norm)
      fun z => by simpa using hq0 z) hu⟩
  set k : I × Circle → ℝ := fun p => (1 - (p.1 : ℝ)) + p.1 / ‖(q p.2).1‖
  have hk : ∀ p, 0 < k p := fun p => by
    have h1 := norm_pos_iff.2 (hq0 p.2)
    rcases eq_or_lt_of_le p.1.2.2 with h | h
    · simp only [k, h, sub_self, zero_add]; positivity
    · exact add_pos_of_pos_of_nonneg (by linarith) (div_nonneg p.1.2.1 h1.le)
  have hkc : Continuous k := (continuous_const.sub (by fun_prop)).add
    ((by fun_prop : Continuous fun p : I × Circle => (p.1 : ℝ)).div₀
      (continuous_fst.comp (hqc.comp continuous_snd)).norm fun p => (norm_pos_iff.2 (hq0 p.2)).ne')
  have hom : γ.Homotopic ((hb.circle one_ne_zero 0).comp u) := by
    refine ⟨{ toFun := fun p => ⟨b ((k p : ℂ) * (q p.2).1,
                  ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (q p.2).2), (hb.2 _).1, fun h => ?_⟩
              continuous_toFun := Continuous.subtype_mk (hb.1.continuous.comp
                (((continuous_ofReal.comp hkc).mul
                  (continuous_fst.comp (hqc.comp continuous_snd))).prodMk
                  ((by fun_prop : Continuous fun p : I × Circle => ((1 - (p.1 : ℝ) : ℝ) : ℂ)).mul
                    (continuous_snd.comp (hqc.comp continuous_snd))))) _
              map_zero_left := fun z => Subtype.ext (by simp [k, hq])
              map_one_left := fun z => Subtype.ext (by
                show b _ = b (((1 : ℝ) : ℂ) * ((q z).1 / (‖(q z).1‖ : ℂ)), 0)
                simp [k, div_eq_mul_inv, mul_comm]) }⟩
    exact hq0 p.2 ((mul_eq_zero.1 ((hb.2 _).2.1 h)).resolve_left (by exact_mod_cast (hk p).ne'))
  obtain ⟨x, hx⟩ := hnull.comp_left u
  exact ⟨x, hom.trans hx⟩

/-- At a point of a box small loops die exactly when the unit circle of the box does. -/
theorem IsPlaneBox.hasNullMeridianAt_iff (hb : IsPlaneBox W C b) (e : ℂ) :
    HasNullMeridianAt W C (b (0, e)) ↔ (hb.circle one_ne_zero 0).Nullhomotopic := by
  refine ⟨fun ⟨V, hV, hnull⟩ => ?_, fun h => ⟨range b, hb.1.isOpen_range.mem_nhds (mem_range_self _),
    hb.nullhomotopic h⟩⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (hb.1.continuous.continuousAt.preimage_mem_nhds hV)
  obtain ⟨x, hx⟩ := hnull (hb.circle (half_pos hε).ne' e) fun z => hsub (by
    rw [mem_ball, dist_eq_norm, Prod.norm_def]
    simp [abs_of_pos hε, Circle.norm_coe, hε])
  exact ⟨x, (hb.circle_homotopic (half_pos hε) e).symm.trans hx⟩

/-- One null-homotopic circle round `C` in a chart kills the small loops at its centre. -/
theorem hasNullMeridianAt_of_circle (e : OpenPartialHomeomorph (ℂ × ℂ) M)
    (he : ∀ q ∈ e.source, e q ∈ C ↔ q.1 = 0) {w : ℂ} {r : ℝ} (hr : 0 < r) (hW : IsOpen W)
    (hsub : ∀ a : ℂ, ‖a‖ ≤ r → (a, w) ∈ e.source ∧ e (a, w) ∈ W)
    (γ : C(Circle, ↥(W \ C))) (hγ : ∀ z : Circle, (γ z : M) = e ((r : ℂ) * z, w))
    (hnull : γ.Nullhomotopic) : HasNullMeridianAt W C (e (0, w)) := by
  obtain ⟨h0s, h0W⟩ := hsub 0 (by simpa using hr.le)
  obtain ⟨b, k, hb, hb0, hk, hkr, hround⟩ := exists_planeBox_of_chart e he h0s hW h0W hr
  rw [← hb0, hb.hasNullMeridianAt_iff]
  have hmem : ∀ (t : I) (z : Circle),
      ‖(((1 - (t : ℝ)) * r + t * k : ℝ) : ℂ) * z‖ ≤ r ∧ 0 < (1 - (t : ℝ)) * r + t * k := fun t z => by
    have h1 : k ≤ (1 - (t : ℝ)) * r + t * k := by nlinarith [t.2.1, t.2.2]
    refine ⟨?_, hk.trans_le h1⟩
    rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg (hk.le.trans h1)]
    nlinarith [t.2.1, t.2.2]
  have hom : γ.Homotopic (hb.circle one_ne_zero 0) := by
    refine ⟨{ toFun := fun p : I × Circle => ⟨e ((((1 - (p.1 : ℝ)) * r + p.1 * k : ℝ) : ℂ) * p.2, w),
                (hsub _ (hmem p.1 p.2).1).2, fun h => ?_⟩
              continuous_toFun := Continuous.subtype_mk (e.continuousOn.comp_continuous
                (f := fun p : I × Circle =>
                  (((((1 - (p.1 : ℝ)) * r + p.1 * k : ℝ) : ℂ) * p.2), w))
                (by fun_prop) fun p => (hsub _ (hmem p.1 p.2).1).1) _
              map_zero_left := fun z => Subtype.ext (by simp [hγ])
              map_one_left := fun z => Subtype.ext (by
                simp [IsPlaneBox.circle, hround _ (Circle.norm_coe z)]) }⟩
    have := (he _ (hsub _ (hmem p.1 p.2).1).1).1 h
    simp only [mul_eq_zero, ofReal_eq_zero, Circle.coe_ne_zero, or_false] at this
    exact (hmem p.1 p.2).2.ne' this
  obtain ⟨x, hx⟩ := hnull
  exact ⟨x, hom.symm.trans hx⟩

/-- Along a connected part of a flat set the small loops die everywhere or nowhere. -/
theorem hasNullMeridianAt_of_isPreconnected {S : Set M} (hS : IsPreconnected S) (hSW : S ⊆ W ∩ C)
    (hW : IsOpen W) (hflat : ∀ y ∈ S, IsFlatAt C y) {y₀ : M} (hy₀ : y₀ ∈ S)
    (h : HasNullMeridianAt W C y₀) {y : M} (hy : y ∈ S) : HasNullMeridianAt W C y := by
  by_contra hbad
  set O : Prop → Set M := fun P => {x | ∃ b, ∃ hb : IsPlaneBox W C b,
    x ∈ range b ∧ ((hb.circle one_ne_zero 0).Nullhomotopic ↔ P)}
  have hO : ∀ P, IsOpen (O P) := fun P => isOpen_iff_mem_nhds.2 fun x ⟨b, hb, hxb, hP⟩ =>
    Filter.mem_of_superset (hb.1.isOpen_range.mem_nhds hxb) fun x' hx' => ⟨b, hb, hx', hP⟩
  have hiff : ∀ x ∈ S, ∀ P, x ∈ O P → (HasNullMeridianAt W C x ↔ P) := by
    rintro x hx P ⟨b, hb, ⟨⟨a, e⟩, rfl⟩, hP⟩
    obtain rfl : a = 0 := (hb.2 (a, e)).2.1 (hSW hx).2
    exact (hb.hasNullMeridianAt_iff e).trans hP
  have hin : ∀ x ∈ S, x ∈ O (HasNullMeridianAt W C x) := fun x hx => by
    obtain ⟨b, hb, rfl⟩ := (hflat x hx).exists_planeBox hW (hSW hx).1 (hSW hx).2
    exact ⟨b, hb, mem_range_self _, (hb.hasNullMeridianAt_iff 0).symm⟩
  obtain ⟨x, hxS, hxT, hxF⟩ := hS (O True) (O False) (hO _) (hO _)
    (fun x hx => (em (HasNullMeridianAt W C x)).imp (fun h' => by simpa [h'] using hin x hx)
      fun h' => by simpa [h'] using hin x hx)
    ⟨y₀, hy₀, by simpa [h] using hin y₀ hy₀⟩ ⟨y, hy, by simpa [hbad] using hin y hy⟩
  exact (hiff x hxS _ hxF).1 ((hiff x hxS _ hxT).2 trivial)

/-- A null-homotopy of a loop stays in the path component of the loop. -/
theorem nullhomotopic_codRestrict {A B W' : Set M} (hBA : B ⊆ A) (hAW : A ⊆ W') {x : M}
    (hB : A ∩ pathComponentIn W' x ⊆ B) (γ : C(Circle, ↥B)) (hx : (γ 1 : M) ∈ pathComponentIn W' x)
    (h : ((ContinuousMap.inclusion hBA).comp γ).Nullhomotopic) : γ.Nullhomotopic := by
  obtain ⟨a, ⟨H⟩⟩ := h
  have hr : IsPathConnected (range fun p : I × Circle => (H p : M)) := by
    have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
    rw [← image_univ, ← univ_prod_univ]
    exact (isPathConnected_univ.prod isPathConnected_univ).image
      (continuous_subtype_val.comp H.continuous)
  have hsub : (range fun p : I × Circle => (H p : M)) ⊆ pathComponentIn W' x := by
    rw [← pathComponentIn_congr hx]
    exact hr.subset_pathComponentIn ⟨((0 : I), (1 : Circle)), congrArg Subtype.val (H.apply_zero 1)⟩
      (range_subset_iff.2 fun p => hAW (H p).2)
  have hmem : ∀ p, (H p : M) ∈ B := fun p => hB ⟨(H p).2, hsub (mem_range_self p)⟩
  refine ⟨⟨a, by simpa using hmem (1, 1)⟩, ⟨{
    toFun := fun p => ⟨H p, hmem p⟩
    continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
    map_zero_left := fun z => Subtype.ext (congrArg Subtype.val (H.apply_zero z) :)
    map_one_left := fun z => Subtype.ext (by simp) }⟩⟩

/-- **A flat set whose small loops die is negligible.** -/
theorem isNegligible_of_hasNullMeridianAt [T2Space M] [LocallyPathConnectedSpace M]
    (hW : IsOpen W) (hC : IsClosed (Subtype.val ⁻¹' C : Set W))
    (hflat : ∀ y ∈ W ∩ C, IsFlatAt C y) (hnull : ∀ y ∈ W ∩ C, HasNullMeridianAt W C y) :
    IsNegligible W C := fun γ hγ => by
  set x : M := (γ 1 : M) with hx_def
  set Z := pathComponentIn W x with hZ_def
  have hxW : x ∈ W := (γ 1).2.1
  have hxZ : x ∈ Z := mem_pathComponentIn_self hxW
  have hZW : Z ⊆ W := pathComponentIn_subset
  have hZo : IsOpen Z := hW.pathComponentIn x
  have : PathConnectedSpace Z :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_pathComponentIn hxW)
  have : LocallyPathConnectedSpace Z := hZo.locallyPathConnectedSpace
  set C₀ : Set Z := Subtype.val ⁻¹' C
  have hC₀ : IsClosed C₀ := hC.preimage (continuous_inclusion hZW)
  choose b hb hb0 using fun y : C₀ =>
    (hflat _ ⟨hZW y.1.2, y.2⟩).exists_planeBox hW (hZW y.1.2) y.2
  have hbZ : ∀ y q, b y q ∈ Z := fun y q => by
    have h : IsPathConnected (range (b y)) := isPathConnected_range (hb y).1.continuous
    have h' : range (b y) ⊆ pathComponentIn W y.1.1 :=
      h.subset_pathComponentIn ⟨(0, 0), hb0 y⟩ (range_subset_iff.2 fun q => ((hb y).2 q).1)
    rw [pathComponentIn_congr y.1.2] at h'
    exact h' (mem_range_self q)
  have hemb : ∀ y, IsEmbedding fun q => (⟨b y q, hbZ y q⟩ : Z) := fun y =>
    (hb y).1.isEmbedding.codRestrict _ (hbZ y)
  let c : C₀ → PlaneChart ℂ Z C₀ := fun y =>
    { source := range fun q => (⟨b y q, hbZ y q⟩ : Z)
      isOpen_source := by
        rw [show (range fun q => (⟨b y q, hbZ y q⟩ : Z)) = Subtype.val ⁻¹' range (b y) from
          Set.ext fun z => ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩,
            fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩]
        exact (hb y).1.isOpen_range.preimage continuous_subtype_val
      toHomeomorph := (hemb y).toHomeomorph.symm
      mem_iff := fun z => by
        obtain ⟨z, q, rfl⟩ := z
        show b y q ∈ C ↔ _
        rw [((hb y).2 q).2, show (hemb y).toHomeomorph.symm ⟨⟨b y q, hbZ y q⟩, mem_range_self q⟩ = q
          from (hemb y).toHomeomorph.symm_apply_apply q] }
  have hcov : C₀ ⊆ ⋃ y, (c y).source := fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, (0, 0), Subtype.ext (hb0 ⟨y, hy⟩)⟩
  have : PathConnectedSpace ↥C₀ᶜ := isPathConnected_iff_pathConnectedSpace.1
    (hC₀.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨⟨x, hxZ⟩, (γ 1).2.2⟩, PlaneChart.isPreconnected_compl hC₀ c hcov⟩)
  -- the loop, moved into the component
  let ι : C(↥C₀ᶜ, ↥(W \ C)) := ⟨fun z => ⟨z.1.1, hZW z.1.2, z.2⟩, by fun_prop⟩
  have hlift : ∀ l : C(Circle, ↥C₀ᶜ), (ι.comp l).Nullhomotopic → l.Nullhomotopic := fun l hl => by
    let e : C(↥C₀ᶜ, ↥(Z \ C)) := ⟨fun z => ⟨z.1.1, z.1.2, z.2⟩, by fun_prop⟩
    let e' : C(↥(Z \ C), ↥C₀ᶜ) := ⟨fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩, by fun_prop⟩
    have h1 : (e.comp l).Nullhomotopic :=
      nullhomotopic_codRestrict (sdiff_subset_sdiff_left hZW) sdiff_subset
        (fun z hz => ⟨hz.2, hz.1.2⟩) (e.comp l) (l 1).1.2 hl
    exact h1.comp_right e'
  let γ₀ : C(Circle, ↥C₀ᶜ) := ⟨fun z => ⟨⟨γ z, by
    have h : IsPathConnected (range fun z => (γ z : M)) := by
      exact isPathConnected_range (continuous_subtype_val.comp γ.continuous)
    exact h.subset_pathComponentIn (mem_range_self 1) (range_subset_iff.2 fun z => (γ z).2.1)
      (mem_range_self z)⟩, (γ z).2.2⟩, by fun_prop⟩
  suffices h : γ₀.Nullhomotopic by exact h.comp_right ι
  obtain ⟨hs, hk⟩ := PlaneChart.surjective_map_val_and_ker hC₀ c hcov (γ₀ 1)
    fun y => PathConnectedSpace.somePath (c y).base (γ₀ 1)
  set v : C(↥C₀ᶜ, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  have hγ₀ := FundamentalGroup.representsLoop_circleClass γ₀
  have hker : FundamentalGroup.circleClass γ₀ ∈ (FundamentalGroup.map v (γ₀ 1)).ker := by
    refine MonoidHom.mem_ker.2 ((hγ₀.map v).eq_one_iff_nullhomotopic.2 ?_)
    exact nullhomotopic_codRestrict hZW subset_rfl (fun z hz => hz.2) (v.comp γ₀) (γ₀ 1).1.2 hγ
  have hone : ∀ y, fromPath (Path.Homotopic.Quotient.mk (c y).meridian) = 1 := fun y => by
    let l : C(Circle, ↥C₀ᶜ) :=
      ⟨fun z => ⟨⟨b y (z, 0), hbZ y _⟩, fun h => Circle.coe_ne_zero z (((hb y).2 _).2.1 h)⟩,
        Continuous.subtype_mk (Continuous.subtype_mk
          ((hb y).1.continuous.comp (by fun_prop)) _) _⟩
    have hl : l.Nullhomotopic := hlift l <| by
      have h0 := ((hb y).hasNullMeridianAt_iff 0).1 (hb0 y ▸ hnull _ ⟨hZW y.1.2, y.2⟩)
      convert h0 using 1
      ext z
      simp [ι, l, IsPlaneBox.circle]
    refine (FundamentalGroup.representsLoop_fromPath (c y).meridian l fun t => ?_).eq_one_iff_nullhomotopic.2 hl
    refine Subtype.ext (Subtype.ext ?_)
    show b y _ = b y (_, 0)
    rw [Circle.coe_exp]
    push_cast
    rfl
  rw [hk] at hker
  refine hγ₀.eq_one_iff_nullhomotopic.1 (Subgroup.mem_bot.1 ?_)
  refine Subgroup.normalClosure_le_normal ?_ hker
  rintro _ ⟨y, rfl⟩
  exact Subgroup.mem_bot.2 ((congrArg _ (hone y)).trans (map_one _))

/-- **A flat set does not disconnect** an open set in which it is closed. -/
theorem isPathConnected_diff_of_isFlatAt [LocallyPathConnectedSpace M] {W C : Set M}
    (hW : IsOpen W) (hWc : IsPathConnected W) (hC : IsClosed (Subtype.val ⁻¹' C : Set W))
    (hflat : ∀ y ∈ W ∩ C, IsFlatAt C y) : IsPathConnected (W \ C) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hWc
  set C₀ : Set W := Subtype.val ⁻¹' C
  choose b hb hb0 using fun y : C₀ => (hflat _ ⟨y.1.2, y.2⟩).exists_planeBox hW y.1.2 y.2
  have hemb : ∀ y, Topology.IsEmbedding fun q => (⟨b y q, ((hb y).2 q).1⟩ : W) := fun y =>
    (hb y).1.isEmbedding.codRestrict _ fun q => ((hb y).2 q).1
  let c : C₀ → PlaneChart ℂ W C₀ := fun y =>
    { source := range fun q => (⟨b y q, ((hb y).2 q).1⟩ : W)
      isOpen_source := by
        rw [show (range fun q => (⟨b y q, ((hb y).2 q).1⟩ : W)) = Subtype.val ⁻¹' range (b y) from
          Set.ext fun z => ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩,
            fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩]
        exact (hb y).1.isOpen_range.preimage continuous_subtype_val
      toHomeomorph := (hemb y).toHomeomorph.symm
      mem_iff := fun z => by
        obtain ⟨z, q, rfl⟩ := z
        show b y q ∈ C ↔ _
        rw [((hb y).2 q).2, show (hemb y).toHomeomorph.symm
          ⟨⟨b y q, ((hb y).2 q).1⟩, mem_range_self q⟩ = q
          from (hemb y).toHomeomorph.symm_apply_apply q] }
  have hpre : IsPreconnected C₀ᶜ := PlaneChart.isPreconnected_compl hC c fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, (0, 0), Subtype.ext (hb0 ⟨y, hy⟩)⟩
  have heq : W \ C = Subtype.val '' C₀ᶜ :=
    Set.ext fun z => ⟨fun hz => ⟨⟨z, hz.1⟩, hz.2, rfl⟩, fun ⟨w, hw, he⟩ => he ▸ ⟨w.2, hw⟩⟩
  have hne : (W \ C).Nonempty := by
    obtain ⟨x, hx⟩ := hWc.nonempty
    by_cases hxC : x ∈ C
    · refine ⟨b ⟨⟨x, hx⟩, hxC⟩ (1, 0), ((hb _).2 _).1, fun hc => ?_⟩
      exact one_ne_zero (((hb _).2 _).2.1 hc)
    · exact ⟨x, hx, hxC⟩
  refine IsOpen.isConnected_iff_isPathConnected ?_ |>.1
    ⟨hne, heq ▸ hpre.image _ continuous_subtype_val.continuousOn⟩
  rw [heq]
  exact hW.isOpenMap_subtype_val _ hC.isOpen_compl

end DiscEmbedding
