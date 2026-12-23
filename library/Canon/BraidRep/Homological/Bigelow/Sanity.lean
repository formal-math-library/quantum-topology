import Canon.BraidRep.Homological.Bigelow
import Canon.BraidRep.Homological.PlatDisc.Sanity
import Canon.Lemmas.Braid.Homological.Conf.MiddleTwistValue
import Canon.Lemmas.Braid.Homological.Conf.PlatTorusValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Tests for Bigelow's ball, torus and pairing

The orientation functional, the lifted handles, the ball, the figure eights, the torus and the
values of the pairing of the ball with the torus, one of which has a power of `t`, and the images
of the handles under the lifts of homeomorphisms.
-/


noncomputable section

namespace Braid.BigelowSanity

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace Topology
open _root_.Complex (I)

open Braid.PlatDisc

variable {n : ℕ} (D : PlatDisc n) (c : D.BaseLift)

/-! ### The orientation functional -/

/-- The intersection class is the class of the chart with that neighbourhood and map. -/
theorem intersectionClass_eq_localClass {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    [Zero E] {U : Set X} (f : C(U, E)) (hU : IsOpen U)
    (hZ : IsClosed (Subtype.val '' (f ⁻¹' {0}))) (k : ℕ) :
    intersectionClass f hU hZ k = (⟨U, hU, f, hZ⟩ : ZeroSetChart X E).localClass ℤ k :=
  rfl

/-- The standard torus class at the origin has the value one. -/
theorem orientationFunctional_torusClass (m : ℕ) :
    orientationFunctional m ((intersectionClass (torusCoord m)
        (Manifold.FlatTorus.isOpenEmbedding_param 0).isOpen_range
        (isClosed_zero_torusCoord m) m).hom
          (Manifold.FlatTorus.torusClass m)) = 1 :=
  Classical.choose_spec (exists_orientationFunctional m)

/-- It is one to one and onto in every dimension. -/
theorem bijective_orientationFunctional (m : ℕ) :
    Function.Bijective (orientationFunctional m) :=
  (Classical.choose (exists_orientationFunctional m)).bijective

/-- The value on the torus class determines it. -/
theorem eq_orientationFunctional (m : ℕ)
    (L : relativeHomology ℤ (univ : Set (Fin m → ℝ)) ({0}ᶜ : Set (Fin m → ℝ))
        (subset_univ _) m →ₗ[ℤ] ℤ)
    (hL : L ((intersectionClass (torusCoord m)
        (Manifold.FlatTorus.isOpenEmbedding_param 0).isOpen_range
        (isClosed_zero_torusCoord m) m).hom
          (Manifold.FlatTorus.torusClass m)) = 1) :
    L = orientationFunctional m := by
  refine LinearMap.ext fun x => ?_
  set μ := (intersectionClass (torusCoord m)
        (Manifold.FlatTorus.isOpenEmbedding_param 0).isOpen_range
        (isClosed_zero_torusCoord m) m).hom
          (Manifold.FlatTorus.torusClass m) with hμ
  have hx : x = orientationFunctional m x • μ :=
    (bijective_orientationFunctional m).1 (by
      rw [map_zsmul, hμ, orientationFunctional_torusClass, smul_eq_mul, mul_one])
  conv_lhs => rw [hx]
  rw [map_zsmul, hL, smul_eq_mul, mul_one]

/-- It counts transverse zeros on the torus with the products of their signs. -/
theorem orientationFunctional_eq_sum_signs (m : ℕ)
    (e : ZeroSetChart (Manifold.FlatTorus (m + 1)) (Fin (m + 1) → ℝ)) (J : Type) [Fintype J]
    [DecidableEq J] (a : J → Manifold.FlatTorus (m + 1)) (ha : Injective a)
    (hmem : ∀ i, a i ∈ e.nhd) (hZ : ∀ x ∈ e.zeroSet, ∃ i, a i = x)
    (s : J → Fin (m + 1) → ℤˣ)
    (hs : ∀ i, ∀ᶠ y in 𝓝 (0 : Fin (m + 1) → ℝ),
      ∀ (hy : Manifold.FlatTorus.param (a i) y ∈ e.nhd) (j : Fin (m + 1)), y j ≠ 0 →
        0 < ((s i j : ℤ) : ℝ) * y j * e.toMap ⟨Manifold.FlatTorus.param (a i) y, hy⟩ j) :
    orientationFunctional (m + 1) ((e.localClass ℤ (m + 1)).hom
        (Manifold.FlatTorus.torusClass (m + 1))) = ∑ i, ((∏ j, s i j : ℤˣ) : ℤ) := by
  obtain ⟨ε, hε⟩ := Manifold.FlatTorus.exists_localClass_eq_sum_signs m
  rw [← eq_orientationFunctional (m + 1) ε.toLinearMap ?_]
  · exact hε e J a ha hmem hZ s hs
  show ε (((ZeroSetChart.coordChart (Manifold.FlatTorus.param 0)
    (Manifold.FlatTorus.isOpenEmbedding_param 0)).localClass ℤ (m + 1)).hom
      (Manifold.FlatTorus.torusClass (m + 1))) = 1
  refine (hε _ Unit (fun _ => 0) (fun _ _ _ => rfl)
    (fun _ => show (0 : Manifold.FlatTorus (m + 1)) ∈ range (Manifold.FlatTorus.param 0) from
      ⟨0, Manifold.FlatTorus.param_zero _⟩) ?_ (fun _ _ => 1) ?_).trans (by simp)
  · intro x hx
    rw [ZeroSetChart.zeroSet_coordChart] at hx
    exact ⟨(), ((Set.mem_singleton_iff.1 hx).trans (Manifold.FlatTorus.param_zero _)).symm⟩
  · intro i
    refine Filter.Eventually.of_forall fun y hy j hj => ?_
    rw [congrFun (ZeroSetChart.coordChart_toMap_apply (Manifold.FlatTorus.param 0)
      (Manifold.FlatTorus.isOpenEmbedding_param 0) y hy) j]
    simpa using mul_self_pos.2 hj

/-- In dimension zero the class of the point is sent to one, so it is not the zero map. -/
theorem orientationFunctional_zero :
    orientationFunctional 0 ((intersectionClass (torusCoord 0)
        (Manifold.FlatTorus.isOpenEmbedding_param 0).isOpen_range
        (isClosed_zero_torusCoord 0) 0).hom (Manifold.FlatTorus.torusClass 0)) = 1 ∧
      orientationFunctional 0 ≠ 0 := by
  refine ⟨orientationFunctional_torusClass 0, fun h => ?_⟩
  have e := orientationFunctional_torusClass 0
  rw [h, LinearMap.zero_apply] at e
  exact zero_ne_one e

/-! ### The handles -/

/-- The handles run from the boundary points to the middles of the pairs. -/
theorem handlePoint_ends (i : Fin n) :
    D.handlePoint 0 i = D.bdry i ∧ D.handlePoint 1 i = (D.mid i : ℂ) := by
  constructor <;> simp [handlePoint]

/-- `γ̃(1)` lies over the configuration of the middles. -/
theorem point_handleTuple_one (i : Fin n) :
    Config.point (D.handleTuple 1) i =
        (((D.point (leftIdx i) + D.point (rightIdx i)) / 2 : ℝ) : ℂ) ∧
      LogCover.proj (D.handleEnd c) = UnorderedConfigurationSpace.mk (D.handleTuple 1) :=
  ⟨(handlePoint_ends D i).2, D.proj_handleEnd c⟩

/-- `γ̃(1)` is the end of a path from `c̃` over the handles, and that determines it. -/
theorem exists_path_handleEnd :
    ∃ Γ : C(unitInterval, D.Cover), (∀ s, LogCover.proj (Γ s) = D.handlePath s) ∧
      Γ 0 = c.1 ∧ Γ 1 = D.handleEnd c :=
  ⟨_, fun s => congrFun ((PlatDiscSanity.isCoveringMap_proj D).liftPath_lifts D.handlePath c.1
      (D.handlePath_zero.trans c.2.symm)) s,
    (PlatDiscSanity.isCoveringMap_proj D).liftPath_zero D.handlePath c.1
      (D.handlePath_zero.trans c.2.symm), rfl⟩

/-- Two continuous logarithms of one function on the interval differ by a constant. -/
theorem sub_const_of_exp_eq {f g : unitInterval → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s, Complex.exp (f s) = Complex.exp (g s)) (s t : unitInterval) :
    f s - g s = f t - g t :=
  Complex.eq_of_continuous_of_forall_exists_int_mul (hf.sub hg) (fun u => by
    rw [← Complex.exp_eq_one_iff, Pi.sub_apply, Complex.exp_sub, h,
      div_self (Complex.exp_ne_zero _)]) s t

/-- Along the handles the branches cut upwards stay continuous, so the logarithms at `γ̃(1)` are
those at `c̃` moved by the change of these branches. -/
theorem log_handleEnd :
    LogCover.log (D.handleEnd c) 0 - LogCover.log c.1 0 =
        (∑ i, D.prodLower (D.mid i)) - ∑ i, D.prodLower (D.bdry i) ∧
      LogCover.log (D.handleEnd c) 1 - LogCover.log c.1 1 =
        (∑ i, ∑ j ∈ Finset.Ioi i, 2 * LKCover.lowerLog ((D.mid i : ℂ) - D.mid j)) -
          ∑ i, ∑ j ∈ Finset.Ioi i, 2 * LKCover.lowerLog (D.bdry i - D.bdry j) := by
  obtain ⟨Γ, hp, h0, h1⟩ := exists_path_handleEnd D c
  have hpt : ∀ i, Continuous fun s : unitInterval => D.handlePoint s i := fun i => by
    unfold handlePoint
    fun_prop
  have him : ∀ s i, (D.handlePoint s i).im ≤ 0 := fun s i => by
    simp [handlePoint]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 s.2.2) (D.bdry_im_neg i).le
  have hA : Continuous fun s => ∑ i, D.prodLower (D.handlePoint s i) :=
    continuous_finsetSum _ fun i _ => continuous_iff_continuousAt.2 fun s =>
      (D.continuousAt_prodLower (D.handlePoint_notMem s i) (Or.inl (him s i))).comp
        (f := fun s => D.handlePoint s i) (hpt i).continuousAt
  have hre : ∀ s, ∀ i j : Fin n, i < j → (D.handlePoint s i - D.handlePoint s j).re < 0 :=
    fun s i j h => by
      have := D.strictMono_re_handlePoint s h
      rw [Complex.sub_re]
      linarith
  have hB : Continuous fun s =>
      ∑ i, ∑ j ∈ Finset.Ioi i, 2 * LKCover.lowerLog (D.handlePoint s i - D.handlePoint s j) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj =>
      continuous_const.mul (continuous_iff_continuousAt.2 fun s =>
        ContinuousAt.comp (g := LKCover.lowerLog)
          (LKCover.continuousAt_lowerLog fun h => (hre s i j (Finset.mem_Ioi.1 hj)).ne h.1)
          ((hpt i).sub (hpt j)).continuousAt)
  have eA := sub_const_of_exp_eq ((LogCover.continuous_log 0).comp Γ.continuous) hA (fun s => by
    show Complex.exp (LogCover.log (Γ s) 0) = _
    rw [LogCover.exp_log, hp, Complex.exp_sum]
    show ∏ i, ∏ p ∈ D.marked, (D.handlePoint s i - (p : ℂ)) = _
    exact Finset.prod_congr rfl fun i _ => (D.exp_prodLower (D.handlePoint_notMem s i)).symm) 1 0
  have eB := sub_const_of_exp_eq ((LogCover.continuous_log 1).comp Γ.continuous) hB (fun s => by
    show Complex.exp (LogCover.log (Γ s) 1) = _
    rw [LogCover.exp_log, hp, Complex.exp_sum]
    show ∏ i, ∏ j ∈ Finset.Ioi i, (D.handlePoint s i - D.handlePoint s j) ^ 2 = _
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [two_mul, Complex.exp_add, LKCover.exp_lowerLog (fun e => by
      have := hre s i j (Finset.mem_Ioi.1 hj)
      simp [e] at this), sq]) 1 0
  simp only [Function.comp_apply, h0, h1, (handlePoint_ends D _).1, (handlePoint_ends D _).2]
    at eA eB
  exact ⟨by linear_combination eA, by linear_combination eB⟩

/-! ### The ball -/

/-- The sheet over the strips passes through `γ̃(1)`. -/
theorem sheet_middles : D.sheet c D.middles = D.handleEnd c :=
  LogCover.ext (D.proj_handleEnd c).symm fun a => by
    show D.stripLog a D.middles + D.sheetShift c a = _
    rw [sheetShift]
    ring

/-- A tine edge lies in its strip. -/
theorem tineEdge_subset (i : Fin n) : D.tineEdge i ⊆ D.strip i :=
  fun _ h => h.2

/-- The ball at a point of the box lies over the real points with these coordinates, in their
order from left to right. -/
theorem proj_standardBall (t : D.tineBox) :
    LogCover.proj (D.standardBall c t) = UnorderedConfigurationSpace.mk (D.edgeTuple t) ∧
      ∀ i, Config.point (D.edgeTuple t) i = ((t.1 i : ℝ) : ℂ) :=
  ⟨rfl, fun _ => rfl⟩

/-- The middles of the pairs are a point of the box, which the ball sends to `γ̃(1)`. -/
theorem standardBall_mid :
    ∃ h : D.mid ∈ D.tineBox, D.standardBall c ⟨D.mid, h⟩ = D.handleEnd c := by
  have h : D.mid ∈ D.tineBox := fun i => by
    have h1 := D.margin_le_halfWidth i
    have h2 := D.margin_pos
    simp only [halfWidth, mid, mem_Ioo] at *
    constructor <;> linarith
  refine ⟨h, ?_⟩
  rw [← sheet_middles]
  refine congrArg (D.sheet c) (Subtype.ext (congrArg UnorderedConfigurationSpace.mk
    (Subtype.ext (funext fun i => Subtype.ext (Subtype.ext ?_)))))
  exact (handlePoint_ends D i).2.symm

/-- The ball consists of the points of the sheet over the products of the tine edges. -/
theorem mem_standardBall_iff (x : D.Cover) :
    x ∈ range (D.standardBall c) ↔
      x ∈ range (D.sheet c) ∧ LogCover.proj x ∈ slots D.tineEdge := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨⟨_, rfl⟩, mem_image_of_mem _ fun i =>
      ⟨Complex.ofReal_im _, show ((t.1 i : ℝ) : ℂ).re ∈ Ioo _ _ by simpa using t.2 i⟩⟩
  · rintro ⟨⟨⟨_, hy⟩, rfl⟩, w, hw, hwy⟩
    have hwy' : UnorderedConfigurationSpace.mk w = _ := hwy
    subst hwy'
    refine ⟨⟨fun i => ((w.1 i).1 : ℂ).re, fun i => (hw i).2⟩, congrArg (D.sheet c)
      (Subtype.ext (congrArg UnorderedConfigurationSpace.mk
        (Subtype.ext (funext fun i => Subtype.ext (Subtype.ext ?_)))))⟩
    exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (hw i).1.symm)

/-- The points joined to `γ̃(1)` over the products of the tine edges are those of the sheet. -/
theorem joinedIn_iff (x : D.Cover) :
    JoinedIn (LogCover.proj ⁻¹' slots D.tineEdge) (D.handleEnd c) x ↔
      x ∈ range (D.sheet c) ∧ LogCover.proj x ∈ slots D.tineEdge := by
  constructor
  · rintro ⟨γ, hγ⟩
    have hs : ∀ t, LogCover.proj (γ t) ∈ slots D.strip := fun t =>
      slots_mono (tineEdge_subset D) (hγ t)
    have hcont : Continuous fun t => D.sheet c ⟨LogCover.proj (γ t), hs t⟩ :=
      (D.sheet c).continuous.comp ((LogCover.continuous_proj.comp γ.continuous).subtype_mk _)
    have e0 : LogCover.proj (γ 0) = D.handlePath 1 := by rw [γ.source, proj_handleEnd]
    have h0 : D.sheet c ⟨LogCover.proj (γ 0), hs 0⟩ = γ 0 :=
      ((congrArg (D.sheet c) (Subtype.ext e0 : _ = D.middles)).trans (sheet_middles D c)).trans
        γ.source.symm
    have h := (PlatDiscSanity.isCoveringMap_proj D).eq_of_comp_eq hcont γ.continuous
      (funext fun t => rfl) 0 h0
    have h1 := congrFun h 1
    exact ⟨⟨_, h1.trans γ.target⟩, by simpa using hγ 1⟩
  · rintro ⟨⟨⟨_, hy⟩, rfl⟩, w, hw, hwy⟩
    have hwy' : UnorderedConfigurationSpace.mk w = _ := hwy
    subst hwy'
    let u : unitInterval → Fin n → ℝ := fun s i =>
      (1 - (s : ℝ)) * D.mid i + (s : ℝ) * ((w.1 i).1 : ℂ).re
    have hu : ∀ s i, u s i ∈ Ioo (D.point (leftIdx i)) (D.point (rightIdx i)) := by
      intro s i
      have h1 := (hw i).2
      have h2 := D.margin_le_halfWidth i
      have hm := D.margin_pos
      simp only [u, mid, halfWidth, mem_Ioo] at *
      constructor <;> nlinarith [s.2.1, s.2.2]
    have hdisc : ∀ s i, ‖((u s i : ℝ) : ℂ)‖ ≤ 1 := fun s i => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      have := D.point_mem (leftIdx i)
      have := D.point_mem (rightIdx i)
      simp only [mem_Ioo] at *
      constructor <;> linarith [(hu s i).1, (hu s i).2]
    have hnot : ∀ s i, ((u s i : ℝ) : ℂ) ∉ punctures D.marked := fun s i h => by
      obtain ⟨j, hj⟩ := D.mem_punctures_marked.1 h
      have e : D.point j = u s i := Complex.ofReal_inj.1 hj
      have h1 := hu s i
      rw [← e] at h1
      rcases D.point_le_left_or_right_le i j with (h | rfl) | (h | rfl) <;>
        linarith [h1.1, h1.2, D.margin_pos]
    let pt : unitInterval → Fin n → UnmarkedPoint D.marked := fun s i =>
      ⟨⟨(u s i : ℂ), mem_closedBall_zero_iff.2 (hdisc s i)⟩, hnot s i⟩
    have hedge : ∀ s i, pt s i ∈ D.tineEdge i := fun s i =>
      ⟨Complex.ofReal_im _, by simpa [pt] using hu s i⟩
    let τ : unitInterval → Config.Tuples D.marked n := fun s => ⟨pt s, fun i j h => by
      by_contra hne
      exact Set.disjoint_left.1 (D.disjoint_strip hne) (tineEdge_subset D i (hedge s i))
        (h ▸ tineEdge_subset D j (hedge s j))⟩
    have hτ : Continuous τ := continuous_tuple fun i =>
      Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
    have hmem : ∀ s, UnorderedConfigurationSpace.mk (τ s) ∈ slots D.strip := fun s =>
      mem_image_of_mem _ fun i => tineEdge_subset D i (hedge s i)
    refine ⟨{ toFun := fun s => D.sheet c ⟨_, hmem s⟩
              continuous_toFun := (D.sheet c).continuous.comp
                ((continuous_mk.comp hτ).subtype_mk _)
              source' := ?_
              target' := ?_ }, fun s => mem_image_of_mem _ (hedge s)⟩
    · rw [← sheet_middles]
      refine congrArg (D.sheet c) (Subtype.ext (congrArg UnorderedConfigurationSpace.mk
        (Subtype.ext (funext fun i => Subtype.ext (Subtype.ext ?_)))))
      show ((u 0 i : ℝ) : ℂ) = D.handlePoint 1 i
      simp [u, (handlePoint_ends D i).2]
    · refine congrArg (D.sheet c) (Subtype.ext (congrArg UnorderedConfigurationSpace.mk
        (Subtype.ext (funext fun i => Subtype.ext (Subtype.ext ?_)))))
      show ((u 1 i : ℝ) : ℂ) = ((w.1 i).1 : ℂ)
      exact Complex.ext (by simp [u]) (by simp [(hw i).1])

/-- The ball is the lift through `γ̃(1)`: its points are those joined to `γ̃(1)` over the products
of the tine edges. -/
theorem range_standardBall :
    range (D.standardBall c) =
      {x | JoinedIn (LogCover.proj ⁻¹' slots D.tineEdge) (D.handleEnd c) x} :=
  Set.ext fun x => (mem_standardBall_iff D c x).trans (joinedIn_iff D c x).symm

/-- The ball is one to one. -/
theorem injective_standardBall : Injective (D.standardBall c) := fun t u h => by
  have hp : UnorderedConfigurationSpace.mk (D.edgeTuple t) =
      UnorderedConfigurationSpace.mk (D.edgeTuple u) := congrArg LogCover.proj h
  obtain ⟨σ, hσ⟩ := mk_eq_mk_iff.1 hp
  have he : ∀ i, t.1 i = u.1 (σ i) ∨ u.1 i = t.1 (σ i) := fun i => by
    have e := congrArg (fun z : UnmarkedPoint D.marked => (z.1 : ℂ).re) (congrFun hσ i)
    simp [edgeTuple, edgePoint] at e
    first | exact Or.inl e | exact Or.inr e
  have hσ1 : ∀ i, σ i = i := fun i => by
    by_contra hne
    have ht := t.2 i
    have hu := u.2 i
    have ht' := t.2 (σ i)
    have hu' := u.2 (σ i)
    simp only [mem_Ioo] at *
    rcases he i with e | e <;> rcases lt_or_gt_of_ne hne with h' | h' <;>
      linarith [D.right_add_le_left h', D.margin_pos]
  exact Subtype.ext (funext fun i => by
    rcases he i with e | e <;> rw [hσ1] at e
    exacts [e, e.symm])

/-- The ball contains `γ̃(1)`. -/
theorem handleEnd_mem_standardBall : D.handleEnd c ∈ range (D.standardBall c) :=
  let ⟨h, e⟩ := standardBall_mid D c
  ⟨⟨D.mid, h⟩, e⟩

/-- The projection carries the ball one to one onto the product of the tine edges. -/
theorem bijOn_proj_standardBall :
    BijOn LogCover.proj (range (D.standardBall c)) (slots D.tineEdge) := by
  refine ⟨fun x hx => ((mem_standardBall_iff D c x).1 hx).2, fun x hx y hy h => ?_, fun z hz => ?_⟩
  · obtain ⟨⟨a, rfl⟩, -⟩ := (mem_standardBall_iff D c x).1 hx
    obtain ⟨⟨b, rfl⟩, -⟩ := (mem_standardBall_iff D c y).1 hy
    exact congrArg (D.sheet c) (Subtype.ext h)
  · exact ⟨D.sheet c ⟨z, slots_mono (tineEdge_subset D) hz⟩,
      (mem_standardBall_iff D c _).2 ⟨mem_range_self _, hz⟩, rfl⟩

/-- The normal coordinates of a point over a configuration with one point in each strip are the
imaginary parts of these points. -/
theorem normalCoord_eq_im (x : range (D.sheet c)) (w : Config.Tuples D.marked n)
    (hw : ∀ i, w.1 i ∈ D.strip i) (h : LogCover.proj x.1 = UnorderedConfigurationSpace.mk w)
    (i : Fin n) : D.normalCoord c x i = (Config.point w i).im := by
  show (D.stripEntry i ⟨LogCover.proj x.1, D.proj_mem_of_mem_sheet c x.2⟩).im = _
  rw [show (⟨LogCover.proj x.1, D.proj_mem_of_mem_sheet c x.2⟩ : slots D.strip) =
    ⟨UnorderedConfigurationSpace.mk w, mem_image_of_mem _ hw⟩ from Subtype.ext h]
  exact congrArg (fun u : UnmarkedPoint D.marked => (u.1 : ℂ).im)
    (slotEntry_mk D.disjoint_strip D.isOpen_strip i w hw)

/-- The ball is the common zero set of the normal coordinates. -/
theorem standardBall_eq_zero :
    range (D.standardBall c) = Subtype.val '' (D.normalCoord c ⁻¹' {0}) := by
  ext x
  rw [mem_standardBall_iff]
  constructor
  · rintro ⟨hx, w, hw, hwx⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    funext i
    exact (normalCoord_eq_im D c ⟨x, hx⟩ w (fun i => tineEdge_subset D i (hw i)) hwx.symm i).trans
      (hw i).1
  · rintro ⟨⟨_, ⟨_, w, hw, rfl⟩, rfl⟩, h0, rfl⟩
    refine ⟨mem_range_self _, mem_image_of_mem _ fun i => ⟨?_, hw i⟩⟩
    exact (normalCoord_eq_im D c ⟨_, mem_range_self _⟩ w hw rfl i).symm.trans (congrFun h0 i)

/-! ### The figure eights -/

/-- The real and imaginary parts of a figure eight, in the parameter `θ`. -/
theorem figureEight_apply (i : Fin n) (θ : ℝ) :
    ((D.figureEight i (θ : UnitAddCircle)).1 : ℂ) =
      ⟨D.mid i + (D.halfWidth i + D.margin / 2) * Real.sin (2 * Real.pi * θ) -
          D.margin / 4 * (1 - Real.cos (2 * Real.pi * θ)),
        -(D.margin / 8) * Real.sin (4 * Real.pi * θ)⟩ := by
  show D.eightPoint i ((AddCircle.toCircle (θ : UnitAddCircle) : Circle) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  refine Complex.ext ?_ ?_
  · show _ = _
    simp only [eightPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · show _ = _
    simp only [eightPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [show 4 * Real.pi * θ = 2 * (2 * Real.pi * θ) by ring, Real.sin_two_mul]
    ring

/-- It meets the edge at the middle and left of it, and the axis right of the right puncture and
left of the left one. -/
theorem figureEight_axis (i : Fin n) :
    ((D.figureEight i ((0 : ℝ) : UnitAddCircle)).1 : ℂ) = (D.mid i : ℂ) ∧
      ((D.figureEight i ((1 / 4 : ℝ) : UnitAddCircle)).1 : ℂ) =
        ((D.point (rightIdx i) + D.margin / 4 : ℝ) : ℂ) ∧
      ((D.figureEight i ((1 / 2 : ℝ) : UnitAddCircle)).1 : ℂ) =
        ((D.mid i - D.margin / 2 : ℝ) : ℂ) ∧
      ((D.figureEight i ((3 / 4 : ℝ) : UnitAddCircle)).1 : ℂ) =
        ((D.point (leftIdx i) - 3 * D.margin / 4 : ℝ) : ℂ) := by
  simp only [figureEight_apply]
  have e1 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  have e2 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  have e3 : 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi := by ring
  have f1 : 4 * Real.pi * (1 / 4 : ℝ) = Real.pi := by ring
  have f2 : 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi := by ring
  have f3 : 4 * Real.pi * (3 / 4 : ℝ) = Real.pi + 2 * Real.pi := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [e1, e2, e3, f1, f2, f3, mul_zero, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi, Real.sin_two_pi, Real.sin_add_pi,
      Real.cos_add_pi, Real.sin_add_two_pi] <;>
    apply Complex.ext <;> simp [mid, halfWidth] <;> ring

/-- At one eighth of the turn it is below the axis and right of the middle: the right puncture is
encircled counterclockwise. -/
theorem figureEight_eighth (i : Fin n) :
    ((D.figureEight i ((1 / 8 : ℝ) : UnitAddCircle)).1 : ℂ).im = -(D.margin / 8) ∧
      D.mid i < ((D.figureEight i ((1 / 8 : ℝ) : UnitAddCircle)).1 : ℂ).re := by
  rw [figureEight_apply]
  have e : 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 := by ring
  have f : 4 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 := by ring
  refine ⟨?_, ?_⟩
  · show -(D.margin / 8) * Real.sin _ = _
    rw [f, Real.sin_pi_div_two, mul_one]
  show D.mid i < _ + _ * Real.sin (2 * Real.pi * (1 / 8)) - _ * (1 - Real.cos _)
  rw [e, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h2 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  nlinarith [D.margin_pos, D.margin_le_halfWidth i]

/-- It stays in the strip of its pair widened by the margin. -/
theorem figureEight_re_mem (i : Fin n) (θ : UnitAddCircle) :
    ((D.figureEight i θ).1 : ℂ).re ∈
      Icc (D.point (leftIdx i) - D.margin) (D.point (rightIdx i) + D.margin / 2) :=
  D.re_eightPoint_mem i _

/-! ### The torus -/

/-- The lift lies over the product of the figure eights and starts at `γ̃(1)`. -/
theorem torusLift_spec :
    (∀ θ, LogCover.proj (D.torusLift c θ) = UnorderedConfigurationSpace.mk (D.torusTuple θ)) ∧
      D.torusLift c 0 = D.handleEnd c :=
  Classical.choose_spec (D.exists_torusLift c)

/-- There is only one such lift. -/
theorem eq_torusLift (T : C(Manifold.FlatTorus n, D.Cover))
    (hT : ∀ θ, LogCover.proj (T θ) = UnorderedConfigurationSpace.mk (D.torusTuple θ))
    (h0 : T 0 = D.handleEnd c) : T = D.torusLift c := by
  have : PathConnectedSpace (Manifold.FlatTorus n) :=
    Function.Surjective.pathConnectedSpace (f := Manifold.FlatTorus.proj)
      (fun x => ⟨_, Manifold.FlatTorus.proj_lift x⟩) Manifold.FlatTorus.continuous_proj
  exact ContinuousMap.ext fun θ => congrFun
    ((PlatDiscSanity.isCoveringMap_proj D).eq_of_comp_eq T.continuous (D.torusLift c).continuous
      (funext fun θ => (hT θ).trans ((torusLift_spec D c).1 θ).symm) 0
      (h0.trans (torusLift_spec D c).2.symm)) θ

/-- The class is the image of the fundamental class under any such lift. -/
theorem torusClass_eq (T : C(Manifold.FlatTorus n, D.Cover))
    (hT : ∀ θ, LogCover.proj (T θ) = UnorderedConfigurationSpace.mk (D.torusTuple θ))
    (h0 : T 0 = D.handleEnd c) :
    D.torusClass c = (HomologicalComplex.homologyMap (singularChainMap ℤ T) n).hom
      (Manifold.FlatTorus.torusClass n) := by
  rw [eq_torusLift D c T hT h0]
  rfl

/-! ### The pairing -/

/-- The coefficient at `g` is the intersection number of `S̃` with the translate by `g⁻¹`. -/
theorem coeff_standardBallPairing (y : D.Homology) (g : Multiplicative (ℤ × ℤ)) :
    (D.standardBallPairing c y).coeff g = D.intersectionNumber c g y :=
  rfl

/-- It is the pairing of the chart of the shifted strips. -/
theorem standardBallPairing_eq_pairing :
    D.standardBallPairing c = (D.sheetData c).chart.pairing ℤ (orientationFunctional n)
      (D.translatesLocallyFinite_sheetData c) :=
  rfl

/-- It is linear over the group ring. -/
theorem standardBallPairing_smul (g : Multiplicative (ℤ × ℤ)) (y : D.Homology) :
    D.standardBallPairing c (D.induced ⟨fun x => g • x, continuous_const_smul g⟩ y) =
      MonoidAlgebra.single g 1 * D.standardBallPairing c y := by
  rw [standardBallPairing_eq_pairing]
  exact (D.sheetData c).chart.pairing_map_smul ℤ (orientationFunctional n)
    (D.translatesLocallyFinite_sheetData c) g y

/-- The translation `g⁻¹ T̃` with the normal coordinates of `S̃` as a chart of the torus. -/
def pulledChart (g : Multiplicative (ℤ × ℤ)) :
    ZeroSetChart (Manifold.FlatTorus n) (Fin n → ℝ) where
  nhd := (fun θ => g⁻¹ • D.torusLift c θ) ⁻¹' range (D.sheet c)
  isOpen_nhd := (D.isOpen_range_sheet c).preimage
    ((continuous_const_smul g⁻¹).comp (D.torusLift c).continuous)
  toMap := ⟨fun θ => D.normalCoord c ⟨g⁻¹ • D.torusLift c θ.1, θ.2⟩,
    (D.normalCoord c).continuous.comp (((continuous_const_smul g⁻¹).comp
      ((D.torusLift c).continuous.comp continuous_subtype_val)).subtype_mk _)⟩
  isClosed_zeroSet := by
    convert (D.isClosed_zero_normalCoord c).preimage
      ((continuous_const_smul g⁻¹).comp (D.torusLift c).continuous) using 1
    ext θ
    constructor
    · rintro ⟨θ', h, rfl⟩
      exact ⟨⟨_, θ'.2⟩, h, rfl⟩
    · rintro ⟨⟨y, hy⟩, h, e⟩
      obtain rfl : y = g⁻¹ • D.torusLift c θ := e
      exact ⟨⟨θ, hy⟩, h, rfl⟩

/-- The intersection number with the torus is computed on the torus. -/
theorem intersectionNumber_torusClass (g : Multiplicative (ℤ × ℤ)) :
    D.intersectionNumber c g (D.torusClass c) = orientationFunctional n
      (((pulledChart D c g).localClass ℤ n).hom (Manifold.FlatTorus.torusClass n)) := by
  have h := ZeroSetChart.localClass_comp_map ℤ (D.sheetData c).chart (pulledChart D c g)
    ((ZeroSetChart.smulMap g⁻¹ : C(D.Cover, D.Cover)).comp (D.torusLift c)) (fun θ hθ => hθ)
    (fun θ => rfl) (fun θ hθ => (D.sheetData c).chart.zeroSet_subset hθ) n
  rw [singularChainMap_comp, HomologicalComplex.homologyMap_comp, Category.assoc] at h
  rw [← h]
  rfl

section OnePair

variable (D : PlatDisc 1) (c : D.BaseLift)

/-- The half turn of the single figure eight. -/
def halfTime : Manifold.FlatTorus 1 :=
  (fun _ => ((1 / 2 : ℝ) : UnitAddCircle) : UnitAddTorus (Fin 1))

/-- The middle point of the loop is `q` times a point of `S̃`: the first half of the figure eight
winds once counterclockwise round the right puncture. -/
theorem torusLift_halfTime :
    (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))⁻¹ • D.torusLift c (halfTime) ∈
      range (D.standardBall c) := by
  classical
  obtain ⟨hT, hT0⟩ := torusLift_spec D c
  have hg := D.margin_pos
  have hh := D.margin_le_halfWidth 0
  let θ : unitInterval → Manifold.FlatTorus 1 := fun s =>
    (fun _ => (((s : ℝ) / 2 : ℝ) : UnitAddCircle) : UnitAddTorus (Fin 1))
  have hθ : Continuous θ := continuous_pi fun _ =>
    (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.div_const _)
  let z : unitInterval → ℂ := fun s => Config.point (D.torusTuple (θ s)) 0
  have hz : Continuous z :=
    (Config.continuous_point 0).comp (D.torusTuple.continuous.comp hθ)
  have hzv : ∀ s, z s = ⟨D.mid 0 + (D.halfWidth 0 + D.margin / 2) * Real.sin (Real.pi * s) -
      D.margin / 4 * (1 - Real.cos (Real.pi * s)),
      -(D.margin / 8) * Real.sin (2 * Real.pi * s)⟩ := fun s => by
    refine (figureEight_apply D 0 _).trans ?_
    rw [show 2 * Real.pi * ((s : ℝ) / 2) = Real.pi * s by ring,
      show 4 * Real.pi * ((s : ℝ) / 2) = 2 * Real.pi * s by ring]
  have hnot : ∀ s, z s ∉ punctures D.marked := fun s =>
    ((D.torusTuple (θ s)).1 0).2
  let J : ℂ := D.jump ((D.point (rightIdx 0) + D.margin / 4 : ℝ) : ℂ)
  let A : unitInterval → ℂ := fun s =>
    if (s : ℝ) ≤ 1 / 2 then D.prodLower (z s) else D.prodUpper (z s) - J
  have hJ : J = 0 := by
    show D.jump _ = 0
    rw [D.jump_ofReal, Finset.sum_eq_zero]
    · intro j _
      rw [if_neg]
      have := D.strictMono_point.monotone (show j ≤ rightIdx 0 from Fin.le_def.2 (by
        show (j : ℕ) ≤ _; simp [rightIdx]; omega))
      linarith
    · intro j
      rcases D.point_le_left_or_right_le 0 j with (h | rfl) | (h | rfl) <;> intro e <;>
        simp only [halfWidth] at hh <;> linarith
  have hA : Continuous A := by
    refine continuous_if_le continuous_subtype_val continuous_const ?_ ?_ ?_
    · rintro s (hs : (s : ℝ) ≤ 1 / 2)
      refine ((D.continuousAt_prodLower (hnot s) (Or.inl ?_)).comp
        hz.continuousAt).continuousWithinAt
      rw [hzv]
      show -(D.margin / 8) * _ ≤ 0
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * s)
        (by nlinarith [Real.pi_pos, s.2.1]) (by nlinarith [Real.pi_pos])
      nlinarith
    · rintro s (hs : 1 / 2 ≤ (s : ℝ))
      refine (((D.continuousAt_prodUpper (hnot s) ?_).comp
        hz.continuousAt).sub continuousAt_const).continuousWithinAt
      rw [hzv]
      show 0 ≤ -(D.margin / 8) * _
      have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * Real.pi * s - Real.pi)
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, s.2.2])
      rw [Real.sin_sub_pi] at h
      nlinarith
    · intro s hs
      have e : z s = ((D.point (rightIdx 0) + D.margin / 4 : ℝ) : ℂ) := by
        rw [hzv, hs]
        apply Complex.ext
        · rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring]
          simp [mid, halfWidth]
          ring
        · rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
          simp
      rw [e]
      show _ = D.prodUpper _ - (D.prodUpper _ - D.prodLower _)
      ring
  have hexpA : ∀ s, Complex.exp (A s) = ∏ p ∈ D.marked, (z s - (p : ℂ)) := fun s => by
    simp only [A]
    split_ifs
    · exact D.exp_prodLower (hnot s)
    · rw [hJ, sub_zero]
      exact D.exp_prodUpper (hnot s)
  have hexp0 : ∀ s, Complex.exp (LogCover.log (D.torusLift c (θ s)) 0) = Complex.exp (A s) :=
    fun s => by
    rw [LogCover.exp_log, hT, hexpA]
    show ∏ i : Fin 1, _ = _
    rw [Fin.prod_univ_one]
    rfl
  have hexp1 : ∀ s, Complex.exp (LogCover.log (D.torusLift c (θ s)) 1) = Complex.exp 0 :=
    fun s => by
    rw [LogCover.exp_log, hT, Complex.exp_zero]
    show ∏ i : Fin 1, ∏ j ∈ Finset.Ioi i, _ = (1 : ℂ)
    simp
  have e0 := sub_const_of_exp_eq ((LogCover.continuous_log 0).comp
    ((D.torusLift c).continuous.comp hθ)) hA hexp0 1 0
  have e1 := sub_const_of_exp_eq ((LogCover.continuous_log 1).comp
    ((D.torusLift c).continuous.comp hθ)) continuous_const hexp1 1 0
  have hθ0 : θ 0 = 0 := funext fun _ => by
    show ((((0 : unitInterval) : ℝ) / 2 : ℝ) : UnitAddCircle) = 0
    simp
  have hθ1 : θ 1 = halfTime := funext fun _ => by
    show ((((1 : unitInterval) : ℝ) / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle)
    simp
  have hz0 : z 0 = (D.mid 0 : ℂ) := by
    rw [hzv]; apply Complex.ext <;> simp
  have hz1 : z 1 = ((D.mid 0 - D.margin / 2 : ℝ) : ℂ) := by
    rw [hzv]; apply Complex.ext
    · simp [Real.cos_pi, Real.sin_pi]; ring
    · simp [Real.sin_two_pi]
  have hx : ∀ j, D.mid 0 - D.margin / 2 ≠ D.point j := by
    intro j e
    simp only [mid, halfWidth] at e hh
    rcases D.point_le_left_or_right_le 0 j with (h | rfl) | (h | rfl) <;> linarith
  have hjump : D.jump ((D.mid 0 - D.margin / 2 : ℝ) : ℂ) = 2 * Real.pi * I := by
    rw [D.jump_ofReal hx, Fin.sum_univ_two]
    have hl : (0 : Fin (2 * 1)) = leftIdx 0 := rfl
    have hr : (1 : Fin (2 * 1)) = rightIdx 0 := rfl
    simp only [hl, hr, mid, halfWidth] at *
    rw [if_neg (by linarith : ¬ (D.point (leftIdx 0) + D.point (rightIdx 0)) / 2 - D.margin / 2 <
        D.point (leftIdx 0)),
      if_pos (by linarith : (D.point (leftIdx 0) + D.point (rightIdx 0)) / 2 - D.margin / 2 <
        D.point (rightIdx 0)), zero_add]
  have hA1 : A 1 = D.prodLower (z 1) + 2 * Real.pi * I := by
    simp only [A, Set.Icc.coe_one]
    rw [if_neg (by norm_num), hJ, sub_zero, hz1, ← hjump, jump]
    ring
  have hA0 : A 0 = D.prodLower (z 0) := by
    simp only [A, Set.Icc.coe_zero]
    rw [if_pos (by norm_num)]
  simp only [Function.comp_apply, hθ0, hθ1, hT0] at e0 e1
  -- compare with the sheet at the configuration of the half time
  have hmem : ∀ i, (D.torusTuple (θ 1)).1 i ∈ D.tineEdge i := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have e : ((((D.torusTuple (θ 1)).1 0 : UnmarkedPoint D.marked).1) : ℂ) = z 1 := rfl
    refine ⟨by rw [e, hz1, Complex.ofReal_im], ?_⟩
    rw [e, hz1, Complex.ofReal_re]
    simp only [mid, halfWidth] at *
    constructor <;> linarith
  rw [mem_standardBall_iff]
  refine ⟨⟨⟨UnorderedConfigurationSpace.mk (D.torusTuple (θ 1)),
    mem_image_of_mem _ fun i => tineEdge_subset D i (hmem i)⟩, ?_⟩, ?_⟩
  · refine LogCover.ext ?_ fun a => ?_
    · show _ = LogCover.proj (D.torusLift c halfTime)
      rw [hT, ← hθ1]
      rfl
    have hw : ∀ (v : Config.Tuples D.marked 1) (hv : ∀ i, v.1 i ∈ D.strip i),
        D.stripLog 0 ⟨_, mem_image_of_mem _ hv⟩ = D.prodLower (Config.point v 0) ∧
          D.stripLog 1 ⟨_, mem_image_of_mem _ hv⟩ = 0 := fun v hv => by
      refine ⟨?_, ?_⟩
      · show ∑ i : Fin 1, D.prodLower (D.stripEntry i _) = _
        rw [Fin.sum_univ_one]
        exact congrArg D.prodLower (congrArg (fun u : UnmarkedPoint D.marked => (u.1 : ℂ))
          (slotEntry_mk D.disjoint_strip D.isOpen_strip 0 v hv))
      · show ∑ i : Fin 1, ∑ j ∈ Finset.Ioi i, _ = (0 : ℂ)
        simp
    show D.stripLog a _ + D.sheetShift c a = LogCover.log (D.torusLift c halfTime) a + _
    rw [sheetShift]
    obtain ⟨hw10, hw11⟩ := hw _ fun i => tineEdge_subset D i (hmem i)
    obtain ⟨hw00, hw01⟩ := hw _ D.handleTuple_one_mem
    have hmid : Config.point (D.handleTuple 1) 0 = z 0 :=
      ((handlePoint_ends D 0).2).trans hz0.symm
    fin_cases a
    · show D.stripLog 0 _ + (LogCover.log (D.handleEnd c) 0 - D.stripLog 0 D.middles) = _
      rw [hw10, show D.stripLog 0 D.middles = _ from hw00, hmid]
      show D.prodLower (z 1) + (_ - D.prodLower (z 0)) = LogCover.log _ 0 +
        (((-(1 : ℤ)) : ℤ) : ℂ) * _
      rw [hA1, hA0] at e0
      push_cast
      linear_combination -e0
    · show D.stripLog 1 _ + (LogCover.log (D.handleEnd c) 1 - D.stripLog 1 D.middles) = _
      rw [hw11, show D.stripLog 1 D.middles = _ from hw01]
      show _ = LogCover.log _ 1 + (((-(0 : ℤ)) : ℤ) : ℂ) * _
      push_cast
      linear_combination -e1
  · rw [PlatDiscSanity.proj_smul, hT, ← hθ1]
    exact mem_image_of_mem _ hmem

/-- The torus meets the translates of the ball at its origin, in `S̃`, and at its half time, in
`q S̃`, and nowhere else. -/
theorem torusLift_mem_smul_iff (g : Multiplicative (ℤ × ℤ)) (θ : Manifold.FlatTorus 1) :
    g⁻¹ • D.torusLift c θ ∈ range (D.standardBall c) ↔
      (g = 1 ∧ θ = 0) ∨ (g = Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ∧ θ = halfTime) := by
  obtain ⟨hT, hT0⟩ := torusLift_spec D c
  have hinj : ∀ {g g' : Multiplicative (ℤ × ℤ)} {y : D.Cover},
      g⁻¹ • y ∈ range (D.standardBall c) → g'⁻¹ • y ∈ range (D.standardBall c) → g = g' := by
    intro g g' y h h'
    have e := (bijOn_proj_standardBall D c).injOn h h' rfl
    exact inv_injective ((PlatDiscSanity.existsUnique_smul D
      (x := y) (y := g'⁻¹ • y) rfl).unique e rfl)
  constructor
  · intro h
    obtain ⟨w, hw, hwx⟩ := ((mem_standardBall_iff D c _).1 h).2
    rw [PlatDiscSanity.proj_smul, hT] at hwx
    obtain ⟨σ, hσ⟩ := mk_eq_mk_iff.1 hwx
    obtain rfl : w = D.torusTuple θ := Subtype.ext (funext fun i => by
      rw [hσ, Function.comp_apply, Subsingleton.elim (σ i) i])
    obtain ⟨him, hre⟩ := hw 0
    set u : Circle := AddCircle.toCircle ((θ : UnitAddTorus (Fin 1)) 0) with hu
    have e : (((D.torusTuple θ).1 0 : UnmarkedPoint D.marked).1 : ℂ) = D.eightPoint 0 u := rfl
    rw [e] at him hre
    have h0 : (u : ℂ).re * (u : ℂ).im = 0 := by
      have hm := D.margin_pos
      rcases mul_eq_zero.1 (show -(D.margin / 4) * _ = 0 from him) with h' | h'
      · linarith
      · exact h'
    have hcase : θ = 0 ∨ θ = halfTime := by
      have hu1 : ∀ (a : UnitAddCircle), (u : ℂ) = ((AddCircle.toCircle a : Circle) : ℂ) →
          θ = ((fun _ => a) : UnitAddTorus (Fin 1)) := fun a ha => funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext ha)
      have hm := D.margin_pos
      have hh := D.margin_le_halfWidth 0
      rcases circle_coe_cases u h0 with (e | e) | (e | e)
      · exact Or.inl ((hu1 0 (by rw [e, AddCircle.toCircle_zero]; rfl)).trans rfl)
      · refine Or.inr (hu1 _ ?_)
        show _ = ((AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle) : Circle) : ℂ)
        rw [e, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
        rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I]
      · rw [e] at hre
        simp [eightPoint, mid, halfWidth] at hre hh
        linarith [hre.2]
      · rw [e] at hre
        simp [eightPoint, mid, halfWidth] at hre hh
        linarith [hre.1]
    rcases hcase with rfl | rfl
    · refine Or.inl ⟨hinj h ?_, rfl⟩
      rw [inv_one, one_smul, hT0]
      exact handleEnd_mem_standardBall D c
    · exact Or.inr ⟨hinj h (torusLift_halfTime D c), rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [inv_one, one_smul, hT0]
      exact handleEnd_mem_standardBall D c
    · exact torusLift_halfTime D c

/-- Near each meeting the figure eight goes downwards. -/
theorem pulledChart_sign (g : Multiplicative (ℤ × ℤ)) (a : Manifold.FlatTorus 1)
    (ha : a = 0 ∨ a = halfTime) :
    ∀ᶠ y in 𝓝 (0 : Fin 1 → ℝ), ∀ (hy : Manifold.FlatTorus.param a y ∈ (pulledChart D c g).nhd)
      (j : Fin 1), y j ≠ 0 →
        0 < (((-1 : ℤˣ) : ℤ) : ℝ) * y j *
          (pulledChart D c g).toMap ⟨Manifold.FlatTorus.param a y, hy⟩ j := by
  obtain ⟨hT, -⟩ := torusLift_spec D c
  have hnb : ∀ᶠ y : Fin 1 → ℝ in 𝓝 0, |y 0| < 1 :=
    (continuous_apply 0).abs.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [hnb] with y hy1 hy j hj
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have hval : (pulledChart D c g).toMap ⟨Manifold.FlatTorus.param a y, hy⟩ 0 =
      (Config.point (D.torusTuple (Manifold.FlatTorus.param a y)) 0).im := by
    have hy' := hy
    obtain ⟨⟨_, w, hw, rfl⟩, hwy⟩ := hy
    have hp := congrArg LogCover.proj hwy
    rw [PlatDiscSanity.proj_smul, hT] at hp
    obtain ⟨σ, hσ⟩ := mk_eq_mk_iff.1 (show UnorderedConfigurationSpace.mk w = _ from hp)
    obtain rfl : w = D.torusTuple (Manifold.FlatTorus.param a y) :=
      Subtype.ext (funext fun i => by rw [hσ, Function.comp_apply, Subsingleton.elim (σ i) i])
    exact normalCoord_eq_im D c ⟨_, hy'⟩ _ hw
      ((PlatDiscSanity.proj_smul D _ _).trans (hT _)) 0
  obtain ⟨b, hb⟩ : ∃ b : ℝ, (b = 0 ∨ b = 1 / 2) ∧
      (a : UnitAddTorus (Fin 1)) 0 = (b : UnitAddCircle) := by
    rcases ha with rfl | rfl
    · exact ⟨0, Or.inl rfl, rfl⟩
    · exact ⟨1 / 2, Or.inr rfl, rfl⟩
  have hpt : Config.point (D.torusTuple (Manifold.FlatTorus.param a y)) 0 =
      ((D.figureEight 0 ((b + Real.arctan (y 0) / Real.pi : ℝ) : UnitAddCircle)).1 : ℂ) := by
    show ((D.figureEight 0 ((a : UnitAddTorus (Fin 1)) 0 +
      Manifold.FlatTorus.arc (y 0))).1 : ℂ) = _
    rw [hb.2]
    rfl
  rw [hval, hpt, figureEight_apply]
  show 0 < _ * y 0 * (-(D.margin / 8) * Real.sin _)
  have hlo := Real.arctan_strictMono (abs_lt.1 hy1).1
  have hhi := Real.arctan_strictMono (abs_lt.1 hy1).2
  rw [Real.arctan_one] at hhi
  rw [Real.arctan_neg, Real.arctan_one] at hlo
  have hsin : Real.sin (4 * Real.pi * (b + Real.arctan (y 0) / Real.pi)) =
      Real.sin (4 * Real.arctan (y 0)) := by
    have e : 4 * Real.pi * (b + Real.arctan (y 0) / Real.pi) =
        4 * Real.arctan (y 0) + 4 * Real.pi * b := by
      field_simp
      ring
    rw [e]
    rcases hb.1 with rfl | rfl
    · simp
    · rw [show 4 * Real.pi * (1 / 2) = 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hsy : 0 < y 0 * Real.sin (4 * Real.arctan (y 0)) := by
    rcases lt_or_gt_of_ne hj with h | h
    · have h0 : Real.arctan (y 0) < 0 := by simpa using Real.arctan_strictMono h
      exact mul_pos_of_neg_of_neg h (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
    · have h0 : 0 < Real.arctan (y 0) := by simpa using Real.arctan_strictMono h
      exact mul_pos h (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  rw [hsin]
  push_cast
  nlinarith [D.margin_pos]

/-- **The value for one pair.**  The pairing of `S̃` with `T̃` is `-1 - q`. -/
theorem standardBallPairing_torusClass_one :
    D.standardBallPairing c (D.torusClass c) =
      -1 - MonoidAlgebra.single (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) 1 := by
  classical
  set q : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) with hq
  have hq1 : q ≠ 1 := by simp [hq, ← ofAdd_zero, Prod.ext_iff]
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  rw [coeff_standardBallPairing, intersectionNumber_torusClass]
  have hz : ∀ θ ∈ (pulledChart D c g).zeroSet, (g = 1 ∧ θ = 0) ∨ (g = q ∧ θ = halfTime) := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine (torusLift_mem_smul_iff D c g θ).1 ?_
    rw [standardBall_eq_zero]
    exact ⟨⟨_, θ.2⟩, hθ, rfl⟩
  have hmem : ∀ θ, g⁻¹ • D.torusLift c θ ∈ range (D.standardBall c) → θ ∈ (pulledChart D c g).nhd :=
    fun θ h => ((mem_standardBall_iff D c _).1 h).1
  have hr : (-1 - MonoidAlgebra.single q 1 : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))).coeff g =
      if g = 1 then -1 else if g = q then -1 else 0 := by
    simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_neg,
      MonoidAlgebra.coeff_single, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_apply]
    by_cases h : g = 1
    · subst h; simp [hq1]
    · by_cases h' : g = q
      · subst h'; simp [Ne.symm h]
      · simp [Ne.symm h, Ne.symm h', h, h']
  refine Eq.trans ?_ hr.symm
  by_cases h1 : g = 1
  · rw [if_pos h1]
    refine (orientationFunctional_eq_sum_signs 0 _ Unit (fun _ => 0) (fun _ _ _ => rfl)
      (fun _ => hmem 0 ((torusLift_mem_smul_iff D c g 0).2 (Or.inl ⟨h1, rfl⟩)))
      (fun θ hθ => ⟨(), ?_⟩) (fun _ _ => -1) fun _ => pulledChart_sign D c g 0 (Or.inl rfl)).trans
        (by simp)
    rcases hz θ hθ with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.symm
    · exact absurd (h.symm.trans h1) hq1
  rw [if_neg h1]
  by_cases hgq : g = q
  · rw [if_pos hgq]
    refine (orientationFunctional_eq_sum_signs 0 _ Unit (fun _ => halfTime) (fun _ _ _ => rfl)
      (fun _ => hmem halfTime ((torusLift_mem_smul_iff D c g halfTime).2 (Or.inr ⟨hgq, rfl⟩)))
      (fun θ hθ => ⟨(), ?_⟩) (fun _ _ => -1)
      fun _ => pulledChart_sign D c g halfTime (Or.inr rfl)).trans (by simp)
    rcases hz θ hθ with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h h1
    · exact h.symm
  rw [if_neg hgq]
  refine (orientationFunctional_eq_sum_signs 0 _ Empty (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun θ hθ => ?_) (fun i => i.elim) (fun i => i.elim)).trans (by simp)
  rcases hz θ hθ with ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h h1
  · exact absurd h hgq

end OnePair

/-- **The value for every number of pairs.**  The pairing of `S̃` with `T̃` is `(-1 - q) ^ n`: the
signs multiply over the points, as the orientation by real parts before imaginary parts gives. -/
theorem standardBallPairing_torusClass_succ {m : ℕ} (D : PlatDisc (m + 1)) (c : D.BaseLift) :
    D.standardBallPairing c (D.torusClass c) =
      (-1 - MonoidAlgebra.single (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) 1) ^ (m + 1) :=
  D.standardBallPairing_torusClass c

/-- For two pairs it is `1 + 2 q + q ^ 2`; with the orientation of the configurations as complex
points it would be the negative. -/
theorem standardBallPairing_torusClass_two (D : PlatDisc 2) (c : D.BaseLift) :
    D.standardBallPairing c (D.torusClass c) =
      1 + 2 * MonoidAlgebra.single (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd ((2 : ℤ), (0 : ℤ))) 1 := by
  rw [standardBallPairing_torusClass_succ (m := 1) D c,
    show MonoidAlgebra.single (Multiplicative.ofAdd ((2 : ℤ), (0 : ℤ))) (1 : ℤ) =
      MonoidAlgebra.single (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) 1 *
        MonoidAlgebra.single (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) 1 by
      rw [MonoidAlgebra.single_mul_single, ← ofAdd_add]; rfl]
  noncomm_ring

/-! ### Braids -/

/-- **The value with `t`.**  For two pairs the half twist of the two middle punctures carries the
torus to a class whose pairing with the ball is `1 - q ^ 2 t`: the exponent of `t` is `1`, not `-1`,
and the meeting at which the two points have changed places counts negatively. -/
theorem standardBallPairing_middleTwist (D : PlatDisc 2) (c : D.BaseLift) :
    D.standardBallPairing c ((D.braidAction c (D.generator 1)).val (D.torusClass c)) =
      1 - MonoidAlgebra.single (Multiplicative.ofAdd ((2 : ℤ), (1 : ℤ))) 1 :=
  D.standardBallPairing_middleTwist c

/-- **The image of the handles.**  A lift from `c̃` of the image of the handles under a
homeomorphism ends at the lift of the homeomorphism at `γ̃(1)`. -/
theorem eq_lift_handleEnd (h : discHomeoGroup D.marked) (Γ : C(unitInterval, D.Cover))
    (hΓ : ∀ s, LogCover.proj (Γ s) = Config.mapFun h (D.handlePath s)) (h0 : Γ 0 = c.1) :
    Γ 1 = D.lift c h (D.handleEnd c) :=
  D.eq_lift_handleEnd c h Γ hΓ h0

/-- **The lift of a generator.**  For one pair the lift of the half twist multiplies `γ̃(1)` by
`q`. -/
theorem lift_halfTwist_handleEnd (D : PlatDisc 1) (c : D.BaseLift) :
    D.lift c (D.transport (halfTwist (2 * 1) 0)) (D.handleEnd c) =
      Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) • D.handleEnd c :=
  D.lift_halfTwist_handleEnd c

/-! ### The substitution -/

/-- It sends `q` to `x^4` and `t` to `-x^(-4)`. -/
theorem substitute_generators :
    substitute (MonoidAlgebra.single (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) 1) =
        LaurentPolynomial.T 4 ∧
      substitute (MonoidAlgebra.single (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) 1) =
        -LaurentPolynomial.T (-4) := by
  refine ⟨?_, ?_⟩ <;> simp [substitute, substituteMonomial]

/-- It sends `q t` to `-1`. -/
theorem substitute_q_mul_t :
    substitute (MonoidAlgebra.single (Multiplicative.ofAdd ((1 : ℤ), (1 : ℤ))) 1) = -1 := by
  simp [substitute, substituteMonomial]

/-- For the trivial braid on two strands it gives Bigelow's bracket of the unknot: `x^(-2)` times
the image of the pairing is `-x^2 - x^(-2)`. -/
theorem substitute_identity_one (D : PlatDisc 1) (c : D.BaseLift) :
    LaurentPolynomial.T (-2) *
        substitute (D.standardBallPairing c ((D.braidAction c 1).val (D.torusClass c))) =
      -LaurentPolynomial.T 2 - LaurentPolynomial.T (-2) := by
  rw [PlatDiscSanity.braidAction_one, standardBallPairing_torusClass_one, map_sub, map_neg,
    map_one, substitute_generators.1, mul_sub, mul_neg, mul_one, ← LaurentPolynomial.T_add]
  ring_nf

end Braid.BigelowSanity

end
