/-
Maps to the circle on the exterior of a tangle got by surgery.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.LinkingMatrix
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.Analysis.GaussLinking.Integrality
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.LoopWinding
import Mathlib.Topology.TietzeExtension

/-!
# Windings in the exterior of a tangle got by surgery

A map to the circle turns by a real number along a path, and by a multiple of `2π` along a loop;
this multiple is read on the homology class of the loop. The angle under which a closed curve is
seen turns along a closed curve by half their Gauss linking integral. A map to the circle on the
part of the cube outside the tubes of a surgery presentation extends to the exterior of the
presented tangle when it does not turn along the parallels of the link.

## Main definitions

* `FiniteTypeFoundations.circleWinding`: the winding along a map to the circle, on first homology.
* `FiniteTypeFoundations.PathTurn`: the angle by which a map turns along a path.

## Main results

* `FiniteTypeFoundations.exists_lift_toCircle_solidAngle`: the turning of the solid angle.
* `FiniteTypeFoundations.exists_extension_of_turn_eq_zero`: the extension to the exterior.
-/

open Set Metric Topology Function GaussLinking AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x y z : X}

/-- The winding along a map to the circle, as a functional on first homology. -/
def circleWinding (f : C(X, Circle)) : firstHomology X →ₗ[ℤ] ℤ :=
  (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))).toLinearMap ∘ₗ
    firstHomologyMap f

/-- The map `f` turns by the angle `δ` along the path `γ`. -/
def PathTurn (f : X → Circle) (γ : Path x y) (δ : ℝ) : Prop :=
  ∃ (a : ℝ) (Γ : Path a (a + δ)), ∀ t, Circle.exp (Γ t) = f (γ t)

/-- A lift of a path gives its turn. -/
theorem PathTurn.of_lift {f : X → Circle} {γ : Path x y} (P : C(I, ℝ))
    (hP : ∀ t, Circle.exp (P t) = f (γ t)) : PathTurn f γ (P 1 - P 0) :=
  ⟨P 0, ⟨P, rfl, by simp⟩, hP⟩

/-- The turn of a path is unique. -/
theorem PathTurn.unique {f : X → Circle} {γ : Path x y} {δ δ' : ℝ} (h : PathTurn f γ δ)
    (h' : PathTurn f γ δ') : δ = δ' := by
  obtain ⟨a, Γ, hΓ⟩ := h
  obtain ⟨a', Γ', hΓ'⟩ := h'
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hΓ 0).trans (hΓ' 0).symm)
  have key : (fun t => Γ t) = fun t => Γ' t + n * (2 * Real.pi) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq Γ.continuous (by fun_prop)
      (funext fun t => by
        show Circle.exp (Γ t) = Circle.exp (Γ' t + n * (2 * Real.pi))
        rw [hΓ t, ← hΓ' t, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]) 0 hn
  have h0 := congrFun key 0
  have h1 := congrFun key 1
  simp only [Path.source, Path.target] at h0 h1
  linarith

/-- Turns along consecutive paths add. -/
theorem PathTurn.trans {f : X → Circle} {γ : Path x y} {γ' : Path y z} {δ δ' : ℝ}
    (h : PathTurn f γ δ) (h' : PathTurn f γ' δ') : PathTurn f (γ.trans γ') (δ + δ') := by
  obtain ⟨a, Γ, hΓ⟩ := h
  obtain ⟨a', Γ', hΓ'⟩ := h'
  have hc : Circle.exp (a + δ) = Circle.exp a' := by
    have e1 := hΓ 1
    have e2 := hΓ' 0
    simp only [Path.source, Path.target] at e1 e2
    exact e1.trans e2.symm
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hc
  let Δ : Path (a + δ) (a + (δ + δ')) :=
    ⟨⟨fun t => Γ' t + n * (2 * Real.pi), by fun_prop⟩, by simp [hn], by simp; linarith⟩
  refine ⟨a, Γ.trans Δ, fun t => ?_⟩
  simp only [Path.trans_apply]
  split_ifs
  · exact hΓ _
  · show Circle.exp (Γ' _ + n * (2 * Real.pi)) = _
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact hΓ' _

/-- The turn along the reversed path. -/
theorem PathTurn.symm {f : X → Circle} {γ : Path x y} {δ : ℝ} (h : PathTurn f γ δ) :
    PathTurn f γ.symm (-δ) := by
  obtain ⟨a, Γ, hΓ⟩ := h
  exact ⟨a + δ, Γ.symm.cast rfl (add_neg_cancel_right a δ), fun t => hΓ _⟩

/-- The turn only depends on the values of the map along the path. -/
theorem PathTurn.congr {f : X → Circle} {f' : Y → Circle} {γ : Path x y} {u v : Y}
    {γ' : Path u v} {δ : ℝ} (h : PathTurn f γ δ) (e : ∀ t, f' (γ' t) = f (γ t)) :
    PathTurn f' γ' δ := by
  obtain ⟨a, Γ, hΓ⟩ := h
  exact ⟨a, Γ, fun t => (hΓ t).trans (e t).symm⟩

/-- Turns are additive in the map. -/
theorem PathTurn.prod_zpow {ι : Type*} (s : Finset ι) {f : ι → X → Circle} (n : ι → ℤ)
    {γ : Path x y} {δ : ι → ℝ} (h : ∀ i ∈ s, PathTurn (f i) γ (δ i)) :
    PathTurn (fun q => ∏ i ∈ s, f i q ^ n i) γ (∑ i ∈ s, n i * δ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, ⟨⟨fun _ => 0, continuous_const⟩, rfl, by simp⟩, fun t => by
      show Circle.exp 0 = _
      simp⟩
  | insert i s hi ih =>
    obtain ⟨a, Γ, hΓ⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨b, Δ, hΔ⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨n i * a + b, ⟨⟨fun t => n i * Γ t + Δ t, by fun_prop⟩, by simp, ?_⟩, fun t => ?_⟩
    · simp [Finset.sum_insert hi]
      ring
    · show Circle.exp (n i * Γ t + Δ t) = _
      rw [Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul, hΓ, hΔ]
      exact (Finset.prod_insert (f := fun j => f j (γ t) ^ n j) hi).symm

/-- **The turn of a loop is its winding.** -/
theorem circleWinding_loopClassInt {f : C(X, Circle)} {γ : Path x x} {k : ℤ}
    (h : PathTurn f γ (k * (2 * Real.pi))) : circleWinding f (loopClassInt γ) = k := by
  obtain ⟨a, Γ, hΓ⟩ := h
  show (Hurewicz.circleHomologyOneEquiv _) ((firstHomologyMap f) (Hurewicz.loopClass _ _
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))) = k
  rw [firstHomologyMap]
  erw [Hurewicz.loopClass_map, Hurewicz.circleHomologyOneEquiv_loopClass]
  exact congrArg Multiplicative.toAdd <|
    (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map f.continuous) ⟨Γ, Γ.continuous⟩ hΓ k).2
      (by simp)

/-- **The turn of the solid angle.** Along a closed curve, the angle of half the solid angle of
another one turns by half their linking integral. -/
theorem exists_lift_toCircle_solidAngle {K γ : ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ 1 K)
    (hγ : ContDiff ℝ 1 γ) (hp : Periodic K 1) (hne : ∀ u t, K u ≠ γ t) :
    ∃ P : ℝ → ℝ, Continuous P ∧
      (∀ v, Circle.exp (P v) = AddCircle.toCircle (solidAngle 1 K (γ v))) ∧
      P 1 - P 0 = gaussLinking 1 K γ / 2 := by
  obtain ⟨c, hc⟩ := Circle.exp_surjective (AddCircle.toCircle (solidAngle 1 K (γ 0)))
  let Ω : ℝ → ℝ := fun v => ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..v,
    gaussIntegrand (deriv K u) (deriv γ t) (K u - γ t)
  have hΩ : Continuous Ω := by
    have h := intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := MeasureTheory.volume) (a₀ := (0 : ℝ))
      (f := fun u t => gaussIntegrand (deriv K u) (deriv γ t) (K u - γ t))
      (continuous_gaussIntegrand_of_contDiff hK hγ hne)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun v u => ∫ t in (0 : ℝ)..v, gaussIntegrand (deriv K u) (deriv γ t) (K u - γ t))
      (h.comp continuous_swap) 0 1
  refine ⟨fun v => c + Ω v / 2, by fun_prop, fun v => ?_, ?_⟩
  · have h := coe_integral_gaussIntegrand_eq_solidAngle_sub hK hγ hp hne 0 v
    rw [eq_sub_iff_add_eq] at h
    rw [← h, AddCircle.toCircle_add, AddCircle.toCircle_apply_mk, ← hc, ← Circle.exp_add]
    congr 1
    have := Real.pi_ne_zero
    field_simp
    ring
  · have h0 : Ω 0 = 0 := by simp [Ω]
    have h1 : Ω 1 = gaussLinking 1 K γ := rfl
    simp only [h0, h1]
    ring

/-! ### The exterior of the cube and the exterior of the tangle -/

section Surgery

variable {g f k : ℕ} {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space} {B : BottomTopTangle g f}

/-- The open tubes around the circles are open. -/
theorem AreTubesOf.isOpen_image_tube (hT : AreTubesOf S K J) (j : Fin k) :
    IsOpen (J j '' {p | ‖p.2‖ < 1}) := by
  have hU : {p : ℝ × ℂ | ‖p.2‖ < 1} =
      ⋃ a : ℝ, Ioo (a - 1 / 2) (a + 1 / 2) ×ˢ ball (0 : ℂ) 1 := by
    ext ⟨t, w⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_ball_zero_iff, mem_Ioo]
    exact ⟨fun h => ⟨t, ⟨by linarith, by linarith⟩, h⟩, fun ⟨_, _, h⟩ => h⟩
  rw [hU, image_iUnion]
  refine isOpen_iUnion fun a => Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (by simp [Complex.finrank_real_complex]) (isOpen_Ioo.prod isOpen_ball)
    (hT.2.1 j).1.continuous.continuousOn ?_
  rintro ⟨t, w⟩ ⟨ht, hw⟩ ⟨t', w'⟩ ⟨ht', hw'⟩ h
  rw [mem_ball_zero_iff] at hw hw'
  have hw2 : ‖w‖ ≤ 2 := hw.le.trans one_le_two
  have hw2' : ‖w'‖ ≤ 2 := hw'.le.trans one_le_two
  rw [← hT.periodic j hw2 t, ← hT.periodic j hw2' t'] at h
  have e := hT.2.2.2.2.2.2.1 (x₁ := (j, Int.fract t, w)) (x₂ := (j, Int.fract t', w'))
    ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hw2⟩
    ⟨⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩, hw2'⟩ h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨e, rfl⟩ := e
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 e
  have hm0 : m = 0 := by
    have h1 : (-1 : ℝ) < m := by rw [← hm]; linarith [ht.1, ht'.2]
    have h2 : (m : ℝ) < 1 := by rw [← hm]; linarith [ht.2, ht'.1]
    norm_cast at h1 h2
    omega
  subst hm0
  exact Prod.ext (sub_eq_zero.1 (by simpa using hm)) rfl

/-- The cube without the open tubes is compact. -/
theorem AreTubesOf.isCompact_cubeExterior (hT : AreTubesOf S K J) :
    IsCompact (cubeExterior J) := by
  have hcube : IsCompact standardCube := by
    have hp : ∀ i : Fin 3, Continuous fun q : Space => |q i| := fun i =>
      ((PiLp.continuous_apply 2 _ i).abs)
    refine isCompact_of_isClosed_isBounded ?_ ?_
    · simp only [standardCube, ofPred_and]
      exact (isClosed_le (hp 0) continuous_const).inter
        ((isClosed_le (hp 1) continuous_const).inter (isClosed_le (hp 2) continuous_const))
    · refine isBounded_iff_forall_norm_le.2 ⟨2, fun q hq => ?_⟩
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      simp only [Real.norm_eq_abs, Fin.sum_univ_three]
      have h0 := pow_le_one₀ (abs_nonneg (q 0)) hq.1 (n := 2)
      have h1 := pow_le_one₀ (abs_nonneg (q 1)) hq.2.1 (n := 2)
      have h2 := pow_le_one₀ (abs_nonneg (q 2)) hq.2.2 (n := 2)
      linarith
  exact hcube.diff (isOpen_iUnion hT.isOpen_image_tube)

/-- The tubes around the arcs lie in the cube without the open tubes of the circles. -/
theorem AreTubesOf.arc_mem_cubeExterior (hT : AreTubesOf S K J) (a : ArcIndex g f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 2) : K a (t, w) ∈ cubeExterior J := by
  refine ⟨?_, fun hJ => ?_⟩
  · rcases eq_or_ne t 0 with rfl | h0
    · rw [(hT.2.2.1 a _ hw).1]
      exact (mem_modelSurface_zero.1 (endPoint a false _).2).1
    rcases eq_or_ne t 1 with rfl | h1
    · rw [(hT.2.2.1 a _ hw).2]
      exact (mem_modelSurface_zero.1 (endPoint a true _).2).1
    exact openCube_subset_standardCube
      (hT.2.2.2.1 a _ ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩ _ hw)
  · obtain ⟨j, ⟨s, v⟩, hv, e⟩ := mem_iUnion.1 hJ
    exact hT.2.2.2.2.2.2.2 a j _ _ s v ht hw ((le_of_lt hv).trans one_le_two) e.symm

/-- **Extension to the exterior.** A map to the circle on the part of the cube sent to the
exterior of the tangle extends to the exterior if it does not turn along the parallels of the
circles. -/
theorem exists_extension_of_turn_eq_zero (hT : AreTubesOf S K J)
    {h : C(cubeExterior J, B.carrier)}
    {ν : Fin k → C(Circle × closedBall (0 : ℂ) 1, B.carrier)} (hinj : Injective h)
    (hνinj : Injective fun p : Fin k × (Circle × closedBall (0 : ℂ) 1) => ν p.1 p.2)
    (hcov : (range h ∪ ⋃ j, range (ν j)) = univ) (hmeet : ∀ q j p, h q = ν j p → ‖(p.2 : ℂ)‖ = 1)
    (harc : ∀ (q : cubeExterior J) (a : ArcIndex g f) (p : TubeDomain),
      (q : Space) = K a ((p.1 : ℝ), (p.2 : ℂ)) → h q = B.tube a p)
    (htor : ∀ (q : cubeExterior J) (j : Fin k) (t θ : ℝ),
      (q : Space) = J j (t, Circle.exp θ) →
        h q = ν j (Circle.exp θ,
          ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩))
    (φ : C({q : cubeExterior J // h q ∈ B.exterior}, Circle))
    (hφ : ∀ (j : Fin k) (x : {q : cubeExterior J // h q ∈ B.exterior}) (γ : Path x x),
      (∀ t, ((γ t).1 : Space) = J j (t, 1)) → PathTurn φ γ 0) :
    ∃ Φ : C(B.exterior, Circle),
      ∀ q : {q : cubeExterior J // h q ∈ B.exterior}, Φ ⟨h q.1, q.2⟩ = φ q := by
  classical
  set Q := {q : cubeExterior J // h q ∈ B.exterior}
  -- the boundary of a solid torus
  have hbd : ∀ (j : Fin k) (u v : Circle), ∃ q : cubeExterior J,
      h q = ν j (u, ⟨v, by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩) ∧
        ∀ t θ : ℝ, Circle.exp θ = u → Circle.exp (2 * Real.pi * t) = v →
          (q : Space) = J j (t, Circle.exp θ) := by
    intro j u v
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    have hs : 2 * Real.pi * (s / (2 * Real.pi)) = s := by field_simp
    refine ⟨⟨_, hT.circle_mem_cubeExterior j (s / (2 * Real.pi)) (Circle.norm_coe (Circle.exp θ))⟩,
      ?_, fun t θ' hθ ht => ?_⟩
    · rw [htor _ j (s / (2 * Real.pi)) θ rfl]
      simp only [hs]
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ht
      have : t = s / (2 * Real.pi) + m := by field_simp; linarith
      rw [hθ, this]
      have hp : Periodic (fun s => J j (s, (Circle.exp θ : ℂ))) 1 := fun s =>
        (hT.2.2.2.2.1 j s _ (by rw [Circle.norm_coe]; norm_num)).2
      exact ((hp.int_mul m (s / (2 * Real.pi))).symm.trans (by simp)).trans rfl
  -- solid tori miss the tubes of the arcs
  have hν : ∀ j p, ν j p ∈ B.exterior := by
    intro j p
    simp only [BottomTopTangle.exterior, BottomTopTangle.openTube, mem_compl_iff, mem_iUnion,
      mem_image]
    rintro ⟨a, p', hp', e⟩
    have hp2 : ‖(p'.2 : ℂ)‖ ≤ 2 := (le_of_lt hp').trans one_le_two
    have hK : K a ((p'.1 : ℝ), (p'.2 : ℂ)) ∈ cubeExterior J := hT.arc_mem_cubeExterior a p'.1.2 hp2
    have e' : h ⟨_, hK⟩ = ν j p := (harc ⟨_, hK⟩ a p' rfl).trans e
    obtain ⟨u, w, hw⟩ := p
    have hw1 : ‖w‖ = 1 := hmeet _ _ _ e'
    obtain ⟨q, hq, hqJ⟩ := hbd j u ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective u
    obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩
    have := congrArg Subtype.val (hinj (e'.trans hq.symm))
    have hs' : 2 * Real.pi * (s / (2 * Real.pi)) = s := by field_simp
    rw [hqJ (s / (2 * Real.pi)) θ hθ ((congrArg Circle.exp hs').trans hs)] at this
    exact hT.2.2.2.2.2.2.2 a j _ _ _ _ p'.1.2 hp2 (by rw [Circle.norm_coe]; norm_num) this
  choose qbd hqbd hqJ using hbd
  have hqQ : ∀ j u v, h (qbd j u v) ∈ B.exterior := fun j u v => (hqbd j u v).symm ▸ hν j _
  -- the map on the boundary of a solid torus
  let P : Fin k → ℝ × ℝ → Circle := fun j p =>
    φ ⟨qbd j (Circle.exp p.1) (Circle.exp (2 * Real.pi * p.2)), hqQ j _ _⟩
  have hqc : ∀ j, Continuous fun p : ℝ × ℝ =>
      (⟨qbd j (Circle.exp p.1) (Circle.exp (2 * Real.pi * p.2)), hqQ j _ _⟩ : Q) := fun j => by
    refine (Continuous.subtype_mk ?_ _).subtype_mk _
    exact ((hT.2.1 j).1.continuous.comp (continuous_snd.prodMk
      (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_fst)))).congr
        fun p => (hqJ j _ _ p.2 p.1 rfl rfl).symm
  have hquot : IsQuotientMap (fun p : ℝ × ℝ =>
      (Circle.exp p.1, Circle.exp (2 * Real.pi * p.2))) := by
    have h2 : IsOpenMap fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
        (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap
    refine (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap h2).isQuotientMap
      (by fun_prop) (Circle.exp_surjective.prodMap fun v => ?_)
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    exact ⟨s / (2 * Real.pi), congrArg Circle.exp (by field_simp)⟩
  have hG : ∀ j, ∃ G : C(Circle × closedBall (0 : ℂ) 1, Circle), ∀ u v : Circle,
      G (u, ⟨v, by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩) =
        φ ⟨qbd j u v, hqQ j u v⟩ := by
    intro j
    have hPc : Continuous (P j) := φ.continuous.comp (hqc j)
    let D : C(ℝ × ℝ, Circle) := ⟨fun p => P j p / P j (p.1, 0),
      hPc.div' (hPc.comp (by fun_prop))⟩
    obtain ⟨E, ⟨hE0, hE⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts D
      ((0, 0) : ℝ × ℝ) 0 (by simp [D])
    have hE' : ∀ p, Circle.exp (E p) = D p := fun p => congrFun hE p
    have hPθ : ∀ θ t, P j (θ + 2 * Real.pi, t) = P j (θ, t) := fun θ t => by
      simp only [P, Circle.exp_add_two_pi]
    have hPt : ∀ θ t, P j (θ, t + 1) = P j (θ, t) := fun θ t => by
      simp only [P, mul_add, mul_one, Circle.exp_add_two_pi]
    -- periodicity in the second variable: the parallel does not turn
    have hEt : ∀ p : ℝ × ℝ, E (p.1, p.2 + 1) = E p := by
      have key : (fun p : ℝ × ℝ => E (p.1, p.2 + 1)) = fun p => E p := by
        refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) E.continuous
          (funext fun p => ?_) (0, 0) ?_
        · show Circle.exp (E (p.1, p.2 + 1)) = Circle.exp (E p)
          rw [hE', hE']
          simp only [D, ContinuousMap.coe_mk, hPt]
        · show E (0, 0 + 1) = E (0, 0)
          let x₀ : Q := ⟨qbd j (Circle.exp 0) (Circle.exp (2 * Real.pi * 0)), hqQ j _ _⟩
          let γ : Path x₀ x₀ :=
            { toFun := fun t => ⟨qbd j (Circle.exp 0) (Circle.exp (2 * Real.pi * t)), hqQ j _ _⟩
              continuous_toFun :=
                (hqc j).comp (continuous_const.prodMk continuous_subtype_val)
              source' := by simp [x₀]
              target' := by simp [x₀] }
          have h0 : PathTurn φ γ 0 := hφ j x₀ γ fun t =>
            (hqJ j (Circle.exp 0) (Circle.exp (2 * Real.pi * t)) (t : ℝ) 0 rfl rfl).trans (by simp)
          have hP0 : PathTurn (fun q => φ q / φ x₀) γ (E (0, 1) - E (0, 0)) := by
            have := PathTurn.of_lift (f := fun q => φ q / φ x₀) (γ := γ)
              ⟨fun t : I => E (0, (t : ℝ)), by fun_prop⟩ fun t => by
                show Circle.exp (E (0, (t : ℝ))) = _
                rw [hE']
                rfl
            simpa using this
          have hdiv : PathTurn (fun q => φ q / φ x₀) γ 0 := by
            obtain ⟨a, Γ, hΓ⟩ := h0
            obtain ⟨c, hc⟩ := Circle.exp_surjective (φ x₀)
            refine ⟨a - c, ⟨⟨fun t => Γ t - c, by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
            show Circle.exp (Γ t - c) = _
            rw [Circle.exp_sub, hΓ, hc]
          rw [zero_add]
          linarith [hP0.unique hdiv]
      exact congrFun key
    have hEθ : ∀ p : ℝ × ℝ, E (p.1 + 2 * Real.pi, p.2) = E p := by
      have key : (fun p : ℝ × ℝ => E (p.1 + 2 * Real.pi, p.2)) = fun p => E p := by
        refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) E.continuous
          (funext fun p => ?_) (0, 0) ?_
        · show Circle.exp (E (p.1 + 2 * Real.pi, p.2)) = Circle.exp (E p)
          rw [hE', hE']
          simp only [D, ContinuousMap.coe_mk, hPθ]
        · show E (0 + 2 * Real.pi, 0) = E (0, 0)
          have hline : (fun θ : ℝ => E (θ, 0)) = fun _ => (0 : ℝ) := by
            refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) continuous_const
              (funext fun θ => ?_) 0 hE0
            show Circle.exp (E (θ, 0)) = Circle.exp 0
            rw [hE']
            simp [D]
          exact (congrFun hline _).trans (congrFun hline 0).symm
      exact congrFun key
    -- descent to the torus
    have hdesc : ∀ p p' : ℝ × ℝ, Circle.exp p.1 = Circle.exp p'.1 →
        Circle.exp (2 * Real.pi * p.2) = Circle.exp (2 * Real.pi * p'.2) → E p = E p' := by
      intro p p' e₁ e₂
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e₁
      obtain ⟨m', hm'⟩ := Circle.exp_eq_exp.1 e₂
      have e : p = (p'.1 + m * (2 * Real.pi), p'.2 + m' * 1) := by
        refine Prod.ext hm ?_
        have h2 : 2 * Real.pi * p.2 = 2 * Real.pi * (p'.2 + m' * 1) := by linarith
        exact mul_left_cancel₀ (by positivity) h2
      rw [e]
      have a1 : Periodic (fun s => E (p'.1 + m * (2 * Real.pi), s)) 1 := fun s => hEt (_, s)
      have a2 : Periodic (fun s => E (s, p'.2)) (2 * Real.pi) := fun s => hEθ (s, _)
      exact (a1.int_mul m' p'.2).trans (a2.int_mul m p'.1)
    let e₀ : Circle × Circle → ℝ := fun w =>
      E (surjInv hquot.surjective w)
    have he₀ : Continuous e₀ := by
      rw [hquot.continuous_iff]
      refine E.continuous.congr fun p => ?_
      have hp := surjInv_eq hquot.surjective
        (Circle.exp p.1, Circle.exp (2 * Real.pi * p.2))
      simp only [Prod.mk.injEq] at hp
      exact hdesc _ _ hp.1.symm hp.2.symm
    let emb : Circle × Circle → Circle × closedBall (0 : ℂ) 1 := fun w =>
      (w.1, ⟨w.2, by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩)
    have hemb : IsClosedEmbedding emb :=
      (show Continuous emb by fun_prop).isClosedEmbedding fun w w' e => by
        simp only [emb, Prod.mk.injEq, Subtype.mk.injEq] at e
        exact Prod.ext e.1 (Subtype.ext e.2)
    obtain ⟨Et, hEt'⟩ := ContinuousMap.exists_extension' hemb (⟨e₀, he₀⟩ : C(Circle × Circle, ℝ))
    let base : C(Circle, Circle) :=
      ⟨fun u => φ ⟨qbd j u 1, hqQ j u 1⟩, by
        have hq1 : IsQuotientMap (Circle.exp : ℝ → Circle) :=
          Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
            Circle.exp.continuous Circle.exp_surjective
        rw [hq1.continuous_iff]
        refine (hPc.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).congr fun θ => ?_
        simp [P]⟩
    refine ⟨⟨fun w => base w.1 * Circle.exp (Et w), by fun_prop⟩, fun u v => ?_⟩
    obtain ⟨⟨θ, t⟩, hp⟩ := hquot.surjective (u, v)
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have h1 : Et (emb (Circle.exp θ, Circle.exp (2 * Real.pi * t))) = E (θ, t) := by
      have := congrFun hEt' (Circle.exp θ, Circle.exp (2 * Real.pi * t))
      simp only [comp_apply, ContinuousMap.coe_mk, e₀] at this
      rw [this]
      have hp := surjInv_eq hquot.surjective (Circle.exp θ, Circle.exp (2 * Real.pi * t))
      simp only [Prod.mk.injEq] at hp
      exact hdesc _ _ hp.1 hp.2
    show base (Circle.exp θ) * Circle.exp (Et (emb (_, _))) = _
    rw [h1, hE']
    have hb : base (Circle.exp θ) = P j (θ, 0) := by simp [base, P]
    rw [hb]
    exact mul_div_cancel (P j (θ, 0)) (P j (θ, t))
  choose G hG using hG
  -- gluing
  have : CompactSpace Q := by
    have : CompactSpace (cubeExterior J) :=
      isCompact_iff_compactSpace.1 hT.isCompact_cubeExterior
    exact isCompact_iff_compactSpace.1 ((B.isClosed_exterior.preimage h.continuous).isCompact)
  have : T2Space B.carrier := B.isTopologicalManifold.2.1
  let π : Q ⊕ (Fin k × (Circle × closedBall (0 : ℂ) 1)) → B.exterior :=
    Sum.elim (fun q => ⟨h q.1, q.2⟩) fun p => ⟨ν p.1 p.2, hν _ _⟩
  have hπc : Continuous π := Continuous.sumElim
    ((h.continuous.comp continuous_subtype_val).subtype_mk _)
    ((continuous_prod_of_discrete_left.2 fun j => (ν j).continuous).subtype_mk _)
  have hπs : Surjective π := by
    intro x
    have hx : (x : B.carrier) ∈ range h ∪ ⋃ j, range (ν j) := hcov.symm ▸ mem_univ _
    rcases hx with ⟨q, hq⟩ | hx
    · exact ⟨Sum.inl ⟨q, hq.symm ▸ x.2⟩, Subtype.ext hq⟩
    · obtain ⟨j, p, hp⟩ := mem_iUnion.1 hx
      exact ⟨Sum.inr (j, p), Subtype.ext hp⟩
  have hπ : IsQuotientMap π := IsQuotientMap.of_surjective_continuous hπs hπc
  let val : Q ⊕ (Fin k × (Circle × closedBall (0 : ℂ) 1)) → Circle :=
    Sum.elim φ fun p => G p.1 p.2
  have hvc : Continuous val := Continuous.sumElim φ.continuous
    (continuous_prod_of_discrete_left.2 fun j => (G j).continuous)
  have hmix : ∀ (q : Q) j p, h q.1 = ν j p → φ q = G j p := by
    intro q j p e
    obtain ⟨u, w, hw⟩ := p
    have hw1 : ‖w‖ = 1 := hmeet _ _ _ e
    have e' := hinj (e.trans (hqbd j u ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩).symm)
    exact (congrArg φ (Subtype.ext e')).trans (hG j u ⟨w, mem_sphere_zero_iff_norm.2 hw1⟩).symm
  have hfib : ∀ a b, π a = π b → val a = val b := by
    intro a b e
    have e' := congrArg Subtype.val e
    rcases a with q | p <;> rcases b with q' | p' <;>
      simp only [π, val, Sum.elim_inl, Sum.elim_inr] at e' ⊢
    · rw [Subtype.ext (hinj e') (a1 := q) (a2 := q')]
    · exact hmix q _ _ e'
    · exact (hmix q' _ _ e'.symm).symm
    · rw [hνinj e']
  refine ⟨⟨fun x => val (surjInv hπs x), ?_⟩, fun q => ?_⟩
  · rw [hπ.continuous_iff]
    exact hvc.congr fun a => (hfib _ _ (surjInv_eq hπs (π a))).symm
  · exact hfib _ (Sum.inl q) (surjInv_eq hπs (π (Sum.inl q)))

end Surgery

end FiniteTypeFoundations

end
