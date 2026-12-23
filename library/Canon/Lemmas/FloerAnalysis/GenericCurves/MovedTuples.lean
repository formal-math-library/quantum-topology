/-
Tuples and tori under the diffeomorphisms of a moving family.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.FlatTuples
import Canon.Lemmas.FloerAnalysis.GenericCurves.ShiftProduct
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# The tuples of a moving family

The diffeomorphisms of the symmetric product in a moving family carry the lower torus of a diagram
to the torus of the moved circles, fix the upper torus, and fix the tuples near the generators when
only finitely many motions occur.

## Main results

* `FloerAnalysis.GenericCurves.isCurveFamily_comp`: circles moved by a diffeomorphism.
* `FloerAnalysis.GenericCurves.shift_add`: a motion followed by one with disjoint support.
* `FloerAnalysis.GenericCurves.IsMovingFamily.apply_add_single`: one more motion.
* `FloerAnalysis.GenericCurves.IsMovingFamily.mem_torus_iff`: the torus of the moved circles.
* `FloerAnalysis.GenericCurves.IsMovingFamily.mem_points_iff`: crossings stay in the tuples.
* `FloerAnalysis.GenericCurves.IsMovingFamily.eventually_apply_eq`: tuples near the generators.
-/

open Set Metric Filter HeegaardFloer SymmetricProductSpace
open FarFloer FarFloer.Based.TR
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

section Surface

variable {S : Type*} [TopologicalSpace S] {φ : OpenPartialHomeomorph S ℂ}

/-- A point does not move when its coordinate does not. -/
theorem shift_eq_self {h : ℂ → ℂ} {p : S} (hp : p ∈ φ.source → h (φ p) = 0) :
    shift φ h p = p := by
  rw [shift]
  split_ifs with hs
  · rw [hp hs, add_zero, φ.left_inv hs]
  · rfl

/-- A small motion and then one with disjoint support. -/
theorem shift_add {f g : ℂ → ℂ} (hf : LipschitzWith (1 / 2) f) (hft : ∀ z ∉ φ.target, f z = 0)
    (hfg : ∀ z, f z = 0 ∨ g z = 0) (p : S) :
    shift φ (fun z => f z + g z) p = shift φ g (shift φ f p) := by
  by_cases hs : p ∈ φ.source
  · by_cases h0 : f (φ p) = 0
    · rw [shift_eq_self fun _ => h0, shift, shift, if_pos hs, if_pos hs, h0, zero_add]
    · have ht : φ p + f (φ p) ∈ φ.target := add_mem_of_lipschitzWith hf hft (φ.map_source hs)
      have h1 : f (φ p + f (φ p)) ≠ 0 :=
        add_mem_of_lipschitzWith (T := {z | f z ≠ 0}) hf (fun z hz => not_not.1 hz) h0
      have h2 : shift φ f p = φ.symm (φ p + f (φ p)) := if_pos hs
      have h3 : shift φ g (φ.symm (φ p + f (φ p))) = φ.symm (φ p + f (φ p)) :=
        shift_eq_self fun _ => by
          rw [φ.right_inv ht]
          exact (hfg _).resolve_left h1
      rw [h2, h3, shift, if_pos hs, (hfg _).resolve_left h0, add_zero]
  · rw [shift_eq_self fun h => absurd h hs, shift_eq_self fun h => absurd h hs,
      shift_eq_self fun h => absurd h hs]

omit [TopologicalSpace S] in
/-- Some of the circles of a family lie on its circles. -/
theorem circleSet_subset {m k : ℕ} {c : Fin k → Circle → S} {c' : Fin m → Circle → S}
    (h : ∀ i, c' i ∈ range c) : Manifold3.circleSet c' ⊆ Manifold3.circleSet c :=
  iUnion_subset fun i => by
    obtain ⟨j, hj⟩ := h i
    exact hj ▸ subset_iUnion (fun j => range (c j)) j

variable [ChartedSpace ℂ S] {d : ℕ}

/-- Circles moved by a diffeomorphism are a family of circles. -/
theorem isCurveFamily_comp (h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) {c : Fin d → Circle → S}
    (hc : CurveFamily.IsCurveFamily c) : CurveFamily.IsCurveFamily fun k => h ∘ c k := by
  refine ⟨fun k => h.injective.comp (hc.injective k), fun i j hij => ?_,
    fun k => (h.contMDiff.of_le (by simp)).comp (hc.contMDiff k), fun k s => ?_⟩
  · simp only [Function.onFun, Function.comp_apply, range_comp]
    exact (disjoint_image_iff h.injective).2 (hc.disjoint hij)
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun r => c k (Circle.exp t * Circle.exp r)) 0 := by
      simp only [← Circle.exp_add]
      exact (((hc.contMDiff k).mdifferentiable one_ne_zero (t + 0))).comp (0 : ℝ)
        (mdifferentiableAt_const.add mdifferentiableAt_id)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (c k (Circle.exp t * Circle.exp 0)) :=
      h.mdifferentiable (by simp) _
    have h3 := hc.velocity_ne_zero k (Circle.exp t)
    rw [MOV.velocity_eq_mfderiv h1] at h3
    rw [MOV.velocity_eq_mfderiv (c := h ∘ c k) (h2.comp (0 : ℝ) h1)]
    have h4 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (0 : ℝ) h2 h1
    rw [show (fun r => (h ∘ c k) (Circle.exp t * Circle.exp r)) =
      h ∘ fun r => c k (Circle.exp t * Circle.exp r) from rfl, h4]
    exact fun h0 => h3 ((h.mfderivToContinuousLinearEquiv (by simp) _).injective
      (h0.trans (map_zero _).symm))

end Surface

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {n : ℕ}
  {a b : Fin n → Circle → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ} {U : Set (Parameters a b)}
  {Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : Parameters a b → A.PathsOf} {c : Parameters a b}

/-- The sum of motions changes the coordinates by a contraction. -/
theorem IsMotionSum.lipschitzWith (hΛ : IsMotionSum a b φ w Λ) (hc : ‖c‖ ≤ 1) :
    LipschitzWith (1 / 2) fun z => Λ z c := by
  have hL : LipschitzWith (1 / 2 : ℝ≥0) Λ :=
    lipschitzWith_of_nnnorm_fderiv_le (hΛ.contDiff.differentiable (by simp)) hΛ.norm_fderiv_le
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [dist_eq_norm, ← sub_apply]
  calc ‖(Λ z - Λ z') c‖ ≤ ‖Λ z - Λ z'‖ * 1 := ((Λ z - Λ z').le_opNorm c).trans
        (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
    _ ≤ _ := by
        rw [mul_one, ← dist_eq_norm]
        exact hL.dist_le_mul z z'

/-- The sum with one more motion. -/
theorem IsMotionSum.apply_add_single [DecidableEq (crossings a b × ℤˣ × ℕ)]
    (hΛ : IsMotionSum a b φ w Λ) (c : Parameters a b) (i : crossings a b × ℤˣ × ℕ) (r : ℝ) (z : ℂ) :
    Λ z (c + r • lp.single 2 i 1) = Λ z c + (r * w i : ℝ) * motion (φ i.1) i.2.1 i.2.2 z := by
  have h1 : Λ z (lp.single 2 i 1) = w i • motion (φ i.1) i.2.1 i.2.2 z := by
    refine (hΛ.hasSum z (lp.single 2 i 1)).unique ?_
    convert hasSum_single i fun j hj => ?_ using 1
    · rw [lp.single_apply_self, mul_one]
    · rw [lp.single_apply_ne 2 i 1 hj, mul_zero, zero_smul]
  rw [map_add, map_smul, h1, smul_smul, Complex.real_smul]

/-- A motion of high level is disjoint from a sum of motions of low levels. -/
theorem IsMotionSum.apply_apply_eq_zero_or (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) {K : ℕ}
    (hK : ∀ i, c i ≠ 0 → i.2.2 + 2 ≤ K) {i : crossings a b × ℤˣ × ℕ} (hi : K ≤ i.2.2) (z : ℂ) :
    Λ z c = 0 ∨ motion (φ i.1) i.2.1 i.2.2 z = 0 := by
  rcases le_or_gt (2 ^ K * ‖z - φ i.1‖) 1 with h | h
  · exact .inl (hΛ.apply_apply_eq_zero_of_le hφ hK i.1.2 h)
  · refine .inr (motion_eq_zero ?_)
    have h1 := norm_sub_norm_le (((i.2.1 : ℤ) : ℂ) * 2 ^ (i.2.2 + 1) * (z - φ i.1)) 1
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two (α := ℝ)) hi)
      (norm_nonneg (z - φ i.1))
    rw [norm_units_mul_two_pow_mul, norm_one, pow_succ] at h1
    linarith

namespace IsMovingFamily

/-- On the lower torus one more motion of high level follows the diffeomorphism. -/
theorem apply_add_single [DecidableEq (crossings a b × ℤˣ × ℕ)] (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : c ∈ U) {K : ℕ} (hK : ∀ i, c i ≠ 0 → i.2.2 + 2 ≤ K)
    {i : crossings a b × ℤˣ × ℕ} (hi : K ≤ i.2.2) {r : ℝ} (hr : c + r • lp.single 2 i 1 ∈ U)
    {s : SymmetricProductSpace D.Surface D.d} (hs : s ∈ lowerTorus D) :
    Θ (c + r • lp.single 2 i 1) s = SymmetricProductSpace.map
      (shift φ fun z => (r * w i : ℝ) * motion (φ i.1) i.2.1 i.2.2 z) (Θ c s) := by
  rw [H.lower _ hr s hs, H.lower c hc s hs, SymmetricProductSpace.map_map]
  refine SymmetricProductSpace.map_congr fun p _ => ?_
  simp only [hΛ.apply_add_single]
  refine shift_add (hΛ.lipschitzWith (mem_ball_zero_iff.1 (H.subset_ball hc)).le) (fun z hz => ?_)
    (fun z => (hΛ.apply_apply_eq_zero_or hφ hK hi z).imp_right fun h => by rw [h, mul_zero]) p
  rw [image_eq_zero_of_notMem_tsupport fun h => hz (hΛ.tsupport_subset hφ ha hb h), zero_apply]

/-- The diffeomorphisms carry the lower torus to the torus of the moved circles. -/
theorem mem_torus_iff (H : IsMovingFamily A φ Λ U Θ G) (hc : c ∈ U) {h : D.Surface → D.Surface}
    (hh : h = shift φ fun z => Λ z c) (s : SymmetricProductSpace D.Surface D.d) :
    Θ c s ∈ torus (range ∘ fun i => h ∘ D.lower i) ↔ s ∈ lowerTorus D := by
  constructor
  · rintro ⟨f, hf, hfs⟩
    choose t ht using hf
    have h1 : SymmetricProductSpace.mk (fun i => D.lower i (t i)) ∈ lowerTorus D :=
      ⟨_, fun i => mem_range_self _, rfl⟩
    have h2 := H.lower c hc _ h1
    rw [map_mk, ← hh] at h2
    have h3 : Θ c (SymmetricProductSpace.mk fun i => D.lower i (t i)) = Θ c s := by
      rw [h2, ← hfs]
      exact congrArg _ (funext ht)
    exact (Θ c).injective h3 ▸ h1
  · rintro hs
    rw [H.lower c hc s hs, ← hh]
    obtain ⟨f, hf, rfl⟩ := hs
    refine ⟨h ∘ f, fun i => ?_, (map_mk _ _).symm⟩
    obtain ⟨t, ht⟩ := hf i
    exact ⟨t, congrArg h ht⟩

/-- The diffeomorphisms keep the upper torus. -/
theorem mem_upperTorus_iff (H : IsMovingFamily A φ Λ U Θ G) (hc : c ∈ U)
    (s : SymmetricProductSpace D.Surface D.d) : Θ c s ∈ upperTorus D ↔ s ∈ upperTorus D := by
  refine ⟨fun hs => ?_, fun hs => by rwa [H.upper c hc s hs]⟩
  rwa [← (Θ c).injective (H.upper c hc _ hs)]

/-- The diffeomorphisms keep the points of the tuples on the circles of the second family. -/
theorem mem_points_iff (H : IsMovingFamily A φ Λ U Θ G) (hΛ : IsMotionSum a b φ w Λ)
    (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hc : c ∈ U) {e : D.Surface} (he : e ∈ Manifold3.circleSet b)
    (s : SymmetricProductSpace D.Surface D.d) : e ∈ points (Θ c s) ↔ e ∈ points s := by
  obtain ⟨k, hk, hks⟩ := H.exists_eq_map c hc s
  have hc1 : ‖k • c‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hk.1]
    exact (mul_le_of_le_one_left (norm_nonneg c) hk.2).trans_lt
      (mem_ball_zero_iff.1 (H.subset_ball hc))
  obtain ⟨h, hh, -, hfix⟩ := hΛ.exists_diffeomorph hφ ha hb hc1
  have h1 : (shift φ fun z => k * Λ z c) = h := by
    simp only [hh, map_smul, Complex.real_smul]
  rw [hks, h1, points_map, Multiset.mem_map]
  refine ⟨fun ⟨p, hp, hpe⟩ => ?_, fun hp => ⟨e, hp, hfix e he⟩⟩
  rwa [← h.injective (hpe.trans (hfix e he).symm)]

/-- Near a tuple of crossings the diffeomorphisms with motions of low levels are the identity. -/
theorem eventually_apply_eq (H : IsMovingFamily A φ Λ U Θ G) (hΛ : IsMotionSum a b φ w Λ)
    (hφ : IsFlat a b φ) {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∀ p ∈ points x, p ∈ crossings a b) (K : ℕ) :
    ∀ᶠ s in 𝓝 x, ∀ c ∈ U, (∀ i, c i ≠ 0 → i.2.2 + 2 ≤ K) → Θ c s = s := by
  set N : Set D.Surface := ⋃ e ∈ crossings a b, φ.source ∩ φ ⁻¹' ball (φ e) (1 / 2 ^ K) with hN
  have hNo : IsOpen N := isOpen_biUnion fun e _ => φ.isOpen_inter_preimage isOpen_ball
  have hcl := isClosed_setOf_cons (d := D.d) hNo.isClosed_compl (isClosed_univ (X := D.Surface))
  filter_upwards [hcl.isOpen_compl.mem_nhds (x := x) fun ⟨p, t, hpt, hp, _⟩ => hp (mem_biUnion
    (hx p (hpt ▸ Multiset.mem_cons_self _ _)) ⟨hφ.mem_source p (hx p (hpt ▸
      Multiset.mem_cons_self _ _)), mem_ball_self (by positivity)⟩)] with s hs c hc hK
  obtain ⟨k, -, hk⟩ := H.exists_eq_map c hc s
  rw [hk]
  refine (SymmetricProductSpace.map_congr fun p hp => shift_eq_self fun _ => ?_).trans
    (SymmetricProductSpace.map_id' s)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hp
  obtain ⟨e, he, -, hpe⟩ := mem_iUnion₂.1
    (not_not.1 fun h => hs ⟨p, t, ht, h, fun _ _ => mem_univ _⟩ : p ∈ N)
  rw [hΛ.apply_apply_eq_zero_of_le hφ hK he, mul_zero]
  have h1 : ‖φ p - φ e‖ < 1 / 2 ^ K := mem_ball_iff_norm.1 hpe
  exact ((lt_div_iff₀' (by positivity)).1 h1).le

end IsMovingFamily

end FloerAnalysis.GenericCurves
