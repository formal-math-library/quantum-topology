/-
The winding and the index of a turned class of rectangles.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedClass

/-!
# Winding and index of turned rectangles

The turn of a rectangle is an automorphism of the disc that keeps orientations: it is joined to
the identity through maps of the circle and carries each edge onto an edge in the positive
direction.  So a turned class winds as often about the divisor of a point as the class, and as a
polygon it is the same one read from the next vertex, with the same index (the two turns at the
vertices that change their roles add up to the same).

## Main results

* `FloerAnalysis.isCircleDeformation_turnMap`: the turn is joined to the identity.
* `FloerAnalysis.hasRectangleWinding_turnClass_iff`: the winding of a turned class.
* `FloerAnalysis.Polygon.HasRectangleIndex.turn`: the index of a turned rectangle.
* `FloerAnalysis.Polygon.IsRectangleClassIndex.turnClass`: the index of a turned class.
-/

noncomputable section

open Complex Metric Set HeegaardFloer
open scoped Real Manifold ContDiff

namespace FloerAnalysis

/-- **The turn is joined to the identity through maps of the circle.** -/
theorem isCircleDeformation_turnMap (k : ℝ) : IsCircleDeformation (turnMap k) := by
  -- the three turns of the vertices, reached from the identity
  set num : ℝ → ℂ → ℂ := fun s z => (1 + 2 * s * I) * z + s * I with hnum
  set den : ℝ → ℂ → ℂ := fun s z => 1 - 2 * s * I - s * I * z with hden
  have key : ∀ (s : ℝ) (z : ℂ), normSq (num s z) - normSq (den s z) =
      (1 + 3 * s ^ 2) * (normSq z - 1) := fun s z => by
    simp [hnum, hden, normSq_apply]
    ring
  have hden0 : ∀ s : unitInterval, ∀ z : ℂ, ‖z‖ ≤ 1 → den s z ≠ 0 := fun s z hz h => by
    have hz' : normSq z ≤ 1 := by
      rw [normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg z) hz
    have hk := key s z
    have hn : normSq (den s z) = 0 := by rw [h, map_zero]
    have h0 : normSq (num s z) = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (s : ℝ)]) (normSq_nonneg _)
    have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    have e3 := congrArg Complex.re (normSq_eq_zero.1 h0)
    simp [hnum, hden] at e1 e2 e3
    have : z.re = -2 := by linarith
    rw [normSq_apply, this] at hz'
    nlinarith [sq_nonneg z.im]
  set M : unitInterval → ℂ → ℂ := fun s z => num s z / den s z with hM
  have hMle : ∀ (s : unitInterval) {z : ℂ}, ‖z‖ ≤ 1 → ‖M s z‖ ≤ 1 := fun s z hz => by
    rw [hM, norm_div, div_le_one (norm_pos_iff.2 (hden0 s z hz)),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    have hz' : normSq z ≤ 1 := by
      rw [normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg z) hz
    nlinarith [key s z, sq_nonneg (s : ℝ)]
  have hMeq : ∀ (s : unitInterval) {z : ℂ}, ‖z‖ = 1 → ‖M s z‖ = 1 := fun s z hz => by
    rw [hM, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (hden0 s z hz.le)),
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      ← sub_eq_zero, key, normSq_eq_norm_sq, hz]
    ring
  have hM1 : ∀ z, M 1 z = vertexShiftFun z := fun z => by
    simp [hM, hnum, hden, vertexShiftFun, add_comm]
  have hM0 : ∀ z, M 0 z = z := fun z => by simp [hM, hnum, hden]
  have hMc : ∀ {g : unitInterval × closedBall (0 : ℂ) 1 → ℂ}, Continuous g → (∀ a, ‖g a‖ ≤ 1) →
      Continuous fun a => M a.1 (g a) := fun hg hle => by
    refine Continuous.div ?_ ?_ fun a => hden0 _ _ (hle a)
    · simp only [hnum]; fun_prop
    · simp only [hden]; fun_prop
  set g₀ : unitInterval × closedBall (0 : ℂ) 1 → ℂ := fun a => stripShift (-((a.1 : ℝ) * k)) a.2 with hg₀
  have h₀le : ∀ a, ‖g₀ a‖ ≤ 1 := fun a =>
    norm_stripShift_le _ (mem_closedBall_zero_iff.1 a.2.2)
  have h₀c : Continuous g₀ := contDiffOn_stripShift_prod.continuousOn.comp_continuous
    (f := fun a : unitInterval × closedBall (0 : ℂ) 1 => (-((a.1 : ℝ) * k), (a.2 : ℂ))) (by fun_prop)
    fun a => ⟨mem_univ _, a.2.2⟩
  have h₁le : ∀ a, ‖M a.1 (g₀ a)‖ ≤ 1 := fun a => hMle _ (h₀le a)
  refine ⟨⟨fun a => ⟨M a.1 (M a.1 (g₀ a)), mem_closedBall_zero_iff.2 (hMle _ (h₁le a))⟩,
    Continuous.subtype_mk (hMc (hMc h₀c h₀le) h₁le) _⟩, fun z => Subtype.ext ?_,
    fun z => Subtype.ext ?_, fun s z hz => hMeq _ (hMeq _ (norm_stripShift_eq _ hz))⟩
  · simp [hg₀, hM0, stripShift_zero]
  · simp [hg₀, hM1, rectangleTurn]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Set S} {p : S} {x y z v : SymmetricProductSpace S d} {N : ℤ}

omit [Nonempty S] in
/-- **A turned class winds as often** about the divisor of a point off the curves. -/
theorem hasRectangleWinding_turnClass_iff (hpa : ∀ i, p ∉ a i) (hpb : ∀ i, p ∉ b i)
    (hpc : ∀ i, p ∉ c i) (hpe : ∀ i, p ∉ e i)
    (R : RectangleClass (torus a) (torus b) (torus c) (torus e) x y z v) :
    HasRectangleWinding p (turnClass R) N ↔ HasRectangleWinding p R N := by
  obtain ⟨u, hu, rfl⟩ := exists_rectangleClassAt_one R
  have hto : ∀ {M : ℤ}, HasRectangleWinding p (rectangleClassAt (tanh_heights one_pos) u hu) M →
      HasRectangleWinding p (turnClass (rectangleClassAt (tanh_heights one_pos) u hu)) M :=
    fun h => by
      rw [turnClass_rectangleClassAt one_pos hu,
        hasRectangleWinding_rectangleClassAt_iff hpb hpc hpe hpa]
      exact ((hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe _ hu).1 h).comp_deformation
        (isCircleDeformation_turnMap _)
  refine ⟨fun h => ?_, hto⟩
  obtain ⟨M, hM, -⟩ := existsUnique_hasRectangleWinding hpa hpb hpc hpe
    (rectangleClassAt (tanh_heights one_pos) u hu)
  rwa [(existsUnique_hasRectangleWinding hpb hpc hpe hpa _).unique h (hto hM)]

namespace Polygon

open HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily

/-- The edges and vertices of the turn: it carries the boundary of the rectangle of height `k`
onto that of the dual height, from the next vertex on. -/
theorem turn_edges {h : ℝ} (hh : 0 < h) :
    ∀ j < 4,
      rectangleTurn (dualHeight h)
        (exp (rectangleTimes 0 (Real.tanh (π * dualHeight h)) j * I)) =
          exp (rectangleTimes 0 (Real.tanh (π * h)) ((j + 3) % 4) * I) ∧
      rectangleTurn (dualHeight h)
        (exp (rectangleTimes 0 (Real.tanh (π * dualHeight h)) (j + 1) * I)) =
          exp (rectangleTimes 0 (Real.tanh (π * h)) ((j + 3) % 4 + 1) * I) ∧
      MapsTo (fun s : ℝ => rectangleTurn (dualHeight h) (exp (s * I)))
        (Icc (rectangleTimes 0 (Real.tanh (π * dualHeight h)) j)
          (rectangleTimes 0 (Real.tanh (π * dualHeight h)) (j + 1)))
        ((fun r : ℝ => exp (r * I)) '' Icc (rectangleTimes 0 (Real.tanh (π * h)) ((j + 3) % 4))
          (rectangleTimes 0 (Real.tanh (π * h)) ((j + 3) % 4 + 1))) := by
  set k := dualHeight h
  set m := Real.tanh (π * h)
  set m' := Real.tanh (π * k)
  obtain ⟨-, hm0, hm1⟩ := tanh_heights hh
  obtain ⟨-, hm0', hm1'⟩ := tanh_heights (dualHeight_pos hh)
  set E : ℕ → Set (closedBall (0 : ℂ) 1) := fun i =>
    {w | (w : ℂ) ∈ (fun r : ℝ => exp (r * I)) '' Icc (rectangleTimes 0 m i)
      (rectangleTimes 0 m (i + 1))}
  set V : ℕ → closedBall (0 : ℂ) 1 := fun i => ⟨exp (rectangleTimes 0 m i * I),
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I _).le⟩
  have eI : exp (((π / 2 : ℝ) : ℂ) * I) = I := by apply Complex.ext <;> simp
  have eN : exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
    apply Complex.ext <;> simp [exp_re, exp_im]
  have eN' : exp (((3 * π / 2 : ℝ) : ℂ) * I) = -I := by
    rw [show (3 * π / 2 : ℝ) = -(π / 2) + 2 * π by ring, exp_add_two_pi, eN]
  have hid : BoundaryIn (rectangleBoundary 0 m (E 0) (E 3) (E 2) (E 1) (V 0) (V 3) (V 2) (V 1))
      (ContinuousMap.id (closedBall (0 : ℂ) 1)) := by
    intro w hw
    have hmono : ∀ {t t' : ℝ}, t ≤ t' → π - Real.arcsin t' ≤ π - Real.arcsin t := fun h =>
      sub_le_sub le_rfl (Real.monotone_arcsin h)
    refine ⟨fun e' => Subtype.ext ?_, fun hr e' => Subtype.ext ?_, fun hr e' => Subtype.ext ?_,
      fun e' => Subtype.ext ?_, fun hr => ?_, fun hr hi => ?_, fun hr hl hu => ?_,
      fun hr hi => ?_⟩
    · exact e'.trans eN.symm
    · exact (eq_exp_pi_sub_arcsin hw hr).trans (by simp [V, rectangleTimes, e'])
    · exact (eq_exp_pi_sub_arcsin hw hr).trans (by simp [V, rectangleTimes, e'])
    · exact e'.trans eI.symm
    · exact ⟨_, ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩,
        (eq_exp_arcsin hw hr).symm⟩
    · exact ⟨_, ⟨hmono hi, show _ ≤ 3 * π / 2 by linarith [Real.neg_pi_div_two_le_arcsin (w : ℂ).im]⟩,
        (eq_exp_pi_sub_arcsin hw hr).symm⟩
    · exact ⟨_, ⟨hmono hu, hmono hl⟩, (eq_exp_pi_sub_arcsin hw hr).symm⟩
    · exact ⟨_, ⟨show π / 2 ≤ _ by linarith [Real.arcsin_le_pi_div_two (w : ℂ).im], hmono hi⟩,
        (eq_exp_pi_sub_arcsin hw hr).symm⟩
  have hB := boundaryIn_turn hh hid
  have hmem : ∀ s : ℝ, exp (s * I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I _).le
  have hat := fun s : ℝ => hB ⟨exp (s * I), hmem s⟩ (norm_exp_ofReal_mul_I s)
  have hre : ∀ t : ℝ, (exp (((π - Real.arcsin t : ℝ) : ℂ) * I)).re ≤ 0 := fun t =>
    (sin_of_mem_left ⟨by linarith [Real.arcsin_le_pi_div_two t],
      by linarith [Real.neg_pi_div_two_le_arcsin t]⟩).2
  have him : ∀ t ∈ Icc (-1 : ℝ) 1, (exp (((π - Real.arcsin t : ℝ) : ℂ) * I)).im = t :=
    fun t ht => by
      rw [exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_arcsin ht.1 ht.2]
  -- the images of the five times
  have v0 : rectangleTurn k (exp (rectangleTimes 0 m' 0 * I)) = (V 3 : ℂ) :=
    congrArg Subtype.val ((hat _).1 eN)
  have v1 : rectangleTurn k (exp (rectangleTimes 0 m' 1 * I)) = (V 0 : ℂ) :=
    congrArg Subtype.val ((hat _).2.2.2.1 eI)
  have v2 : rectangleTurn k (exp (rectangleTimes 0 m' 2 * I)) = (V 1 : ℂ) :=
    congrArg Subtype.val ((hat _).2.2.1 (hre m') (him m' ⟨le_trans (by norm_num) hm0'.le, hm1'.le⟩))
  have v3 : rectangleTurn k (exp (rectangleTimes 0 m' 3 * I)) = (V 2 : ℂ) :=
    congrArg Subtype.val ((hat _).2.1 (hre 0) (him 0 ⟨by norm_num, zero_le_one⟩))
  have v4 : rectangleTurn k (exp (rectangleTimes 0 m' 4 * I)) = (V 3 : ℂ) :=
    congrArg Subtype.val ((hat _).1 eN')
  have h4 : exp (rectangleTimes 0 m 4 * I) = (V 0 : ℂ) := eN'.trans eN.symm
  have a1 := Real.arcsin_le_pi_div_two m'
  have a2 := Real.neg_pi_div_two_le_arcsin m'
  have a3 := Real.monotone_arcsin hm0'.le
  have a0 : Real.arcsin 0 = 0 := Real.arcsin_zero
  intro j hj
  match j, hj with
  | 0, _ =>
    refine ⟨v0, v1.trans h4.symm, fun s hs => ?_⟩
    refine (hat s).2.2.2.2.1 ?_
    show 0 ≤ (exp (s * I)).re
    rw [exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc hs
  | 1, _ =>
    refine ⟨v1, v2, fun s hs => ?_⟩
    simp only [rectangleTimes, mem_Icc] at hs
    refine (hat s).2.2.2.2.2.2.2 ?_ ?_
    · show (exp (s * I)).re ≤ 0
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2])
    · show m' ≤ (exp (s * I)).im
      rw [exp_ofReal_mul_I_im]
      exact (sin_mem_of_mem_left (s := s) ⟨le_trans (by norm_num) hm0'.le, hm1'.le⟩
          ⟨by norm_num, le_rfl⟩
        ⟨by rw [Real.arcsin_one]; linarith [hs.1], hs.2⟩).1
  | 2, _ =>
    refine ⟨v2, v3, fun s hs => ?_⟩
    simp only [rectangleTimes, mem_Icc] at hs
    have h := sin_mem_of_mem_left (s := s) ⟨by norm_num, zero_le_one⟩
      ⟨le_trans (by norm_num) hm0'.le, hm1'.le⟩ hs
    refine (hat s).2.2.2.2.2.2.1 ?_ ?_ ?_
    · show (exp (s * I)).re ≤ 0
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1]) (by linarith [hs.2])
    · show 0 ≤ (exp (s * I)).im
      rw [exp_ofReal_mul_I_im]
      exact h.1
    · show (exp (s * I)).im ≤ m'
      rw [exp_ofReal_mul_I_im]
      exact h.2
  | 3, _ =>
    refine ⟨v3, v4, fun s hs => ?_⟩
    simp only [rectangleTimes, mem_Icc] at hs
    refine (hat s).2.2.2.2.2.1 ?_ ?_
    · show (exp (s * I)).re ≤ 0
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1]) (by linarith [hs.2])
    · show (exp (s * I)).im ≤ 0
      rw [exp_ofReal_mul_I_im]
      exact (sin_mem_of_mem_left (s := s) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, zero_le_one⟩
        ⟨hs.1, by rw [Real.arcsin_neg_one]; linarith [hs.2]⟩).2

section Model

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {q : (Fin d → S) → X}
  {a b c e : Fin d → Circle → S} {x y z v : X}

/-- **The index of a turned rectangle.** -/
theorem HasRectangleIndex.turn
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (he : IsCurveFamily e) (hab : Crosses a b)
    (hae : Crosses a e) {h : ℝ} (hh : 0 < h) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h))
      (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k))
      (torus.model q fun k => range (c k)) (torus.model q fun k => range (e k)) x y z v) u)
    {μ : ℤ} (hμ : HasRectangleIndex q a b c e x y z v 0 (Real.tanh (π * h)) u μ) :
    HasRectangleIndex q b c e a y z v x 0 (Real.tanh (π * dualHeight h))
      (u.comp (turnMap (dualHeight h))) μ := by
  obtain ⟨Θx, Θy, Θz, Θv, kx, ky, kz, kv, Ψ, δ, hΨ, hδ, hsum⟩ := hμ
  set k := dualHeight h with hk
  obtain ⟨hxb, hve⟩ : x ∈ torus.model q (fun j => range (b j)) ∧
      v ∈ torus.model q fun j => range (e j) := by
    obtain ⟨x1, -, -, -, -, x6, -, -⟩ := hu ⟨-I, by simp⟩ (by simp)
    obtain ⟨-, -, -, v4, -, -, -, v8⟩ := hu ⟨I, by simp⟩ (by simp)
    exact ⟨x1 rfl ▸ x6 (by simp) (by simp),
      v4 rfl ▸ v8 (by simp) (by simp [(Real.tanh_lt_one _).le])⟩
  have hext : ∀ w ∈ closedBall (0 : ℂ) 1,
      diskExtension (u.comp (turnMap k)) w = diskExtension u (rectangleTurn k w) := fun w hw => by
    rw [show w = ((⟨w, hw⟩ : closedBall (0 : ℂ) 1) : ℂ) from rfl, Pinch.diskExtension_coe,
      ← coe_turnMap, Pinch.diskExtension_coe]
    rfl
  refine ⟨Θy, Θz, _, _, ky, kz, Duality.exists_isCornerAngle_swap hfib ha he hae hve kv,
    Duality.exists_isCornerAngle_swap hfib ha hb hab hxb kx, Ψ ∘ rectangleTurn k,
    fun j => δ ((j + 3) % 4), ?_, fun j hj => ?_, ?_⟩
  · refine isTrivialization_iff_isFrameOn.2 ((isTrivialization_iff_isFrameOn.1 hΨ).pullback
      (contDiffOn_rectangleTurn.continuousOn.comp (f := fun w : ℂ => (k, w))
        (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨mem_univ _, hw⟩)
      (fun w hw => mem_closedBall_zero_iff.2
        (norm_rectangleTurn_le k (mem_closedBall_zero_iff.1 hw))) hext)
  · obtain ⟨e₀, e₁, hmaps⟩ := turn_edges hh j hj
    have hi : (j + 3) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hfam : rectangleFamilies b c e a j = rectangleFamilies a b c e ((j + 3) % 4) := by
      match j, hj with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
    obtain ⟨-, hm0, hm1⟩ := tanh_heights hh
    obtain ⟨-, hm0', hm1'⟩ := tanh_heights (dualHeight_pos hh)
    have hlen := rectangleTimes_lengths hm0.le _ hi
    have hgc : Continuous fun s : ℝ => rectangleTurn k (exp (s * I)) :=
      contDiffOn_rectangleTurn.continuousOn.comp_continuous
        (f := fun s : ℝ => (k, exp (s * I))) (by fun_prop) fun s =>
        ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I _).le⟩
    obtain ⟨φ, hφc, hφm, f₀, f₁, hφ⟩ := exists_argument_in hlen.1 hlen.2
      (rectangleTimes_le hm0'.le j hj) hgc.continuousOn hmaps e₀ e₁
    rw [hfam]
    refine ((hδ _ hi).reparam hφc hφm f₀ f₁).congr (fun s hs => ?_) fun s hs => ?_
    · simp only [Function.comp_apply, ← hφ s hs]
      exact hext _ (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I _).le)
    · simp only [Function.comp_apply, ← hφ s hs]
  · rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, rectangleAngles,
      show (0 + 3) % 4 = 3 from rfl, show (1 + 3) % 4 = 0 from rfl,
      show (2 + 3) % 4 = 1 from rfl, show (3 + 3) % 4 = 2 from rfl]
    ring

end Model

section Classes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {x y z v : SymmetricProductSpace S d}

/-- **The index of a turned class** is the index of the class. -/
theorem IsRectangleClassIndex.turnClass (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (he : IsCurveFamily e) (hab : Crosses a b) (hae : Crosses a e)
    {R : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v} {μ : ℤ}
    (h : IsRectangleClassIndex a b c e R μ) :
    IsRectangleClassIndex b c e a (FloerAnalysis.turnClass R) μ := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨u, hu, rfl, hμ⟩ := h
  obtain ⟨p, hp⟩ := exists_isRectangleMap (tanh_heights one_pos) standardHeights
  have hμ₁ := hμ.comp hp (tanh_heights one_pos) standardHeights
  rw [← rectangleClassAt_standard hu,
    ← rectangleClassAt_comp (tanh_heights one_pos) standardHeights hp hu,
    turnClass_rectangleClassAt one_pos]
  exact isRectangleClassIndex_rectangleClassAt _ _
    (hμ₁.turn SymmetricProductSpace.mk_eq_mk_iff ha hb he hab hae one_pos
      (hp.boundaryIn_comp hu))

end Classes

end Polygon

end FloerAnalysis
