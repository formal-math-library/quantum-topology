/-
The pieces that exhaust the holomorphic triangles.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.TR.Pieces
import Canon.Lemmas.FloerAnalysis.TRI.CornerTransfer
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pieces of the spaces of triangles

With the target embedded in a normed space by `e`, the piece of level `K` consists of the
triangles whose form in the punctured strip has distance to the values at the two ends at most
`K e^{-|t| / K}`, distance to the value at the puncture at most `K w ^ (1 / K)`, and gradient
times `w` at most `K w ^ (1 / K) e^{-|t| / K}`, where `w` is the distance from the puncture cut off
at `1`.  In the coordinate of the corner these are exponential bounds.  The pieces grow with the
level, and every triangle that is smooth off the vertices and converges exponentially at the three
ends is in one of them.

## Main definitions and results

* `FloerAnalysis.punctureWeight`, `FloerAnalysis.IsPieceTriangle`: the pieces.
* `FloerAnalysis.exists_isPieceTriangle_of_bounds`: bounds at the three ends give a piece.
* `FloerAnalysis.exists_isPieceTriangle`: every triangle with exponential ends is in a piece.
-/

open Set Filter Metric Complex
open HeegaardFloer (strip diskExtension)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- The distance from the puncture of the strip, cut off at `1`. -/
def punctureWeight (p : ℝ × ℝ) : ℝ :=
  min ‖p‖ 1

/-- The weight is at most one. -/
theorem punctureWeight_le_one (p : ℝ × ℝ) : punctureWeight p ≤ 1 :=
  min_le_right _ _

/-- Off the puncture the weight is positive. -/
theorem punctureWeight_pos {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < punctureWeight p :=
  lt_min (norm_pos_iff.2 hp) one_pos

/-- The form of a disc map in the strip is its form in the unturned chart. -/
theorem stripForm_eq_cornerForm {X : Type*} [TopologicalSpace X]
    (u : C(closedBall (0 : ℂ) 1, X)) : stripForm u = cornerForm 1 (diskExtension u) := by
  funext p
  simp [stripForm, cornerForm, discChart]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The triangle `u` lies in the piece of level `K`: see the introduction of the file. -/
structure IsPieceTriangle (e : X → W) (x y v : X) (K : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    Prop where
  norm_fderiv_le : ∀ p ∈ triangleStrip,
    punctureWeight p * ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤
      K * punctureWeight p ^ (1 / K) * Real.exp (-|p.2| / K)
  dist_left_le : ∀ p ∈ triangleStrip, p.2 ≤ 0 →
    dist (e (stripForm u p)) (e x) ≤ K * Real.exp (p.2 / K)
  dist_right_le : ∀ p ∈ triangleStrip, 0 ≤ p.2 →
    dist (e (stripForm u p)) (e v) ≤ K * Real.exp (-p.2 / K)
  dist_corner_le : ∀ p ∈ triangleStrip,
    dist (e (stripForm u p)) (e y) ≤ K * punctureWeight p ^ (1 / K)

omit [IsManifold 𝓘(ℝ, E) ∞ X] [ChartedSpace E X] in
/-- The pieces grow with the level. -/
theorem IsPieceTriangle.mono {e : X → W} {x y v : X} {K K' : ℝ}
    {u : C(closedBall (0 : ℂ) 1, X)} (h : IsPieceTriangle e x y v K u) (hK : 0 < K)
    (hKK' : K ≤ K') : IsPieceTriangle e x y v K' u := by
  have hK' : 0 < K' := hK.trans_le hKK'
  have hexp : ∀ a : ℝ, 0 ≤ a → Real.exp (-a / K) ≤ Real.exp (-a / K') := fun a ha => by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ hK hK']
    nlinarith
  have hpow : ∀ p ∈ triangleStrip, K * punctureWeight p ^ (1 / K) ≤
      K' * punctureWeight p ^ (1 / K') := fun p hp =>
    mul_le_mul hKK' (Real.rpow_le_rpow_of_exponent_ge (punctureWeight_pos hp.2)
      (punctureWeight_le_one p) (one_div_le_one_div_of_le hK hKK'))
      (Real.rpow_nonneg (punctureWeight_pos hp.2).le _) hK'.le
  refine ⟨fun p hp => (h.norm_fderiv_le p hp).trans (mul_le_mul (hpow p hp)
      (hexp _ (abs_nonneg _)) (Real.exp_pos _).le
      (mul_nonneg hK'.le (Real.rpow_nonneg (punctureWeight_pos hp.2).le _))),
    fun p hp ht => (h.dist_left_le p hp ht).trans ?_,
    fun p hp ht => (h.dist_right_le p hp ht).trans
      (mul_le_mul hKK' (hexp _ ht) (Real.exp_pos _).le hK'.le),
    fun p hp => (h.dist_corner_le p hp).trans (hpow p hp)⟩
  refine mul_le_mul hKK' ?_ (Real.exp_pos _).le hK'.le
  simpa using hexp (-p.2) (neg_nonneg.2 ht)

/-- At a negative end a map that converges exponentially has exponentially small gradient and
distance to its limit, measured by a smooth `e`. -/
theorem exists_end_bound_neg {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {f : ℝ × ℝ → X}
    {y : X} (hf : ConvergesExponentially 𝓘(ℝ, E) (fun p => f (p.1, -p.2)) y) :
    ∃ δ > 0, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e (f z)) (e y) ≤ C * Real.exp (δ * z.2) ∧
      ‖fderivWithin ℝ (e ∘ f) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C * Real.exp (δ * z.2) := by
  obtain ⟨δ, hδ, C, R, hC, hR, h⟩ := exists_end_bound he hf
  refine ⟨δ, hδ, C, R, hC, hR, fun z hz => ?_⟩
  have h' := h (z.1, -z.2) ⟨hz.1, show R ≤ -z.2 from le_neg.1 hz.2⟩
  simp only [neg_neg, Prod.mk.eta, mul_neg, neg_mul] at h'
  refine ⟨h'.1, le_trans ?_ h'.2⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  have hS' : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  let σ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ))
  have hσS : σ ⁻¹' S = S := by ext p; simp [σ, S]
  have hcomp : fderivWithin ℝ ((e ∘ f) ∘ σ) S (σ z) =
      (fderivWithin ℝ (e ∘ f) S z).comp (σ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    have h := σ.comp_right_fderivWithin (f := e ∘ f) (s := S) (x := σ z)
      (by rw [hσS]; exact hS' _ ⟨by simpa [σ] using hz.1, trivial⟩)
    rw [hσS] at h
    rw [h]
    congr 2
    simp [σ]
  have hnorm : ‖fderivWithin ℝ (e ∘ f) S z‖ ≤
      ‖(fderivWithin ℝ (e ∘ f) S z).comp (σ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have := ((fderivWithin ℝ (e ∘ f) S z).comp
      (σ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))).le_opNorm (σ v)
    simpa [σ, Prod.norm_def] using this
  refine hnorm.trans ?_
  rw [← hcomp]
  simp [σ, Function.comp_def, S]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The form in the punctured strip of a map that is smooth off the vertices is smooth. -/
theorem contDiffOn_comp_stripForm {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) puncturedTriangle) :
    ContDiffOn ℝ ∞ (e ∘ stripForm u) triangleStrip := by
  intro p hp
  have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Icc (0 : ℝ) 1 := by rw [re_coord]; exact hp.1.1
  have hmaps : MapsTo (fun q : ℝ × ℝ => HeegaardFloer.stripMap (q.1 + q.2 * I)) triangleStrip
      puncturedTriangle := fun q hq => by
    have hq' : ((q.1 : ℂ) + q.2 * I).re ∈ Icc (0 : ℝ) 1 := by rw [re_coord]; exact hq.1.1
    exact ⟨mem_closedBall_zero_iff.2 (HeegaardFloer.norm_stripMap_le hq'.1 hq'.2),
      stripMap_notMem_vertices hq' fun h => hq.2 (Prod.ext (by simpa using congrArg re h)
        (by simpa using congrArg im h))⟩
  show ContDiffWithinAt ℝ ∞
    ((e ∘ diskExtension u) ∘ fun q : ℝ × ℝ => HeegaardFloer.stripMap (q.1 + q.2 * I)) triangleStrip p
  refine ((contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hsm)) _ (hmaps hp)).comp p ?_ hmaps
  exact ((StripDisc.contDiffAt_stripMap (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hre.1 hre.2)).comp
    p (f := fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I)
    ((ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffAt).contDiffWithinAt

/-- Near the puncture a triangle that converges exponentially in the coordinate at `-1` has
distance to its value there and gradient times the distance from the puncture bounded by a
positive power of that distance. -/
theorem exists_corner_bound {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    {u : C(closedBall (0 : ℂ) 1, X)} {y : X}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) puncturedTriangle)
    (hy : ConvergesExponentially 𝓘(ℝ, E)
      (fun p => cornerForm (-I) (diskExtension u) (p.1, -p.2)) y) :
    ∃ a > (0 : ℝ), ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ triangleStrip, ‖p‖ < ε →
      dist (e (stripForm u p)) (e y) ≤ C * ‖p‖ ^ a ∧
      ‖p‖ * ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤ C * ‖p‖ ^ a := by
  obtain ⟨δ, hδ, C, R, hC, hR, h⟩ := exists_end_bound_neg he hy
  obtain ⟨ε, hε, hε1, htr⟩ := exists_cornerTransfer (W := W)
  have ha : 0 < δ / π := div_pos hδ Real.pi_pos
  refine ⟨δ / π, ha, min ε (Real.exp (-(π * R)) / 16), lt_min hε (by positivity),
    (min_le_left _ _).trans hε1, 240 * C * 16 ^ (δ / π), by positivity, fun p hp hsmall => ?_⟩
  obtain ⟨q, hq, heq, hle, hg⟩ := htr p hp.1 hp.2 (hsmall.trans_le (min_le_left _ _))
  have hqR : q.2 ≤ -R := by
    have : Real.exp (π * q.2) ≤ Real.exp (-(π * R)) := hle.trans (by
      linarith [hsmall.trans_le (min_le_right ε (Real.exp (-(π * R)) / 16))])
    nlinarith [Real.exp_le_exp.1 this, Real.pi_pos]
  obtain ⟨hd, hgr⟩ := h q ⟨hq.1, hqR⟩
  have hexp : Real.exp (δ * q.2) ≤ 16 ^ (δ / π) * ‖p‖ ^ (δ / π) := by
    rw [← Real.mul_rpow (by norm_num) (norm_nonneg p),
      show δ * q.2 = π * q.2 * (δ / π) by field_simp, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le hle ha.le
  have hpow : 0 ≤ (16 : ℝ) ^ (δ / π) * ‖p‖ ^ (δ / π) := by positivity
  refine ⟨?_, ?_⟩
  · have hval : stripForm u p = cornerForm (-I) (diskExtension u) q := by
      simp [stripForm_eq_cornerForm, cornerForm, heq]
    rw [hval]
    refine hd.trans ((mul_le_mul_of_nonneg_left hexp hC).trans ?_)
    nlinarith [mul_nonneg hC hpow]
  · have hdiff : DifferentiableWithinAt ℝ (e ∘ diskExtension u)
        (closedBall 0 1 \ triangleVertices) (discChart 1 (p.1 + p.2 * I)) := by
      refine ((contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hsm)).differentiableOn
        (by simp)) _ ⟨mem_closedBall_zero_iff.2
          (norm_discChart_le norm_one (by rw [re_coord]; exact hp.1.1)), ?_⟩
      rw [discChart, one_mul]
      exact stripMap_notMem_vertices (by rw [re_coord]; exact hp.1.1) fun h => hp.2
        (Prod.ext (by simpa using congrArg re h) (by simpa using congrArg im h))
    rw [stripForm_eq_cornerForm]
    refine (hg hdiff).trans ?_
    calc 240 * ‖fderivWithin ℝ (cornerForm (-I) (e ∘ diskExtension u))
          (Icc (0 : ℝ) 1 ×ˢ univ) q‖
        ≤ 240 * (C * Real.exp (δ * q.2)) := mul_le_mul_of_nonneg_left hgr (by norm_num)
      _ ≤ 240 * (C * (16 ^ (δ / π) * ‖p‖ ^ (δ / π))) := by gcongr
      _ = _ := by ring

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **Bounds at the three ends give a piece.**  A triangle that is smooth off the vertices, with
exponential bounds on distance and gradient at the two ends of the strip and a power bound at the
puncture, is in a piece. -/
theorem exists_isPieceTriangle_of_bounds {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) puncturedTriangle)
    (hx : ∃ δ > 0, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e (stripForm u z)) (e x) ≤ C * Real.exp (δ * z.2) ∧
      ‖fderivWithin ℝ (e ∘ stripForm u) strip z‖ ≤ C * Real.exp (δ * z.2))
    (hy : ∃ a > (0 : ℝ), ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ triangleStrip, ‖p‖ < ε →
      dist (e (stripForm u p)) (e y) ≤ C * ‖p‖ ^ a ∧
      ‖p‖ * ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤ C * ‖p‖ ^ a)
    (hv : ∃ δ > 0, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (e (stripForm u z)) (e v) ≤ C * Real.exp (-δ * z.2) ∧
      ‖fderivWithin ℝ (e ∘ stripForm u) strip z‖ ≤ C * Real.exp (-δ * z.2)) :
    ∃ K > 0, IsPieceTriangle e x y v K u := by
  obtain ⟨δv, hδv, Cv, Rv, hCv, hRv, hbv⟩ := hv
  obtain ⟨δx, hδx, Cx, Rx, hCx, hRx, hbx⟩ := hx
  obtain ⟨a, ha, ε, hε, hε1, Cy, hCy, hby⟩ := hy
  set R := max (max Rx Rv) 1
  have hR1 : 1 ≤ R := le_max_right _ _
  set f := e ∘ stripForm u with hf
  have hfs := contDiffOn_comp_stripForm he hsm
  have hT : UniqueDiffOn ℝ triangleStrip :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter isClosed_singleton.isOpen_compl
  have hder : EqOn (fderivWithin ℝ f triangleStrip) (fderivWithin ℝ f strip) triangleStrip :=
    fun p hp => fderivWithin_inter (isClosed_singleton.isOpen_compl.mem_nhds hp.2)
  have hKc : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) \ ball 0 ε) :=
    (isCompact_Icc.prod isCompact_Icc).diff isOpen_ball
  obtain ⟨M₁, hM₁⟩ := hKc.exists_bound_of_continuousOn
    (((hfs.continuousOn_fderivWithin hT (by simp)).congr hder.symm).mono
      fun p hp => ⟨⟨hp.1.1, trivial⟩, fun h => hp.2 (h ▸ mem_ball_self hε)⟩)
  have hbd : Bornology.IsBounded (range fun w => e (u w)) :=
    (isCompact_range (he.continuous.comp u.continuous)).isBounded
  obtain ⟨B, hB⟩ := ((hbd.insert (e x)).insert (e v)).insert (e y) |>.subset_closedBall (e x)
  have hval : ∀ z, e (stripForm u z) ∈ range fun w => e (u w) := fun z => by
    unfold stripForm HeegaardFloer.diskExtension
    split_ifs with h
    · exact ⟨⟨_, h⟩, rfl⟩
    · exact ⟨_, rfl⟩
  have hd : ∀ z, ∀ w ∈ ({e x, e v, e y} : Set W), dist (e (stripForm u z)) w ≤ B + B := by
    intro z w hw
    refine (dist_triangle_right _ _ (e x)).trans (add_le_add
      (mem_closedBall.1 (hB ?_)) (mem_closedBall.1 (hB ?_)))
    · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ (hval z)))
    · rcases hw with rfl | rfl | rfl
      · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))
      · exact mem_insert_of_mem _ (mem_insert _ _)
      · exact mem_insert _ _
  set M := max (max M₁ (B + B)) 0
  -- the level without the puncture, and the level
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ 1 / δx ≤ K₀ ∧ 1 / δv ≤ K₀ ∧ R ≤ K₀ ∧ Cx ≤ K₀ ∧
      Cv ≤ K₀ ∧ Real.exp 1 * M ≤ K₀ :=
    (((eventually_ge_atTop _).and <| (eventually_ge_atTop _).and <| (eventually_ge_atTop _).and <|
      (eventually_ge_atTop _).and <| (eventually_ge_atTop _).and <| (eventually_ge_atTop _).and
      (eventually_ge_atTop _))).exists
  obtain ⟨hK1, hKx, hKv, hKR, hKCx, hKCv, hKM⟩ := hK₀
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K₀ / ε ≤ K ∧ 1 / a ≤ K ∧ Real.exp 1 * Cy ≤ K :=
    (((eventually_ge_atTop _).and <| (eventually_ge_atTop _).and (eventually_ge_atTop _))).exists
  obtain ⟨hKε, hKa, hKCy⟩ := hK
  have hK₀K : K₀ ≤ K := (le_div_self (by linarith) hε hε1).trans hKε
  have hKpos : 0 < K := by linarith
  have hMB : B + B ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hleft : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → p.2 ≤ 0 →
      dist (e (stripForm u p)) (e x) ≤ K₀ * Real.exp (p.2 / K₀) := fun p hp _ => by
    rw [show p.2 / K₀ = -(-p.2) / K₀ by ring]
    refine le_mul_exp_of_end (R := R) (M := M) hδx hK1 hKx hKR hKCx hKM (fun h _ => ?_)
      fun _ => (hd p _ (mem_insert _ _)).trans hMB
    have hpR : p.2 ≤ -Rx := by linarith [(le_max_left Rx Rv).trans (le_max_left _ (1 : ℝ))]
    simpa using (hbx p ⟨hp, hpR⟩).1
  have hright : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → 0 ≤ p.2 →
      dist (e (stripForm u p)) (e v) ≤ K₀ * Real.exp (-p.2 / K₀) := fun p hp _ =>
    le_mul_exp_of_end (R := R) (M := M) hδv hK1 hKv hKR hKCv hKM
      (fun h _ => (hbv p ⟨hp, ((le_max_right Rx Rv).trans (le_max_left _ (1 : ℝ))).trans h⟩).1)
      fun _ => (hd p _ (mem_insert_of_mem _ (mem_insert _ _))).trans hMB
  have hexp : ∀ b : ℝ, 0 ≤ b → Real.exp (-b / K₀) ≤ Real.exp (-b / K) := fun b hb => by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ (by linarith) hKpos]
    nlinarith
  have hgrad : ∀ p ∈ triangleStrip, ε ≤ ‖p‖ →
      ‖fderivWithin ℝ f strip p‖ ≤ K₀ * Real.exp (-|p.2| / K₀) := by
    intro p hp hfar
    have hmem : |p.2| < R ∨ |p.2| < 0 → ‖fderivWithin ℝ f strip p‖ ≤ M := fun h => by
      have h' : |p.2| < R := h.resolve_right (abs_nonneg _).not_gt
      refine (hM₁ p ⟨⟨hp.1.1, abs_le.1 h'.le⟩, fun hb => ?_⟩).trans
        ((le_max_left _ _).trans (le_max_left _ _))
      rw [mem_ball_zero_iff] at hb
      linarith
    rcases le_total 0 p.2 with ht | ht
    · refine le_mul_exp_of_end (R := R) (M := M) hδv hK1 hKv hKR hKCv hKM (fun h _ => ?_) hmem
      rw [abs_of_nonneg ht] at h ⊢
      exact (hbv p ⟨hp.1.1, ((le_max_right Rx Rv).trans (le_max_left _ (1 : ℝ))).trans h⟩).2
    · refine le_mul_exp_of_end (R := R) (M := M) hδx hK1 hKx hKR hKCx hKM (fun h _ => ?_) hmem
      rw [abs_of_nonpos ht] at h ⊢
      simpa using! (hbx p ⟨hp.1.1,
        show p.2 ≤ -Rx by linarith [(le_max_left Rx Rv).trans (le_max_left _ (1 : ℝ))]⟩).2
  -- the power of the weight
  have hw : ∀ p ∈ triangleStrip, punctureWeight p ≤ punctureWeight p ^ (1 / K) := fun p hp => by
    have := Real.rpow_le_rpow_of_exponent_ge (punctureWeight_pos hp.2) (punctureWeight_le_one p)
      (show 1 / K ≤ 1 by rw [div_le_one hKpos]; linarith)
    rwa [Real.rpow_one] at this
  have hnear : ∀ p ∈ triangleStrip, ‖p‖ < ε →
      Cy * ‖p‖ ^ a ≤ K * Real.exp (-1) * punctureWeight p ^ (1 / K) := fun p hp h => by
    rw [punctureWeight, min_eq_left (by linarith)]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hp.2) (by linarith)
      (by rw [div_le_iff₀ hKpos]; rw [div_le_iff₀ ha] at hKa; linarith)) (by positivity)
      (by positivity)
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
    linarith
  refine ⟨K, hKpos, ⟨fun p hp => ?_, fun p hp ht => ?_, fun p hp ht => ?_, fun p hp => ?_⟩⟩
  · rcases lt_or_ge ‖p‖ ε with h | h
    · calc punctureWeight p * ‖fderivWithin ℝ f strip p‖
          = ‖p‖ * ‖fderivWithin ℝ f strip p‖ := by rw [punctureWeight, min_eq_left (by linarith)]
        _ ≤ K * Real.exp (-1) * punctureWeight p ^ (1 / K) :=
            (hby p hp h).2.trans (hnear p hp h)
        _ = K * punctureWeight p ^ (1 / K) * Real.exp (-1) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
              (mul_nonneg hKpos.le (Real.rpow_nonneg (punctureWeight_pos hp.2).le _))
            rw [le_div_iff₀ hKpos]
            have : |p.2| ≤ ‖p‖ := by rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_right _ _
            linarith
    · refine mul_le_mul (hw p hp) ((hgrad p hp h).trans (mul_le_mul hK₀K (hexp _ (abs_nonneg _))
        (Real.exp_pos _).le hKpos.le)) (norm_nonneg _)
        (Real.rpow_nonneg (punctureWeight_pos hp.2).le _) |>.trans (le_of_eq (by ring))
  · refine (hleft p hp.1.1 ht).trans (mul_le_mul hK₀K ?_ (Real.exp_pos _).le hKpos.le)
    simpa using hexp (-p.2) (neg_nonneg.2 ht)
  · exact (hright p hp.1.1 ht).trans
      (mul_le_mul hK₀K (hexp _ ht) (Real.exp_pos _).le hKpos.le)
  · rcases lt_or_ge ‖p‖ ε with h | h
    · exact ((hby p hp h).1.trans (hnear p hp h)).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hKpos.le (Real.exp_le_one_iff.2 (by norm_num)))
        (Real.rpow_nonneg (punctureWeight_pos hp.2).le _))
    · refine (hd p _ (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))).trans (hMB.trans ?_)
      calc M ≤ K₀ := le_trans (le_mul_of_one_le_left (le_max_right _ _)
            (Real.one_le_exp zero_le_one)) hKM
        _ ≤ K * ε := (div_le_iff₀ hε).1 hKε
        _ ≤ K * punctureWeight p := mul_le_mul_of_nonneg_left (le_min h hε1) hKpos.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (hw p hp) hKpos.le

/-- **Every triangle with exponential ends is in a piece.** -/
theorem exists_isPieceTriangle {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {x y v : X}
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) puncturedTriangle)
    (hx : ConvergesExponentially 𝓘(ℝ, E) (fun p => stripForm u (p.1, -p.2)) x)
    (hy : ConvergesExponentially 𝓘(ℝ, E)
      (fun p => cornerForm (-I) (diskExtension u) (p.1, -p.2)) y)
    (hv : ConvergesExponentially 𝓘(ℝ, E) (stripForm u) v) :
    ∃ K > 0, IsPieceTriangle e x y v K u :=
  exists_isPieceTriangle_of_bounds he hsm (exists_end_bound_neg he hx)
    (exists_corner_bound he hsm hy) (exists_end_bound he hv)

end FloerAnalysis
