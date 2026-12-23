import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Mathlib.Algebra.Order.Ring.Star

/-!
# The half twist of the pair of pants

On the plane model with three circles, `ModularFunctor.modelHalfTwist` turns the two holes about
one another through half a turn, each hole being turned back, and fixes the outer circle.
`exists_halfTwist` shows that it gives a self-homeomorphism of a realised pair of pants: near the
outer circle it is a rotation of each concentric circle, hence isotopic there to the identity,
so that it preserves the orientation.
-/

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace HalfTwist

/-- The centre `1 / 3` of the hole `2`; the hole `1` has the opposite centre. -/
def centre : ℂ := ((1 / 3 : ℝ) : ℂ)

lemma norm_centre : ‖centre‖ = 1 / 3 := by simp [centre]

/-- `modelHalfTwist` with all angles multiplied by `s`: the model map for `s = 1`, its inverse for
`s = -1`. -/
def planeMap (s : ℝ) (z : ℂ) : ℂ :=
  if 3 / 4 ≤ ‖z‖ then z * Circle.exp (s * (4 * π * (1 - ‖z‖)))
  else if ‖z + centre‖ ≤ 1 / 4 then centre + (z + centre) * Circle.exp (s * (2 * π *
      (‖z + centre‖ - 1 / 6) / (1 / 6)))
  else if ‖z - centre‖ ≤ 1 / 4 then
    -centre + (z - centre) * Circle.exp (s * (2 * π * (‖z - centre‖ - 1 / 6) / (1 / 6)))
  else -z

lemma modelCentre_one : modelCentre 3 1 = -centre := by
  simp [modelCentre, centre]; norm_num

lemma modelCentre_two : modelCentre 3 2 = centre := by
  simp [modelCentre, centre]; norm_num

lemma modelRadius_three : modelRadius 3 = 1 / 6 := by simp [modelRadius]; norm_num

lemma modelHalfTwist_eq (z : ℂ) : modelHalfTwist z = planeMap 1 z := by
  simp only [modelHalfTwist, modelCentre_one, modelCentre_two, modelRadius_three, planeMap,
      one_mul, sub_neg_eq_add, neg_neg]
  norm_num

lemma norm_mul_exp (w : ℂ) (a : ℝ) : ‖w * (Circle.exp a : ℂ)‖ = ‖w‖ := by
  rw [norm_mul, Circle.norm_coe, mul_one]

lemma mul_exp_cancel (w : ℂ) (a : ℝ) : w * (Circle.exp a : ℂ) * (Circle.exp (-a) : ℂ) = w := by
  rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
    Circle.coe_one, mul_one]

lemma exp_pi (s : ℝ) (hs : s = 1 ∨ s = -1) : (Circle.exp (s * π) : ℂ) = -1 := by
  rcases hs with rfl | rfl <;> simp [Circle.coe_exp, Complex.exp_pi_mul_I]

lemma mem_modelSurface_three (z : ℂ) :
    z ∈ modelSurface 3 ↔ ‖z‖ ≤ 1 ∧ 1 / 6 ≤ ‖z + centre‖ ∧ 1 / 6 ≤ ‖z - centre‖ := by
  constructor
  · rintro ⟨h1, h2⟩
    have a := h2 1 (by decide); have b := h2 2 (by decide)
    rw [modelCentre_one, modelRadius_three, sub_neg_eq_add] at a; rw [modelCentre_two,
        modelRadius_three] at b
    exact ⟨h1, a, b⟩
  · rintro ⟨h1, a, b⟩
    refine ⟨h1, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · simpa [modelCentre_one, modelRadius_three] using a
    · simpa [modelCentre_two, modelRadius_three] using b

lemma norm_centre_add : ‖centre + centre‖ = 2 / 3 := by
  rw [centre, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; norm_num

lemma planeMap_leftInv (s : ℝ) (z : ℂ) : planeMap (-s) (planeMap s z) = z := by
  have := norm_centre; have := norm_centre_add
  by_cases hA : 3 / 4 ≤ ‖z‖
  · have e : planeMap s z = z * (Circle.exp (s * (4 * π * (1 - ‖z‖))) : ℂ) := by rw [planeMap,
      if_pos hA]
    rw [e, planeMap, if_pos (by rw [norm_mul_exp]; exact hA), norm_mul_exp, neg_mul, mul_exp_cancel]
  by_cases h1 : ‖z + centre‖ ≤ 1 / 4
  · set u := (z + centre) * (Circle.exp (s * (2 * π * (‖z + centre‖ - 1 / 6) / (1 / 6))) :
      ℂ) with hu
    have nu : ‖u‖ = ‖z + centre‖ := norm_mul_exp _ _
    have e : planeMap s z = centre + u := by rw [planeMap, if_neg hA, if_pos h1]
    rw [e]
    have n1 : ‖centre + u‖ < 3 / 4 := (norm_add_le _ _).trans_lt (by linarith)
    have n2 : ¬ ‖centre + u + centre‖ ≤ 1 / 4 := by
      have : centre + u + centre = (centre + centre) + u := by ring
      rw [this]; have := norm_sub_norm_le (centre + centre) (-u); rw [sub_neg_eq_add,
          norm_neg] at this
      linarith
    have n3 : centre + u - centre = u := by ring
    rw [planeMap, if_neg (not_le.2 n1), if_neg n2, n3, if_pos (by linarith), nu, neg_mul, hu,
        mul_exp_cancel]
    ring
  by_cases h2 : ‖z - centre‖ ≤ 1 / 4
  · set u := (z - centre) * (Circle.exp (s * (2 * π * (‖z - centre‖ - 1 / 6) / (1 / 6))) :
      ℂ) with hu
    have nu : ‖u‖ = ‖z - centre‖ := norm_mul_exp _ _
    have e : planeMap s z = -centre + u := by rw [planeMap, if_neg hA, if_neg h1, if_pos h2]
    rw [e]
    have n1 : ‖-centre + u‖ < 3 / 4 := (norm_add_le _ _).trans_lt (by rw [norm_neg]; linarith)
    have n3 : -centre + u + centre = u := by ring
    rw [planeMap, if_neg (not_le.2 n1), n3, if_pos (by linarith), nu, neg_mul, hu, mul_exp_cancel]
    ring
  have e : planeMap s z = -z := by rw [planeMap, if_neg hA, if_neg h1, if_neg h2]
  rw [e, planeMap, norm_neg, if_neg hA, show -z + centre = -(z - centre) by ring, norm_neg,
      if_neg h2,
    show -z - centre = -(z + centre) by ring, norm_neg, if_neg h1, neg_neg]

lemma continuous_planeMap (s : ℝ) (hs : s = 1 ∨ s = -1) : Continuous (planeMap s) := by
  have := norm_centre; have := norm_centre_add
  unfold planeMap
  refine Continuous.if_le (by fun_prop) ?_ continuous_const continuous_norm ?_
  · refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) continuous_const ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
      intro z hz
      rw [hz, show s * (2 * π * (1 / 4 - 1 / 6) / (1 / 6)) = s * π by ring, exp_pi s hs]; ring
    · intro z hz
      have : ¬ ‖z - centre‖ ≤ 1 / 4 := by
        have := norm_sub_norm_le (centre + centre) (z + centre)
        rw [show centre + centre - (z + centre) = -(z - centre) by ring, norm_neg] at this
        linarith
      rw [if_neg this, hz, show s * (2 * π * (1 / 4 - 1 / 6) / (1 / 6)) = s * π by ring,
        exp_pi s hs]; ring
  · intro z hz
    have a : ¬ ‖z + centre‖ ≤ 1 / 4 := by
      have := norm_sub_norm_le z (-centre); rw [sub_neg_eq_add, norm_neg] at this; linarith
    have b : ¬ ‖z - centre‖ ≤ 1 / 4 := by
      have := norm_sub_norm_le z centre; linarith
    rw [if_neg a, if_neg b, ← hz, show s * (4 * π * (1 - 3 / 4)) = s * π by ring, exp_pi s hs]
    ring

lemma planeMap_mem (s : ℝ) (z : ℂ) (hz : z ∈ modelSurface 3) : planeMap s z ∈ modelSurface 3 := by
  have := norm_centre; have := norm_centre_add
  rw [mem_modelSurface_three] at hz ⊢
  obtain ⟨h0, ha, hb⟩ := hz
  by_cases hA : 3 / 4 ≤ ‖z‖
  · rw [planeMap, if_pos hA]
    set u := z * (Circle.exp (s * (4 * π * (1 - ‖z‖))) : ℂ)
    have nu : ‖u‖ = ‖z‖ := norm_mul_exp _ _
    have := norm_sub_norm_le u (-centre); have := norm_sub_norm_le u centre
    rw [sub_neg_eq_add, norm_neg] at *
    refine ⟨by linarith, by linarith, by linarith⟩
  by_cases h1 : ‖z + centre‖ ≤ 1 / 4
  · rw [planeMap, if_neg hA, if_pos h1]
    set u := (z + centre) * (Circle.exp (s * (2 * π * (‖z + centre‖ - 1 / 6) / (1 / 6))) : ℂ)
    have nu : ‖u‖ = ‖z + centre‖ := norm_mul_exp _ _
    have := norm_add_le centre u
    have := norm_sub_norm_le (centre + centre) (-u)
    rw [sub_neg_eq_add, norm_neg] at this
    refine ⟨by linarith, by rw [show centre + u + centre = centre + centre + u by ring]; linarith,
        ?_⟩
    rw [show centre + u - centre = u by ring]; linarith
  by_cases h2 : ‖z - centre‖ ≤ 1 / 4
  · rw [planeMap, if_neg hA, if_neg h1, if_pos h2]
    set u := (z - centre) * (Circle.exp (s * (2 * π * (‖z - centre‖ - 1 / 6) / (1 / 6))) : ℂ)
    have nu : ‖u‖ = ‖z - centre‖ := norm_mul_exp _ _
    have := norm_add_le (-centre) u
    have := norm_sub_norm_le (centre + centre) u
    rw [norm_neg] at *
    refine ⟨by linarith, by rw [show -centre + u + centre = u by ring]; linarith, ?_⟩
    rw [show -centre + u - centre = -(centre + centre - u) by ring, norm_neg]; linarith
  · rw [planeMap, if_neg hA, if_neg h1, if_neg h2]
    rw [norm_neg, show -z + centre = -(z - centre) by ring, show -z - centre =
        -(z + centre) by ring, norm_neg,
      norm_neg]
    exact ⟨h0, hb, ha⟩

lemma norm_scaled_conj (w : Circle) : ‖((1 / 6 : ℝ) : ℂ) * conj (w : ℂ)‖ = 1 / 6 := by
  rw [norm_mul, Complex.norm_conj, Circle.norm_coe, Complex.norm_real]; norm_num

lemma modelParam_one (w : Circle) : modelParam 3 1 w = -centre + ((1 / 6 : ℝ) : ℂ) * conj (w :
    ℂ) := by
  simp [modelParam, modelCentre_one, modelRadius_three]

lemma modelParam_two (w : Circle) : modelParam 3 2 w = centre + ((1 / 6 : ℝ) : ℂ) * conj (w : ℂ) :=
    by
  simp [modelParam, modelCentre_two, modelRadius_three]

lemma planeMap_param_zero (w : Circle) : planeMap 1 (modelParam 3 0 w) = modelParam 3 0 w := by
  simp [modelParam, planeMap, Circle.norm_coe]; norm_num

lemma planeMap_param_one (w : Circle) : planeMap 1 (modelParam 3 1 w) = modelParam 3 2 w := by
  have := norm_centre; have := norm_scaled_conj w
  rw [modelParam_one, modelParam_two]
  set v := ((1 / 6 : ℝ) : ℂ) * conj (w : ℂ)
  have n1 : ¬ 3 / 4 ≤ ‖-centre + v‖ := not_le.2 ((norm_add_le _ _).trans_lt
      (by rw [norm_neg]; linarith))
  rw [planeMap, if_neg n1, show -centre + v + centre = v by ring, if_pos (by linarith), this]
  simp

lemma planeMap_param_two (w : Circle) : planeMap 1 (modelParam 3 2 w) = modelParam 3 1 w := by
  have := norm_centre; have := norm_scaled_conj w; have := norm_centre_add
  rw [modelParam_one, modelParam_two]
  set v := ((1 / 6 : ℝ) : ℂ) * conj (w : ℂ)
  have n1 : ¬ 3 / 4 ≤ ‖centre + v‖ := not_le.2 ((norm_add_le _ _).trans_lt (by linarith))
  have n2 : ¬ ‖centre + v + centre‖ ≤ 1 / 4 := by
    have := norm_sub_norm_le (centre + centre) (-v)
    rw [sub_neg_eq_add, norm_neg, show centre + centre + v =
        centre + v + centre by ring] at this; linarith
  rw [planeMap, if_neg n1, if_neg n2, show centre + v - centre = v by ring, if_pos (by linarith),
      this]
  simp

lemma affineIndependent_of_positive {Y : ExtendedSurface} {v : Fin (2 + 1) → EuclideanSpace ℝ
    (Fin Y.pl.N)}
    (hv : Y.orientation.toFun v = 1) : AffineIndependent ℝ v := by
  have hf : Y.pl.complex.IsOrderedFace v := by
    by_contra h; rw [Y.orientation.toFun_eq_zero v h] at hv; exact absurd hv (by decide)
  have hi := Y.pl.complex.indep hf.2
  let e : Fin (2 + 1) ↪ (Finset.univ.image v : Set _) :=
    ⟨fun i => ⟨v i, by simp⟩, fun i j h => hf.1 (congrArg Subtype.val h)⟩
  exact hi.comp_embedding e

lemma weights_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : Fin (2 + 1) → E}
    (hv : AffineIndependent ℝ v) {w w' : Fin (2 + 1) → ℝ} (hw : ∑ i, w i = 1)
    (hw' : ∑ i, w' i = 1) (h : ∑ i, w i • v i = ∑ i, w' i • v i) : w = w' := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hv
  apply hv w w' hw hw'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw', h]

lemma chart_injective {Y : ExtendedSurface} {c₀ : C(stdPLTriangle, Y.carrier)}
    (h : Y.IsPositiveChart c₀) : Function.Injective c₀ := by
  obtain ⟨v, hv, hc⟩ := h
  intro x y hxy
  have h1 := hc x; have h2 := hc y
  rw [hxy, h2] at h1
  exact Subtype.ext (weights_eq (affineIndependent_of_positive hv) y.2.2 x.2.2 h1).symm

lemma subchart_injective {Y : ExtendedSurface} {c : C(stdPLTriangle, Y.carrier)}
    (h : Y.IsPositiveSubchart c) : Function.Injective c := by
  obtain ⟨c₀, hc₀, p, s, hs0, hs1, hc⟩ := h
  have hy : ∀ x : stdPLTriangle, (1 - s) • (p : Fin (2 + 1) → ℝ) + s • (x : Fin (2 + 1) → ℝ) ∈
      stdSimplex ℝ (Fin (2 + 1)) :=
    fun x => convex_stdSimplex ℝ (Fin (2 + 1)) p.2 x.2 (sub_nonneg.2 hs1) hs0.le (by ring)
  intro x x' hxx
  rw [hc x ⟨_, hy x⟩ rfl, hc x' ⟨_, hy x'⟩ rfl] at hxx
  have := congrArg Subtype.val (chart_injective hc₀ hxx)
  simp only [add_right_inj] at this
  exact Subtype.ext (smul_right_injective _ hs0.ne' this)

/-- The half twist as a self-homeomorphism of the model. -/
def modelHomeomorph : modelSurface 3 ≃ₜ modelSurface 3 where
  toFun z := ⟨planeMap 1 z, planeMap_mem 1 z z.2⟩
  invFun z := ⟨planeMap (-1) z, planeMap_mem (-1) z z.2⟩
  left_inv z := Subtype.ext (planeMap_leftInv 1 z)
  right_inv z := Subtype.ext (by have := planeMap_leftInv (-1) (z : ℂ); rwa [neg_neg] at this)
  continuous_toFun := ((continuous_planeMap 1
      (Or.inl rfl)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_planeMap (-1)
      (Or.inr rfl)).comp continuous_subtype_val).subtype_mk _

/-- The half twist carried to the surface by the chart. -/
def carrierMap (S : StdS 3) : S.Q.carrier ≃ₜ S.Q.carrier := S.Q.chart.trans
    (modelHomeomorph.trans S.Q.chart.symm)

lemma chart_carrierMap (S : StdS 3) (x : S.Q.carrier) :
    (S.Q.chart (carrierMap S x) : ℂ) = planeMap 1 (S.Q.chart x) := by
  simp [carrierMap, modelHomeomorph]

lemma carrierMap_param (S : StdS 3) (j : Fin 3) (t : stdPLCircle) :
    carrierMap S (S.Q.param (S.Q.numbering j) t) = S.Q.param (S.Q.numbering
        (Equiv.swap 1 2 j)) t := by
  apply S.Q.chart.injective; apply Subtype.ext
  rw [chart_carrierMap, S.Q.chart_param, S.Q.chart_param]
  fin_cases j
  · exact planeMap_param_zero _
  · exact planeMap_param_one _
  · exact planeMap_param_two _

lemma isOrientationPreserving_carrierMap (hL : IsoLaws) (hS : Shrink) (hM : MapCrit) (hC :
    ClauseOP) (hT : TameEx)
    (hK : KnGood) (S : StdS 3) : IsOrientationPreserving S.Q.toExtendedSurface
      S.Q.toExtendedSurface ⟨carrierMap S, (carrierMap S).continuous⟩ := by
  have : T2Space S.Q.carrier := (hL.2.2.2 S.Q.toExtendedSurface).2
  have hG := hK 3 (by norm_num)
  have hTE := hT _ _ (Kn 3) _ S.real hG.1
  have hI := hTE.1 hG.2.1
  have hinj : Function.Injective (carrierMap S) := (carrierMap S).injective
  apply hC _ _ _ hinj
  apply hM _ _ _ hI hinj.injOn
  let U : Set S.Q.carrier := {x | 3 / 4 < ‖(S.Q.chart x : ℂ)‖}
  have hU : IsOpen U := isOpen_lt continuous_const
    (continuous_norm.comp (continuous_subtype_val.comp S.Q.chart.continuous))
  have h1 : (1 : ℂ) ∈ modelSurface 3 := by
    rw [mem_modelSurface_three]; have := norm_centre
    have a := norm_sub_norm_le (1 : ℂ) (-centre); have b := norm_sub_norm_le (1 : ℂ) centre
    rw [sub_neg_eq_add, norm_neg] at a
    simp only [norm_one] at *
    refine ⟨le_rfl, by linarith, by linarith⟩
  have hUn : U.Nonempty := ⟨S.Q.chart.symm ⟨1, h1⟩, by simp [U]; norm_num⟩
  obtain ⟨c, hc, hcU⟩ := hTE.2 U hU hUn
  obtain ⟨c₀, hc₀, hcc₀⟩ := (hS _).2.2 c hc
  refine ⟨c, c₀, hc, fun y hy => (hcU hy).2, hc₀, Relation.ReflTransGen.head ?_ hcc₀⟩
  have hcu : ∀ x, 3 / 4 < ‖(S.Q.chart (c x) : ℂ)‖ := fun x => (hcU ⟨x, rfl⟩).1
  let R : ℝ → ℂ → ℂ := fun t z => z * (Circle.exp ((1 - t) * (4 * π * (1 - ‖z‖))) : ℂ)
  have nR : ∀ t z, ‖R t z‖ = ‖z‖ := fun t z => norm_mul_exp _ _
  have Rmem : ∀ (t : ℝ) x, R t (S.Q.chart (c x)) ∈ modelSurface 3 := by
    intro t x
    have hz := (S.Q.chart (c x)).2
    rw [mem_modelSurface_three] at hz ⊢
    have := norm_centre; have := hcu x; have := nR t (S.Q.chart (c x))
    have a := norm_sub_norm_le (R t (S.Q.chart (c x))) (-centre)
    have b := norm_sub_norm_le (R t (S.Q.chart (c x))) centre
    rw [sub_neg_eq_add, norm_neg] at a
    refine ⟨by linarith, by linarith, by linarith⟩
  have hRc : Continuous fun p : unitInterval × stdPLTriangle =>
      R p.1 (S.Q.chart (c p.2)) := by
    have : Continuous fun p : unitInterval × stdPLTriangle => (S.Q.chart (c p.2) : ℂ) :=
      continuous_subtype_val.comp (S.Q.chart.continuous.comp (c.continuous.comp continuous_snd))
    simp only [R]; fun_prop
  let H : C(unitInterval × stdPLTriangle, S.Q.carrier) :=
    ⟨fun p => S.Q.chart.symm ⟨R p.1 (S.Q.chart (c p.2)), Rmem _ _⟩,
      S.Q.chart.symm.continuous.comp (hRc.subtype_mk _)⟩
  refine ⟨H, fun t => ?_, fun x => ?_, fun x => ?_⟩
  · refine (Continuous.isClosedEmbedding (H.continuous.comp
      (continuous_const.prodMk continuous_id)) ?_).isEmbedding
    intro x x' hxx
    simp only [H, ContinuousMap.coe_mk, Function.comp_apply] at hxx
    have e := congrArg Subtype.val (S.Q.chart.symm.injective hxx)
    simp only at e
    have en := congrArg norm e
    rw [nR, nR] at en
    simp only [R, en] at e
    have e2 := mul_right_cancel₀ (Circle.coe_ne_zero _) e
    exact subchart_injective hc (S.Q.chart.injective (Subtype.ext e2))
  · apply S.Q.chart.injective; apply Subtype.ext
    simp only [H, ContinuousMap.coe_mk, ContinuousMap.comp_apply, Homeomorph.apply_symm_apply,
      chart_carrierMap]
    rw [planeMap, if_pos (hcu x).le]
    simp [R]
  · apply S.Q.chart.injective; apply Subtype.ext
    simp [H, R]

end HalfTwist

/-- A realised pair of pants has a self-homeomorphism which is `modelHalfTwist` in the chart. It
exchanges the circles `1` and `2`, with their parametrisations, and keeps the circle `0`. -/
theorem exists_halfTwist (hL : IsoLaws) (hS : Shrink) (hM : MapCrit) (hC : ClauseOP)
    (hT : TameEx) (hK : KnGood) (S : StdS 3) :
    ∃ h : Auto S, Conj S.Q h modelHalfTwist ∧ S.Q.PermutesBoundary (Equiv.swap 1 2) h := by
  refine ⟨⟨HalfTwist.carrierMap S, fun i => ?_,
    HalfTwist.isOrientationPreserving_carrierMap hL hS hM hC hT hK S, fun x y => ?_⟩,
    fun x => ?_, fun j t => HalfTwist.carrierMap_param S j t⟩
  · obtain ⟨j, rfl⟩ := S.Q.numbering.surjective i
    exact ⟨_, HalfTwist.carrierMap_param S j⟩
  · rw [S.Q.form_eq_zero]; rfl
  · rw [HalfTwist.modelHalfTwist_eq]; exact HalfTwist.chart_carrierMap S x

end StandardSurfaceConstruction

end
