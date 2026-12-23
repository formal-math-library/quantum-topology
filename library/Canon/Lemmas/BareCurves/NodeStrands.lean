/-
Lemmas only: the strands at a node as graphs.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.BareCurves.NodeBoxes
import Canon.Lemmas.BareCurves.StrandCrossing

/-!
# The strands at a node as graphs

The two strands of a link at a node are graphs over the sum of the first two coordinates, and so
are the two branches of the hyperbola which smooths their crossing.

This file contains definitions for lemmas only.

## Main results

* `BareCurves.exists_isNodeParameter`: the parameter of the graphs.
* `BareCurves.IsNodeParameter.nodeCrossing_eq`, `BareCurves.nodeSmoothing_eq`: the pictures.
-/

open Filter Function Homfly Set Skein Topology
open Knot.BallCurve (vec)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The function `1 / a`, cut off near zero. -/
def cutInv (a : ℝ) : ℝ :=
  (1 - nodeCut a) / a

/-- The values of the cutoff. -/
theorem nodeCut_mem (a : ℝ) : nodeCut a ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The function is bounded. -/
theorem abs_cutInv_le (a : ℝ) : |cutInv a| ≤ 2 := by
  rcases le_or_gt |a| (1 / 2) with h | h
  · simp [cutInv, nodeCut_of_abs_le h]
  · have h1 : |1 - nodeCut a| ≤ 1 :=
      abs_le.2 ⟨by linarith [(nodeCut_mem a).2], by linarith [(nodeCut_mem a).1]⟩
    rw [cutInv, abs_div, div_le_iff₀ (by linarith)]
    linarith

private theorem mul_deriv_cutInv_lt {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 16)) (a : ℝ) :
    r * deriv cutInv a < 1 := by
  have hc (a : ℝ) :
      HasDerivAt nodeCut (deriv Real.smoothTransition (2 - 4 * a ^ 2) * (-8 * a)) a := by
    have h1 : HasDerivAt (fun a : ℝ => 2 - 4 * a ^ 2) (-8 * a) a :=
      (((hasDerivAt_pow 2 a).const_mul 4).const_sub 2).congr_deriv (by push_cast; ring)
    have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (2 - 4 * a ^ 2)
    exact h2.hasDerivAt.comp a h1
  rcases eq_or_ne a 0 with rfl | ha
  · have h1 : cutInv =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const
        (show |(0 : ℝ)| < 1 / 2 by norm_num)] with b hb
      rw [cutInv, nodeCut_of_abs_le hb.le, sub_self, zero_div]
    rw [h1.deriv_eq, deriv_const, mul_zero]
    exact one_pos
  have h1 : deriv cutInv a =
      8 * deriv Real.smoothTransition (2 - 4 * a ^ 2) - (1 - nodeCut a) / a ^ 2 := by
    refine (((hc a).const_sub 1).div (hasDerivAt_id a) ha).deriv.trans ?_
    simp only [id_eq]
    field_simp
  rw [h1]
  have ha2 : 0 < a ^ 2 := by positivity
  rcases lt_or_ge (2 - 4 * a ^ 2) 1 with h | h
  · have h2 : 0 < (1 - nodeCut a) / a ^ 2 :=
      div_pos (sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one h)) ha2
    have h3 := Real.deriv_smoothTransition_le_two (2 - 4 * a ^ 2)
    nlinarith [hr.1, hr.2, mul_pos hr.1 h2]
  · have h2 : IsLocalMax Real.smoothTransition (2 - 4 * a ^ 2) := .of_forall fun y => by
      rw [Real.smoothTransition.one_of_one_le h]
      exact Real.smoothTransition.le_one y
    rw [h2.deriv_eq_zero, show nodeCut a = 1 from Real.smoothTransition.one_of_one_le h]
    simp

/-- The parameter of the strands at a node in which the sum of the first two coordinates is
half the identity. -/
structure IsNodeParameter (r : ℝ) (u : ℝ → ℝ) : Prop where
  /-- The parameter is smooth. -/
  contDiff : ContDiff ℝ ∞ u
  /-- It keeps the directions of the strands. -/
  deriv_pos (θ : ℝ) : 0 < deriv u θ
  /-- It takes every value. -/
  surjective : Surjective u
  /-- The sum of the first two coordinates of a point of a strand. -/
  sub_eq (θ : ℝ) : u θ - r * cutInv (u θ) = θ / 2

/-- **The strands are graphs over the sum of the first two coordinates.** -/
theorem exists_isNodeParameter {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 16)) :
    ∃ u, IsNodeParameter r u := by
  let G (a : ℝ) : ℝ := 2 * (a - r * cutInv a)
  have hG : ContDiff ℝ ∞ G :=
    contDiff_const.mul (contDiff_id.sub (contDiff_const.mul contDiff_nodeCut_div))
  have hGd (a : ℝ) : HasDerivAt G (2 * (1 - r * deriv cutInv a)) a :=
    ((hasDerivAt_id a).sub ((contDiff_nodeCut_div.differentiable (by simp) a).hasDerivAt.const_mul
      r)).const_mul 2
  have hpos (a : ℝ) : 0 < 2 * (1 - r * deriv cutInv a) :=
    mul_pos two_pos (sub_pos.2 (mul_deriv_cutInv_lt hr a))
  have hmono : StrictMono G := strictMono_of_deriv_pos fun a => (hGd a).deriv ▸ hpos a
  have hb (a : ℝ) : |r * cutInv a| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos hr.1]
    nlinarith [abs_cutInv_le a, hr.1, hr.2, abs_nonneg (cutInv a)]
  have hsurj : Surjective G := by
    refine hG.continuous.surjective (tendsto_atTop_mono (fun a => ?_)
      (tendsto_atTop_add_const_right _ (-1 / 4) (tendsto_id.const_mul_atTop two_pos)))
      (tendsto_atBot_mono (fun a => ?_)
        (tendsto_atBot_add_const_right _ (1 / 4) (tendsto_id.const_mul_atBot two_pos)))
    · have h := (abs_le.1 (hb a)).2
      simp only [G, id_eq]
      linarith
    · have h := (abs_le.1 (hb a)).1
      simp only [G, id_eq]
      linarith
  let f : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective G hsurj).toHomeomorph
  have hf (θ : ℝ) : G (f.symm θ) = θ := f.apply_symm_apply θ
  have hu : ContDiff ℝ ∞ f.symm := f.contDiff_symm_deriv (fun a => (hpos a).ne') hGd hG
  refine ⟨f.symm, hu, fun θ => ?_, f.symm.surjective, fun θ => ?_⟩
  · have h1 := ((hGd (f.symm θ)).comp θ (hu.differentiable (by simp) θ).hasDerivAt).deriv
    rw [show G ∘ f.symm = id from funext hf, deriv_id] at h1
    exact pos_of_mul_pos_right (h1 ▸ one_pos) (hpos _).le
  · have h1 : 2 * (f.symm θ - r * cutInv (f.symm θ)) = θ := hf θ
    linarith

/-- The coordinates in which the strands at a node are graphs over the first axis. -/
def nodeTurn (e : ℝ) : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => vec (p 0 / 4 - e * p 1) (p 0 / 4 + e * p 1) (p 2)
      map_add' := fun p q => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun a p => by ext k; fin_cases k <;> simp <;> ring }

/-- The values of the map. -/
theorem nodeTurn_apply (e : ℝ) (p : R3) :
    nodeTurn e p = vec (p 0 / 4 - e * p 1) (p 0 / 4 + e * p 1) (p 2) :=
  rfl

/-- The image of a graph. -/
private theorem image_strand {e : ℝ} {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {γ : ℝ → R3} {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : ∀ θ, 0 < deriv u θ) (hγ : ∀ θ, DifferentiableAt ℝ γ (u θ))
    (h : ∀ θ, nodeTurn e (across θ (w θ)) = γ (u θ)) :
    pushPoints (nodeTurn e) '' strand w = framedPointsOn γ (fun _ => vertical) (range u) := by
  have hd (θ : ℝ) : deriv (γ ∘ u) θ = deriv u θ • deriv γ (u θ) :=
    ((hγ θ).hasDerivAt.scomp θ (hu θ).hasDerivAt).deriv
  have hv : nodeTurn e vertical = vertical := by
    ext k
    fin_cases k <;> simp [nodeTurn_apply, vertical]
  rw [strand, AnnulusLoop.image_pushPoints_framedPointsOn
    ((contDiff_across (f := fun θ => θ) contDiff_id hw).differentiable (by simp))
    fun t _ => (nodeTurn e).differentiableAt,
    show nodeTurn e ∘ (fun θ => across θ (w θ)) = γ ∘ u from funext h]
  simp only [ContinuousLinearMap.fderiv, hv]
  ext q
  constructor
  · rintro ⟨θ, -, a, c, b, ha, hc, rfl⟩
    exact ⟨u θ, ⟨θ, rfl⟩, a * deriv u θ, c, b * deriv u θ, mul_pos ha (hu' θ), hc,
      by simp only [hd, smul_smul, comp_apply]⟩
  · rintro ⟨_, ⟨θ, rfl⟩, a, c, b, ha, hc, rfl⟩
    exact ⟨θ, mem_univ _, a / deriv u θ, c, b / deriv u θ, div_pos ha (hu' θ), hc,
      by simp only [hd, smul_smul, comp_apply, div_mul_cancel₀ _ (hu' θ).ne']⟩

/-- The strand at the height `η`, seen along the sum of the first two coordinates. -/
def nodePath (e r η : ℝ) (u : ℝ → ℝ) (θ : ℝ) : ℂ :=
  ⟨-e * (u θ + r * cutInv (u θ)) / 2, η * nodeCut (u θ)⟩

/-- The hyperbola, seen along the sum of the first two coordinates. -/
def hyperbolaPath (e r : ℝ) (θ : ℝ) : ℂ :=
  ⟨e * √(θ ^ 2 / 4 + 4 * r) / 2, 0⟩

/-- A path in the plane is smooth if its coordinates are. -/
theorem contDiff_mk {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun θ => (⟨f θ, g θ⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)

/-- The path of a strand is smooth. -/
theorem IsNodeParameter.contDiff_nodePath {r : ℝ} {u : ℝ → ℝ} (hu : IsNodeParameter r u)
    (e η : ℝ) : ContDiff ℝ ∞ (nodePath e r η u) :=
  contDiff_mk ((contDiff_const.mul (hu.contDiff.add
    (contDiff_const.mul (contDiff_nodeCut_div.comp hu.contDiff)))).div_const 2)
    (contDiff_const.mul (contDiff_nodeCut.comp hu.contDiff))

/-- The path of a branch of the hyperbola is smooth. -/
theorem contDiff_hyperbolaPath (e : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (hyperbolaPath e r) :=
  contDiff_mk ((contDiff_const.mul ((((contDiff_id.pow 2).div_const 4).add contDiff_const).sqrt
    fun θ => by simp only [id_eq]; positivity)).div_const 2) contDiff_const

/-- The picture of the two strands. -/
private theorem image_nodePath {e r : ℝ} (he : e * e = 1) (η : ℝ) {u : ℝ → ℝ}
    (hu : IsNodeParameter r u) :
    pushPoints (nodeTurn e) '' twoStrands ![nodePath e r η u, -nodePath e r η u] =
      framedPointsOn (firstStrand r η) (fun _ => vertical) univ ∪
        framedPointsOn (secondStrand r (-η)) (fun _ => vertical) univ := by
  have h1 : ContDiff ℝ ∞ (firstStrand r η) :=
    contDiff_firstStrand.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have h2 : ContDiff ℝ ∞ (secondStrand r (-η)) :=
    contDiff_secondStrand.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hw := hu.contDiff_nodePath e η
  have hd := hu.contDiff.differentiable (by simp)
  rw [twoStrands_eq, image_union, ← hu.surjective.range_eq]
  refine congrArg₂ _ (image_strand hw hd hu.deriv_pos (fun θ => h1.differentiable (by simp) _)
    fun θ => ?_) (image_strand hw.neg hd hu.deriv_pos (fun θ => h2.differentiable (by simp) _)
    fun θ => ?_)
  all_goals
    have h3 : r * cutInv (u θ) = r * ((1 - nodeCut (u θ)) / u θ) := rfl
    have h4 := hu.sub_eq θ
    ext k
  · fin_cases k
    · simp [nodeTurn_apply, across, nodePath, firstStrand]
      linear_combination (-1 / 2) * h4 + (u θ + r * cutInv (u θ)) / 2 * he
    · simp [nodeTurn_apply, across, nodePath, firstStrand]
      linear_combination (-1 / 2) * h4 - (u θ + r * cutInv (u θ)) / 2 * he - h3
    · simp [nodeTurn_apply, across, nodePath, firstStrand]
  · fin_cases k
    · simp [nodeTurn_apply, across, nodePath, secondStrand]
      linear_combination (-1 / 2) * h4 - (u θ + r * cutInv (u θ)) / 2 * he - h3
    · simp [nodeTurn_apply, across, nodePath, secondStrand]
      linear_combination (-1 / 2) * h4 + (u θ + r * cutInv (u θ)) / 2 * he
    · simp [nodeTurn_apply, across, nodePath, secondStrand]

/-- The picture of the two branches of the hyperbola. -/
private theorem image_hyperbolaPath {e r : ℝ} (he : e * e = 1) (hr : 0 < r) :
    pushPoints (nodeTurn e) '' twoStrands ![hyperbolaPath e r, -hyperbolaPath e r] =
      framedPointsOn (fun a => !₂[a, -r / a, 0]) (fun _ => vertical) {0}ᶜ := by
  let q (θ : ℝ) : ℝ := √(θ ^ 2 / 4 + 4 * r)
  have hq2 (θ : ℝ) : q θ ^ 2 = θ ^ 2 / 4 + 4 * r := Real.sq_sqrt (by positivity)
  have hq0 (θ : ℝ) : 0 < q θ := Real.sqrt_pos.2 (by positivity)
  have hqθ (θ : ℝ) : |θ / 2| < q θ := abs_lt_of_sq_lt_sq (by rw [hq2]; nlinarith) (hq0 θ).le
  have hqd (θ : ℝ) : HasDerivAt q (θ / (4 * q θ)) θ := by
    have h1 : HasDerivAt (fun θ : ℝ => θ ^ 2 / 4 + 4 * r) (θ / 2) θ :=
      (((hasDerivAt_pow 2 θ).div_const 4).add_const (4 * r)).congr_deriv (by push_cast; ring)
    refine (h1.sqrt (by positivity)).congr_deriv ?_
    rw [div_div]
    congr 1
    ring
  let u (σ θ : ℝ) : ℝ := θ / 4 + σ * q θ / 2
  have hud {σ : ℝ} (θ : ℝ) : HasDerivAt (u σ) (1 / 4 + σ * (θ / (4 * q θ)) / 2) θ :=
    ((hasDerivAt_id θ).div_const 4).add (((hqd θ).const_mul σ).div_const 2)
  have hu' {σ : ℝ} (hσ : |σ| = 1) (θ : ℝ) : 0 < deriv (u σ) θ := by
    have h1 : |σ * (θ / (4 * q θ))| < 1 / 2 := by
      have h2 := hqθ θ
      rw [abs_div, abs_two] at h2
      rw [abs_mul, hσ, one_mul, abs_div, abs_of_pos (by linarith [hq0 θ] : 0 < 4 * q θ),
        div_lt_iff₀ (by linarith [hq0 θ])]
      linarith
    rw [(hud θ).deriv]
    linarith [(abs_lt.1 h1).1]
  have hmul (θ : ℝ) : u 1 θ * u (-1) θ = -r := by
    simp only [u]
    linear_combination (-1 / 4) * hq2 θ
  have hu0 (θ : ℝ) : u 1 θ ≠ 0 ∧ u (-1) θ ≠ 0 := by
    rw [← mul_ne_zero_iff, hmul]
    exact neg_ne_zero.2 hr.ne'
  have hγ {a : ℝ} (ha : a ≠ 0) : DifferentiableAt ℝ (fun a => (!₂[a, -r / a, 0] : R3)) a := by
    refine differentiableAt_euclidean.2 fun k => ?_
    fin_cases k
    exacts [differentiableAt_id, (differentiableAt_const _).div differentiableAt_id ha,
      differentiableAt_const _]
  have hw := contDiff_hyperbolaPath e hr
  have hrange : ({0}ᶜ : Set ℝ) = range (u (-1)) ∪ range (u 1) := by
    ext a
    refine ⟨fun ha => ?_, ?_⟩
    · have ha : a ≠ 0 := ha
      have h1 : q (2 * (a - r / a)) = |a + r / a| := by
        rw [← Real.sqrt_sq_eq_abs]
        refine congrArg Real.sqrt ?_
        field_simp
        ring
      rcases lt_or_gt_of_ne ha with h | h
      · have h2 : a + r / a < 0 := add_neg h (div_neg_of_pos_of_neg hr h)
        refine .inl ⟨2 * (a - r / a), ?_⟩
        simp only [u, h1, abs_of_neg h2]
        ring
      · have h2 : 0 < a + r / a := add_pos h (div_pos hr h)
        refine .inr ⟨2 * (a - r / a), ?_⟩
        simp only [u, h1, abs_of_pos h2]
        ring
    · rintro (⟨θ, rfl⟩ | ⟨θ, rfl⟩)
      exacts [(hu0 θ).2, (hu0 θ).1]
  have hunion {γ f : ℝ → R3} {s t : Set ℝ} :
      framedPointsOn γ f (s ∪ t) = framedPointsOn γ f s ∪ framedPointsOn γ f t := by
    ext q
    simp only [framedPointsOn, mem_union, mem_ofPred_eq, or_and_right, exists_or]
  rw [twoStrands_eq, image_union, hrange, hunion]
  refine congrArg₂ _ (image_strand hw (fun θ => (hud θ).differentiableAt) (hu' (by norm_num))
    (fun θ => hγ (hu0 θ).2) fun θ => ?_) (image_strand hw.neg
    (fun θ => (hud θ).differentiableAt) (hu' (by norm_num)) (fun θ => hγ (hu0 θ).1) fun θ => ?_)
  all_goals
    have h1 : u 1 θ = -r / u (-1) θ := eq_div_of_mul_eq (hu0 θ).2 (hmul θ)
    have h2 : u (-1) θ = -r / u 1 θ := eq_div_of_mul_eq (hu0 θ).1 ((mul_comm _ _).trans (hmul θ))
    ext k
  · fin_cases k
    · simp [nodeTurn_apply, across, hyperbolaPath, u, q]
      linear_combination (-q θ / 2) * he
    · refine Eq.trans ?_ h1
      simp [nodeTurn_apply, across, hyperbolaPath, u, q]
      linear_combination (q θ / 2) * he
    · simp [nodeTurn_apply, across, hyperbolaPath]
  · fin_cases k
    · simp [nodeTurn_apply, across, hyperbolaPath, u, q]
      linear_combination (q θ / 2) * he
    · refine Eq.trans ?_ h2
      simp [nodeTurn_apply, across, hyperbolaPath, u, q]
      linear_combination (-q θ / 2) * he
    · simp [nodeTurn_apply, across, hyperbolaPath]

/-- The framed points over a part of space. -/
private theorem framedPointsOn_inter (γ f : ℝ → R3) (s : Set ℝ) (K : Set R3) :
    framedPointsOn γ f s ∩ Prod.fst ⁻¹' K = framedPointsOn γ f (s ∩ γ ⁻¹' K) := by
  ext q
  constructor
  · rintro ⟨⟨t, ht, a, e, b, ha, he, rfl⟩, h⟩
    exact ⟨t, ⟨ht, h⟩, a, e, b, ha, he, rfl⟩
  · rintro ⟨t, ⟨ht, h⟩, a, e, b, ha, he, rfl⟩
    exact ⟨⟨t, ht, a, e, b, ha, he, rfl⟩, h⟩

/-- **The picture of the crossing.** -/
theorem IsNodeParameter.nodeCrossing_eq {e r η : ℝ} {u : ℝ → ℝ} (hu : IsNodeParameter r u)
    (he : e * e = 1) (hr : r ∈ Ioc (0 : ℝ) (1 / 16)) (hη : |η| ≤ 1 / 4) : nodeCrossing r η =
      pushPoints (nodeTurn e) '' twoStrands ![nodePath e r η u, -nodePath e r η u] ∩
        Prod.fst ⁻¹' nodeCube := by
  have h1 (a : ℝ) : |-r * (1 - nodeCut a) / a| < 8 := by
    have h : -r * (1 - nodeCut a) / a = -(r * cutInv a) := by
      rw [cutInv]
      ring
    rw [h, abs_neg, abs_mul, abs_of_pos hr.1]
    nlinarith [abs_cutInv_le a, hr.1, hr.2, abs_nonneg (cutInv a)]
  have h2 {η : ℝ} (hη : |η| ≤ 1 / 4) (a : ℝ) : |η * nodeCut a| < 8 := by
    rw [abs_mul, abs_of_nonneg (nodeCut_mem a).1]
    nlinarith [(nodeCut_mem a).1, (nodeCut_mem a).2, abs_nonneg η]
  have h3 : Ioo (-8 : ℝ) 8 = univ ∩ firstStrand r η ⁻¹' nodeCube := by
    ext a
    refine ⟨fun h => ⟨mem_univ a, fun k => ?_⟩, fun h => abs_lt.1 (h.2 0)⟩
    fin_cases k
    exacts [abs_lt.2 h, h1 a, h2 hη a]
  have h4 : Ioo (-8 : ℝ) 8 = univ ∩ secondStrand r (-η) ⁻¹' nodeCube := by
    ext a
    refine ⟨fun h => ⟨mem_univ a, fun k => ?_⟩, fun h => abs_lt.1 (h.2 1)⟩
    fin_cases k
    exacts [h1 a, abs_lt.2 h, h2 ((abs_neg η).trans_le hη) a]
  rw [image_nodePath he η hu, union_inter_distrib_right, framedPointsOn_inter,
    framedPointsOn_inter, ← h3, ← h4, nodeCrossing]

/-- **The picture of the smoothing.** -/
theorem nodeSmoothing_eq {e r : ℝ} (he : e * e = 1) (hr : 0 < r) : nodeSmoothing r =
    pushPoints (nodeTurn e) '' twoStrands ![hyperbolaPath e r, -hyperbolaPath e r] ∩
      Prod.fst ⁻¹' nodeCube := by
  rw [image_hyperbolaPath he hr, framedPointsOn_inter, nodeSmoothing]
  congr 1
  ext a
  have h1 {a : ℝ} (ha : a ≠ 0) : |-r / a| < 8 ↔ r / 8 < |a| := by
    rw [abs_div, abs_neg, abs_of_pos hr, div_lt_iff₀ (abs_pos.2 ha), div_lt_iff₀ (by norm_num),
      mul_comm]
  constructor
  · rintro ⟨h2, h3⟩
    have ha : a ≠ 0 := abs_pos.1 ((div_pos hr (by norm_num)).trans h2)
    refine ⟨ha, fun k => ?_⟩
    fin_cases k
    exacts [h3, (h1 ha).2 h2, abs_zero.trans_lt (by norm_num)]
  · rintro ⟨ha, h⟩
    exact ⟨(h1 ha).1 (h 1), h 0⟩

end BareCurves
