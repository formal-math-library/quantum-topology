import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardModel
import Canon.Surface.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The lower third of an annulus, and a further disc

The part of an embedded annulus `Circle × [0, 1]` of a surface strictly between the heights `0`
and `1 / 3` is a diffeomorphic copy of `Circle × ℝ` with core the circle at height `1 / 6`.  A
surface with one boundary circle less an open disc of its interior has two boundary circles.

## Main results

* `FiniteTypeFoundations.BandTwist.exists_diffeomorph_lowerThird`: the open annulus.
* `FiniteTypeFoundations.BandTwist.isOfType_compl_disc`: the type of the complement of the disc.
-/

open Set Metric Topology Function Surface
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.BandTwist

/-- The heights of the lower third, `1 / 6` at zero. -/
def lowerHeight (t : ℝ) : ℝ := 1 / 6 + Real.arctan t / (3 * Real.pi)

/-- The heights of the lower third are in `(0, 1 / 3)`. -/
theorem lowerHeight_mem (t : ℝ) : lowerHeight t ∈ Ioo (0 : ℝ) (1 / 3) := by
  have hpi := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  have e : Real.arctan t / (3 * Real.pi) * (3 * Real.pi) = Real.arctan t :=
    div_mul_cancel₀ _ (by positivity)
  constructor <;> unfold lowerHeight <;> nlinarith

/-- The sign of the parameter is that of the height less `1 / 6`. -/
theorem lowerHeight_le_iff (t : ℝ) : lowerHeight t ≤ 1 / 6 ↔ t ≤ 0 := by
  have h : lowerHeight 0 = 1 / 6 := by simp [lowerHeight]
  rw [← h]
  refine StrictMono.le_iff_le fun a b hab => ?_
  unfold lowerHeight
  gcongr

/-- The parameter of a height. -/
theorem tan_lowerHeight (t : ℝ) : Real.tan (3 * Real.pi * (lowerHeight t - 1 / 6)) = t := by
  rw [lowerHeight, add_sub_cancel_left, mul_div_cancel₀ _ (by positivity), Real.tan_arctan]

/-- The height of a parameter. -/
theorem lowerHeight_tan {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1 / 3)) :
    lowerHeight (Real.tan (3 * Real.pi * (u - 1 / 6))) = u := by
  have hpi := Real.pi_pos
  rw [lowerHeight, Real.arctan_tan (by nlinarith [hu.1]) (by nlinarith [hu.2]),
    mul_div_cancel_left₀ _ (by positivity)]
  ring

/-- The parametrisation of the lower third of the standard annulus. -/
def lowerThird (q : Circle × ℝ) : Circle × Icc (0 : ℝ) 1 :=
  (q.1, projIcc 0 1 zero_le_one (lowerHeight q.2))

/-- The height of the parametrisation. -/
theorem lowerThird_snd (q : Circle × ℝ) : ((lowerThird q).2 : ℝ) = lowerHeight q.2 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one
    (Ioo_subset_Icc_self ⟨(lowerHeight_mem q.2).1, (lowerHeight_mem q.2).2.trans (by norm_num)⟩))

/-- The parametrisation is smooth. -/
theorem contMDiff_lowerThird :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) ∞ lowerThird := by
  refine contMDiff_fst.prodMk (contMDiffOn_projIcc.comp_contMDiff ?_ fun q => ?_)
  · have h : ContDiff ℝ ∞ lowerHeight := contDiff_const.add (Real.contDiff_arctan.div_const _)
    exact h.contMDiff.comp contMDiff_snd
  · exact ⟨(lowerHeight_mem q.2).1.le, (lowerHeight_mem q.2).2.le.trans (by norm_num)⟩

/-- The parametrisation is injective. -/
theorem injective_lowerThird : Injective lowerThird := fun a b h => by
  refine Prod.ext (congrArg Prod.fst h :) ?_
  have := congrArg (fun p : Circle × Icc (0 : ℝ) 1 =>
    Real.tan (3 * Real.pi * ((p.2 : ℝ) - 1 / 6))) h
  simpa only [lowerThird_snd, tan_lowerHeight] using this

/-- The parametrisation has bijective differential. -/
theorem bijective_mfderiv_lowerThird (q : Circle × ℝ) :
    Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) lowerThird q) := by
  let θ : Circle × Icc (0 : ℝ) 1 → ℝ := fun p => 3 * Real.pi * ((p.2 : ℝ) - 1 / 6)
  let back : Circle × Icc (0 : ℝ) 1 → Circle × ℝ := fun p => (p.1, Real.tan (θ p))
  have hθ : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ θ :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const) :
      ContDiff ℝ ∞ fun u : ℝ => 3 * Real.pi * (u - 1 / 6)).contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  have hback : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) back (lowerThird q) := by
    have hcos : Real.cos (θ (lowerThird q)) ≠ 0 := by
      simp only [θ, lowerThird_snd, lowerHeight, add_sub_cancel_left]
      rw [mul_div_cancel₀ _ (by positivity)]
      exact (Real.cos_arctan_pos q.2).ne'
    exact (contMDiff_fst.contMDiffAt.prodMk ((Real.contDiffAt_tan.2 hcos).contMDiffAt.comp _
      (hθ _))).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  refine Manifold.bijective_mfderiv_of_inverse (g := back)
    (contMDiff_lowerThird.mdifferentiableAt (by simp)) hback
    (Filter.Eventually.of_forall fun y => Prod.ext rfl ?_) ?_
  · simp only [back, θ, lowerThird_snd, tan_lowerHeight]
  · have hopen : IsOpen {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo (0 : ℝ) (1 / 3)} :=
      isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
    filter_upwards [hopen.mem_nhds (show _ ∈ Ioo (0 : ℝ) (1 / 3) by
      rw [lowerThird_snd]; exact lowerHeight_mem q.2)] with p hp
    refine Prod.ext rfl (Subtype.ext ?_)
    exact (lowerThird_snd (back p)).trans (lowerHeight_tan hp)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The lower third of an embedded annulus is a diffeomorphic copy of `Circle × ℝ`. -/
theorem exists_diffeomorph_lowerThird {e : Circle × Icc (0 : ℝ) 1 → M} (he : IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p)) :
    ∃ (U : TopologicalSpace.Opens M) (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U),
      ∀ q, (Ψ q : M) = e (lowerThird q) := by
  let j : Circle × ℝ → M := e ∘ lowerThird
  have hloc : ∀ q, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ j q := fun q => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => (hsm.comp contMDiff_lowerThird) y) ?_
    rw [mfderiv_comp q (hsm.mdifferentiableAt (by simp))
      (contMDiff_lowerThird.mdifferentiableAt (by simp))]
    exact (hbij _).comp (bijective_mfderiv_lowerThird q)
  have hopen : IsOpen (range j) := by
    rw [← image_univ]
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, -, rfl⟩
    obtain ⟨Φ, hΦ, hEq⟩ := hloc q
    refine Filter.mem_of_superset (Φ.open_target.mem_nhds (hEq hΦ ▸ Φ.map_source hΦ)) fun y hy => ?_
    exact ⟨Φ.symm y, trivial, (hEq (Φ.map_target hy)).trans (Φ.right_inv hy)⟩
  let U : TopologicalSpace.Opens M := ⟨range j, hopen⟩
  let r : Circle × ℝ → U := fun q => ⟨j q, mem_range_self q⟩
  have hr : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ r := fun q => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val U (r q)) (hloc q) ?_
    exact IsInducing.subtypeVal.continuousAt_iff.2
      ((hsm.comp contMDiff_lowerThird).continuous.continuousAt)
  refine ⟨U, hr.diffeomorphOfBijective ⟨fun a b h => ?_, ?_⟩, fun q => rfl⟩
  · exact injective_lowerThird (he.injective (congrArg Subtype.val h))
  · rintro ⟨_, q, rfl⟩
    exact ⟨q, rfl⟩

/-- A surface with one boundary circle less an open disc inside its planar points has two
boundary circles. -/
theorem isOfType_compl_disc {A : Type*} [TopologicalSpace A] {g : ℕ} (hA : IsOfType A g 1 0)
    {d : EuclideanSpace ℝ (Fin 2) → A} (hd : IsOpenEmbedding d) :
    IsOfType ↥(d '' ball 0 1)ᶜ g 2 0 := by
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := hA
  obtain rfl := Finset.card_eq_zero.1 hP
  let c : EuclideanSpace ℝ (Fin 2) → standard g := fun v => (e (d v) : standard g)
  have hM : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  -- the new disc is off the old one
  have hoff : ∀ v, c v ∉ D 0 '' closedBall 0 1 := fun v hv => by
    have hpl : IsPlanarAt (e (d v)) :=
      (IsPlanarAt.map (e.isOpenEmbedding.comp hd) ⟨OpenPartialHomeomorph.refl _, trivial⟩ :)
    obtain ⟨w, hw, hwv⟩ := hv
    have hcirc : (e (d v) : standard g) ∈ ⋃ j, D j '' sphere 0 1 := by
      refine mem_iUnion.2 ⟨0, w, mem_sphere_zero_iff_norm.2
        (le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun h => ?_)), hwv⟩
      exact (e (d v)).2 (Or.inl (mem_iUnion.2 ⟨0, w, mem_ball_zero_iff.2 h, hwv⟩))
    exact (not_isPlanarAt_compl_discs_iff D _ hM (fun j => (hD j).continuous)
      (Finset.finite_toSet _) (e (d v))).2 hcirc hpl
  have hcl : IsClosed (D 0 '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image (hD 0).continuous).isClosed
  have hc : IsOpenEmbedding c := by
    refine ⟨IsEmbedding.subtypeVal.comp (e.isEmbedding.comp hd.isEmbedding), ?_⟩
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (e.isOpenEmbedding.comp hd).isOpen_range
    rw [show range c = O ∩ (D 0 '' closedBall 0 1)ᶜ from ?_]
    · exact hO.inter hcl.isOpen_compl
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨hOe.symm.subset ⟨v, rfl⟩, hoff v⟩
    · rintro ⟨hyO, hy⟩
      have hymem : y ∈ ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set _))ᶜ := by
        simp only [Finset.coe_empty, union_empty, mem_compl_iff, mem_iUnion, Fin.exists_fin_one]
        exact fun h => hy (image_mono ball_subset_closedBall h)
      let z : ↥((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set _))ᶜ := ⟨y, hymem⟩
      obtain ⟨v, hv⟩ := hOe.subset (show z ∈ Subtype.val ⁻¹' O from hyO)
      exact ⟨v, congrArg Subtype.val hv⟩
  refine ⟨![D 0, c], ∅, Fin.forall_fin_two.2 ⟨hD 0, hc⟩, ?_, fun j => by simp, rfl, ⟨?_⟩⟩
  · have h01 : Disjoint (D 0 '' closedBall 0 1) (c '' closedBall 0 1) :=
      disjoint_right.2 fun y ⟨v, _, hv⟩ => hv ▸ hoff v
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact h01
    · exact h01.symm
  · have hfwd : ∀ x : ↥(d '' ball 0 1)ᶜ, (e x : standard g) ∈
        ((⋃ j, ![D 0, c] j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set _))ᶜ := by
      rintro x (h | h)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        fin_cases j
        · exact (e x).2 (Or.inl (mem_iUnion.2 ⟨0, hj⟩))
        · obtain ⟨v, hv, hvx⟩ := hj
          exact x.2 ⟨v, hv, e.injective (Subtype.ext hvx)⟩
      · simp at h
    have hold : ∀ y : ↥((⋃ j, ![D 0, c] j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set _))ᶜ,
        (y : standard g) ∈ ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set _))ᶜ :=
      fun y h => y.2 (h.imp (fun h => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        obtain rfl := Subsingleton.elim j 0
        exact mem_iUnion.2 ⟨0, hj⟩) id)
    have hbwd : ∀ y, e.symm ⟨_, hold y⟩ ∈ (d '' ball 0 1)ᶜ := by
      rintro y ⟨v, hv, hvy⟩
      refine y.2 (Or.inl (mem_iUnion.2 ⟨1, v, hv, ?_⟩))
      exact (congrArg (fun a => (e a : standard g)) hvy).trans
        (congrArg Subtype.val (e.apply_symm_apply _))
    exact
    { toFun := fun x => ⟨(e x : standard g), hfwd x⟩
      invFun := fun y => ⟨e.symm ⟨y, hold y⟩, hbwd y⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (congrArg Subtype.val (e.apply_symm_apply ⟨_, hold y⟩) :)
      continuous_toFun := (continuous_subtype_val.comp
        (e.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }

end FiniteTypeFoundations.BandTwist
