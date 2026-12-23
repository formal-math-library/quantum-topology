import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Basic
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.BaseLift
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.CollaredPlane
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.HomologySphere

/-!
# The base of a fibration with meridian fibres about the removed circles

For a Seifert fibration of the complement of the cores of finitely many tubes of the sphere, at
least one, in which the fibres near the cores are the meridians, the base is a plane and there is
one tube.  Every loop of the base is the image of a loop of the complement, which bounds in the
sphere, and a disc may be pushed off the cores because the meridians go to points of the base: so
the base is simply connected, and the tubes are its collars.

## Main results

* `Manifold3.SeifertFibration.simplyConnectedSpace_fibreSpace_of_meridians`: the base is simply
  connected.
* `Manifold3.SeifertFibration.subsingleton_and_nonempty_homeomorph_of_meridians`: there is one
  tube and the base is a plane.
-/

noncomputable section

open Set Topology Metric Function
open Canon

namespace Manifold3

namespace SeifertFibration

variable {U : Set SphereThree} {ι : Type} {g : ι → Circle × ℂ → SphereThree}

/-- The points of tubes off their cores lie off all the cores. -/
private theorem mem_of_ne_zero (hg : ∀ i, IsOpenEmbedding (g i))
    (hd : Pairwise (Disjoint on fun i => range (g i)))
    (hU : U = (⋃ i, range fun w => g i (w, 0))ᶜ) (i : ι) (w : Circle) {z : ℂ} (hz : z ≠ 0) :
    g i (w, z) ∈ U := by
  rw [hU, mem_compl_iff, mem_iUnion]
  rintro ⟨j, w', hw⟩
  obtain rfl : j = i := by
    by_contra hne
    exact disjoint_left.1 (hd hne) ⟨_, hw⟩ ⟨_, rfl⟩
  exact hz (congrArg Prod.snd ((hg j).injective hw)).symm

/-- Every complex number other than zero is turned to its absolute value by the circle. -/
private theorem exists_circle_mul_eq_norm {z : ℂ} (hz : z ≠ 0) :
    ∃ θ : Circle, (θ : ℂ) * z = (‖z‖ : ℂ) :=
  ⟨⟨(‖z‖ : ℂ) / z, mem_sphere_zero_iff_norm.2 (by simp [hz])⟩, div_mul_cancel₀ _ hz⟩

variable (S : SeifertFibration ↥U)

/-- In a meridian shell the fibre of a point is its meridian. -/
private theorem sameFibre_iff_meridian {g : Circle × ℂ → SphereThree}
    (hs : S.HasLinearShell g 0 1 (Ioo 0 2)) {w : Circle} {z : ℂ} (hz : ‖z‖ ∈ Ioo (0 : ℝ) 2)
    (y : SphereThree) : S.SameFibre (g (w, z)) y ↔ ∃ θ : Circle, y = g (w, (θ : ℂ) * z) := by
  simpa using hs w z hz y

/-- The projection of a point of a shell depends on its radius alone. -/
private theorem fibreMk_eq_norm {g : Circle × ℂ → SphereThree}
    (hs : S.HasLinearShell g 0 1 (Ioo 0 2)) {w : Circle} {z : ℂ} (hz : ‖z‖ ∈ Ioo (0 : ℝ) 2)
    (h₁ : g (w, z) ∈ U) (h₂ : g (w, (‖z‖ : ℂ)) ∈ U) :
    S.fibreMk ⟨g (w, z), h₁⟩ = S.fibreMk ⟨g (w, (‖z‖ : ℂ)), h₂⟩ := by
  obtain ⟨θ, hθ⟩ := exists_circle_mul_eq_norm (norm_pos_iff.1 hz.1)
  obtain ⟨_, _, h⟩ := (sameFibre_iff_meridian S hs hz _).2 ⟨θ, by rw [hθ]⟩
  exact S.fibreMk_eq_iff.2 h

variable [Finite ι]

/-- A map of the whole sphere to the base which is the projection on a compact subset of the
complement of the cores. -/
private theorem exists_extension (hg : ∀ i, IsOpenEmbedding (g i))
    (hd : Pairwise (Disjoint on fun i => range (g i)))
    (hU : U = (⋃ i, range fun w => g i (w, 0))ᶜ) (hs : ∀ i, S.HasLinearShell (g i) 0 1 (Ioo 0 2))
    {C : Set SphereThree} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ R : C(SphereThree, Quotient S.fibres), ∀ x : ↥U, (x : SphereThree) ∈ C →
      R x = S.fibreMk x := by
  classical
  have hne : ∀ i w z, z ≠ 0 → g i (w, z) ∈ U := fun i w z h => mem_of_ne_zero hg hd hU i w h
  obtain ⟨ε, hε0, hε1, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ i w (z : ℂ), ‖z‖ ≤ ε → g i (w, z) ∉ C := by
    have h : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ w ∈ (univ : Set Circle), g i (w, z) ∉ C := fun i =>
      isCompact_univ.eventually_forall_of_forall_eventually fun w _ => by
        refine ((hC.isClosed.isOpen_compl.preimage
          ((hg i).continuous.comp continuous_swap)).mem_nhds ?_)
        change g i (w, 0) ∈ Cᶜ
        intro hw
        have := hCU hw
        rw [hU, mem_compl_iff, mem_iUnion] at this
        exact this ⟨i, w, rfl⟩
    obtain ⟨r, hr, hrC⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 h)
    refine ⟨min (r / 2) 1, by positivity, min_le_right _ _, fun i w z hz => ?_⟩
    refine hrC ?_ i w (mem_univ w)
    rw [dist_zero_right]
    linarith [min_le_left (r / 2) 1]
  have hεne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
  have hin : ∀ x : SphereThree,
      (¬ ∃ q : ι × Circle × ℂ, ‖q.2.2‖ < ε ∧ g q.1 q.2 = x) → x ∈ U := by
    intro x hx
    rw [hU, mem_compl_iff, mem_iUnion]
    rintro ⟨i, w, rfl⟩
    exact hx ⟨(i, w, 0), by simpa using hε0, rfl⟩
  let R : SphereThree → Quotient S.fibres := fun x =>
    if h : ∃ q : ι × Circle × ℂ, ‖q.2.2‖ < ε ∧ g q.1 q.2 = x then
      S.fibreMk ⟨g h.choose.1 (h.choose.2.1, (ε : ℂ)), hne _ _ _ hεne⟩
    else S.fibreMk ⟨x, hin x h⟩
  have hmax : ∀ z : ℂ, ((max ‖z‖ ε : ℝ) : ℂ) ≠ 0 := fun z =>
    Complex.ofReal_ne_zero.2 (hε0.trans_le (le_max_right _ _)).ne'
  have hRin : ∀ i w (z : ℂ), ‖z‖ < 2 →
      R (g i (w, z)) = S.fibreMk ⟨g i (w, ((max ‖z‖ ε : ℝ) : ℂ)), hne _ _ _ (hmax z)⟩ := by
    intro i w z hz
    by_cases h : ∃ q : ι × Circle × ℂ, ‖q.2.2‖ < ε ∧ g q.1 q.2 = g i (w, z)
    · simp only [R, dif_pos h]
      obtain ⟨hlt, heq⟩ := h.choose_spec
      have hi : h.choose.1 = i := by
        by_contra hne'
        exact disjoint_left.1 (hd hne') ⟨_, rfl⟩ ⟨_, heq.symm⟩
      rw [hi] at heq
      have hp := (hg i).injective heq
      rw [hp] at hlt
      simp only [hi, hp, max_eq_right hlt.le]
    · simp only [R, dif_neg h]
      have hε : ε ≤ ‖z‖ := not_lt.1 fun hlt => h ⟨(i, w, z), hlt, rfl⟩
      simp only [max_eq_left hε]
      exact fibreMk_eq_norm S (hs i) ⟨hε0.trans_le hε, hz⟩ _ _
  have hclosed : IsClosed (⋃ i, g i '' (univ ×ˢ closedBall 0 ε)) :=
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image (hg i).continuous).isClosed
  refine ⟨⟨R, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x hx => ?_⟩
  · by_cases hx : ∃ i w, ∃ z : ℂ, ‖z‖ < 2 ∧ g i (w, z) = x
    · obtain ⟨i, w, z, hz, rfl⟩ := hx
      rw [← (hg i).continuousAt_iff]
      refine ContinuousAt.congr (f := fun q : Circle × ℂ =>
        S.fibreMk ⟨g i (q.1, ((max ‖q.2‖ ε : ℝ) : ℂ)), hne _ _ _ (hmax q.2)⟩) ?_ ?_
      · exact (S.continuous_fibreMk.comp (((hg i).continuous.comp (continuous_fst.prodMk
          (Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_snd).max
            continuous_const)))).subtype_mk _)).continuousAt
      · filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd)
          (continuous_const (y := (2 : ℝ)))).mem_nhds (show ‖(w, z).2‖ < 2 from hz)] with q hq
        exact (hRin i q.1 q.2 hq).symm
    · have hxO : x ∈ (⋃ i, g i '' (univ ×ˢ closedBall 0 ε))ᶜ := by
        simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
        rintro i ⟨w, z⟩ ⟨-, hz⟩ rfl
        exact hx ⟨i, w, z, by linarith [mem_closedBall_zero_iff.1 hz], rfl⟩
      refine (ContinuousOn.continuousAt ?_ (hclosed.isOpen_compl.mem_nhds hxO))
      have hno : ∀ y ∈ (⋃ i, g i '' (univ ×ˢ closedBall 0 ε))ᶜ,
          ¬ ∃ q : ι × Circle × ℂ, ‖q.2.2‖ < ε ∧ g q.1 q.2 = y := by
        rintro y hy ⟨⟨i, w, z⟩, hz, he⟩
        exact hy (mem_iUnion.2 ⟨i, (w, z), ⟨mem_univ w, mem_closedBall_zero_iff.2 hz.le⟩, he⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      have : (⋃ i, g i '' (univ ×ˢ closedBall 0 ε))ᶜ.domRestrict R =
          fun y => S.fibreMk ⟨y.1, hin y.1 (hno y.1 y.2)⟩ := funext fun y => dif_neg (hno y.1 y.2)
      rw [this]
      exact S.continuous_fibreMk.comp (continuous_subtype_val.subtype_mk _)
  · refine dif_neg ?_
    rintro ⟨⟨i, w, z⟩, hz, he⟩
    exact hεC i w z hz.le (he ▸ hx)

/-- The complement of the cores is open. -/
private theorem isOpen_of_cores (hg : ∀ i, IsOpenEmbedding (g i))
    (hU : U = (⋃ i, range fun w => g i (w, 0))ᶜ) : IsOpen U := by
  rw [hU]
  exact (isClosed_iUnion_of_finite fun i => (isCompact_range
    ((hg i).continuous.comp (continuous_id.prodMk continuous_const))).isClosed).isOpen_compl

/-- **The base of a fibration with meridian fibres about the cores is simply connected.** -/
theorem simplyConnectedSpace_fibreSpace_of_meridians [Nonempty ι]
    (hg : ∀ i, IsOpenEmbedding (g i)) (hd : Pairwise (Disjoint on fun i => range (g i)))
    (hU : U = (⋃ i, range fun w => g i (w, 0))ᶜ)
    (hs : ∀ i, S.HasLinearShell (g i) 0 1 (Ioo 0 2)) :
    SimplyConnectedSpace (Quotient S.fibres) := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hM := boundary_eq_empty_of_isOpen_sphere (isOpen_of_cores hg hU)
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨⟨⟨S.fibreMk ⟨g (Classical.arbitrary ι) (1, 1),
    mem_of_ne_zero hg hd hU _ 1 one_ne_zero⟩⟩, fun a b => ?_⟩, fun b γ => ?_⟩
  · obtain ⟨x, rfl⟩ := S.fibreMk_surjective a
    obtain ⟨y, rfl⟩ := S.fibreMk_surjective b
    obtain ⟨R, hR⟩ := exists_extension S hg hd hU hs (C := {(x : SphereThree), (y : SphereThree)})
      (finite_singleton _ |>.insert _).isCompact (by
        rintro z (rfl | rfl)
        exacts [x.2, y.2])
    exact ⟨((PathConnectedSpace.somePath (x : SphereThree) y).map R.continuous).cast
      (hR x (Or.inl rfl)).symm (hR y (Or.inr rfl)).symm⟩
  · obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    obtain ⟨δ, hδ⟩ := S.exists_loop_lift hM x γ
    obtain ⟨R, hR⟩ := exists_extension S hg hd hU hs
      (C := range fun t => (δ t : SphereThree))
      (isCompact_range (continuous_subtype_val.comp δ.continuous))
      (range_subset_iff.2 fun t => (δ t).2)
    have hx : R (x : SphereThree) = S.fibreMk x := hR x ⟨0, by simp⟩
    have h := ((SimplyConnectedSpace.paths_homotopic (δ.map continuous_subtype_val)
      (Path.refl (x : SphereThree))).map R).pathCast hx.symm hx.symm
    refine hδ.symm.trans ?_
    convert h using 1 <;> refine Path.ext (funext fun t => ?_)
    · exact (hR (δ t) ⟨t, rfl⟩).symm
    · exact hx.symm

/-- **Meridian fibres about the cores: one tube, and the base is a plane.** -/
theorem subsingleton_and_nonempty_homeomorph_of_meridians [Nonempty ι]
    (hg : ∀ i, IsOpenEmbedding (g i)) (hd : Pairwise (Disjoint on fun i => range (g i)))
    (hU : U = (⋃ i, range fun w => g i (w, 0))ᶜ)
    (hs : ∀ i, S.HasLinearShell (g i) 0 1 (Ioo 0 2)) :
    Subsingleton ι ∧ Nonempty (Quotient S.fibres ≃ₜ ℂ) := by
  classical
  have hne : ∀ i w z, z ≠ 0 → g i (w, z) ∈ U := fun i w z h => mem_of_ne_zero hg hd hU i w h
  have hM := boundary_eq_empty_of_isOpen_sphere (isOpen_of_cores hg hU)
  have : T2Space (Quotient S.fibres) := S.t2Space_fibreSpace
  have : SecondCountableTopology (Quotient S.fibres) := S.secondCountableTopology_fibreSpace
  have : SimplyConnectedSpace (Quotient S.fibres) :=
    S.simplyConnectedSpace_fibreSpace_of_meridians hg hd hU hs
  -- radii of the collars
  let σ : ℝ → ℝ := fun t => 1 + t / (1 + |t|)
  let τ : ℝ → ℝ := fun r => (r - 1) / (1 - |r - 1|)
  have hσI : ∀ t, σ t ∈ Ioo (0 : ℝ) 2 := fun t => by
    have h : |t / (1 + |t|)| < 1 := by
      rw [abs_div, abs_of_pos (show 0 < 1 + |t| by positivity),
        div_lt_one (show 0 < 1 + |t| by positivity)]
      linarith
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    constructor <;> simp only [σ] <;> linarith
  have hτσ : ∀ t, τ (σ t) = t := fun t => by
    have hp : 0 < 1 + |t| := by positivity
    simp only [τ, σ, add_sub_cancel_left, abs_div, abs_of_pos hp]
    field_simp
    ring
  have hστ : ∀ r ∈ Ioo (0 : ℝ) 2, σ (τ r) = r := fun r hr => by
    have hp : 0 < 1 - |r - 1| := by
      have := abs_lt.2 (show -1 < r - 1 ∧ r - 1 < 1 by constructor <;> linarith [hr.1, hr.2])
      linarith
    simp only [τ, σ, abs_div, abs_of_pos hp]
    field_simp
    ring
  have hσ : Continuous σ :=
    continuous_const.add (continuous_id.div (by fun_prop) fun t => by positivity)
  have hτ : ContinuousOn τ (Ioo 0 2) := (continuous_id.sub continuous_const).continuousOn.div
    (by fun_prop) fun r hr => by
      have := abs_lt.2 (show -1 < r - 1 ∧ r - 1 < 1 by constructor <;> linarith [hr.1, hr.2])
      linarith
  have hσne : ∀ t, ((σ t : ℝ) : ℂ) ≠ 0 := fun t => Complex.ofReal_ne_zero.2 (hσI t).1.ne'
  have hσnorm : ∀ t, ‖((σ t : ℝ) : ℂ)‖ = σ t := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hσI t).1]
  let c : ι → Circle × ℝ → Quotient S.fibres := fun i p =>
    S.fibreMk ⟨g i (p.1, (σ p.2 : ℂ)), hne _ _ _ (hσne p.2)⟩
  have hcz : ∀ i w (z : ℂ) (hz : ‖z‖ ∈ Ioo (0 : ℝ) 2),
      S.fibreMk ⟨g i (w, z), hne _ _ _ (norm_pos_iff.1 hz.1)⟩ = c i (w, τ ‖z‖) := by
    intro i w z hz
    rw [fibreMk_eq_norm S (hs i) hz _ (hne _ _ _ (Complex.ofReal_ne_zero.2 hz.1.ne'))]
    simp only [c, hστ _ hz]
  have hpre : ∀ (J : Set ℝ) (x : ↥U), S.fibreMk x ∈ ⋃ i, c i '' (univ ×ˢ J) ↔
      ∃ i w, ∃ z : ℂ, ‖z‖ ∈ Ioo (0 : ℝ) 2 ∧ τ ‖z‖ ∈ J ∧ g i (w, z) = x := by
    intro J x
    constructor
    · simp only [mem_iUnion, mem_image]
      rintro ⟨i, ⟨w, t⟩, ⟨-, ht⟩, he⟩
      have hsf : S.SameFibre (g i (w, (σ t : ℂ))) x := ⟨_, x.2, S.fibreMk_eq_iff.1 he⟩
      obtain ⟨θ, hθ⟩ := (sameFibre_iff_meridian S (hs i) (by rw [hσnorm]; exact hσI t) _).1 hsf
      have hn : ‖(θ : ℂ) * (σ t : ℂ)‖ = σ t := by rw [norm_mul, Circle.norm_coe, one_mul, hσnorm]
      exact ⟨i, w, _, by rw [hn]; exact hσI t, by rw [hn, hτσ]; exact ht, hθ.symm⟩
    · rintro ⟨i, w, z, hz, hzJ, he⟩
      refine mem_iUnion.2 ⟨i, (w, τ ‖z‖), ⟨mem_univ w, hzJ⟩, ?_⟩
      rw [← hcz i w z hz]
      exact congrArg S.fibreMk (Subtype.ext he)
  have hcinj : ∀ i j p q, c i p = c j q → i = j ∧ p = q := by
    rintro i j ⟨w, t⟩ ⟨w', t'⟩ he
    have hsf : S.SameFibre (g i (w, (σ t : ℂ))) (g j (w', (σ t' : ℂ))) :=
      ⟨_, _, S.fibreMk_eq_iff.1 he⟩
    obtain ⟨θ, hθ⟩ := (sameFibre_iff_meridian S (hs i) (by rw [hσnorm]; exact hσI t) _).1 hsf
    obtain rfl : i = j := by
      by_contra h
      exact disjoint_left.1 (hd h) ⟨_, hθ.symm⟩ ⟨_, rfl⟩
    have hp := (hg i).injective hθ
    have hn := congrArg (fun q : Circle × ℂ => ‖q.2‖) hp
    simp only [norm_mul, Circle.norm_coe, one_mul, hσnorm] at hn
    exact ⟨rfl, Prod.ext (congrArg Prod.fst hp).symm (by rw [← hτσ t, ← hn, hτσ])⟩
  have hc : ∀ i, IsOpenEmbedding (c i) := by
    intro i
    refine .of_continuous_injective_isOpenMap ?_ (fun p q h => (hcinj i i p q h).2) fun O hO => ?_
    · exact S.continuous_fibreMk.comp (((hg i).continuous.comp (continuous_fst.prodMk
        (Complex.continuous_ofReal.comp (hσ.comp continuous_snd)))).subtype_mk _)
    · set W : Set (Circle × ℂ) := {q | ‖q.2‖ ∈ Ioo (0 : ℝ) 2} ∩
        (fun q => (q.1, τ ‖q.2‖)) ⁻¹' O with hWdef
      have hW : IsOpen W := by
        refine ContinuousOn.isOpen_inter_preimage ?_
          (isOpen_Ioo.preimage (continuous_norm.comp continuous_snd)) hO
        exact continuous_fst.continuousOn.prodMk
          (hτ.comp (continuous_norm.comp continuous_snd).continuousOn fun q hq => hq)
      have himg : c i '' O = S.fibreMk '' (Subtype.val ⁻¹' (g i '' W)) := by
        ext b
        constructor
        · rintro ⟨⟨w, t⟩, hp, rfl⟩
          refine ⟨_, ⟨(w, (σ t : ℂ)), ⟨?_, ?_⟩, rfl⟩, rfl⟩
          · change ‖((σ t : ℝ) : ℂ)‖ ∈ Ioo (0 : ℝ) 2
            rw [hσnorm]; exact hσI t
          · change (w, τ ‖((σ t : ℝ) : ℂ)‖) ∈ O
            rwa [hσnorm, hτσ]
        · rintro ⟨x, ⟨⟨w, z⟩, ⟨hz, hzO⟩, he⟩, rfl⟩
          refine ⟨(w, τ ‖z‖), hzO, ?_⟩
          rw [← hcz i w z hz]
          exact congrArg S.fibreMk (Subtype.ext he)
      rw [himg]
      exact S.isOpenMap_fibreMk _
        (((hg i).isOpenMap _ hW).preimage continuous_subtype_val)
  have hmono : StrictMono σ := fun s t hst => by
    have hps : 0 < 1 + |s| := by positivity
    have hpt : 0 < 1 + |t| := by positivity
    simp only [σ, add_lt_add_iff_left, div_lt_div_iff₀ hps hpt]
    rcases abs_cases s with ⟨es, hs'⟩ | ⟨es, hs'⟩ <;>
      rcases abs_cases t with ⟨et, ht'⟩ | ⟨et, ht'⟩ <;> rw [es, et] <;> nlinarith
  have hσ0 : σ 0 = 1 := by simp [σ]
  refine subsingleton_and_nonempty_homeomorph_of_collars (S.exists_plane_chart hM) hc
    (fun i j hij => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
      hij (hcinj i j p q (hp.trans hq.symm)).1) (fun a => ?_) ?_
  · set A := ⋃ i, g i '' (univ ×ˢ closedBall 0 (σ a))
    have hA : IsClosed A := isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image (hg i).continuous).isClosed
    have hiff : ∀ x : ↥U, S.fibreMk x ∈ (⋃ i, c i '' (univ ×ˢ Iic a))ᶜ ↔ (x : SphereThree) ∉ A := by
      intro x
      rw [mem_compl_iff, hpre]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨i, w, z, hz, hzJ, he⟩
        refine mem_iUnion.2 ⟨i, (w, z), ⟨mem_univ w, mem_closedBall_zero_iff.2 ?_⟩, he⟩
        rw [← hστ _ hz]
        exact hmono.monotone hzJ
      · simp only [A, mem_iUnion, mem_image]
        rintro ⟨i, ⟨w, z⟩, ⟨-, hz⟩, he⟩
        have hz0 : z ≠ 0 := fun h => by
          have := x.2
          rw [← he, h, hU, mem_compl_iff, mem_iUnion] at this
          exact this ⟨i, w, rfl⟩
        have hle := mem_closedBall_zero_iff.1 hz
        have hI : ‖z‖ ∈ Ioo (0 : ℝ) 2 := ⟨norm_pos_iff.2 hz0, hle.trans_lt (hσI a).2⟩
        exact ⟨i, w, z, hI, hmono.le_iff_le.1 (by rw [hστ _ hI]; exact hle), he⟩
    have h : (⋃ i, c i '' (univ ×ˢ Iic a))ᶜ = S.fibreMk '' {x | (x : SphereThree) ∉ A} := by
      refine Subset.antisymm (fun b hb => ?_) (image_subset_iff.2 fun x hx => (hiff x).2 hx)
      obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
      exact ⟨x, (hiff x).1 hb, rfl⟩
    rw [← isOpen_compl_iff, h]
    exact S.isOpenMap_fibreMk _ (hA.isOpen_compl.preimage continuous_subtype_val)
  · set A := ⋃ i, g i '' (univ ×ˢ ball (0 : ℂ) 1)
    have hiff : ∀ x : ↥U, S.fibreMk x ∈ (⋃ i, c i '' (univ ×ˢ Iio 0))ᶜ ↔ (x : SphereThree) ∉ A := by
      intro x
      rw [mem_compl_iff, hpre]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨i, w, z, hz, hzJ, he⟩
        refine mem_iUnion.2 ⟨i, (w, z), ⟨mem_univ w, mem_ball_zero_iff.2 ?_⟩, he⟩
        rw [← hστ _ hz, ← hσ0]
        exact hmono hzJ
      · simp only [A, mem_iUnion, mem_image]
        rintro ⟨i, ⟨w, z⟩, ⟨-, hz⟩, he⟩
        have hz0 : z ≠ 0 := fun h => by
          have := x.2
          rw [← he, h, hU, mem_compl_iff, mem_iUnion] at this
          exact this ⟨i, w, rfl⟩
        have hlt := mem_ball_zero_iff.1 hz
        have hI : ‖z‖ ∈ Ioo (0 : ℝ) 2 := ⟨norm_pos_iff.2 hz0, by linarith⟩
        exact ⟨i, w, z, hI, hmono.lt_iff_lt.1 (by rw [hστ _ hI, hσ0]; exact hlt), he⟩
    have h : (⋃ i, c i '' (univ ×ˢ Iio 0))ᶜ = S.fibreMk '' {x | (x : SphereThree) ∉ A} := by
      refine Subset.antisymm (fun b hb => ?_) (image_subset_iff.2 fun x hx => (hiff x).2 hx)
      obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
      exact ⟨x, (hiff x).1 hb, rfl⟩
    rw [h]
    refine IsCompact.image ?_ S.continuous_fibreMk
    rw [Subtype.isCompact_iff]
    have hsub : Aᶜ ⊆ U := by
      intro y hy
      rw [hU, mem_compl_iff, mem_iUnion]
      rintro ⟨i, w, rfl⟩
      exact hy (mem_iUnion.2 ⟨i, (w, 0), ⟨mem_univ w, mem_ball_self one_pos⟩, rfl⟩)
    rw [show Subtype.val '' {x : ↥U | (x : SphereThree) ∉ A} = Aᶜ from
      Subset.antisymm (image_subset_iff.2 fun x hx => hx) fun y hy => ⟨⟨y, hsub hy⟩, hy, rfl⟩]
    exact (isOpen_iUnion fun i =>
      (hg i).isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl.isCompact

end SeifertFibration

end Manifold3

end
