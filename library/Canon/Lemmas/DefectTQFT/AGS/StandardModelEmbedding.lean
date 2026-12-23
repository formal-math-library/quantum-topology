import Canon.DefectTQFT.AGS.FatGraph
import Canon.Lemmas.DefectTQFT.AGS.BandCoordinatesRange
import Canon.Lemmas.Surface.PeripheralAroundChart
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Surface.StandardSmooth

/-!
# The surface of the standard pattern in the standard closed surface

The surface of the pattern of `g` punctured tori is the standard closed surface of genus `g` less
a closed disc, the boundary chain of the disc with crossed bands going onto the rim of the disc,
and the disc can be parametrised so that a given compact set of the surface stays away from its
multiple of radius `3`.

## Main results

* `DefectTQFT.AGS.exists_standardModel`: the embedding.
* `DefectTQFT.AGS.isOpenEmbedding_of_injective`: invariance of domain for maps of this surface.
-/

open Set Function Metric Topology FactorizationHomology
open scoped unitInterval

noncomputable section

namespace DefectTQFT.AGS

open Surface.BandModel

variable {g : ℕ}

/-- The surface of a gluing pattern is planar at every point. -/
theorem isPlanarAt_carrier {n : ℕ} (P : Surface.GluingPattern n)
    (m : GluingPattern.Carrier.{0} P) : Surface.IsPlanarAt m := by
  have h : IsLocalHomeomorph
      ((planeHomeomorph.symm : Orthant ∅ → EuclideanSpace ℝ (Fin 2)) ∘ GluingPattern.proj.{0} P) :=
    planeHomeomorph.symm.isLocalHomeomorph.comp (GluingPattern.isLocalHomeomorph_proj P)
  obtain ⟨e, he, -⟩ := h m
  exact ⟨e, he⟩

/-- **Invariance of domain** for a continuous injective map of the surface of a gluing pattern
into a space all of whose points are planar. -/
theorem isOpenEmbedding_of_injective {n : ℕ} {P : Surface.GluingPattern n} {M : Type*}
    [TopologicalSpace M] (hM : ∀ x : M, Surface.IsPlanarAt x)
    {f : GluingPattern.Carrier.{0} P → M} (hc : Continuous f) (hi : Injective f) :
    IsOpenEmbedding f := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi fun O hO => ?_
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨φ, hφ, hφ0⟩ := (isPlanarAt_carrier P m).exists_isOpenEmbedding
  let κ : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hE := Surface.isOpenEmbedding_of_injective_of_isPlanarAt hM
    (E := f ∘ φ ∘ κ) (hc.comp (hφ.continuous.comp κ.continuous))
    (hi.comp (hφ.injective.comp κ.injective))
  refine Filter.mem_of_superset ((hE.isOpenMap _ (hO.preimage (hφ.continuous.comp
    κ.continuous))).mem_nhds ⟨κ.symm 0, ?_, ?_⟩) ?_
  · show φ (κ (κ.symm 0)) ∈ O
    rw [κ.apply_symm_apply, hφ0]
    exact hm
  · show f (φ (κ (κ.symm 0))) = f m
    rw [κ.apply_symm_apply, hφ0]
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨φ (κ z), hz, rfl⟩

/-- The radial map of the plane that is the identity on the closed unit disc and multiplies the
distance from it by `c`. -/
def radialScale (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 + c * (max ‖v‖ 1 - 1)) / max ‖v‖ 1) • v

theorem radialScale_of_le {c : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (h : ‖v‖ ≤ 1) : radialScale c v = v := by
  simp [radialScale, max_eq_right h]

theorem norm_radialScale {c : ℝ} (hc : 0 < c) {v : EuclideanSpace ℝ (Fin 2)} (h : 1 ≤ ‖v‖) :
    ‖radialScale c v‖ = 1 + c * (‖v‖ - 1) := by
  have h1 : 0 ≤ 1 + c * (‖v‖ - 1) := by nlinarith
  rw [radialScale, norm_smul, max_eq_left h, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg h1 (by linarith)), div_mul_cancel₀ _ (by linarith)]

theorem radialScale_inverse {c d : ℝ} (hc : 0 < c) (h : c * d = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    radialScale d (radialScale c v) = v := by
  rcases le_total ‖v‖ 1 with hv | hv
  · rw [radialScale_of_le hv, radialScale_of_le hv]
  · have hn := norm_radialScale hc hv
    have h1 : 1 ≤ ‖radialScale c v‖ := by rw [hn]; nlinarith
    rw [radialScale, max_eq_left h1, hn, radialScale, max_eq_left hv, smul_smul]
    convert one_smul ℝ v using 2
    have h2 : 1 + d * (1 + c * (‖v‖ - 1) - 1) = ‖v‖ := by linear_combination (‖v‖ - 1) * h
    rw [h2]
    have h3 : 1 + c * (‖v‖ - 1) ≠ 0 := by nlinarith
    have h4 : ‖v‖ ≠ 0 := by linarith
    field_simp

theorem continuous_radialScale (c : ℝ) : Continuous (radialScale c) := by
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => max ‖v‖ 1 :=
      continuous_norm.max continuous_const
  exact ((continuous_const.add (continuous_const.mul (h1.sub continuous_const))).div h1
    fun v => ne_of_gt (lt_of_lt_of_le one_pos (le_max_right _ _))).smul continuous_id

/-- The radial map as a homeomorphism. -/
def radialScaleHomeomorph (c : ℝ) (hc : 0 < c) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := radialScale c
  invFun := radialScale c⁻¹
  left_inv := radialScale_inverse hc (mul_inv_cancel₀ hc.ne')
  right_inv := radialScale_inverse (inv_pos.2 hc) (inv_mul_cancel₀ hc.ne')
  continuous_toFun := continuous_radialScale c
  continuous_invFun := continuous_radialScale c⁻¹

/-- **The closed model.** The surface of the standard pattern of genus `g ≥ 1` is the complement
of a closed disc in the standard surface, through the disc with crossed bands, the chain of the
model going onto the rim, and a given compact set stays off the disc of radius `3`. -/
theorem exists_standardModel (hg : 0 < g) {K : Set (GluingPattern.Carrier.{0} (standardPattern g))}
    (hK : IsCompact K) :
    ∃ (D : EuclideanSpace ℝ (Fin 2) → Surface.standard g) (H : C(↥(carrier g), Surface.standard g))
      (J : C(GluingPattern.Carrier.{0} (standardPattern g), Surface.standard g)),
      IsOpenEmbedding D ∧ IsEmbedding H ∧ range H = (D '' ball 0 1)ᶜ ∧
      (∀ (i : ℕ) (hi : i < (chain g).length) (s : I) (hs : (chain g)[i] s ∈ carrier g),
        H ⟨(chain g)[i] s, hs⟩ = D (Surface.circlePlane
          (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / (chain g).length)))) ∧
      IsOpenEmbedding J ∧ range J = (D '' closedBall 0 1)ᶜ ∧
      (∀ m (h : modelMap g m ∈ carrier g), J m = H ⟨modelMap g m, h⟩) ∧
      ∀ m ∈ K, J m ∉ D '' closedBall 0 3 := by
  classical
  have hM := isMarked_carrier hg
  obtain ⟨D, H, hD, -, hH⟩ := hM.exists_homeomorph_compl_discs
  have hset : (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = D 0 '' ball 0 1 := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rwa [show j = 0 from Fin.ext (by omega)] at hj
    · exact fun h => ⟨0, h⟩
  let Hι : C(↥(carrier g), Surface.standard g) := ⟨fun a => (H a : Surface.standard g), by fun_prop⟩
  have hHe : IsEmbedding Hι := IsEmbedding.subtypeVal.comp H.isEmbedding
  have hHr : range Hι = (D 0 '' ball 0 1)ᶜ := by
    rw [← hset]
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact (H a).2
    · exact fun hx => ⟨H.symm ⟨x, hx⟩, by simp [Hι]⟩
  have hN : 0 < (chain g).length := by
    have := hM.isClosedChain.two_le
    omega
  -- the chain is the rim
  have hrim : ∀ a : ↥(carrier g), (a : ℂ × ℝ) ∈ (⋃ c ∈ chain g, range c) ↔
      Hι a ∈ D 0 '' sphere 0 1 := by
    intro a
    constructor
    · intro ha
      obtain ⟨c, hc, s, hs⟩ := mem_iUnion₂.1 ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hmem : (chain g)[i] s ∈ carrier g := hs ▸ a.2
      obtain rfl : (⟨(chain g)[i] s, hmem⟩ : ↥(carrier g)) = a := Subtype.ext hs
      exact ⟨_, mem_sphere_zero_iff_norm.2 (Surface.norm_circlePlane _), (hH i hi s hmem).symm⟩
    · rintro ⟨v, hv, hva⟩
      obtain ⟨z, rfl⟩ : ∃ z : Circle, Surface.circlePlane z = v := by
        refine ⟨⟨⟨v 0, v 1⟩, ?_⟩, ?_⟩
        · have h := mem_sphere_zero_iff_norm.1 hv
          rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
          simp only [Real.norm_eq_abs, sq_abs] at h
          refine mem_sphere_zero_iff_norm.2 ?_
          rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
          linarith [h]
        · ext k
          fin_cases k <;> rfl
      obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi), Circle.exp θ = z := by
        refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg z), ?_, ?_⟩
        · simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg z)
        · rw [toIcoMod, zsmul_eq_mul]
          refine (Circle.exp_eq_exp.2
            ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg z), ?_⟩).trans (Circle.exp_arg z)
          push_cast
          ring
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = θ / (2 * Real.pi) * (chain g).length := ⟨_, rfl⟩
      have hu0 : 0 ≤ u := by
        rw [hu]
        exact mul_nonneg (div_nonneg hθ.1 Real.two_pi_pos.le) (by positivity)
      have hu1 : u < (chain g).length := by
        rw [hu]
        exact mul_lt_of_lt_one_left (by exact_mod_cast hN)
          ((div_lt_one Real.two_pi_pos).2 hθ.2)
      obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌊u⌋₊ := ⟨_, rfl⟩
      have hi1 : (i : ℝ) ≤ u := hi ▸ Nat.floor_le hu0
      have hi2 : u < i + 1 := hi ▸ Nat.lt_floor_add_one u
      have hil : i < (chain g).length := by exact_mod_cast lt_of_le_of_lt hi1 hu1
      let s : I := ⟨u - i, by linarith, by linarith⟩
      have hs : (chain g)[i] s ∈ carrier g := hM.subset _ (List.getElem_mem hil) ⟨s, rfl⟩
      have he : Hι ⟨(chain g)[i] s, hs⟩ = Hι a := by
        rw [← hva]
        refine (hH i hil s hs).trans ?_
        congr 3
        show 2 * Real.pi * ((i : ℝ) + (u - i)) / _ = θ
        rw [add_sub_cancel, hu]
        have : ((chain g).length : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp
      rw [← hHe.injective he]
      exact mem_iUnion₂.2 ⟨_, List.getElem_mem hil, s, rfl⟩
  have hmem : ∀ m, modelMap g m ∈ carrier g := fun m =>
    ((range_modelMap hg).subset ⟨m, rfl⟩).1
  let J : C(GluingPattern.Carrier.{0} (standardPattern g), Surface.standard g) :=
    ⟨fun m => Hι ⟨modelMap g m, hmem m⟩,
      Hι.continuous.comp ((continuous_modelMap hg).subtype_mk _)⟩
  have hJi : Injective J := fun a b h =>
    injective_modelMap hg (congrArg Subtype.val (hHe.injective h))
  have hJr : range J = (D 0 '' closedBall 0 1)ᶜ := by
    rw [← ball_union_sphere, image_union, compl_union]
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨hHr.subset ⟨_, rfl⟩, fun h =>
        ((range_modelMap hg).subset ⟨m, rfl⟩).2 ((hrim ⟨_, hmem m⟩).2 h)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ := hHr.superset h1
      obtain ⟨m, hm⟩ := (range_modelMap hg).superset
        (show (a : ℂ × ℝ) ∈ carrier g \ _ from ⟨a.2, fun h => h2 ((hrim a).1 h)⟩)
      exact ⟨m, congrArg Hι (Subtype.ext hm)⟩
  have hJ : IsOpenEmbedding J := isOpenEmbedding_of_injective
    (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩) J.continuous hJi
  -- squeeze the plane towards the unit disc
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > 0, ∀ m ∈ K, J m ∉ D 0 '' closedBall 0 (1 + ε) := by
    by_contra hcon
    push Not at hcon
    have hne : ∀ n : ℕ, ((J '' K) ∩ D 0 '' closedBall 0 (1 + 1 / ((n : ℝ) + 1))).Nonempty := by
      intro n
      obtain ⟨m, hm, hmD⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨J m, ⟨m, hm, rfl⟩, hmD⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n : ℕ => (J '' K) ∩ D 0 '' closedBall 0 (1 + 1 / ((n : ℝ) + 1)))
      (fun n => inter_subset_inter_right _ (image_mono (closedBall_subset_closedBall (by
        push_cast
        gcongr
        linarith))))
      hne ((hK.image J.continuous).inter_right
        ((isCompact_closedBall _ _).image (hD 0).continuous).isClosed)
      fun n => (hK.image J.continuous).isClosed.inter
        ((isCompact_closedBall _ _).image (hD 0).continuous).isClosed
    rw [mem_iInter] at hx
    obtain ⟨v, -, hv⟩ := (hx 0).2
    have hv1 : ‖v‖ ≤ 1 := by
      by_contra h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 h))
      obtain ⟨w, hw, hwx⟩ := (hx n).2
      obtain rfl := (hD 0).injective (hwx.trans hv.symm)
      linarith [mem_closedBall_zero_iff.1 hw]
    obtain ⟨m, -, hm⟩ := (hx 0).1
    exact (hJr.subset ⟨m, rfl⟩ : J m ∈ _) ⟨v, mem_closedBall_zero_iff.2 hv1, hv.trans hm.symm⟩
  let h := radialScaleHomeomorph (ε / 2) (by linarith)
  have h_le : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 → h v = v := fun v hv => radialScale_of_le hv
  have h_ball : ∀ S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (fun v => D 0 (h v)) '' S = D 0 '' S := fun S hS =>
    image_congr fun v hv => by rw [h_le v (mem_closedBall_zero_iff.1 (hS hv))]
  refine ⟨fun v => D 0 (h v), Hι, J, (hD 0).comp h.isOpenEmbedding, hHe, ?_, ?_, hJ, ?_,
    fun m hm => rfl, ?_⟩
  · rw [h_ball _ ball_subset_closedBall, hHr]
  · intro i hi s hs
    show _ = D 0 (h _)
    rw [h_le _ (Surface.norm_circlePlane _).le]
    exact hH i hi s hs
  · rw [h_ball _ Subset.rfl, hJr]
  · rintro m hm ⟨v, hv, hvm⟩
    refine hεK m hm ⟨h v, mem_closedBall_zero_iff.2 ?_, hvm⟩
    rcases le_total ‖v‖ 1 with hv1 | hv1
    · rw [h_le v hv1]
      linarith
    · show ‖radialScale (ε / 2) v‖ ≤ _
      rw [norm_radialScale (by linarith) hv1]
      have := mem_closedBall_zero_iff.1 hv
      nlinarith

end DefectTQFT.AGS
