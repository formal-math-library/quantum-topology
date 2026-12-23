/-
The Seifert fibration of the complement of an unknot by meridians.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Basic
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.RegularBand
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Other.Proofs.Lemmas.Knot.TorusKnotGroup
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.SeifertFibration

/-!
# The meridian model

If the complement of the core of a tube is fibred by circles, all regular, over a plane, and the
fibres near the core are the meridians of the tube, then a homeomorphism of the sphere carries the
core to the circle `z₁ = 0` and the fibres to the circles on which `z₂` is constant.

* `Manifold3.SeifertFibration.exists_meridianModel`: the model.
-/

open Set Metric Topology
open Canon.SphereThree

namespace Manifold3

namespace SeifertFibration

/-- Two continuous surjections of one compact space onto Hausdorff spaces with the same point
inverses differ by a homeomorphism of their images. -/
theorem exists_homeomorph_comp_eq {K X Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {f : K → X} {g : K → Y}
    (hf : Continuous f) (hg : Continuous g) (hfs : Function.Surjective f)
    (hgs : Function.Surjective g) (h : ∀ u v, f u = f v ↔ g u = g v) :
    ∃ φ : X ≃ₜ Y, ∀ u, φ (f u) = g u := by
  obtain ⟨s, hs⟩ := hfs.hasRightInverse
  obtain ⟨s', hs'⟩ := hgs.hasRightInverse
  have hφ : ∀ u, g (s (f u)) = g u := fun u => (h _ _).1 (hs (f u))
  have hψ : ∀ u, f (s' (g u)) = f u := fun u => (h _ _).2 (hs' (g u))
  refine ⟨
    { toFun := fun x => g (s x)
      invFun := fun y => f (s' y)
      left_inv := fun x => (hψ (s x)).trans (hs x)
      right_inv := fun y => (hφ (s' y)).trans (hs' y)
      continuous_toFun := ?_
      continuous_invFun := ?_ }, hφ⟩
  · rw [((hf.isClosedMap).isQuotientMap hf hfs).continuous_iff]
    exact hg.congr fun u => (hφ u).symm
  · rw [((hg.isClosedMap).isQuotientMap hg hgs).continuous_iff]
    exact hf.congr fun u => (hψ u).symm

/-- A compact subset of the plane that contains the unit circle, has a connected complement and
has every point off the circle in its interior is the closed unit disc. -/
theorem eq_closedBall_of_isConnected_compl {K : Set ℂ} (hK : IsCompact K)
    (hs : sphere 0 1 ⊆ K) (hc : IsConnected Kᶜ) (hint : ∀ y ∈ K, ‖y‖ ≠ 1 → K ∈ 𝓝 y) :
    K = closedBall 0 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hfar : ((max R 1 + 1 : ℝ) : ℂ) ∉ K := fun hmem => by
    have := mem_closedBall_zero_iff.1 (hR hmem)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    linarith [le_max_left R 1]
  have hfar1 : 1 < ‖((max R 1 + 1 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_right R 1]
  have hout : IsConnected {y : ℂ | 1 < ‖y‖} := by
    have : {y : ℂ | 1 < ‖y‖} =
        (fun u : Circle × ℝ => ((u.2 : ℝ) : ℂ) * (u.1 : ℂ)) '' (univ ×ˢ Ioi 1) := by
      ext y
      constructor
      · intro hy
        have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (by linarith [mem_ofPred.1 hy] : ‖y‖ ≠ 0)
        refine ⟨(⟨y / (‖y‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hy0])⟩, ‖y‖),
          ⟨trivial, hy⟩, ?_⟩
        change ((‖y‖ : ℝ) : ℂ) * (y / (‖y‖ : ℂ)) = y
        rw [mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 hy0)]
      · rintro ⟨⟨w, r⟩, ⟨-, hr⟩, rfl⟩
        change 1 < ‖((r : ℝ) : ℂ) * (w : ℂ)‖
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (zero_le_one.trans (le_of_lt hr))]
        exact hr
    rw [this]
    exact (isConnected_univ.prod isConnected_Ioi).image _ (by fun_prop)
  refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
  · rw [mem_closedBall_zero_iff]
    by_contra hlt
    obtain ⟨y, -, hy₁, hy₂⟩ := hout.isPreconnected (interior K) Kᶜ isOpen_interior
      hK.isClosed.isOpen_compl (fun y hy => by
        by_cases hyK : y ∈ K
        · exact Or.inl (mem_interior_iff_mem_nhds.2 (hint y hyK (ne_of_gt hy)))
        · exact Or.inr hyK)
      ⟨z, not_le.1 hlt, mem_interior_iff_mem_nhds.2 (hint z hz (fun h => hlt h.le))⟩
      ⟨_, hfar1, hfar⟩
    exact hy₂ (interior_subset hy₁)
  · by_contra hnot
    obtain ⟨y, hy, hy1⟩ := hc.isPreconnected.intermediate_value hnot hfar
      continuous_norm.continuousOn ⟨mem_closedBall_zero_iff.1 hz, hfar1.le⟩
    exact hy (hs (mem_sphere_zero_iff_norm.2 hy1))

variable {U : Set Canon.SphereThree} {g : Circle × ℂ → Canon.SphereThree}

/-- **The meridian model.**  If the complement of the core of a tube is fibred over the plane
without exceptional fibres and the fibres near the core are meridians, a homeomorphism of the
sphere carries the core to the circle `z₁ = 0` and every fibre to a circle on which `z₂` is
constant. -/
theorem exists_meridianModel (hg : IsOpenEmbedding g) (hU : U = (range fun w => g (w, 0))ᶜ)
    (S : SeifertFibration ↥U) (hshell : S.HasLinearShell g 0 1 (Ioo 0 2))
    (hreg : ∀ x, S.fibreMk x ∈ S.regularPart) (hbase : Nonempty (Quotient S.fibres ≃ₜ ℂ)) :
    ∃ h : Canon.SphereThree ≃ₜ Canon.SphereThree,
      h '' range (fun w => g (w, 0)) = {y | firstCoord y = 0} ∧
      ∀ x ∈ U, ∀ y, S.SameFibre x y ↔ (y ∈ U ∧ secondCoord (h y) = secondCoord (h x)) := by
  obtain ⟨Ψ₀⟩ := hbase
  have : T2Space (Quotient S.fibres) := S.t2Space_fibreSpace
  have hgU : ∀ w z, g (w, z) ∈ U ↔ z ≠ 0 := fun w z => by
    rw [hU]
    refine ⟨fun h hz => h ⟨w, by rw [hz]⟩, ?_⟩
    rintro hz ⟨w', hw'⟩
    exact hz (congrArg Prod.snd (hg.injective hw')).symm
  -- the fibres in the tube
  have htube : ∀ w z, z ≠ 0 → ‖z‖ < 2 → ∀ y, S.SameFibre (g (w, z)) y →
      ∃ z', ‖z'‖ = ‖z‖ ∧ y = g (w, z') := fun w z hz hz2 y h => by
    obtain ⟨θ, rfl⟩ := (hshell w z ⟨norm_pos_iff.2 hz, hz2⟩ y).1 h
    refine ⟨((θ ^ (1 : ℤ) : Circle) : ℂ) * z, ?_, by rw [zpow_zero, one_mul]⟩
    rw [norm_mul, Circle.norm_coe, one_mul]
  have hsame : ∀ w z z', z ≠ 0 → ‖z‖ < 2 → ‖z'‖ = ‖z‖ → S.SameFibre (g (w, z)) (g (w, z')) :=
    fun w z z' hz hz2 hzz' => by
    obtain ⟨θ, hθ⟩ : ∃ θ : Circle, (θ : ℂ) = z' / z :=
      ⟨⟨z' / z, mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, hzz', div_self (norm_ne_zero_iff.2 hz)])⟩, rfl⟩
    refine (hshell w z ⟨norm_pos_iff.2 hz, hz2⟩ _).2 ⟨θ, ?_⟩
    rw [zpow_zero, one_mul, zpow_one, hθ, div_mul_cancel₀ _ hz]
  have hsameMk : ∀ x y : ↥U, S.fibreMk x = S.fibreMk y ↔ S.SameFibre x.1 y.1 := fun x y =>
    ⟨fun h => ⟨x.2, y.2, S.fibreMk_eq_iff.1 h⟩, fun h => S.fibreMk_eq_iff.2 h.2.2⟩
  -- the open tube and the rest
  let T₀ : Set Canon.SphereThree := g '' (univ ×ˢ ball 0 1)
  have hT₀ : IsOpen T₀ := hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hT₀mem : ∀ w z, g (w, z) ∈ T₀ ↔ ‖z‖ < 1 := fun w z => by
    rw [show g (w, z) ∈ T₀ ↔ (w, z) ∈ (univ : Set Circle) ×ˢ ball (0 : ℂ) 1 from
      hg.injective.mem_set_image]
    simp
  have hsat : ∀ x y, x ∈ T₀ → S.SameFibre x y → y ∈ T₀ := by
    rintro _ y ⟨⟨w, z⟩, ⟨-, hz⟩, rfl⟩ h
    rw [mem_ball_zero_iff] at hz
    obtain ⟨z', hz', rfl⟩ := htube w z ((hgU w z).1 h.1) (hz.trans one_lt_two) y h
    exact (hT₀mem _ _).2 (hz' ▸ hz)
  have houtU : T₀ᶜ ⊆ U := fun x hx => by
    rw [hU]
    rintro ⟨w, rfl⟩
    exact hx ((hT₀mem w 0).2 (by simp))
  -- the base of the rest is a closed disc
  let b : Circle → Quotient S.fibres := fun w =>
    S.fibreMk ⟨g (w, 1), (hgU w 1).2 one_ne_zero⟩
  have hbc : Continuous b := S.continuous_fibreMk.comp
    (Continuous.subtype_mk (hg.continuous.comp (Continuous.prodMk_left 1)) _)
  have hbinj : Function.Injective b := fun w w' h => by
    obtain ⟨z', -, hz'⟩ := htube w 1 one_ne_zero (by simp) _ ((hsameMk _ _).1 h)
    exact (congrArg Prod.fst (hg.injective hz')).symm
  let γ : Circle → ℂ := fun w => Ψ₀ (b w)
  have hγc : Continuous γ := Ψ₀.continuous.comp hbc
  have hγi : Function.Injective γ := Ψ₀.injective.comp hbinj
  have hJ : Jordan.IsJordanCurve (range γ) := ⟨γ, hγc, hγi, rfl⟩
  have hJ' : Jordan.IsJordanCurve (range fun w : Circle => (w : ℂ)) :=
    ⟨_, continuous_subtype_val, Subtype.val_injective, rfl⟩
  have hγinv : ∀ w, ((Function.invFun γ (γ w) : Circle) : ℂ) = (w : ℂ) := fun w => by
    rw [Function.leftInverse_invFun hγi w]
  obtain ⟨G, hG⟩ := Jordan.exists_homeomorph_plane (h₀ := fun z => (Function.invFun γ z : Circle))
    hJ hJ'
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      have hemb : IsEmbedding γ := (hγc.isClosedEmbedding hγi).isEmbedding
      refine (continuous_subtype_val.comp hemb.toHomeomorph.symm.continuous).congr fun z => ?_
      obtain ⟨w, hw⟩ := z.2
      change ((hemb.toHomeomorph.symm z : Circle) : ℂ) = _
      rw [show z = hemb.toHomeomorph w from Subtype.ext hw.symm,
        hemb.toHomeomorph.symm_apply_apply]
      exact (hγinv w).symm)
    (by
      rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ h
      have h' : (w : ℂ) = w' := by simpa [hγinv] using h
      rw [Subtype.ext h'])
    (by
      ext z
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨w, (hγinv w).symm⟩
      · rintro ⟨w, rfl⟩
        exact ⟨γ w, mem_range_self w, hγinv w⟩)
  let H : Quotient S.fibres ≃ₜ ℂ := Ψ₀.trans G
  have hHb : ∀ w, H (b w) = (w : ℂ) := fun w => (hG (mem_range_self w)).trans (hγinv w)
  let K₁ : Set (Quotient S.fibres) := S.fibreMk '' {x | x.1 ∉ T₀}
  have hK₁mem : ∀ x : ↥U, S.fibreMk x ∈ K₁ ↔ x.1 ∉ T₀ := fun x => by
    refine ⟨?_, fun h => mem_image_of_mem _ h⟩
    rintro ⟨y, hy, hxy⟩ hxT
    exact hy (hsat _ _ hxT ((hsameMk y x).1 hxy).symm)
  have hoc : IsCompact {x : ↥U | x.1 ∉ T₀} := by
    rw [Subtype.isCompact_iff]
    convert hT₀.isClosed_compl.isCompact using 1
    exact Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      fun x hx => ⟨⟨x, houtU hx⟩, hx, rfl⟩
  have hK₁ : IsCompact K₁ := hoc.image S.continuous_fibreMk
  have hC : IsConnected (K₁ᶜ) := by
    let P : Circle × Ioo (0 : ℝ) 1 → Quotient S.fibres := fun u =>
      S.fibreMk ⟨g (u.1, ((u.2 : ℝ) : ℂ)), (hgU _ _).2 (by
        exact_mod_cast (u.2.2.1).ne')⟩
    have hP : K₁ᶜ = range P := by
      ext y
      obtain ⟨x, rfl⟩ := S.fibreMk_surjective y
      rw [mem_compl_iff, hK₁mem, not_not]
      constructor
      · intro hx
        obtain ⟨⟨w, z⟩, ⟨-, hz⟩, hgx⟩ := hx
        rw [mem_ball_zero_iff] at hz
        have hz0 : z ≠ 0 := (hgU w z).1 (by rw [hgx]; exact x.2)
        refine ⟨(w, ⟨‖z‖, norm_pos_iff.2 hz0, hz⟩), ((hsameMk _ _).2 ?_).symm⟩
        change S.SameFibre x.1 (g (w, ((‖z‖ : ℝ) : ℂ)))
        rw [← hgx]
        exact hsame w z _ hz0 (hz.trans one_lt_two) (by simp)
      · rintro ⟨u, hu⟩
        exact hsat _ _ ((hT₀mem _ _).2 (by
          rw [Complex.norm_real, Real.norm_of_nonneg u.2.2.1.le]
          exact u.2.2.2)) ((hsameMk _ _).1 hu)
    have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_Ioo zero_lt_one)
    rw [hP]
    exact isConnected_range (S.continuous_fibreMk.comp (Continuous.subtype_mk
      (hg.continuous.comp (by fun_prop)) _))
  have hbK : ∀ w, b w ∈ K₁ := fun w => (hK₁mem _).2 (by rw [hT₀mem]; simp)
  have hsphere : sphere (0 : ℂ) 1 ⊆ H '' K₁ := fun z hz =>
    ⟨_, hbK ⟨z, hz⟩, hHb ⟨z, hz⟩⟩
  have hdisc : H '' K₁ = closedBall 0 1 := by
    refine eq_closedBall_of_isConnected_compl (hK₁.image H.continuous) hsphere ?_ fun y hy hne => ?_
    · rw [← image_compl_eq H.bijective]
      exact hC.image _ H.continuous.continuousOn
    obtain ⟨β, ⟨x, hx, rfl⟩, rfl⟩ := hy
    -- the fibres off the closed tube form an open subset of the rest
    have hclosed : IsClosed (g '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)) :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image hg.continuous).isClosed
    have hxout : x.1 ∉ g '' (univ ×ˢ closedBall 0 1) := by
      rintro ⟨⟨w, v⟩, ⟨-, hv⟩, hgx⟩
      rw [mem_closedBall_zero_iff] at hv
      have hv1 : ‖v‖ = 1 := le_antisymm hv (not_lt.1 fun h => hx (hgx ▸ (hT₀mem w v).2 h))
      have hxb : S.fibreMk x = b w := ((hsameMk _ _).2 (by
        rw [← hgx]
        exact hsame w 1 v one_ne_zero (by simp) (by simpa using hv1))).symm
      exact hne (by rw [hxb, hHb, Circle.norm_coe])
    refine Filter.mem_of_superset ((H.isOpenMap _ (S.isOpenMap_fibreMk _
      (hclosed.isOpen_compl.preimage continuous_subtype_val))).mem_nhds
      ⟨_, ⟨x, hxout, rfl⟩, rfl⟩) ?_
    rintro _ ⟨_, ⟨x', hx', rfl⟩, rfl⟩
    exact mem_image_of_mem _ ((hK₁mem x').2 fun h =>
      hx' (image_mono (prod_mono Subset.rfl ball_subset_closedBall) h))
  -- the fibration is a product over the plane
  have hUo : IsOpen U := by
    rw [hU]
    exact (isCompact_range (hg.continuous.comp (Continuous.prodMk_left 0))).isClosed.isOpen_compl
  obtain ⟨e, he, hepre, hep, -⟩ := S.exists_product_of_plane hUo H.symm.isOpenEmbedding
    fun β _ => by
    obtain ⟨x, rfl⟩ := S.fibreMk_surjective β
    exact hreg x
  choose heU hepr using hep
  let e' : ℂ × Circle → ↥U := fun q => ⟨e q, heU q⟩
  have he' : IsOpenEmbedding e' := IsOpenEmbedding.of_comp _ hUo.isOpenEmbedding_subtypeVal he
  have hes : Function.Surjective e' := fun x => by
    obtain ⟨q, hq⟩ : x ∈ (Subtype.val : ↥U → Canon.SphereThree) ⁻¹' range e := by
      rw [hepre]
      exact H.symm.surjective _
    exact ⟨q, Subtype.ext hq⟩
  let φ : ↥U ≃ₜ ℂ × Circle := (he'.isEmbedding.toHomeomorphOfSurjective hes).symm
  have hφ : ∀ x, H.symm (φ x).1 = S.fibreMk x := fun x =>
    (hepr (φ x)).symm.trans (congrArg S.fibreMk
      ((he'.isEmbedding.toHomeomorphOfSurjective hes).apply_symm_apply x))
  let X₁ : Type := {x : Canon.SphereThree // x ∉ T₀}
  let toU : X₁ → ↥U := fun x => ⟨x.1, houtU x.2⟩
  let fib : X₁ → Circle := fun x => (φ (toU x)).2
  have hfibc : Continuous fib := continuous_snd.comp (φ.continuous.comp
    (Continuous.subtype_mk continuous_subtype_val _))
  have hfibinj : ∀ x y : X₁, S.fibreMk (toU x) = S.fibreMk (toU y) → fib x = fib y → x = y := by
    intro x y hm hf
    have h1 : (φ (toU x)).1 = (φ (toU y)).1 :=
      H.symm.injective ((hφ (toU x)).trans (hm.trans (hφ (toU y)).symm))
    have h2 := congrArg Subtype.val (φ.injective (Prod.ext h1 hf))
    exact Subtype.ext h2
  have hfibsurj : ∀ β ∈ K₁, ∀ v : Circle, ∃ x : X₁, S.fibreMk (toU x) = β ∧ fib x = v := by
    intro β hβ v
    let x := φ.symm (H β, v)
    have hx : S.fibreMk x = β := by rw [← hφ x, φ.apply_symm_apply, H.symm_apply_apply]
    refine ⟨⟨x.1, (hK₁mem x).1 (hx ▸ hβ)⟩, hx, ?_⟩
    change (φ x).2 = v
    rw [φ.apply_symm_apply]
  -- the map on the rest
  have hnorm₁ : ∀ x : X₁, ‖(2 : ℂ)⁻¹ * H (S.fibreMk (toU x))‖ ≤ 1 / 2 := fun x => by
    have h : H (S.fibreMk (toU x)) ∈ closedBall (0 : ℂ) 1 :=
      hdisc ▸ mem_image_of_mem _ ((hK₁mem _).2 x.2)
    rw [mem_closedBall_zero_iff] at h
    rw [norm_mul, norm_inv, RCLike.norm_ofNat]
    linarith
  have hcoord : ∀ (a : ℂ) (v : Circle), ‖a‖ ≤ 1 →
      Complex.normSq (((√(1 - ‖a‖ ^ 2) : ℝ) : ℂ) * (v : ℂ)) + Complex.normSq a = 1 := by
    intro a v ha
    rw [Complex.normSq_mul, Circle.normSq_coe, mul_one, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, Real.mul_self_sqrt (by nlinarith [norm_nonneg a])]
    ring
  let F₁ : X₁ → Canon.SphereThree := fun x =>
    ofCoords (((√(1 - ‖(2 : ℂ)⁻¹ * H (S.fibreMk (toU x))‖ ^ 2) : ℝ) : ℂ) * (fib x : ℂ))
      ((2 : ℂ)⁻¹ * H (S.fibreMk (toU x))) (hcoord _ _ (by linarith [hnorm₁ x]))
  have hF₁c : Continuous F₁ := by
    have hH : Continuous fun x : X₁ => H (S.fibreMk (toU x)) := H.continuous.comp
      (S.continuous_fibreMk.comp (Continuous.subtype_mk continuous_subtype_val _))
    have hr : Continuous fun x : X₁ => ‖(2 : ℂ)⁻¹ * H (S.fibreMk (toU x))‖ :=
      (continuous_const.mul hH).norm
    have hv : Continuous fun x : X₁ => (fib x : ℂ) := continuous_subtype_val.comp hfibc
    exact continuous_ofCoords
      (f := fun x => ((√(1 - ‖(2 : ℂ)⁻¹ * H (S.fibreMk (toU x))‖ ^ 2) : ℝ) : ℂ) * (fib x : ℂ))
      (by fun_prop) (continuous_const.mul hH) _
  -- the map on the tube
  have hedge : ∀ (w : Circle) (z : ℂ), z ≠ 0 → g (w, z / (‖z‖ : ℂ)) ∉ T₀ := fun w z hz => by
    rw [hT₀mem, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
    exact lt_irrefl 1
  classical
  let fst₂ : (Circle × closedBall (0 : ℂ) 1) → ℂ := fun y => if h : (y.2 : ℂ) = 0 then 0 else
    ((√(1 - ‖((1 - ‖(y.2 : ℂ)‖ / 2 : ℝ) : ℂ) * (y.1 : ℂ)‖ ^ 2) : ℝ) : ℂ) *
      (fib ⟨_, hedge y.1 y.2 h⟩ : ℂ)
  let snd₂ : (Circle × closedBall (0 : ℂ) 1) → ℂ := fun y =>
    ((1 - ‖(y.2 : ℂ)‖ / 2 : ℝ) : ℂ) * (y.1 : ℂ)
  have hz1 : ∀ y : (Circle × closedBall (0 : ℂ) 1), ‖(y.2 : ℂ)‖ ≤ 1 := fun y =>
    mem_closedBall_zero_iff.1 y.2.2
  have hsnd₂ : ∀ y : (Circle × closedBall (0 : ℂ) 1), ‖snd₂ y‖ = 1 - ‖(y.2 : ℂ)‖ / 2 := fun y => by
    change ‖((1 - ‖(y.2 : ℂ)‖ / 2 : ℝ) : ℂ) * (y.1 : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hz1 y])]
  have hsum₂ : ∀ y, Complex.normSq (fst₂ y) + Complex.normSq (snd₂ y) = 1 := fun y => by
    by_cases h : (y.2 : ℂ) = 0
    · simp only [fst₂, dif_pos h, map_zero, zero_add, Complex.normSq_eq_norm_sq, hsnd₂, h]
      simp
    · simp only [fst₂, dif_neg h]
      exact hcoord _ _ (by rw [hsnd₂]; linarith [norm_nonneg (y.2 : ℂ)])
  have hfst₂n : ∀ y, ‖fst₂ y‖ = √(1 - ‖snd₂ y‖ ^ 2) := fun y => by
    rw [← Real.sqrt_sq (norm_nonneg (fst₂ y)), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← hsum₂ y, add_sub_cancel_right]
  have hfst₂c : Continuous fst₂ := continuous_iff_continuousAt.2 fun y => by
    by_cases h : (y.2 : ℂ) = 0
    · have h0 : fst₂ y = 0 := dif_pos h
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [hfst₂n]
      have hc : Continuous fun y => √(1 - ‖snd₂ y‖ ^ 2) := by fun_prop
      have hy : √(1 - ‖snd₂ y‖ ^ 2) = 0 := by simp [hsnd₂, h]
      exact hy ▸ hc.continuousAt
    · have hopen : IsOpen {y : (Circle × closedBall (0 : ℂ) 1) | (y.2 : ℂ) ≠ 0} :=
        isOpen_ne_fun (by fun_prop) continuous_const
      refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have hedgec : Continuous fun y : {y : (Circle × closedBall (0 : ℂ) 1) // (y.2 : ℂ) ≠ 0} =>
          (⟨_, hedge y.1.1 y.1.2 y.2⟩ : X₁) := by
        refine Continuous.subtype_mk (hg.continuous.comp (Continuous.prodMk (by fun_prop) ?_)) _
        exact (by fun_prop : Continuous fun y :
            {y : (Circle × closedBall (0 : ℂ) 1) // (y.2 : ℂ) ≠ 0} => ((y.1.2 : ℂ))).div
          (by fun_prop) fun y => by simpa using y.2
      have hrad : Continuous fun y : {y : (Circle × closedBall (0 : ℂ) 1) // (y.2 : ℂ) ≠ 0} =>
          ((√(1 - ‖snd₂ y.1‖ ^ 2) : ℝ) : ℂ) := by fun_prop
      refine (hrad.mul (continuous_subtype_val.comp (hfibc.comp hedgec))).congr fun y => ?_
      change _ = fst₂ y.1
      exact ((dif_neg y.2 : fst₂ y.1 = _)).symm
  let F₂ : (Circle × closedBall (0 : ℂ) 1) → Canon.SphereThree := fun y =>
    ofCoords (fst₂ y) (snd₂ y) (hsum₂ y)
  have hF₂c : Continuous F₂ := continuous_ofCoords hfst₂c (by fun_prop) hsum₂
  -- the two parametrisations of the sphere
  have : CompactSpace X₁ := isCompact_iff_compactSpace.1 hT₀.isClosed_compl.isCompact
  let Q₀ : X₁ ⊕ (Circle × closedBall (0 : ℂ) 1) → Canon.SphereThree :=
    Sum.elim Subtype.val fun y => g (y.1, (y.2 : ℂ))
  let R₀ : X₁ ⊕ (Circle × closedBall (0 : ℂ) 1) → Canon.SphereThree := Sum.elim F₁ F₂
  have hQ₀c : Continuous Q₀ := continuous_sum_dom.2
    ⟨continuous_subtype_val, hg.continuous.comp (by fun_prop)⟩
  have hR₀c : Continuous R₀ := continuous_sum_dom.2 ⟨hF₁c, hF₂c⟩
  have hQ₀s : Function.Surjective Q₀ := fun x => by
    by_cases hx : x ∈ T₀
    · obtain ⟨⟨w, z⟩, ⟨-, hz⟩, rfl⟩ := hx
      exact ⟨Sum.inr (w, ⟨z, ball_subset_closedBall hz⟩), rfl⟩
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
  have hscale : ∀ x y : X₁, secondCoord (F₁ x) = secondCoord (F₁ y) ↔
      S.fibreMk (toU x) = S.fibreMk (toU y) := fun x y => by
    simp only [F₁, secondCoord_ofCoords]
    exact ⟨fun h => H.injective (mul_left_cancel₀ (inv_ne_zero two_ne_zero) h),
      fun h => by rw [h]⟩
  -- on the common torus the maps agree
  have hmeet : ∀ (x : X₁) (y : (Circle × closedBall (0 : ℂ) 1)), x.1 = g (y.1, (y.2 : ℂ)) →
      F₁ x = F₂ y := by
    intro x y hxy
    have hn : ‖(y.2 : ℂ)‖ = 1 := le_antisymm (hz1 y)
      (not_lt.1 fun h => x.2 (hxy ▸ (hT₀mem _ _).2 h))
    have hb : S.fibreMk (toU x) = b y.1 := ((hsameMk _ _).2 (by
      change S.SameFibre (g (y.1, 1)) x.1
      rw [hxy]
      exact hsame y.1 1 _ one_ne_zero (by simp) (by simpa using hn))).symm
    have hc2 : (2 : ℂ)⁻¹ * H (S.fibreMk (toU x)) = snd₂ y := by
      rw [hb, hHb]
      simp only [snd₂, hn]
      norm_num
    refine ext_coord ?_ ?_
    · simp only [F₁, F₂, firstCoord_ofCoords]
      have hne : (y.2 : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
      rw [hc2, show fst₂ y = _ from dif_neg hne]
      have : x = ⟨_, hedge y.1 y.2 hne⟩ := Subtype.ext (by simp [hxy, hn])
      rw [← this]
    · simp only [F₁, F₂, secondCoord_ofCoords]
      exact hc2
  have hF₁i : Function.Injective F₁ := fun x y h => by
    have hs := congrArg secondCoord h
    have hm := (hscale x y).1 hs
    have hf := congrArg firstCoord h
    simp only [F₁, firstCoord_ofCoords, hm] at hf
    refine hfibinj x y hm (Subtype.ext (mul_left_cancel₀ ?_ hf))
    have := hnorm₁ y
    exact_mod_cast (Real.sqrt_pos.2 (by nlinarith [norm_nonneg ((2 : ℂ)⁻¹ *
      H (S.fibreMk (toU y)))] : 0 < 1 - ‖(2 : ℂ)⁻¹ * H (S.fibreMk (toU y))‖ ^ 2)).ne'
  have hpolar : ∀ {y y' : (Circle × closedBall (0 : ℂ) 1)}, snd₂ y = snd₂ y' →
      y.1 = y'.1 ∧ ‖(y.2 : ℂ)‖ = ‖(y'.2 : ℂ)‖ := fun {y y'} h => by
    have hn : ‖(y.2 : ℂ)‖ = ‖(y'.2 : ℂ)‖ := by
      have := congrArg norm h
      rw [hsnd₂, hsnd₂] at this
      linarith
    refine ⟨Subtype.ext (mul_left_cancel₀ ?_ (?_ : snd₂ y = ((1 - ‖(y.2 : ℂ)‖ / 2 : ℝ) : ℂ) * _)),
      hn⟩
    · exact_mod_cast (by linarith [hz1 y] : (1 - ‖(y.2 : ℂ)‖ / 2 : ℝ) ≠ 0)
    · rw [h, hn]
  have hF₂i : Function.Injective F₂ := fun y y' h => by
    have hs : snd₂ y = snd₂ y' := by simpa [F₂] using congrArg secondCoord h
    obtain ⟨hw, hn⟩ := hpolar hs
    have hf : fst₂ y = fst₂ y' := by simpa [F₂] using congrArg firstCoord h
    by_cases h0 : (y.2 : ℂ) = 0
    · rw [h0, norm_zero, eq_comm, norm_eq_zero] at hn
      exact Prod.ext hw (Subtype.ext (h0.trans hn.symm))
    have h0' : (y'.2 : ℂ) ≠ 0 := fun h' => h0 (norm_eq_zero.1 (by rw [hn, h', norm_zero]))
    simp only [fst₂, dif_neg h0, dif_neg h0'] at hf
    rw [show ((1 - ‖(y'.2 : ℂ)‖ / 2 : ℝ) : ℂ) * (y'.1 : ℂ) = snd₂ y from hs.symm] at hf
    have hpos : ((√(1 - ‖snd₂ y‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
      have := norm_pos_iff.2 h0
      exact_mod_cast (Real.sqrt_pos.2 (by rw [hsnd₂]; nlinarith [hz1 y])).ne'
    have hfib := Subtype.ext (mul_left_cancel₀ hpos hf)
    have hm : S.fibreMk (toU ⟨_, hedge y.1 y.2 h0⟩) = S.fibreMk (toU ⟨_, hedge y'.1 y'.2 h0'⟩) :=
      (hsameMk _ _).2 (by
        change S.SameFibre (g (y.1, _)) (g (y'.1, _))
        rw [← hw]
        exact hsame y.1 _ _ (div_ne_zero h0 (by simpa using h0)) (by simp [h0]) (by simp [h0, h0']))
    have hg' := hg.injective (congrArg Subtype.val (hfibinj _ _ hm hfib))
    refine Prod.ext hw (Subtype.ext ?_)
    have h2 := congrArg Prod.snd hg'
    simp only [← hn] at h2
    exact (div_left_inj' (by exact_mod_cast norm_ne_zero_iff.2 h0)).1 h2
  have hiff : ∀ u v, Q₀ u = Q₀ v ↔ R₀ u = R₀ v := by
    have hcross : ∀ (x : X₁) (y : (Circle × closedBall (0 : ℂ) 1)), x.1 = g (y.1, (y.2 : ℂ)) ↔
        F₁ x = F₂ y := by
      refine fun x y => ⟨hmeet x y, fun h => ?_⟩
      have hs : (2 : ℂ)⁻¹ * H (S.fibreMk (toU x)) = snd₂ y := by
        simpa [F₁, F₂] using congrArg secondCoord h
      have hn : ‖(y.2 : ℂ)‖ = 1 := le_antisymm (hz1 y) (by
        have := hnorm₁ x
        rw [hs, hsnd₂] at this
        linarith)
      have hy : g (y.1, (y.2 : ℂ)) ∉ T₀ := by rw [hT₀mem, hn]; exact lt_irrefl 1
      exact congrArg Subtype.val (hF₁i (h.trans (hmeet ⟨_, hy⟩ y rfl).symm) : x = ⟨_, hy⟩)
    rintro (x | y) (x' | y')
    · exact ⟨fun h => congrArg F₁ (Subtype.ext h), fun h => congrArg Subtype.val (hF₁i h)⟩
    · exact hcross x y'
    · exact eq_comm.trans ((hcross x' y).trans eq_comm)
    · refine ⟨fun h => congrArg F₂ ?_, fun h => by change g _ = g _; rw [hF₂i h]⟩
      have := hg.injective h
      exact Prod.ext (Prod.ext_iff.1 this).1 (Subtype.ext (Prod.ext_iff.1 this).2)
  have hR₀s : Function.Surjective R₀ := fun p => by
    have hp := normSq_firstCoord_add p
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hp
    have hradius : ∀ v : Circle, ((‖firstCoord p‖ : ℝ) : ℂ) * (v : ℂ) = firstCoord p →
        ((√(1 - ‖secondCoord p‖ ^ 2) : ℝ) : ℂ) * (v : ℂ) = firstCoord p := fun v hv => by
      rwa [show 1 - ‖secondCoord p‖ ^ 2 = ‖firstCoord p‖ ^ 2 by linarith,
        Real.sqrt_sq (norm_nonneg _)]
    obtain ⟨v, hv⟩ : ∃ v : Circle, ((‖firstCoord p‖ : ℝ) : ℂ) * (v : ℂ) = firstCoord p :=
      ⟨Circle.exp (firstCoord p).arg, by
        rw [Circle.coe_exp]; exact Complex.norm_mul_exp_arg_mul_I _⟩
    by_cases hs : ‖secondCoord p‖ ≤ 1 / 2
    · obtain ⟨β, hβ, hβH⟩ : (2 : ℂ) * secondCoord p ∈ H '' K₁ := by
        rw [hdisc, mem_closedBall_zero_iff, norm_mul, RCLike.norm_ofNat]
        linarith
      obtain ⟨x, hx, hxv⟩ := hfibsurj β hβ v
      have hs2 : (2 : ℂ)⁻¹ * H (S.fibreMk (toU x)) = secondCoord p := by
        rw [hx, hβH, inv_mul_cancel_left₀ two_ne_zero]
      refine ⟨Sum.inl x, ext_coord ?_ ?_⟩
      · simp only [R₀, Sum.elim_inl, F₁, firstCoord_ofCoords, hs2, hxv]
        exact hradius v hv
      · simp only [R₀, Sum.elim_inl, F₁, secondCoord_ofCoords, hs2]
    rw [not_le] at hs
    have hs1 : ‖secondCoord p‖ ≤ 1 := by nlinarith [norm_nonneg (secondCoord p)]
    have hs0 : secondCoord p ≠ 0 := norm_ne_zero_iff.1 (by linarith : ‖secondCoord p‖ ≠ 0)
    let w : Circle := ⟨secondCoord p / (‖secondCoord p‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by simp [hs0])⟩
    let r : ℝ := 2 * (1 - ‖secondCoord p‖)
    obtain ⟨x, hx, hxv⟩ := hfibsurj (b w) (hbK w) v
    obtain ⟨θ, hθ, hxg⟩ := htube w 1 one_ne_zero (by simp) x.1 ((hsameMk _ _).1 hx.symm)
    rw [norm_one] at hθ
    have hr : 0 ≤ r := by simp only [r]; linarith
    have hrθ : ‖(r : ℂ) * θ‖ = r := by
      rw [norm_mul, hθ, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
    let y : (Circle × closedBall (0 : ℂ) 1) := (w, ⟨(r : ℂ) * θ, by
      rw [mem_closedBall_zero_iff, hrθ]; simp only [r]; linarith⟩)
    have hy2 : snd₂ y = secondCoord p := by
      simp only [snd₂, y, hrθ, r, w]
      rw [show (1 - 2 * (1 - ‖secondCoord p‖) / 2 : ℝ) = ‖secondCoord p‖ by ring,
        mul_div_cancel₀]
      exact_mod_cast norm_ne_zero_iff.2 hs0
    refine ⟨Sum.inr y, ext_coord ?_ ?_⟩
    · simp only [R₀, Sum.elim_inr, F₂, firstCoord_ofCoords]
      by_cases h0 : (y.2 : ℂ) = 0
      · rw [show fst₂ y = 0 from dif_pos h0]
        have : r = 0 := by rw [← hrθ]; exact (by rw [h0, norm_zero] : ‖(y.2 : ℂ)‖ = 0)
        have hs' : ‖secondCoord p‖ = 1 := by simp only [r] at this; linarith
        exact (norm_eq_zero.1 (by nlinarith [norm_nonneg (firstCoord p)])).symm
      · rw [show fst₂ y = _ from dif_neg h0]
        have : (⟨_, hedge y.1 y.2 h0⟩ : X₁) = x := Subtype.ext (by
          change g (w, (r : ℂ) * θ / (‖(r : ℂ) * θ‖ : ℂ)) = x.1
          rw [hrθ, hxg, mul_div_cancel_left₀]
          intro hr0
          exact h0 (by change (r : ℂ) * θ = 0; rw [hr0, zero_mul]))
        rw [this, hxv, show ((1 - ‖(y.2 : ℂ)‖ / 2 : ℝ) : ℂ) * (y.1 : ℂ) = secondCoord p from hy2]
        exact hradius v hv
    · simp only [R₀, Sum.elim_inr, F₂, secondCoord_ofCoords]
      exact hy2
  obtain ⟨h, hh⟩ := exists_homeomorph_comp_eq hQ₀c hR₀c hQ₀s hR₀s hiff
  have hh₁ : ∀ x : X₁, h x.1 = F₁ x := fun x => hh (Sum.inl x)
  have hh₂ : ∀ y : (Circle × closedBall (0 : ℂ) 1), h (g (y.1, (y.2 : ℂ))) = F₂ y :=
    fun y => hh (Sum.inr y)
  refine ⟨h, ?_, fun x hx y => ?_⟩
  · ext p
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      have := hh₂ (w, ⟨0, by simp⟩)
      change h (g (w, (0 : ℂ))) = _ at this
      change firstCoord (h (g (w, 0))) = 0
      rw [this, firstCoord_ofCoords]
      exact dif_pos rfl
    · intro hp
      obtain ⟨u, hu⟩ := hR₀s p
      rcases u with x | y
      · exfalso
        have hx' : firstCoord (F₁ x) = 0 := by rw [show F₁ x = p from hu]; exact hp
        simp only [F₁, firstCoord_ofCoords, mul_eq_zero, Circle.coe_ne_zero, or_false,
          Complex.ofReal_eq_zero] at hx'
        exact (Real.sqrt_pos.2 (show 0 < 1 - ‖(2 : ℂ)⁻¹ * H (S.fibreMk (toU x))‖ ^ 2 by
          nlinarith [hnorm₁ x,
            norm_nonneg ((2 : ℂ)⁻¹ * H (S.fibreMk (toU x)))])).ne' hx'
      · have h0 : (y.2 : ℂ) = 0 := by
          by_contra h0
          have hy' : ‖fst₂ y‖ = 0 := by
            rw [norm_eq_zero, ← firstCoord_ofCoords (fst₂ y) (snd₂ y) (hsum₂ y)]
            change firstCoord (F₂ y) = 0
            rw [show F₂ y = p from hu]; exact hp
          rw [hfst₂n, hsnd₂] at hy'
          exact (Real.sqrt_pos.2 (by nlinarith [norm_pos_iff.2 h0, hz1 y])).ne' hy'
        exact ⟨g (y.1, 0), ⟨y.1, rfl⟩, by
          rw [show g (y.1, 0) = g (y.1, (y.2 : ℂ)) by rw [h0], hh₂]; exact hu⟩
  by_cases hy : y ∈ U
  swap
  · exact iff_of_false (fun h' => hy h'.2.1) fun h' => hy h'.1
  rw [and_iff_right hy]
  have hin : ∀ {a b : Canon.SphereThree}, a ∈ U → a ∈ T₀ → b ∉ T₀ →
      secondCoord (h b) ≠ secondCoord (h a) := fun {a b} ha haT hbT heq => by
    obtain ⟨⟨w, z⟩, ⟨-, hz⟩, rfl⟩ := haT
    rw [hh₁ ⟨b, hbT⟩, hh₂ (w, ⟨z, ball_subset_closedBall hz⟩)] at heq
    simp only [F₁, F₂, secondCoord_ofCoords] at heq
    have := hnorm₁ ⟨b, hbT⟩
    rw [heq, hsnd₂] at this
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    linarith
  by_cases hxT : x ∈ T₀ <;> by_cases hyT : y ∈ T₀
  · obtain ⟨⟨w, z⟩, ⟨-, hz⟩, rfl⟩ := hxT
    obtain ⟨⟨w', z'⟩, ⟨-, hz'⟩, rfl⟩ := hyT
    rw [hh₂ (w, ⟨z, ball_subset_closedBall hz⟩), hh₂ (w', ⟨z', ball_subset_closedBall hz'⟩)]
    simp only [F₂, secondCoord_ofCoords]
    rw [mem_ball_zero_iff] at hz
    constructor
    · intro h'
      obtain ⟨v, hv, hgv⟩ := htube w z ((hgU w z).1 hx) (hz.trans one_lt_two) _ h'
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hg.injective hgv)
      simp only [snd₂, hv]
    · intro h'
      obtain ⟨hw, hn⟩ := hpolar h'
      rw [show w' = w from hw]
      exact hsame w z z' ((hgU w z).1 hx) (hz.trans one_lt_two) hn
  · exact iff_of_false (fun h' => hyT (hsat x y hxT h')) (hin hx hxT hyT)
  · exact iff_of_false (fun h' => hxT (hsat y x hyT h'.symm)) fun h' => hin hy hyT hxT h'.symm
  · rw [hh₁ ⟨x, hxT⟩, hh₁ ⟨y, hyT⟩, hscale]
    exact ⟨fun h' => ((hsameMk (toU ⟨x, hxT⟩) (toU ⟨y, hyT⟩)).2 h').symm,
      fun h' => (hsameMk (toU ⟨x, hxT⟩) (toU ⟨y, hyT⟩)).1 h'.symm⟩

end SeifertFibration

end Manifold3
