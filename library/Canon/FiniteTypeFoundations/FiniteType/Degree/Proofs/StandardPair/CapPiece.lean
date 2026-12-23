/-
The cap of genus three and its interior piece round the flat Y-clasper.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.FiniteTypeFoundations.Examples.CapCobordism
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.StandardPair.Squeeze
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TrivialYGraph
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyHomology
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The cap of genus three

The handlebody of genus three is a Lagrangian cobordism from `F₃` to `F₀`.  The placement, read in
three-space by a positive exchange of the axes, carries its interior onto an open region, and the
inverse is an interior piece of the cobordism.

## Main definitions and results

* `FiniteTypeFoundations.capCobordism`, `FiniteTypeFoundations.isLagrangian_capCobordism`.
* `FiniteTypeFoundations.capPiece`: the piece.
-/

open Set Topology TopManifold AlgebraicTopology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- The model of claspers as three-space: `(h, z)` goes to `(im z, h, re z)`. -/
def toSpace : (ℝ × ℂ) ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.2.im, p.1, p.2.re]
      map_add' := fun p q => by ext l; fin_cases l <;> simp
      map_smul' := fun c p => by ext l; fin_cases l <;> simp
      invFun := fun x => (x 1, ⟨x 2, x 0⟩)
      left_inv := fun p => by simp
      right_inv := fun x => by ext l; fin_cases l <;> simp }

@[simp] theorem toSpace_apply (p : ℝ × ℂ) : toSpace p = !₂[p.2.im, p.1, p.2.re] := rfl

/-- A linear isomorphism of positive determinant carries the standard classes of space to
themselves. -/
theorem carries_spaceClass_linear (L : Space ≃L[ℝ] Space)
    (hL : 0 < LinearMap.det (L.toLinearEquiv : Space →ₗ[ℝ] Space)) (q : Space) :
    Carries spaceClass spaceClass L q := by
  have hc : ContinuousOn (L : Space → Space) univ := L.continuous.continuousOn
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hω⟩ := exists_simplex_around (U := univ) (q := q) Filter.univ_mem
  refine (hasSimplexClass_iff_carries hc L.injective.injOn isOpen_univ Subset.rfl (mem_univ q)
    spaceClass).1 ?_
  rw [hasSimplexClass_iff_relChainClass hc L.injective.injOn Filter.univ_mem ha ht₀ h₀ hw hω]
  have haff : ∀ t : stdSimplex ℝ (Fin 4),
      SingularSimplex.affine (fun k => L (a k)) t = L (SingularSimplex.affine a t) := fun t => by
    simp [SingularSimplex.affine, map_sum]
  have he : affineSimplexOn hc a ha = affineSimplexOn (continuousOn_id (s := (univ : Set Space)))
      (fun k => L (a k)) (fun _ => mem_univ _) :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => (haff t).symm)
  rw [he]
  refine (hasSimplexClass_spaceClass (L q)).relChainClass_eq isOpen_univ (injOn_id _) _
    (fun t => mem_univ _) t₀ ht₀ ((haff t₀).trans (congrArg L h₀)) (w.map L.toLinearEquiv)
    (fun i => by simp [hw]) ?_
  rw [← hω]
  refine ((Module.Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
  rw [Module.Basis.det_apply]
  have e : Module.Basis.toMatrix w (w.map L.toLinearEquiv) =
      LinearMap.toMatrix w w (L.toLinearEquiv : Space →ₗ[ℝ] Space) := by
    ext i j
    simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  rw [e, LinearMap.det_toMatrix]
  exact hL

/-- The placement read in space. -/
def capPlace (q : Space) : Space := toSpace (handlebodyPlacement q)

theorem continuousOn_capPlace : ContinuousOn capPlace (standardHandlebody 3) :=
  toSpace.continuous.comp_continuousOn continuousOn_handlebodyPlacement

theorem injOn_capPlace : InjOn capPlace (standardHandlebody 3) :=
  fun _ hq _ hq' e => injOn_handlebodyPlacement hq hq' (toSpace.injective e)

/-- The region of space which the inside of the handlebody fills. -/
def handlebodyRegion : Opens Space :=
  ⟨capPlace '' interior (standardHandlebody 3), Brouwer.isOpen_image_of_injOn isOpen_interior
    (continuousOn_capPlace.mono interior_subset) (injOn_capPlace.mono interior_subset)⟩

/-- The cap of genus three. -/
def capCobordism : Cobordism 3 0 := (exists_capCobordism 3).choose

/-- It is the handlebody. -/
def capHomeomorph : capCobordism.carrier ≃ₜ standardHandlebody 3 :=
  (exists_capCobordism 3).choose_spec.choose

theorem capHomeomorph_param (p : modelSurface 3 0) :
    (capHomeomorph (capCobordism.param p) : Space) = p - vertical :=
  (exists_capCobordism 3).choose_spec.choose_spec p

/-- The first homology of a handlebody comes from its surface. -/
theorem surjective_firstHomologyMap_handlebodyInclusion (g : ℕ) :
    Function.Surjective (firstHomologyMap (handlebodyInclusion g)) := by
  choose G hG using fun i : Fin g => Windings.exists_extension_alongMap i
  obtain ⟨ι, hι⟩ := exists_injective_handlebodyHomology g
  let w : firstHomology (standardHandlebody g) →ₗ[ℤ] (Fin g → ℤ) := LinearMap.pi fun i =>
    (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))).toLinearMap ∘ₗ
      firstHomologyMap (G i)
  have hw : ∀ (c : firstHomology (standardSurface g)) i,
      w (firstHomologyMap (handlebodyInclusion g) c) i =
        Windings.winding (Windings.alongMap i) c := fun c i => by
    have e : firstHomologyMap (Windings.alongMap i) c =
        firstHomologyMap (G i) (firstHomologyMap (handlebodyInclusion g) c) :=
      hG i ▸ congrArg (fun m => m.hom c) ((singularHomologyB ℤ 1).map_comp
        (TopCat.ofHom (handlebodyInclusion g)) (TopCat.ofHom (G i)))
    show _ = (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)))
      (firstHomologyMap (Windings.alongMap i) c)
    rw [e]
    rfl
  have hsurj : ∀ n, ∃ c, w (firstHomologyMap (handlebodyInclusion g) c) = n := fun n =>
    ⟨-∑ j, n j • parallelClass j, funext fun i => by
      rw [hw]
      simp [Windings.along_parallelClass]⟩
  intro y
  obtain ⟨c, hc⟩ := hsurj (w y)
  exact ⟨c, OrzechProperty.injective_of_surjective_of_injective ι w hι
    (fun n => ⟨_, (hsurj n).choose_spec⟩) hc⟩

/-- The cap is Lagrangian. -/
theorem isLagrangian_capCobordism : capCobordism.IsLagrangian := by
  let E : C(capCobordism.carrier, standardHandlebody 3) :=
    ⟨capHomeomorph, capHomeomorph.continuous⟩
  have hE : Function.Bijective (firstHomologyMap E) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso
      (AlgebraicTopology.singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
        capHomeomorph).hom
  have ht : ∀ x, firstHomologyMap E (firstHomologyMap capCobordism.top x) =
      firstHomologyMap (handlebodyInclusion 3) x := fun x => by
    rw [← show E.comp capCobordism.top = handlebodyInclusion 3 from ContinuousMap.ext fun p =>
      Subtype.ext ((capHomeomorph_param _).trans (add_sub_cancel_right (p : Space) vertical))]
    exact (SingularHomology.integralH1.map_comp_apply _ _ _).symm
  refine ⟨eq_top_iff.2 fun y _ => Submodule.mem_sup_right ?_, ?_⟩
  · obtain ⟨c, hc⟩ := surjective_firstHomologyMap_handlebodyInclusion 3 (firstHomologyMap E y)
    exact ⟨c, hE.1 ((ht c).trans hc)⟩
  · rintro _ ⟨x, hx, rfl⟩
    have : firstHomologyMap capCobordism.top x = 0 :=
      hE.1 ((ht x).trans (Eq.trans hx (map_zero _).symm))
    rw [this]
    exact zero_mem _

/-- The point of the handlebody over a point of the region. -/
def regionPreimage (w : handlebodyRegion) : interior (standardHandlebody 3) :=
  ⟨w.2.choose, w.2.choose_spec.1⟩

theorem capPlace_regionPreimage (w : handlebodyRegion) :
    capPlace (regionPreimage w : Space) = w := w.2.choose_spec.2

/-- The region in the cap. -/
def capEmbedding (w : handlebodyRegion) : capCobordism.carrier :=
  capHomeomorph.symm ⟨regionPreimage w, interior_subset (regionPreimage w).2⟩

theorem capEmbedding_eq_of_capPlace {q : Space} (hq : q ∈ interior (standardHandlebody 3))
    {w : handlebodyRegion} (h : capPlace q = w) :
    capEmbedding w = capHomeomorph.symm ⟨q, interior_subset hq⟩ :=
  congrArg capHomeomorph.symm (Subtype.ext (injOn_capPlace (interior_subset (regionPreimage w).2)
    (interior_subset hq) ((capPlace_regionPreimage w).trans h.symm)))

/-- The region is openly embedded in the cap. -/
theorem isOpenEmbedding_capEmbedding : IsOpenEmbedding capEmbedding := by
  let σ : interior (standardHandlebody 3) → handlebodyRegion := fun q =>
    ⟨capPlace q, q, q.2, rfl⟩
  have hσc : Continuous σ :=
    ((continuousOn_capPlace.mono interior_subset).domRestrict).subtype_mk _
  have hσo : IsOpenMap σ := fun U hU => by
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    have h := Brouwer.isOpen_image_of_injOn (isOpen_interior.inter hU')
      (continuousOn_capPlace.mono (inter_subset_left.trans interior_subset))
      (injOn_capPlace.mono (inter_subset_left.trans interior_subset))
    convert h.preimage (continuous_subtype_val (p := (· ∈ handlebodyRegion))) using 1
    ext x
    exact ⟨fun ⟨q, hq, e⟩ => ⟨q, ⟨q.2, hq⟩, congrArg Subtype.val e⟩,
      fun ⟨q, hq, e⟩ => ⟨⟨q, hq.1⟩, hq.2, Subtype.ext e⟩⟩
  have hσb : Function.Bijective σ := ⟨fun q q' e => Subtype.ext (injOn_capPlace
    (interior_subset q.2) (interior_subset q'.2) (congrArg Subtype.val e)),
    fun ⟨x, q, hq, e⟩ => ⟨⟨q, hq⟩, Subtype.ext e⟩⟩
  let H := (Equiv.ofBijective σ hσb).toHomeomorphOfContinuousOpen hσc hσo
  have hincl : IsOpenEmbedding (inclusion (interior_subset (s := standardHandlebody 3))) :=
    ⟨IsEmbedding.inclusion interior_subset, by
      rw [range_inclusion]; exact isOpen_interior.preimage continuous_subtype_val⟩
  have e : capEmbedding = capHomeomorph.symm ∘ inclusion interior_subset ∘ H.symm :=
    funext fun w => capEmbedding_eq_of_capPlace (H.symm w).2
      (congrArg Subtype.val (H.apply_symm_apply w))
  rw [e]
  exact capHomeomorph.symm.isOpenEmbedding.comp (hincl.comp H.symm.isOpenEmbedding)

/-- The region maps into the interior of the cap. -/
theorem capEmbedding_mem_interior (w : handlebodyRegion) :
    capEmbedding w ∈ manifoldInterior 3 capCobordism.carrier := fun {_} hb => by
  obtain ⟨p, hp⟩ := capCobordism.range_param.ge hb
  have h := congrArg (fun x => (capHomeomorph x : Space)) hp
  simp only [capEmbedding, Homeomorph.apply_symm_apply, capHomeomorph_param] at h
  refine (notMem_interior_standardHandlebody_iff (interior_subset (regionPreimage w).2)).2 ?_
    (regionPreimage w).2
  rw [← h, sub_add_cancel]
  exact p.2

/-- The region is connected. -/
theorem isPreconnected_handlebodyRegion : IsPreconnected (handlebodyRegion : Set Space) := by
  have := capCobordism.compactSpace
  have := capCobordism.connectedSpace
  have hI : IsPreconnected (manifoldInterior 3 capCobordism.carrier) :=
    isPreconnected_iff_preconnectedSpace.2
      capCobordism.isTopologicalManifold.pathConnectedSpace_manifoldInterior.connectedSpace.toPreconnectedSpace
  have e : (fun x => (capHomeomorph x : Space)) '' manifoldInterior 3 capCobordism.carrier =
      interior (standardHandlebody 3) := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_contra hn
      rw [notMem_interior_standardHandlebody_iff (capHomeomorph x).2] at hn
      refine hx (capCobordism.range_param.subset ⟨⟨_, hn⟩, capHomeomorph.injective ?_⟩)
      exact Subtype.ext ((capHomeomorph_param _).trans (add_sub_cancel_right _ _))
    · intro hq
      exact ⟨capHomeomorph.symm ⟨q, interior_subset hq⟩,
        capEmbedding_eq_of_capPlace hq (w := ⟨capPlace q, q, hq, rfl⟩) rfl ▸
          capEmbedding_mem_interior _, by simp⟩
  have hint : IsPreconnected (interior (standardHandlebody 3)) := e ▸
    hI.image (fun x => (capHomeomorph x : Space))
      (continuous_subtype_val.comp capHomeomorph.continuous).continuousOn
  exact hint.image _ (continuousOn_capPlace.mono interior_subset)

/-- The linear map which the placement is under the middle of the patch of the top. -/
def patchScale : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[Real.sqrt 3 * (147 / 20) * p 0, 30 * p 1, 19 / 4 * p 2]
      map_add' := fun p q => by ext l; fin_cases l <;> simp <;> ring
      map_smul' := fun c p => by ext l; fin_cases l <;> simp <;> ring
      invFun := fun p => !₂[(Real.sqrt 3 * (147 / 20))⁻¹ * p 0, p 1 / 30, 4 / 19 * p 2]
      left_inv := fun p => by
        have : Real.sqrt 3 * (147 / 20) ≠ 0 := by positivity
        ext l; fin_cases l <;> simp <;> field_simp
      right_inv := fun p => by
        have : Real.sqrt 3 * (147 / 20) ≠ 0 := by positivity
        ext l; fin_cases l <;> simp <;> field_simp }

theorem det_patchScale_pos :
    0 < LinearMap.det (patchScale.toLinearEquiv : Space →ₗ[ℝ] Space) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, patchScale]

/-- Under the middle of the patch the placement is linear in the point over it. -/
theorem capPlace_sub_vertical {p : Space} (h0 : |p 0| * 18 ≤ 3 * p 2) (h2 : p 2 ≤ 1) :
    capPlace (p - vertical) = patchScale p := by
  have e2 : (p - vertical) 2 = p 2 - 1 := by simp [vertical]
  have e0 : (p - vertical) 0 = p 0 := by simp [vertical]
  have e1 : (p - vertical) 1 = p 1 := by simp [vertical]
  rw [capPlace, handlebodyPlacement_of_nonpos (by rw [e2]; linarith), e0, e1, e2, boxPlane]
  have h := abs_le.1 (show |p 0| ≤ p 2 / 6 by linarith)
  have key : fanMap rectFan hexFan (3 * (2 * p 0), 3 * (p 2 - 1 + 1)) =
      ((p 2 - 6 * p 0) / 2) • hexFan 3 + ((p 2 + 6 * p 0) / 2) • hexFan 4 := by
    rw [show (4 : Fin 10) = 3 + 1 from rfl, ← isFan_rectFan.fanMap_sector (w := hexFan)
      (by linarith [h.1, h.2]) (by linarith [h.1, h.2])]
    have ha : rectVertex 3 = (-1, 3) := rfl
    have hb : rectVertex 4 = (1, 3) := rfl
    congr 1
    ext <;> simp [rectFan, ha, hb] <;> ring
  have ha : hexVertex 3 = (380, 98) := rfl
  have hb : hexVertex 4 = (380, -98) := rfl
  rw [key]
  ext l
  fin_cases l <;> simp [hexFan, ha, hb, patchScale] <;> ring

/-- The extension of the region's map to space. -/
def capExtend (x : Space) : capCobordism.carrier := open Classical in
  if h : x ∈ handlebodyRegion then capEmbedding ⟨x, h⟩
  else capCobordism.bottom (surfaceBasepoint 0)

theorem capExtend_coe (w : handlebodyRegion) : capExtend w = capEmbedding w := dif_pos w.2

/-- The region carries the standard classes of space to the orientation of the cap. -/
theorem carries_capExtend {x : Space} (hx : x ∈ handlebodyRegion) :
    Carries spaceClass (localClass capCobordism.orientation) capExtend x := by
  have hM := capCobordism.isTopologicalManifold
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  have hemb : IsOpenEmbedding ((handlebodyRegion : Set Space).domRestrict capExtend) := by
    have : (handlebodyRegion : Set Space).domRestrict capExtend = capEmbedding :=
      funext capExtend_coe
    rw [this]
    exact isOpenEmbedding_capEmbedding
  -- the translated patch
  have hmemV : ∀ q ∈ patchBox, q - vertical ∈ standardHandlebody 3 := fun q hq => by
    refine ⟨?_, ?_, Or.inl ?_⟩
    · simpa [vertical] using (abs_lt.2 ⟨hq.1.1, hq.1.2⟩).le
    · simpa [vertical] using (abs_lt.2 ⟨by linarith [hq.2.1.1], hq.2.1.2⟩).le
    · simp [vertical]; constructor <;> linarith [hq.2.2.1, hq.2.2.2]
  let ψ : Space → capCobordism.carrier := fun q => open Classical in
    if h : q - vertical ∈ standardHandlebody 3 then capHomeomorph.symm ⟨_, h⟩
    else capCobordism.bottom (surfaceBasepoint 0)
  have hψ : IsPatch capCobordism.param ψ := by
    let j : patchBox → standardHandlebody 3 := fun q => ⟨(q : Space) - vertical, hmemV q q.2⟩
    have hje : IsEmbedding j := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      ((Homeomorph.subRight vertical).isEmbedding.comp IsEmbedding.subtypeVal)
    have e : patchBox.domRestrict ψ = capHomeomorph.symm ∘ j :=
      funext fun q => dif_pos (hmemV q q.2)
    refine ⟨continuousOn_iff_continuous_domRestrict.2 (e ▸ capHomeomorph.symm.continuous.comp
      hje.continuous), e ▸ capHomeomorph.symm.isOpenEmbedding.comp ⟨hje, ?_⟩,
      fun p q h2 hpq => ?_⟩
    · have hr : range j = Subtype.val ⁻¹' {v : Space | v 0 ∈ Ioo (-1 : ℝ) 1 ∧
          v 1 ∈ Ioo (1 / 2 : ℝ) 1 ∧ -1 < v 2} := by
        ext v
        constructor
        · rintro ⟨q, rfl⟩
          simp [j, vertical]
          exact ⟨q.2.1, ⟨by linarith [q.2.2.1.1], q.2.2.1.2⟩, q.2.2.2.1⟩
        · rintro ⟨h0, h1, h2⟩
          have hz : (v : Space) 2 ≤ 0 := by
            rcases v.2.2.2 with h | ⟨-, i, hi⟩
            · exact h.2
            · have : (v : Space) 1 ^ 2 ≤ (1 / 12) ^ 2 :=
                (le_add_of_nonneg_left (sq_nonneg _)).trans hi
              nlinarith [h1.1]
          exact ⟨⟨(v : Space) + vertical, ⟨by simpa [vertical] using h0,
            by simpa [vertical] using h1, by simp [vertical]; constructor <;> linarith⟩⟩,
            Subtype.ext (add_sub_cancel_right _ _)⟩
      rw [hr]
      exact ((isOpen_Ioo.preimage (continuous_coord 0)).inter
        ((isOpen_Ioo.preimage (continuous_coord 1)).inter
          (isOpen_lt continuous_const (continuous_coord 2)))).preimage continuous_subtype_val
    · apply capHomeomorph.injective
      refine Subtype.ext ((capHomeomorph_param p).trans ?_)
      simp [ψ, hmemV q q.2, hpq]
  obtain ⟨ψ', hψ', hc'⟩ := preservesBoundaryOrientation_iff.1
    capCobordism.preservesBoundaryOrientation
  let p₀ : Space := !₂[0, 3 / 4, 1 / 2]
  have hp₀ : p₀ ∈ patchInterior := patchInterior_nonempty
  have hψ₀ := hψ.carries_of_carries hψ' hM (isFamilyOn_localClass _ hM) hc' hp₀
  let D : Set Space := patchInterior ∩ {p | |p 0| * 18 < 3 * p 2}
  have hD : IsOpen D := isOpen_patchInterior.inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hp₀D : p₀ ∈ D := ⟨hp₀, by simp [p₀]⟩
  have heq : ∀ p ∈ D, capExtend (patchScale p) = ψ p := fun p hp => by
    have hpl := capPlace_sub_vertical hp.2.le hp.1.2.2.2.le
    have hint : p - vertical ∈ interior (standardHandlebody 3) :=
      lowerBoxInterior_subset_interior ⟨by simpa [vertical] using abs_lt.2 ⟨hp.1.1.1, hp.1.1.2⟩,
        by simpa [vertical] using abs_lt.2 ⟨by linarith [hp.1.2.1.1], hp.1.2.1.2⟩,
        by simp [vertical]; linarith [hp.1.2.2.1], by simp [vertical]; exact hp.1.2.2.2⟩
    have hw : patchScale p ∈ handlebodyRegion := ⟨_, hint, hpl⟩
    rw [show capExtend (patchScale p) = capEmbedding ⟨_, hw⟩ from dif_pos hw,
      capEmbedding_eq_of_capPlace hint hpl, show ψ p = _ from dif_pos (interior_subset hint)]
  have hcomp : Carries spaceClass (localClass capCobordism.orientation)
      (capExtend ∘ patchScale) p₀ :=
    hψ₀.congr (Filter.eventually_of_mem (hD.mem_nhds hp₀D) fun p hp => (heq p hp).symm)
  have hat := Carries.of_comp isOpen_univ (mem_univ p₀)
    (patchScale.toHomeomorph.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)
    (carries_spaceClass_linear patchScale det_patchScale_pos p₀) hcomp
  have hmem₀ : patchScale p₀ ∈ handlebodyRegion :=
    ⟨p₀ - vertical, lowerBoxInterior_subset_interior ⟨by simp [p₀, vertical],
      by simp [p₀, vertical, abs_lt]; norm_num, by simp [p₀, vertical]; norm_num,
      by simp [p₀, vertical]; norm_num⟩, capPlace_sub_vertical hp₀D.2.le (by simp [p₀]; norm_num)⟩
  exact LocalDegree.carries_of_carries
    (isFamilyOn_spaceClass.mono handlebodyRegion.isOpen (subset_univ _))
    (isFamilyOn_localClass _ hM) isPreconnected_handlebodyRegion hemb
    (fun y hy => (capExtend_coe ⟨y, hy⟩).symm ▸ capEmbedding_mem_interior _) hmem₀ hat hx

/-- **The piece of the cap** round the flat Y-clasper. -/
def capPiece : capCobordism.InteriorPiece where
  space :=
    { carrier := handlebodyRegion
      orientation :=
        haveI : IsManifold (𝓡 3) 1 Space := inferInstance
        (Manifold.Orientation.ofModel (𝓡 3)
          (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin.symm)
            spaceOrientation)).restrictOpens handlebodyRegion }
  map := capEmbedding
  isOrientedPiece := by
    have hM := capCobordism.isTopologicalManifold
    have := hM.t2Space
    refine ⟨isOpenEmbedding_capEmbedding, fun w => ?_⟩
    set T := (extChartAt (𝓡 3) w).target
    have hval : ∀ q ∈ T, (((extChartAt (𝓡 3) w).symm q : handlebodyRegion) : Space) = q :=
      fun q hq => by
        have h1 := (extChartAt (𝓡 3) w).right_inv hq
        rw [Manifold.extChartAt_opens_apply] at h1
        simpa [chartAt_self_eq] using h1
    have hg : ContinuousOn (capEmbedding ∘ (extChartAt (𝓡 3) w).symm) T :=
      isOpenEmbedding_capEmbedding.continuous.comp_continuousOn (continuousOn_extChartAt_symm w)
    have hT : IsOpen T := isOpen_extChartAt_target w
    have hwT : (w : Space) ∈ T := by
      have h1 := mem_extChartAt_target (I := 𝓡 3) w
      rw [Manifold.extChartAt_opens_apply] at h1
      simpa [T, chartAt_self_eq] using h1
    have heq : EqOn (capEmbedding ∘ (extChartAt (𝓡 3) w).symm) capExtend T := fun q hq => by
      conv_rhs => rw [← hval q hq]
      exact (capExtend_coe _).symm
    have hinj : InjOn (capEmbedding ∘ (extChartAt (𝓡 3) w).symm) T := fun a ha b hb h => by
      rw [← hval a ha, ← hval b hb, isOpenEmbedding_capEmbedding.injective h]
    refine ⟨hg, capEmbedding_mem_interior w, ?_⟩
    rw [show Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
      (((Manifold.Orientation.ofModel (𝓡 3)
        (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin.symm)
          spaceOrientation)).restrictOpens handlebodyRegion).toFun w) = spaceOrientation from
      reindex_reindex_finCongr _ _, localClass_eq _ ⟨capEmbedding w, capEmbedding_mem_interior w⟩]
    have hx : (capEmbedding ∘ (extChartAt (𝓡 3) w).symm) (w : Space) = capEmbedding w := by
      rw [Function.comp_apply]
      exact congrArg capEmbedding (Subtype.ext (hval _ hwT))
    show HasSimplexClass hg (capEmbedding w) spaceOrientation
      (localClass capCobordism.orientation (capEmbedding w))
    rw [← hx]
    exact (hasSimplexClass_iff_carries hg hinj hT Subset.rfl hwT _).2
      ((carries_capExtend w.2).congr (Filter.eventually_of_mem (hT.mem_nhds hwT)
        fun q hq => (heq hq).symm))

end FiniteTypeFoundations

end
