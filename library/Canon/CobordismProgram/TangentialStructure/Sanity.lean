import Canon.CobordismProgram.TangentialStructure
import Canon.Topology.UniversalOrientedBundle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.CompactOpen

/-!
# Tests of the bundle of a tangential structure

* The inner product of a fibre is the sum of the products of the coordinates; on the line
  spanned by the first axis of `ℝ^∞` that vector has length one.
* A map into the total space is continuous exactly when its point of `X` and all coordinates of
  its vector are.
* The charts of the bundle are the pairings with frames, and every point lies in one.
* A constant map gives the product bundle: along a constant first axis the total space is
  `X × ℝ`, by the first coordinate, and every chart is global.
* The topology of the total space is also that of the subspace of `X × ℝ^∞` for the topology
  of the union of the `ℝ^q` on `ℝ^∞`, and the bundle of `θ ∘ g` is the pullback along `g`.
* Along the oriented double cover of `BO(d)` the bundle is the universal oriented bundle.
* The charts of the atlas change by linear maps that vary continuously, and the atlas is closed
  under linear automorphisms of `ℝ^d`.
* On the line at angle `t` of a plane the chart of the first axis has the value `cos t` at the
  unit vector.
* The tautological line bundle over `BO(1)` is not trivial: it has no section without zeros.
-/

namespace CobordismProgram.TangentialStructureSanity

open Bundle Topology TangentialFibre

noncomputable section

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- For a plane of `ℝ^q` the inner product is the sum over the first `q` coordinates. -/
theorem inner_eq_sum_fin {x : X} {q : ℕ}
    (hx : (θ x).1 ≤ LinearMap.range (TopCat.finiteCoordinates q)) (v w : TangentialFibre θ x) :
    inner ℝ v w = ∑ i : Fin q, vec v i * vec w i := by
  have hsub : (vec v).support ⊆ Finset.range q := fun m hm => by
    rw [Finset.mem_range]
    by_contra h
    obtain ⟨u, hu⟩ := hx (vec_mem v)
    rw [Finsupp.mem_support_iff, ← hu, TopCat.finiteCoordinates_apply, dif_neg h] at hm
    exact hm rfl
  rw [Fin.sum_univ_eq_sum_range fun i => vec v i * vec w i]
  exact Finsupp.sum_of_support_subset _ hsub _ fun i _ => zero_mul _

/-- The first axis as a map from a point to the space of lines. -/
noncomputable def axis : C(Unit, TopCat.infiniteGrassmannian 1) :=
  ContinuousMap.const _ (TopCat.infiniteGrassmannianSpan (q := 1)
    ⟨fun _ => EuclideanSpace.single 0 1, by simp⟩)

/-- The first axis has length one in its fibre. -/
theorem exists_unit_vector_axis :
    ∃ v : TangentialFibre axis (), vec v 0 = 1 ∧ ‖v‖ = 1 := by
  have hmem : TopCat.finiteCoordinates 1 (EuclideanSpace.single 0 1) ∈ (axis ()).1 :=
    Submodule.subset_span ⟨0, rfl⟩
  have hv : TopCat.finiteCoordinates 1 (EuclideanSpace.single 0 1) 0 = (1 : ℝ) := by
    simp [TopCat.finiteCoordinates_apply]
  obtain ⟨v, hv'⟩ : ∃ v : TangentialFibre axis (), vec v 0 = 1 :=
    ⟨show ↥(axis ()).1 from ⟨_, hmem⟩, hv⟩
  have hi := inner_eq_sum_fin axis (x := ()) (q := 1)
    (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)) v v
  rw [Fin.sum_univ_one, Fin.val_zero, hv', real_inner_self_eq_norm_sq, one_mul] at hi
  exact ⟨v, hv', (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 hi⟩

/-- A map into the total space is continuous exactly when its point and its coordinates are. -/
theorem continuous_iff_proj_coords {Y : Type} [TopologicalSpace Y]
    (f : Y → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)) :
    Continuous f ↔
      (Continuous fun y => (f y).proj) ∧ ∀ m, Continuous fun y => vec (f y).snd m := by
  constructor
  · intro h
    exact ⟨(FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)).comp h,
      fun m => (continuous_apply m).comp ((continuous_vec θ).comp h)⟩
  · rintro ⟨h1, h2⟩
    exact continuous_induced_rng.2 (h1.prodMk (continuous_pi h2))

/-- A point of the total space is determined by its point of `X` and its vector. -/
theorem eq_of_proj_eq_of_vec_eq
    (p p' : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ))
    (h : p.proj = p'.proj) (hv : vec p.snd = vec p'.snd) : p = p' := by
  obtain ⟨x, v⟩ := p
  obtain ⟨x', v'⟩ := p'
  cases h
  exact congrArg (TotalSpace.mk x) (vec_injective hv)

/-- The preferred chart at a point contains it and pairs a vector with the vectors of a frame. -/
theorem exists_frame_trivializationAt (x : X) :
    ∃ (q : ℕ) (b : Fin d → EuclideanSpace ℝ (Fin q)),
      x ∈ (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) x).baseSet ∧
      ∀ p : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ), ∀ i,
        ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) x) p).2 i =
          ∑ m : Fin q, b i m * vec p.snd m :=
  ⟨_, (Theta.exists_mem_chartSet (θ x)).choose_spec.choose,
    mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) x,
    fun _ i => Theta.pairing_apply _ _ i⟩

/-- The chart at a point is linearly bijective on the fibre there. -/
theorem bijective_trivializationAt (x : X) :
    Function.Bijective fun v : TangentialFibre θ x =>
      ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) x) ⟨x, v⟩).2 := by
  let e := trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) x
  have hx := mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) x
  refine ⟨fun v w h => ?_, fun c => ⟨e.symm x c, ?_⟩⟩
  · have hv := e.symm_apply_apply_mk hx v
    have hw := e.symm_apply_apply_mk hx w
    rw [← hv, ← hw]
    exact congrArg (e.symm x) h
  · exact congrArg Prod.snd (e.apply_mk_symm hx c)

/-- The line bundle of a constant axis is the product bundle: the first coordinate gives a
homeomorphism with `X × ℝ`, and each preferred chart is defined everywhere. -/
theorem exists_homeomorph_constant_axis (X : Type) [TopologicalSpace X] :
    (∀ x : X, (trivializationAt (EuclideanSpace ℝ (Fin 1))
      (TangentialFibre (ContinuousMap.const X (axis ()))) x).baseSet = Set.univ) ∧
    ∃ h : TotalSpace (EuclideanSpace ℝ (Fin 1))
        (TangentialFibre (ContinuousMap.const X (axis ()))) ≃ₜ X × ℝ,
      ∀ p, h p = (p.proj, vec p.snd 0) := by
  let θ' : C(X, TopCat.infiniteGrassmannian 1) := ContinuousMap.const X (axis ())
  have hmem : ∀ c : ℝ, Finsupp.single 0 c ∈ (axis ()).1 := fun c => by
    have e : Finsupp.single 0 c =
        c • TopCat.finiteCoordinates 1 (EuclideanSpace.single (0 : Fin 1) 1) := by
      ext m
      rcases m with _ | m <;> simp [TopCat.finiteCoordinates_apply]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hline : ∀ w ∈ (axis ()).1, Finsupp.single 0 (w 0) = w := fun w hw => by
    obtain ⟨u, rfl⟩ := (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩) : (axis ()).1 ≤
        LinearMap.range (TopCat.finiteCoordinates 1)) hw
    ext m
    rcases m with _ | m <;> simp [TopCat.finiteCoordinates_apply]
  let g : X × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 1)) (TangentialFibre θ') := fun q =>
    ⟨q.1, show ↥(θ' q.1).1 from ⟨Finsupp.single 0 q.2, hmem q.2⟩⟩
  refine ⟨fun x => Set.eq_univ_of_forall fun _ => mem_baseSet_trivializationAt
    (EuclideanSpace ℝ (Fin 1)) (TangentialFibre θ') x, {
    toFun := fun p => (p.proj, vec p.snd 0)
    invFun := g
    left_inv := fun p => eq_of_proj_eq_of_vec_eq θ' _ _ rfl (hline _ (vec_mem p.snd))
    right_inv := fun q => Prod.ext rfl (Finsupp.single_eq_same (M := ℝ))
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun _ => rfl⟩
  · have h := (continuous_iff_proj_coords θ' id).1 continuous_id
    exact h.1.prodMk (h.2 0)
  · refine (continuous_iff_proj_coords θ' g).2 ⟨continuous_fst, fun m => ?_⟩
    change Continuous fun q : X × ℝ => Finsupp.single 0 q.2 m
    rcases m with _ | m
    · simp only [Finsupp.single_eq_same]
      exact continuous_snd
    · simp only [Finsupp.single_eq_of_ne (Nat.succ_ne_zero m)]
      exact continuous_const

/-- The coordinates of a vector of `ℝ^∞` with the topology of the union are continuous. -/
theorem continuous_realInfinity_apply (m : ℕ) :
    Continuous fun w : TopCat.realInfinity => (show ℕ →₀ ℝ from w) m := by
  refine continuous_iSup_dom.2 fun q => continuous_coinduced_dom.2 ?_
  change Continuous fun u : EuclideanSpace ℝ (Fin q) => TopCat.finiteCoordinates q u m
  simp only [TopCat.finiteCoordinates_apply]
  split_ifs with h
  · fun_prop
  · exact continuous_const

/-- The inclusion of `ℝ^q` into the union is continuous. -/
theorem continuous_finiteCoordinates (q : ℕ) :
    Continuous fun u : EuclideanSpace ℝ (Fin q) =>
      (show TopCat.realInfinity from TopCat.finiteCoordinates q u) :=
  continuous_iSup_rng (i := q) continuous_coinduced_rng

open scoped Classical in
/-- The vector of a plane with given coordinates in a chart, as a point of the union. -/
def liftInf {q₀ : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin q₀))
    (W : TopCat.infiniteGrassmannian d) (c : Fin d → ℝ) : TopCat.realInfinity :=
  if h : W ∈ Theta.chartSet b then (Theta.chartLiftLinear b W h c : ℕ →₀ ℝ) else (0 : ℕ →₀ ℝ)

/-- On the planes of frames of `ℝ^q` the lift is given by the inverse pairing matrix. -/
theorem liftInf_plane {q₀ q : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin q₀))
    (v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v})
    (hv : Theta.plane d q v ∈ Theta.chartSet b) (c : Fin d → ℝ) :
    liftInf b (Theta.plane d q v) c = TopCat.finiteCoordinates q
      (∑ j, ((Theta.pairingMatrix b v.1)⁻¹.mulVec c) j • v.1 j) := by
  have hdet := (Theta.frameSpan_mem_chartSet_iff b v.1 v.2.linearIndependent).1 hv
  have h := Theta.chartLift_frameSpan b v.1 v.2.linearIndependent hdet c
  rw [← Theta.plane_eq_frameSpan, Theta.chartLift, dif_pos hv] at h
  refine (dif_pos (c := Theta.plane d q v ∈ Theta.chartSet b) hv).trans ?_
  refine (DFunLike.coe_injective h).trans ?_
  simp [map_sum, map_smul]

/-- The vector with given coordinates in a chart depends continuously, in the topology of the
union of the spaces `ℝ^q`, on the plane and the coordinates together. -/
theorem continuousOn_liftInf {q₀ : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin q₀)) :
    ContinuousOn (fun p : TopCat.infiniteGrassmannian d × (Fin d → ℝ) => liftInf b p.1 p.2)
      (Theta.chartSet b ×ˢ Set.univ) := by
  have hfix : ∀ W, Continuous (liftInf b W) := by
    intro W
    by_cases hW : W ∈ Theta.chartSet b
    · obtain ⟨q, v, rfl⟩ := Theta.exists_plane_eq W
      refine Continuous.congr ?_ fun c => (liftInf_plane b v hW c).symm
      exact (continuous_finiteCoordinates q).comp (continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp
          (continuous_const.matrix_mulVec continuous_id)).smul continuous_const)
    · exact continuous_const.congr fun c => (dif_neg hW).symm
  let L : TopCat.infiniteGrassmannian d → C(Fin d → ℝ, TopCat.realInfinity) :=
    fun W => ⟨liftInf b W, hfix W⟩
  have hL : ContinuousOn L (Theta.chartSet b) :=
    Theta.continuousOn_of_frames (Theta.isOpen_chartSet b) fun q => by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      let P := {v : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} //
        v ∈ Theta.plane d q ⁻¹' Theta.chartSet b}
      have hdet : ∀ p : P × (Fin d → ℝ), (Theta.pairingMatrix b p.1.1.1).det ≠ 0 := fun p =>
        (Theta.frameSpan_mem_chartSet_iff b p.1.1.1 p.1.1.2.linearIndependent).1 p.1.2
      have hM : Continuous fun p : P × (Fin d → ℝ) => Theta.pairingMatrix b p.1.1.1 :=
        (Theta.continuous_pairingMatrix b q).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
      have hMi : Continuous fun p : P × (Fin d → ℝ) => (Theta.pairingMatrix b p.1.1.1)⁻¹ :=
        continuous_iff_continuousAt.2 fun p => (continuousAt_matrix_inv _
          (NormedRing.inverse_continuousAt (Units.mk0 _ (hdet p)))).comp
            (f := fun p : P × (Fin d → ℝ) => Theta.pairingMatrix b p.1.1.1) hM.continuousAt
      have hsum : Continuous fun p : P × (Fin d → ℝ) =>
          ∑ j, ((Theta.pairingMatrix b p.1.1.1)⁻¹.mulVec p.2) j • p.1.1.1 j :=
        continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).comp (hMi.matrix_mulVec continuous_snd)).smul
            ((continuous_apply j).comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
      exact ((continuous_finiteCoordinates q).comp hsum).congr
        fun p => (liftInf_plane b p.1.1 p.1.2 p.2).symm
  rw [continuousOn_iff_continuous_domRestrict]
  have h2 : Continuous fun p : Theta.chartSet b × (Fin d → ℝ) => L p.1.1 p.2 :=
    ContinuousMap.continuous_uncurry_of_continuous
      ⟨(Theta.chartSet b).domRestrict L, hL.domRestrict⟩
  exact (h2.comp (f := fun p : ↥(Theta.chartSet b ×ˢ (Set.univ : Set (Fin d → ℝ))) =>
    ((⟨p.1.1, p.2.1⟩, p.1.2) : Theta.chartSet b × (Fin d → ℝ)))
    (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)))

/-- The topology of the total space is that of the subspace of `X × ℝ^∞` for the topology of
the union of the spaces `ℝ^q` on `ℝ^∞`: taking coordinates for it does no harm. -/
theorem totalSpaceTopology_eq_realInfinity :
    (inferInstance : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ))) =
      TopologicalSpace.induced
        (fun p => ((p.proj, vec p.snd) : X × TopCat.realInfinity)) inferInstance := by
  refine le_antisymm ?_ ?_
  · refine continuous_iff_le_induced.1 (continuous_iff_continuousAt.2 fun p => ?_)
    have hp := (continuous_iff_proj_coords θ id).1 continuous_id
    let q := (Theta.exists_mem_chartSet (θ p.proj)).choose
    obtain ⟨b, hb⟩ : ∃ b : Fin d → EuclideanSpace ℝ (Fin q), θ p.proj ∈ Theta.chartSet b :=
      (Theta.exists_mem_chartSet (θ p.proj)).choose_spec
    let U : Set (TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)) :=
      TotalSpace.proj ⁻¹' (θ ⁻¹' Theta.chartSet b)
    have hU : IsOpen U := ((Theta.isOpen_chartSet b).preimage θ.continuous).preimage hp.1
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hb)
    refine ContinuousOn.congr ((hp.1.continuousOn).prodMk
      ((continuousOn_liftInf b).comp
        (f := fun p : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) =>
          (θ p.proj, Theta.pairing b (vec p.snd)))
        ((θ.continuous.comp hp.1).prodMk
          ((Theta.pairing b).continuous.comp (continuous_vec θ))).continuousOn
        fun p hp => ⟨hp, trivial⟩)) fun p' hp' => Prod.ext rfl ?_
    have hp'' : θ p'.proj ∈ Theta.chartSet b := hp'
    have h := Theta.chartLift_pairing b hp'' (vec_mem p'.snd)
    rw [Theta.chartLift, dif_pos hp''] at h
    have h' := DFunLike.coe_injective h
    exact ((dif_pos hp'').trans h').symm
  · let Ψ : X × TopCat.realInfinity → X × (ℕ → ℝ) :=
      fun z => (z.1, fun m => (show ℕ →₀ ℝ from z.2) m)
    have hΨ : Continuous Ψ := continuous_fst.prodMk
      (continuous_pi fun m => (continuous_realInfinity_apply m).comp continuous_snd)
    exact (induced_mono (continuous_iff_le_induced.1 hΨ)).trans (le_of_eq induced_compose)

/-- The bundle of `θ` is the space of pairs `(x, v)` with `v ∈ θ x` in `X × ℝ^∞`, and each chart
of its atlas pairs the vectors with a frame. -/
theorem exists_homeomorph_pairs :
    ∃ h : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) ≃ₜ
        {z : X × TopCat.realInfinity // z.2 ∈ (θ z.1).1},
      (∀ p, (h p).1 = (p.proj, vec p.snd)) ∧
      ∀ e ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ),
        ∃ (q : ℕ) (b : Fin d → EuclideanSpace ℝ (Fin q)), ∀ p i,
          (e p).2 i = ∑ m : Fin q, b i m * (show ℕ →₀ ℝ from (h p).1.2) m := by
  refine ⟨{
    toFun := fun p => ⟨(p.proj, vec p.snd), vec_mem p.snd⟩
    invFun := fun z => ⟨z.1.1, show ↥(θ z.1.1).1 from ⟨z.1.2, z.2⟩⟩
    left_inv := fun p => rfl
    right_inv := fun z => rfl
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun p => rfl, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    exact continuous_iff_le_induced.2 (totalSpaceTopology_eq_realInfinity θ).le
  · exact (continuous_iff_proj_coords θ _).2 ⟨continuous_fst.comp continuous_subtype_val,
      fun m => (continuous_realInfinity_apply m).comp (continuous_snd.comp continuous_subtype_val)⟩
  · rintro _ ⟨q, b, rfl⟩
    exact ⟨q, b, fun p i => Theta.pairing_apply b _ i⟩

/-- The total space is the space of the pairs `(x, v)` with `v ∈ θ x` in `X × ℝ^∞`. -/
theorem exists_homeomorph_realInfinity :
    ∃ h : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) ≃ₜ
        {z : X × TopCat.realInfinity // z.2 ∈ (θ z.1).1},
      ∀ p, (h p).1 = (p.proj, vec p.snd) :=
  let ⟨h, hh, _⟩ := exists_homeomorph_pairs θ
  ⟨h, hh⟩

/-- The bundle of the oriented double cover `BSO(d) → BO(d)` is the universal oriented bundle:
the map that keeps the oriented plane and the vector is a homeomorphism of the total spaces, and
each chart identifies the oriented planes over its base set linearly with `ℝ^d`. -/
theorem exists_homeomorph_universalOrientedBundle (d : ℕ) :
    ∃ h : {z : TopCat.infiniteOrientedGrassmannian d × TopCat.realInfinity // z.2 ∈ z.1.1.1} ≃ₜ
        TotalSpace (EuclideanSpace ℝ (Fin d))
          (TangentialFibre (TopCat.orientedGrassmannianCover d).hom),
      (∀ z, (h z).proj = (TopCat.universalOrientedBundle d).1.hom z ∧ vec (h z).snd = z.1.2) ∧
      ∀ e ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin d))
          (TangentialFibre (TopCat.orientedGrassmannianCover d).hom),
        ∀ ℓ ∈ e.baseSet, ∃ L : ℓ.1.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
          ∀ v : ℓ.1.1, e (h ⟨(ℓ, v.1), v.2⟩) = (ℓ, L v) := by
  obtain ⟨h, hh⟩ := exists_homeomorph_realInfinity (TopCat.orientedGrassmannianCover d).hom
  have hs : ∀ z, vec (h.symm z).snd = z.1.2 ∧ (h.symm z).proj = z.1.1 := fun z => by
    have := hh (h.symm z)
    rw [h.apply_symm_apply] at this
    exact ⟨(congrArg Prod.snd this).symm, (congrArg Prod.fst this).symm⟩
  refine ⟨h.symm, fun z => ⟨(hs z).2, (hs z).1⟩, ?_⟩
  rintro _ ⟨q, b, rfl⟩ ℓ hℓ
  have hb : Function.Bijective ((Theta.pairingFinsupp b).domRestrict ℓ.1.1) := hℓ
  refine ⟨(LinearEquiv.ofBijective _ hb).trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm,
    fun v => Prod.ext (hs ⟨(ℓ, v.1), v.2⟩).2 ?_⟩
  change WithLp.toLp 2 (Theta.pairing b (vec (h.symm ⟨(ℓ, v.1), v.2⟩).snd)) = _
  rw [(hs ⟨(ℓ, v.1), v.2⟩).1]
  rfl

/-- The bundle of a composite `θ ∘ g` is the pullback along `g` of the bundle of `θ`: pairs of
a point `y` and a point of the bundle of `θ` over `g y`, with the same vector, and each chart of
the bundle of `θ` gives a chart over the inverse image of its base set. -/
theorem exists_homeomorph_pullback {Y : Type} [TopologicalSpace Y] (g : C(Y, X)) :
    ∃ h : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre (θ.comp g)) ≃ₜ
        {z : Y × TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) // g z.1 = z.2.proj},
      (∀ p, (h p).1.1 = p.proj ∧ vec (h p).1.2.snd = vec p.snd) ∧
      ∀ e ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ),
        ∃ e' ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin d))
            (TangentialFibre (θ.comp g)),
          e'.baseSet = g ⁻¹' e.baseSet ∧ ∀ p, (e' p).2 = (e (h p).1.2).2 := by
  refine ⟨{
    toFun := fun p => ⟨(p.proj, ⟨g p.proj, show ↥(θ (g p.proj)).1 from ⟨vec p.snd, vec_mem p.snd⟩⟩),
      rfl⟩
    invFun := fun z => ⟨z.1.1, show ↥(θ (g z.1.1)).1 from
      ⟨vec z.1.2.snd, z.2.symm ▸ vec_mem z.1.2.snd⟩⟩
    left_inv := fun p => rfl
    right_inv := fun z => Subtype.ext (Prod.ext rfl
      (eq_of_proj_eq_of_vec_eq θ _ _ z.2 rfl))
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun p => ⟨rfl, rfl⟩, ?_⟩
  · have h := (continuous_iff_proj_coords (θ.comp g) id).1 continuous_id
    exact Continuous.subtype_mk (h.1.prodMk
      ((continuous_iff_proj_coords θ _).2 ⟨g.continuous.comp h.1, h.2⟩)) _
  · have h := (continuous_iff_proj_coords θ id).1 continuous_id
    exact (continuous_iff_proj_coords (θ.comp g) _).2
      ⟨continuous_fst.comp continuous_subtype_val,
        fun m => (h.2 m).comp (continuous_snd.comp continuous_subtype_val)⟩
  · rintro _ ⟨q, b, rfl⟩
    exact ⟨triv (θ.comp g) b, ⟨q, b, rfl⟩, rfl, fun p => rfl⟩

/-- Each chart of the atlas is linear on the fibres. -/
theorem isLinearMap_atlas
    (e : Trivialization (EuclideanSpace ℝ (Fin d))
      (π (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)))
    (he : e ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ))
    {x : X} (hx : x ∈ e.baseSet) :
    IsLinearMap ℝ fun v : TangentialFibre θ x => (e ⟨x, v⟩).2 :=
  have : MemTrivializationAtlas e := ⟨he⟩
  (Trivialization.IsLinear.linear (R := ℝ) (e := e) x hx)

/-- Between two charts of the atlas the coordinates change by a linear map that varies
continuously with the point. -/
theorem exists_continuousOn_transition
    (e e' : Trivialization (EuclideanSpace ℝ (Fin d))
      (π (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)))
    (he : e ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ))
    (he' : e' ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)) :
    ∃ A : X → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      ContinuousOn A (e.baseSet ∩ e'.baseSet) ∧
      ∀ x ∈ e.baseSet ∩ e'.baseSet, ∀ v : TangentialFibre θ x,
        (e' ⟨x, v⟩).2 = A x (e ⟨x, v⟩).2 := by
  have : MemTrivializationAtlas e := ⟨he⟩
  have : MemTrivializationAtlas e' := ⟨he'⟩
  refine ⟨fun x => (Trivialization.coordChangeL ℝ e e' x :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
    continuousOn_coordChange ℝ e e', fun x hx v => ?_⟩
  change _ = Trivialization.coordChangeL ℝ e e' x (e ⟨x, v⟩).2
  rw [Trivialization.coordChangeL_apply' _ _ hx]
  refine congrArg (fun p => (e' p).2) ?_
  rw [show (x, (e ⟨x, v⟩).2) = e ⟨x, v⟩ from Prod.ext (e.coe_fst' (x := ⟨x, v⟩) hx.1).symm rfl]
  exact (e.symm_apply_apply (e.mem_source.2 hx.1)).symm

/-- The vector `(cos t, sin t)` has length one. -/
theorem orthonormal_cos_sin (t : ℝ) : Orthonormal ℝ fun _ : Fin 1 =>
    (WithLp.toLp 2 ![Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) :=
  orthonormal_iff_ite.2 fun i j => by
    obtain rfl := Subsingleton.elim i j
    rw [if_pos rfl, PiLp.inner_apply, Fin.sum_univ_two]
    simpa [pow_two] using Real.cos_sq_add_sin_sq t

/-- The line at angle `t` of the plane of the first two coordinates. -/
def rotatingLine : C(ℝ, TopCat.infiniteGrassmannian 1) :=
  ⟨fun t => TopCat.infiniteGrassmannianSpan (n := 1) (q := 2) ⟨_, orthonormal_cos_sin t⟩,
    (Theta.continuous_plane 2).comp (Continuous.subtype_mk (continuous_pi fun _ =>
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop)) _)⟩

/-- In the chart of the first axis the unit vector `(cos t, sin t)` of the line at angle `t` has
the coordinate `cos t`; the chart is defined over the angles `t` with `cos t ≠ 0`. -/
theorem exists_chart_rotatingLine :
    ∃ e ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin 1))
        (TangentialFibre rotatingLine),
      e.baseSet = {t | Real.cos t ≠ 0} ∧
      ∀ (t : ℝ) (v : TangentialFibre rotatingLine t),
        vec v = TopCat.finiteCoordinates 2 (WithLp.toLp 2 ![Real.cos t, Real.sin t]) →
          (e ⟨t, v⟩).2 0 = Real.cos t := by
  let b : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ => EuclideanSpace.single 0 1
  have hb : ∀ t i, Theta.pairing b
      (TopCat.finiteCoordinates 2 (WithLp.toLp 2 ![Real.cos t, Real.sin t])) i = Real.cos t := by
    intro t i
    rw [Theta.pairing_apply, Fin.sum_univ_one, TopCat.finiteCoordinates_apply]
    simp [b]
  refine ⟨triv rotatingLine b, ⟨1, b, rfl⟩, Set.ext fun t => ?_, fun t v hv => ?_⟩
  · refine (Theta.frameSpan_mem_chartSet_iff b _
      (orthonormal_cos_sin t).linearIndependent).trans ?_
    rw [Matrix.det_fin_one]
    exact not_congr (by rw [Theta.pairingMatrix, Matrix.of_apply, hb])
  · change Theta.pairing b (vec v) 0 = _
    rw [hv, hb]

/-- The line at angle `t` consists of the multiples of `(cos t, sin t)`. -/
theorem mem_rotatingLine {t : ℝ} {w : ℕ →₀ ℝ} :
    w ∈ (rotatingLine t).1 ↔
      ∃ c : ℝ, c • TopCat.finiteCoordinates 2 (WithLp.toLp 2 ![Real.cos t, Real.sin t]) = w := by
  change w ∈ Submodule.span ℝ (Set.range fun _ : Fin 1 =>
    TopCat.finiteCoordinates 2 (WithLp.toLp 2 ![Real.cos t, Real.sin t])) ↔ _
  rw [Set.range_const, Submodule.mem_span_singleton]

/-- The line returns after half a turn. -/
theorem rotatingLine_pi : rotatingLine Real.pi = rotatingLine 0 := by
  refine Subtype.ext (Submodule.ext fun w => ?_)
  rw [mem_rotatingLine, mem_rotatingLine]
  have h : TopCat.finiteCoordinates 2 (WithLp.toLp 2 ![Real.cos Real.pi, Real.sin Real.pi]) =
      -TopCat.finiteCoordinates 2 (WithLp.toLp 2 ![Real.cos 0, Real.sin 0]) := by
    rw [← map_neg]
    refine congrArg _ ?_
    ext i
    fin_cases i <;> simp
  constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨-c, by rw [h]; simp⟩

/-- The tautological line bundle over `BO(1)` is not trivial: it has no continuous section
without zeros, as such a section would change its sign around the loop of the lines of a
plane. -/
theorem not_exists_section_ne_zero :
    ¬ ∃ s : TopCat.infiniteGrassmannian 1 →
        TotalSpace (EuclideanSpace ℝ (Fin 1))
          (TangentialFibre (ContinuousMap.id (TopCat.infiniteGrassmannian 1))),
      Continuous s ∧ ∀ W, (s W).proj = W ∧ vec (s W).snd ≠ 0 := by
  rintro ⟨s, hs, h⟩
  let w : ℝ → ℕ →₀ ℝ := fun t => vec (s (rotatingLine t)).snd
  have hw : ∀ t, ∃ c : ℝ, c ≠ 0 ∧
      c • TopCat.finiteCoordinates 2 (WithLp.toLp 2 ![Real.cos t, Real.sin t]) = w t := by
    intro t
    have hmem : w t ∈ (rotatingLine t).1 := by
      exact (congrArg (fun W : TopCat.infiniteGrassmannian 1 => w t ∈ W.1)
        (h (rotatingLine t)).1).mp (vec_mem (s (rotatingLine t)).snd)
    obtain ⟨c, hc⟩ := mem_rotatingLine.1 hmem
    refine ⟨c, fun h0 => (h (rotatingLine t)).2 ?_, hc⟩
    rw [h0, zero_smul] at hc
    exact hc.symm
  let f : ℝ → ℝ := fun t => w t 0 * Real.cos t + w t 1 * Real.sin t
  have hcoord := ((continuous_iff_proj_coords _ s).1 hs).2
  have hf : Continuous f :=
    ((((hcoord 0).comp rotatingLine.continuous)).mul Real.continuous_cos).add
      (((hcoord 1).comp rotatingLine.continuous).mul Real.continuous_sin)
  have hne : ∀ t, f t ≠ 0 := by
    intro t
    obtain ⟨c, hc, e⟩ := hw t
    have : f t = c := by
      simp only [f, ← e, Finsupp.smul_apply, smul_eq_mul, TopCat.finiteCoordinates_apply]
      simp only [dif_pos zero_lt_two, dif_pos one_lt_two]
      simp only [show (⟨0, zero_lt_two⟩ : Fin 2) = 0 from rfl,
        show (⟨1, one_lt_two⟩ : Fin 2) = 1 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination c * Real.cos_sq_add_sin_sq t
    rw [this]
    exact hc
  have hpi : f Real.pi = -f 0 := by
    have : w Real.pi = w 0 := congrArg (fun W => vec (s W).snd) rotatingLine_pi
    simp [f, this]
  obtain ⟨t, -, ht⟩ : ∃ t ∈ Set.uIcc 0 Real.pi, f t = 0 := by
    refine intermediate_value_uIcc hf.continuousOn ?_
    rw [hpi, Set.mem_uIcc]
    rcases le_total (f 0) 0 with h0 | h0
    · exact .inl ⟨h0, by linarith⟩
    · exact .inr ⟨by linarith, h0⟩
  exact hne t ht

/-- Nor has it a family of non-zero vectors whose coordinates in all charts are continuous. -/
theorem not_exists_section_charts :
    ¬ ∃ s : ∀ W, TangentialFibre (ContinuousMap.id (TopCat.infiniteGrassmannian 1)) W,
      (∀ W, s W ≠ 0) ∧
      ∀ e ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin 1))
          (TangentialFibre (ContinuousMap.id (TopCat.infiniteGrassmannian 1))),
        ContinuousOn (fun W => (e ⟨W, s W⟩).2) e.baseSet := by
  rintro ⟨s, hs, hc⟩
  refine not_exists_section_ne_zero ⟨fun W => ⟨W, s W⟩, continuous_iff_continuousAt.2 fun W =>
    (FiberBundle.continuousAt_totalSpace (EuclideanSpace ℝ (Fin 1)) _).2 ⟨continuousAt_id, ?_⟩,
    fun W => ⟨rfl, fun h => hs W (vec_injective h)⟩⟩
  exact (hc _ (trivialization_mem_atlas _ _ W)).continuousAt
    ((Trivialization.open_baseSet _).mem_nhds (mem_baseSet_trivializationAt _ _ W))

/-- No chart of the atlas covers `BO(1)`. -/
theorem baseSet_ne_univ
    (e : Trivialization (EuclideanSpace ℝ (Fin 1))
      (π (EuclideanSpace ℝ (Fin 1))
        (TangentialFibre (ContinuousMap.id (TopCat.infiniteGrassmannian 1)))))
    (he : e ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin 1))
      (TangentialFibre (ContinuousMap.id (TopCat.infiniteGrassmannian 1)))) :
    e.baseSet ≠ Set.univ := by
  intro h
  have : MemTrivializationAtlas e := ⟨he⟩
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  refine not_exists_section_ne_zero
    ⟨fun W => e.toOpenPartialHomeomorph.symm (W, u), ?_, fun W => ?_⟩
  · refine continuousOn_univ.1 ?_
    refine e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun W _ => ?_
    rw [e.target_eq, h]
    exact ⟨trivial, trivial⟩
  · have hW : W ∈ e.baseSet := h ▸ trivial
    refine ⟨e.proj_symm_apply' hW, fun h0 => ?_⟩
    have h1 : (e (e.toOpenPartialHomeomorph.symm (W, u))).2 = u := by rw [e.apply_symm_apply' hW]
    have hz : (e.toOpenPartialHomeomorph.symm (W, u)).snd = 0 := vec_injective h0
    have hl := isLinearMap_atlas _ e he (x := (e.toOpenPartialHomeomorph.symm (W, u)).proj)
      (h ▸ trivial)
    have hu : u = 0 := by
      rw [← h1, show e.toOpenPartialHomeomorph.symm (W, u) =
        ⟨(e.toOpenPartialHomeomorph.symm (W, u)).proj,
          (e.toOpenPartialHomeomorph.symm (W, u)).snd⟩ from rfl, hz]
      exact hl.map_zero
    exact one_ne_zero (α := ℝ) (by simpa [u] using congrFun (congrArg WithLp.ofLp hu) 0)

/-- The atlas is closed under linear changes of the coordinates: a chart followed by a linear
automorphism of `ℝ^d` is again a chart, with the same base set. -/
theorem exists_mem_atlas_linearEquiv
    (e : Trivialization (EuclideanSpace ℝ (Fin d))
      (π (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)))
    (he : e ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ))
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ e' ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ),
      e'.baseSet = e.baseSet ∧ ∀ p, (e' p).2 = A (e p).2 := by
  obtain ⟨q, b, rfl⟩ := he
  let b' : Fin d → EuclideanSpace ℝ (Fin q) := fun i => ∑ j, A (EuclideanSpace.single j 1) i • b j
  have h (w : ℕ → ℝ) :
      WithLp.toLp 2 (Theta.pairing b' w) = A (WithLp.toLp 2 (Theta.pairing b w)) := by
    ext i
    have hs : WithLp.toLp 2 (Theta.pairing b w) =
        ∑ j, Theta.pairing b w j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    rw [hs, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      Theta.pairing_apply, b', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  refine ⟨triv θ b', ⟨q, b', rfl⟩, Set.ext fun x => ?_, fun p => h _⟩
  let E : (Fin d → ℝ) ≃ (Fin d → ℝ) :=
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.trans (A.trans (WithLp.linearEquiv 2 ℝ _))).toEquiv
  have hE : ⇑((Theta.pairingFinsupp b').domRestrict (θ x).1) =
      E ∘ (Theta.pairingFinsupp b).domRestrict (θ x).1 :=
    funext fun v => congrArg WithLp.ofLp (h _)
  show Function.Bijective ((Theta.pairingFinsupp b').domRestrict (θ x).1) ↔
    Function.Bijective ((Theta.pairingFinsupp b).domRestrict (θ x).1)
  rw [hE]
  exact E.comp_bijective _

/-- Every frame gives a chart of the atlas: it is defined over the points whose planes pair
bijectively with the frame, and there it sends a vector to its pairings with the frame. -/
theorem exists_mem_atlas_frame {q : ℕ} (b : Fin d → EuclideanSpace ℝ (Fin q)) :
    ∃ e ∈ FiberBundle.trivializationAtlas (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ),
      (∀ x : X, x ∈ e.baseSet ↔ Function.Bijective fun (v : TangentialFibre θ x) (i : Fin d) =>
        ∑ m : Fin q, b i m * vec v m) ∧
      ∀ p : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ), ∀ i,
        (e p).2 i = ∑ m : Fin q, b i m * vec p.snd m := by
  refine ⟨triv θ b, ⟨q, b, rfl⟩, fun x => ?_, fun p i => Theta.pairing_apply _ _ i⟩
  show Function.Bijective ((Theta.pairingFinsupp b).domRestrict (θ x).1) ↔ _
  refine iff_of_eq (congrArg Function.Bijective (funext fun v => funext fun i => ?_))
  exact Theta.pairing_apply b (vec v) i

end

end CobordismProgram.TangentialStructureSanity
