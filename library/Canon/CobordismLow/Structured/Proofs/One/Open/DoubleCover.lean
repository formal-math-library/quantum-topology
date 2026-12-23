import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.CobordismLow.Structured.Proofs.One.Open.UnitTangents

/-!
# The orientation double cover of a family of bordisms of dimension one

The unit tangent vectors of a family of bordisms, coded in more coordinates with the same times,
form a family of bordisms with a tautological framing.  It has no compact piece when the family
has none, and changing the sign of the vector reverses the framing.

## Main definitions

* `CobordismLow.DimensionOne.doubleCover`: the family of the unit tangent vectors.
* `CobordismLow.DimensionOne.coverFraming`: its tautological framing.
* `CobordismLow.DimensionOne.coverMirror`: the change of the sign of the vector.

## Main results

* `CobordismLow.DimensionOne.hasNoCompactPiece_doubleCover`: it has no compact piece.
* `CobordismLow.DimensionOne.coverFraming_mirror`: the mirror reverses the framing.
-/

open CategoryTheory Set Filter Canon.Bordism
open scoped Topology

namespace CobordismLow.DimensionOne

/-- The space of the first `N` height coordinates and the time. -/
abbrev CoordSpace (N : ℕ) : Type := (Fin N → ℝ) × (Fin 1 → ℝ)

/-- A point and a vector in `N` coordinates as a point in `2 N + 1` coordinates of the same
time. -/
noncomputable def tangentCode (N : ℕ) :
    (CoordSpace N × CoordSpace N) ≃L[ℝ] CoordSpace (N + (N + 1)) :=
  let e : ((Fin N → ℝ) × CoordSpace N) ≃ₗ[ℝ] (Fin (N + (N + 1)) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ (e (z.1.1, z.2), z.1.2)
      map_add' := fun z z' ↦ Prod.ext (e.map_add (z.1.1, z.2) (z'.1.1, z'.2)) rfl
      map_smul' := fun c z ↦ Prod.ext (e.map_smul c (z.1.1, z.2)) rfl
      invFun := fun v ↦ (((e.symm v.1).1, v.2), (e.symm v.1).2)
      left_inv := fun z ↦ by simp
      right_inv := fun v ↦ by simp }

/-- The code of a point, a vector and a parameter in the ambient space. -/
noncomputable def coverPoint {l : ℕ} (N : ℕ)
    (r : (CoordSpace N × CoordSpace N) × Canon.TopologicalSimplex l) : Point 1 l :=
  (inclLinear 1 (N + (N + 1)) (tangentCode N r.1), r.2)

/-- The point, the vector and the parameter of a coded point. -/
noncomputable def coverBack {l : ℕ} (N : ℕ) (p : Point 1 l) :
    (CoordSpace N × CoordSpace N) × Canon.TopologicalSimplex l :=
  ((tangentCode N).symm (projLinear 1 (N + (N + 1)) p.1), p.2)

/-- The change of the sign of the vector of a coded point. -/
noncomputable def coverMirror (N : ℕ) : Canon.Bordism.Ambient 1 →L[ℝ] Canon.Bordism.Ambient 1 :=
  (inclLinear 1 (N + (N + 1))).comp ((tangentCode N).toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ (CoordSpace N) (CoordSpace N)).prod
      (-ContinuousLinearMap.snd ℝ (CoordSpace N) (CoordSpace N))).comp
        ((tangentCode N).symm.toContinuousLinearMap.comp (projLinear 1 (N + (N + 1))))))

variable {l N : ℕ}

/-- Decoding undoes coding. -/
theorem coverBack_coverPoint (r : (CoordSpace N × CoordSpace N) × Canon.TopologicalSimplex l) :
    coverBack N (coverPoint N r) = r :=
  Prod.ext (by simp [coverBack, coverPoint, projLinear_inclLinear]) rfl

/-- The code is continuous. -/
theorem continuous_coverPoint : Continuous (coverPoint (l := l) N) :=
  (((inclLinear 1 _).continuous.comp (tangentCode N).continuous).comp continuous_fst).prodMk
    continuous_snd

/-- Decoding is continuous. -/
theorem continuous_coverBack : Continuous (coverBack (l := l) N) :=
  (((tangentCode N).symm.continuous.comp (projLinear 1 _).continuous).comp continuous_fst).prodMk
    continuous_snd

/-- The mirror changes the sign of the vector of a code. -/
theorem coverMirror_inclLinear (z : CoordSpace N × CoordSpace N) :
    coverMirror N (inclLinear 1 (N + (N + 1)) (tangentCode N z)) =
      inclLinear 1 (N + (N + 1)) (tangentCode N (z.1, -z.2)) := by
  simp [coverMirror, projLinear_inclLinear]

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} (σ : BordismFamily 1 m k a.len)

variable (N) in
/-- The coded unit tangent vectors of a family of bordisms. -/
def coverSet : Set (Point 1 a.len) :=
  coverPoint N '' unitTangents (inclPoint N ⁻¹' σ.total)

/-- In the coordinates of the code the coded unit tangent vectors are the image of the unit
tangent vectors. -/
theorem inclPoint_preimage_coverSet :
    inclPoint (N + (N + 1)) ⁻¹' coverSet N σ =
      Prod.map (tangentCode N) id '' unitTangents (inclPoint N ⁻¹' σ.total) := by
  have h : coverSet N σ = inclPoint (N + (N + 1)) ''
      (Prod.map (tangentCode N) id '' unitTangents (inclPoint N ⁻¹' σ.total)) := by
    rw [image_image, coverSet]
    exact image_congr fun r _ ↦ (inclPoint_eq (Prod.map (tangentCode N) id r)).symm
  rw [h, preimage_image_eq _ inclPoint_injective]

/-- The codes lie in the first coordinates. -/
theorem coverSet_fst_eq_zero {p : Point 1 a.len} (hp : p ∈ coverSet N σ) (j : ℕ)
    (hj : N + (N + 1) ≤ j) : p.1.1 j = 0 := by
  obtain ⟨r, -, rfl⟩ := hp
  simp [coverPoint, inclLinear, not_lt.2 hj]

/-- The tangent line of the coded unit tangent vectors is the code of that of the unit tangent
vectors. -/
theorem verticalTangent_coverSet
    (r : (CoordSpace N × CoordSpace N) × Canon.TopologicalSimplex a.len) :
    verticalTangent (coverSet N σ) (coverPoint N r) =
      (tangentLine (unitTangents (inclPoint N ⁻¹' σ.total)) r).map
        ((inclLinear 1 (N + (N + 1))).comp (tangentCode N).toContinuousLinearMap).toLinearMap := by
  have he : coverPoint N r = inclPoint (N + (N + 1)) (tangentCode N r.1, r.2) :=
    (inclPoint_eq (tangentCode N r.1, r.2)).symm
  have hfib : {v : CoordSpace (N + (N + 1)) | (v, r.2) ∈ inclPoint (N + (N + 1)) ⁻¹' coverSet N σ} =
      (tangentCode N).toContinuousLinearMap ''
        {z | (z, r.2) ∈ unitTangents (inclPoint N ⁻¹' σ.total)} := by
    rw [inclPoint_preimage_coverSet]
    ext v
    constructor
    · rintro ⟨⟨z, s⟩, hz, h⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      obtain rfl : s = r.2 := h₂
      exact ⟨z, hz, h₁⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z, r.2), hz, rfl⟩
  rw [he, verticalTangent_inclPoint fun p hp ↦ coverSet_fst_eq_zero σ hp]
  simp only
  rw [hfib]
  change (Submodule.span ℝ (tangentConeAt ℝ ((tangentCode N).toContinuousLinearMap '' _)
    ((tangentCode N).toContinuousLinearMap r.1))).map _ = _
  rw [tangentConeAt_image _ (tangentCode N).symm.toContinuousLinearMap
    (fun z ↦ (tangentCode N).symm_apply_apply z), Submodule.map_span, Submodule.map_span,
    ← image_comp]
  rfl

variable {σ} (hN : ∀ p ∈ σ.total, ∀ j, N ≤ j → p.1.1 j = 0)
  (hS : IsFibrewiseSubmanifold 1 (inclPoint N ⁻¹' σ.total))

include hS in
/-- A coded limit of unit tangent vectors in the box is coded by one of them. -/
theorem mem_coverSet_of_mem_closure {p : Point 1 a.len} (hp : p ∈ closure (coverSet N σ))
    (hbox : timeParam p ∈ σ.intervals.box) : p ∈ coverSet N σ := by
  have he : coverPoint N (coverBack N p) = p := by
    refine closure_minimal (t := {p | coverPoint N (coverBack N p) = p}) ?_
      (isClosed_eq (continuous_coverPoint.comp continuous_coverBack) continuous_id) hp
    rintro _ ⟨r, -, rfl⟩
    exact congrArg (coverPoint N) (coverBack_coverPoint r)
  have hr : coverBack N p ∈ closure (unitTangents (inclPoint N ⁻¹' σ.total)) := by
    refine map_mem_closure continuous_coverBack hp ?_
    rintro _ ⟨r, hr, rfl⟩
    rwa [coverBack_coverPoint]
  have hbase : inclPoint N ((coverBack N p).1.1, (coverBack N p).2) ∈ σ.total := by
    refine σ.isBordismFamily_total.isClosed _ (map_mem_closure
      (f := fun r : (CoordSpace N × CoordSpace N) × Canon.TopologicalSimplex a.len ↦
        inclPoint N (r.1.1, r.2))
      ((continuous_inclPoint N).comp (by fun_prop)) hr fun r hr ↦ hr.1) ?_
    rw [← he] at hbox
    exact hbox
  exact ⟨_, mem_unitTangents_of_mem_closure hS hr hbase, he⟩

include hN hS in
/-- The coded unit tangent vectors form a family of bordisms. -/
theorem isBordismFamily_coverSet : IsBordismFamily σ.intervals (coverSet N σ) where
  mem_box := by
    rintro _ ⟨r, hr, rfl⟩
    exact show timeParam (inclPoint N (r.1.1, r.2)) ∈ σ.intervals.box from
      σ.isBordismFamily_total.mem_box _ hr.1
  exists_chart := by
    refine ⟨N + (N + 1), fun p hp j hj ↦ coverSet_fst_eq_zero σ hp j hj, ?_⟩
    rw [inclPoint_preimage_coverSet]
    exact (isFibrewiseSubmanifold_unitTangents hS).image_of_retraction
      (tangentCode N).toContinuousLinearMap (tangentCode N).symm.toContinuousLinearMap
      (fun z ↦ (tangentCode N).symm_apply_apply z)
  isClosed _ hp hbox := mem_coverSet_of_mem_closure hS hp hbox
  proper K hK hKbox := by
    have : CompactSpace (Canon.TopologicalSimplex a.len) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
    have hL := σ.isBordismFamily_total.proper K hK hKbox
    have hball : IsCompact {w : CoordSpace N | ‖toEuclidean w‖ = 1} := by
      refine ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (CoordSpace N)))) 1
        ).image (toEuclidean (E := CoordSpace N)).symm.continuous).of_isClosed_subset
        (isClosed_eq (toEuclidean (E := CoordSpace N)).continuous.norm continuous_const)
        fun w hw ↦ ⟨toEuclidean w, by simpa using hw, by simp⟩
    refine ((((hL.image continuous_fst).image (projLinear 1 N).continuous).prod hball).prod
      isCompact_univ |>.image (continuous_coverPoint (l := a.len))).of_isClosed_subset ?_ ?_
    · refine isClosed_of_closure_subset fun p hp ↦ ?_
      have hpK : timeParam p ∈ K := (hK.isClosed.preimage continuous_timeParam).closure_subset_iff.2
        inter_subset_right hp
      exact ⟨mem_coverSet_of_mem_closure hS (closure_mono inter_subset_left hp) (hKbox hpK), hpK⟩
    · rintro _ ⟨⟨r, hr, rfl⟩, hpK⟩
      refine ⟨r, ⟨⟨⟨(inclPoint N (r.1.1, r.2)).1, ⟨_, ⟨hr.1, hpK⟩, rfl⟩, ?_⟩, hr.2.2⟩, trivial⟩,
        rfl⟩
      rw [inclPoint_eq]
      exact projLinear_inclLinear r.1.1
  bounded := by
    have hbd : Bornology.IsBounded
        ((fun p : Point 1 a.len ↦ (projLinear 1 N p.1).1) '' σ.total) := by
      refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
      rw [image_image]
      have := Bornology.forall_isBounded_image_eval_iff.2 σ.isBordismFamily_total.bounded (j : ℕ)
      rw [image_image] at this
      exact this
    have hball : Bornology.IsBounded {w : CoordSpace N | ‖toEuclidean w‖ = 1} :=
      ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (CoordSpace N)))) 1
        ).image (toEuclidean (E := CoordSpace N)).symm.continuous).isBounded.subset
        fun w hw ↦ ⟨toEuclidean w, by simpa using hw, by simp⟩
    let G : (Fin N → ℝ) × CoordSpace N → ℕ → ℝ := fun z ↦
      (inclLinear 1 (N + (N + 1)) (tangentCode N ((z.1, 0), z.2))).1
    have hG : Continuous G := continuous_fst.comp ((inclLinear 1 _).continuous.comp
      ((tangentCode N).continuous.comp (by fun_prop)))
    have hcpt := (hbd.isCompact_closure.prod hball.isCompact_closure).image hG
    refine (Bornology.forall_isBounded_image_eval_iff.1 fun j ↦
      (hcpt.image (continuous_apply j)).isBounded).subset ?_
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    refine ⟨(r.1.1.1, r.1.2), ⟨subset_closure ⟨_, hr.1, ?_⟩, subset_closure hr.2.2⟩, ?_⟩
    · rw [inclPoint_eq]
      exact congrArg Prod.fst (projLinear_inclLinear r.1.1)
    · funext j
      by_cases hj : j < N + (N + 1) <;> simp [G, coverPoint, inclLinear, tangentCode, hj]
  submersive := by
    rintro _ ⟨r, hr, rfl⟩ i j hij w
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain ⟨e, he, hew⟩ := σ.isBordismFamily_total.submersive _ hr.1 0 j hij w
    rw [verticalTangent_inclPoint hN (r.1.1, r.2)] at he
    obtain ⟨v, hv, rfl⟩ := he
    obtain ⟨hz, hz1⟩ := tangentLift_spec hS hr
    have hr₀ : (⟨r.1.2, hr.2.1⟩ :
        tangentLine (inclPoint N ⁻¹' σ.total) (r.1.1, r.2)) ≠ 0 := fun h ↦ by
      simpa [show r.1.2 = 0 from congrArg Subtype.val h] using hr.2.2
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hr₀).1
      (hS.finrank_span_tangentConeAt hr.1) ⟨v, hv⟩
    have hc' : c • r.1.2 = v := congrArg Subtype.val hc
    refine ⟨inclLinear 1 (N + (N + 1))
      (tangentCode N (c • tangentLift (inclPoint N ⁻¹' σ.total) r)), ?_, fun i hi ↦ ?_⟩
    · rw [verticalTangent_coverSet]
      exact Submodule.mem_map_of_mem (f := ((inclLinear 1 (N + (N + 1))).comp
        (tangentCode N).toContinuousLinearMap).toLinearMap) (Submodule.smul_mem _ c hz)
    · rw [← hew i hi, ← hc', ← hz1]
      rfl

/-- The orientation double cover, as a family with one label. -/
noncomputable def doubleCover : BordismFamily 1 1 k a.len where
  intervals := σ.intervals
  part _ := coverSet N σ
  isBordismFamily _ := isBordismFamily_coverSet hN hS
  disjoint β β' h := absurd (Subsingleton.elim β β') h

/-- The points of the double cover are the coded unit tangent vectors. -/
theorem doubleCover_total : (doubleCover hN hS).total = coverSet N σ :=
  iUnion_const (coverSet N σ)

include hN hS in
/-- The double cover has no compact piece when the family has none. -/
theorem hasNoCompactPiece_doubleCover (hσ : HasNoCompactPiece σ) :
    HasNoCompactPiece (doubleCover hN hS) := by
  intro s U hU hc
  set C := U ∩ memberAt (doubleCover hN hS) s
  let π : Canon.Bordism.Ambient 1 →L[ℝ] Canon.Bordism.Ambient 1 :=
    (inclLinear 1 N).comp ((ContinuousLinearMap.fst ℝ (CoordSpace N) (CoordSpace N)).comp
      ((tangentCode N).symm.toContinuousLinearMap.comp (projLinear 1 (N + (N + 1)))))
  have hπ : ∀ z, π (inclLinear 1 (N + (N + 1)) (tangentCode N z)) = inclLinear 1 N z.1 := fun z ↦ by
    simp [π, projLinear_inclLinear]
  have hC : ∀ e ∈ C, ∃ z, (z, s) ∈ unitTangents (inclPoint N ⁻¹' σ.total) ∧
      e = inclLinear 1 (N + (N + 1)) (tangentCode N z) := fun e he ↦ by
    obtain ⟨⟨z, t⟩, hz, h⟩ := (doubleCover_total hN hS).subset he.2
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain rfl : t = s := h₂
    exact ⟨z, hz, h₁.symm⟩
  have hsub : π '' C ⊆ memberAt σ s := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hC e he
    have := hz.1
    rw [mem_preimage, inclPoint_eq] at this
    rw [hπ]
    exact this
  have hnear : ∀ x ∈ π '' C, ∀ᶠ y in 𝓝 x, y ∈ memberAt σ s → y ∈ π '' C := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hC e he
    obtain ⟨ℓ, O, τ, W, W', hO, hW, hqW, -, -, hτ, hval, hbase, hrτ, -⟩ :=
      exists_unitTangents_chart hS hz
    rw [hπ]
    obtain ⟨hrO, -⟩ := hbase _ hqW hz.1
    let f : Canon.Bordism.Ambient 1 → Canon.Bordism.Ambient 1 := fun y ↦
      inclLinear 1 (N + (N + 1)) (tangentCode N (τ (ℓ (projLinear 1 N y), s)))
    have hf : ContinuousAt f (inclLinear 1 N z.1) := by
      refine ((inclLinear 1 _).continuous.comp (tangentCode N).continuous).continuousAt.comp
        (ContinuousAt.comp (g := τ) (hτ.continuousOn.continuousAt (hO.mem_nhds ?_)) (by fun_prop))
      rw [projLinear_inclLinear]
      exact hrO
    have hfz : f (inclLinear 1 N z.1) = inclLinear 1 (N + (N + 1)) (tangentCode N z) := by
      simp [f, projLinear_inclLinear, hrτ]
    have h₁ : ∀ᶠ y in 𝓝 (inclLinear 1 N z.1), f y ∈ U :=
      hf.eventually (hfz.symm ▸ hU.mem_nhds he.1)
    have h₂ : ∀ᶠ y in 𝓝 (inclLinear 1 N z.1), ((projLinear 1 N y, s) : _ × _) ∈ W :=
      ((projLinear 1 N).continuous.prodMk continuous_const).continuousAt.eventually
        (hW.mem_nhds (by simpa [projLinear_inclLinear] using hqW))
    filter_upwards [h₁, h₂] with y hyU hyW hy
    have hyS : ((projLinear 1 N y, s) : _ × _) ∈ inclPoint N ⁻¹' σ.total := by
      rw [mem_preimage, inclPoint_projLinear (hN (y, s) hy)]
      exact hy
    obtain ⟨hyO, hyτ⟩ := hbase _ hyW hyS
    refine ⟨f y, ⟨hyU, (doubleCover_total hN hS).superset
      ⟨(τ (ℓ (projLinear 1 N y), s), s), (hval _ hyO).1, rfl⟩⟩, ?_⟩
    rw [hπ, hyτ]
    exact congrArg Prod.fst (show (inclLinear 1 N (projLinear 1 N y), s) = (y, s) by
      rw [← inclPoint_eq (projLinear 1 N y, s)]
      exact inclPoint_projLinear (hN (y, s) hy))
  have hV : interior {y | y ∈ memberAt σ s → y ∈ π '' C} ∩ memberAt σ s = π '' C :=
    subset_antisymm (fun y hy ↦ interior_subset (s := {y | y ∈ memberAt σ s → y ∈ π '' C})
        hy.1 hy.2)
      fun x hx ↦ ⟨mem_interior_iff_mem_nhds.2 (hnear x hx), hsub hx⟩
  have h := hσ s _ isOpen_interior (by rw [hV]; exact hc.image π.continuous)
  rw [hV] at h
  exact image_eq_empty.1 h

/-- The tautological framing of the double cover. -/
noncomputable def coverFraming : Framing (doubleCover hN hS).total where
  vec p _ := inclLinear 1 (N + (N + 1))
    (tangentCode N (tangentLift (inclPoint N ⁻¹' σ.total) (coverBack N p.1)))
  continuous_vec := by
    have hmem : ∀ p : (doubleCover hN hS).total,
        coverBack N p.1 ∈ unitTangents (inclPoint N ⁻¹' σ.total) := fun p ↦ by
      obtain ⟨r, hr, h⟩ := (doubleCover_total hN hS).subset p.2
      rw [← h, coverBack_coverPoint]
      exact hr
    exact continuous_pi fun _ ↦ ((inclLinear 1 _).continuous.comp (tangentCode N).continuous).comp
      ((continuousOn_tangentLift hS).comp_continuous
        (continuous_coverBack.comp continuous_subtype_val) hmem)
  linearIndependent p := by
    obtain ⟨r, hr, h⟩ := (doubleCover_total hN hS).subset p.2
    refine linearIndependent_unique_iff.2 fun h0 ↦ ?_
    rw [← h, coverBack_coverPoint] at h0
    have := congrArg (fun e ↦ (tangentCode N).symm (projLinear 1 (N + (N + 1)) e)) h0
    simp only [projLinear_inclLinear, ContinuousLinearEquiv.symm_apply_apply, map_zero] at this
    have hw : r.1.2 = 0 := by rw [← (tangentLift_spec hS hr).2, this]; rfl
    simpa [hw] using hr.2.2
  span_eq p := by
    obtain ⟨r, hr, h⟩ := (doubleCover_total hN hS).subset p.2
    rw [range_const, show verticalTangent (doubleCover hN hS).total p.1 =
        verticalTangent (coverSet N σ) p.1 from
          congrArg (fun T ↦ verticalTangent T p.1) (doubleCover_total hN hS),
      ← h, coverBack_coverPoint, verticalTangent_coverSet]
    obtain ⟨hz, hz1⟩ := tangentLift_spec hS hr
    have hz₀ : (⟨_, hz⟩ : tangentLine (unitTangents (inclPoint N ⁻¹' σ.total)) r) ≠ 0 := fun h0 ↦ by
      have hw : r.1.2 = 0 := by
        rw [← hz1, show tangentLift (inclPoint N ⁻¹' σ.total) r = 0 from congrArg Subtype.val h0]
        rfl
      simpa [hw] using hr.2.2
    refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.mem_map_of_mem (f := ((inclLinear 1 (N + (N + 1))).comp
        (tangentCode N).toContinuousLinearMap).toLinearMap) hz)) (Submodule.map_le_iff_le_comap.2
      fun v hv ↦ ?_)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hz₀).1
      ((isFibrewiseSubmanifold_unitTangents hS).finrank_span_tangentConeAt hr) ⟨v, hv⟩
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    rw [← show c • tangentLift (inclPoint N ⁻¹' σ.total) r = v from congrArg Subtype.val hc]
    simp

/-- The mirror keeps the double cover. -/
theorem coverMirror_mem {p : Point 1 a.len} (hp : p ∈ (doubleCover hN hS).total) :
    (coverMirror N p.1, p.2) ∈ (doubleCover hN hS).total := by
  obtain ⟨r, hr, rfl⟩ := (doubleCover_total hN hS).subset hp
  exact (doubleCover_total hN hS).superset ⟨((r.1.1, -r.1.2), r.2), neg_mem_unitTangents hr,
    Prod.ext (coverMirror_inclLinear r.1).symm rfl⟩

/-- The mirror is an involution of the double cover without fixed point, keeping the times. -/
theorem coverMirror_spec {p : Point 1 a.len} (hp : p ∈ (doubleCover hN hS).total) :
    coverMirror N (coverMirror N p.1) = p.1 ∧ coverMirror N p.1 ≠ p.1 ∧
      (coverMirror N p.1).2 = p.1.2 := by
  obtain ⟨r, hr, rfl⟩ := (doubleCover_total hN hS).subset hp
  have he : (coverPoint N r).1 = inclLinear 1 (N + (N + 1)) (tangentCode N r.1) := rfl
  rw [he, coverMirror_inclLinear, coverMirror_inclLinear, neg_neg]
  refine ⟨rfl, fun h ↦ ?_, rfl⟩
  have := congrArg (fun e ↦ ((tangentCode N).symm (projLinear 1 (N + (N + 1)) e)).2) h
  simp only [projLinear_inclLinear, ContinuousLinearEquiv.symm_apply_apply] at this
  have hw : r.1.2 = 0 := neg_eq_self.1 this
  simpa [hw] using hr.2.2

/-- The mirror reverses the framing. -/
theorem coverFraming_mirror (p : (doubleCover hN hS).total) :
    (coverFraming hN hS).vec ⟨_, coverMirror_mem hN hS p.2⟩ 0 =
      -coverMirror N ((coverFraming hN hS).vec p 0) := by
  obtain ⟨r, hr, h⟩ := (doubleCover_total hN hS).subset p.2
  have he : (coverMirror N p.1.1, p.1.2) = coverPoint N ((r.1.1, -r.1.2), r.2) := by
    rw [← h]
    exact Prod.ext (coverMirror_inclLinear r.1) rfl
  change inclLinear 1 _ (tangentCode N (tangentLift _ (coverBack N (coverMirror N p.1.1, p.1.2)))) =
    -coverMirror N (inclLinear 1 _ (tangentCode N (tangentLift _ (coverBack N p.1))))
  rw [he, ← h, coverBack_coverPoint, coverBack_coverPoint, coverMirror_inclLinear,
    tangentLift_neg hS hr, ← map_neg, ← map_neg]
  exact congrArg (fun z ↦ inclLinear 1 _ (tangentCode N z)) (Prod.ext (by simp) (by simp))

end CobordismLow.DimensionOne
