/-
Tuples with a crossing of two curves added, as a crossed section of a symmetric product.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AppendedSystems
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossedProducts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.ThinData
import Canon.Lemmas.Gauge.MaurerCartanSmooth
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OpenParts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.StaticFrames

/-!
# Adding a crossing is a crossed section

Let the tori of a symmetric product be glued from those of another surface and two curves that meet
once, in `c`.  The tuples of the carried part, with `c` added, are a submanifold along which the
tori cross in the directions of the two curves.

## Main definitions

* `Supplements.ContactIndependence.sourceTuples`: the tuples of the carried part.
* `Supplements.ContactIndependence.crossingNormal`: the directions of the added point.

## Main results

* `Supplements.ContactIndependence.IsGluedCrossing.isCrossedSection`: the crossed section.
-/

open scoped Manifold ContDiff Topology
open Set Metric SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Stab FarFloer.Signs FarFloer.Sutured
open FarFloer.ContactIndependence (extendCoord restrictCoord extendBorder IsImageRep IsSplitOff)
open SeidelSmith (crossedFrame IsCrossedSection image_blockMap)

noncomputable section

namespace Supplements.ContactIndependence

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {d : ℕ}

/-- The tuples of points of the domain of `e`. -/
def sourceTuples (d : ℕ) (e : OpenPartialHomeomorph S S') :
    TopologicalSpace.Opens (SymmetricProductSpace S d) :=
  ⟨{x | ∀ q ∈ points x, q ∈ e.source}, isOpen_setOf_forall_mem e.open_source⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'} {a b : Fin d → Set S}
  {Tα Tβ : Set (SymmetricProductSpace S' (d + 1))} {ξ η : S' → ℂ} {θ : ℝ}

/-- The velocities of a tuple whose last point `c` moves along the multiples of `v`. -/
def crossingNormal (e : OpenPartialHomeomorph S S') (c : S') (v : ℂ)
    (z : SymmetricProductSpace S d) : (Fin 1 → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  (glueDeriv e (z, c)).comp ((lastSplitting d).inr.comp (scalarBlock v))

section Smooth

variable (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
  (hW : IsOpen W) (hc : c ∈ W)
include he hes hW hc

/-- The velocities depend smoothly on the tuple. -/
theorem contMDiff_crossingNormal (v : ℂ) :
    ContMDiff (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ).tangent ∞
      fun p : sourceTuples d e × (Fin 1 → ℂ) =>
        (⟨gluePoint e (p.1, c), crossingNormal e c v p.1 p.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))) := by
  have hu : UniqueMDiffOn (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, ℂ)) (piece d e W) :=
    (isOpen_piece hW).uniqueMDiffOn
  have h1 : ContMDiffOn (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (gluePoint e)
      (piece d e W) := fun q hq => (contMDiffAt_gluePoint he hes hq).contMDiffWithinAt
  have h2 := h1.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hu
  have h3 : ContMDiff (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      fun p : sourceTuples d e × (Fin 1 → ℂ) =>
        (⟨p.1, 0⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (M := SymmetricProductSpace S d))).comp (contMDiff_subtype_val.comp contMDiff_fst)
  have h4 : ContMDiff (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℂ).tangent ∞
      fun p : sourceTuples d e × (Fin 1 → ℂ) =>
        (⟨c, v * p.2 0⟩ : TangentBundle 𝓘(ℝ, ℂ) S') := fun p =>
    Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_const, (ContDiff.contMDiff (𝕜 := ℝ)
      (f := fun w : Fin 1 → ℂ => v * w 0) (by fun_prop)).comp contMDiff_snd p
        |>.congr_of_eventuallyEq (.of_forall fun _ =>
          TangentBundle.trivializationAt_snd_of_proj_eq _ _ rfl)⟩
  have h5 := contMDiff_equivTangentBundleProd_symm.comp (h3.prodMk h4)
  refine (h2.comp_contMDiff h5 fun p => ?_).congr fun p => ?_
  · exact ⟨p.1.2, hc⟩
  · have hp : ((p.1 : SymmetricProductSpace S d), c) ∈ piece d e W := ⟨p.1.2, hc⟩
    have h6 := mfderivWithin_eq_mfderiv (hu _ hp)
      ((contMDiffAt_gluePoint he hes hp).mdifferentiableAt (by simp))
    refine (Bundle.TotalSpace.mk_inj (F := Fin (d + 1) → ℂ)).2 (Eq.trans ?_
      (DFunLike.congr_fun h6.symm ((0, v * p.2 0) : (Fin d → ℂ) × ℂ)))
    rw [crossingNormal, ContinuousLinearMap.comp_apply, glueDeriv_apply]
    simp only [ContinuousLinearMap.comp_apply, FibreSplitting.fst_inr, FibreSplitting.snd_inr]
    rfl

end Smooth

/-- **Adding the crossing is a crossed section.** -/
theorem IsGluedCrossing.isCrossedSection (h : IsGluedCrossing θ e W A B c a b Tα Tβ ξ η)
    (F : FramedTori (d := d) (torus a) (torus b))
    (j : C(sourceTuples d e, SymmetricProductSpace S' (d + 1)))
    (hj : ∀ z, j z = gluePoint e (z, c)) :
    IsCrossedSection (lastSplitting d) (fun _ => θ) j (fun z => crossingNormal e c (η c) z)
      (complexStructurePath _) (complexStructurePath _) (Subtype.val ⁻¹' torus a)
      (Subtype.val ⁻¹' torus b) Tα Tβ := by
  have hc : c ∈ A ∧ c ∈ B := (Set.mem_inter_iff _ _ _).1 (h.inter_eq ▸ mem_singleton c)
  have hp : ∀ z : sourceTuples d e, ((z : SymmetricProductSpace S d), c) ∈ piece d e W := fun z =>
    ⟨z.2, h.lower_new hc.1⟩
  have hgl := fun z : sourceTuples d e =>
    contMDiffAt_gluePoint_left h.contMDiffOn h.contMDiffOn_symm (hp z)
  have hjf : (j : sourceTuples d e → _) = fun z : sourceTuples d e => gluePoint e (z, c) :=
    funext hj
  have hη : η c ≠ 0 := by
    obtain ⟨ψ, hψ₀, -, -, hψd, -⟩ := h.flat_upper c hc.2
    exact fun h0 => one_ne_zero (α := ℂ) ((hψd c ⟨hψ₀, hc.2⟩ (1 : ℂ)).symm.trans (by
      rw [h0, zero_mul]
      exact map_zero _))
  have hdj : ∀ (z : sourceTuples d e) (v : Fin d → ℂ), (show Fin (d + 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) j z v) =
        glueDeriv e (z, c) ((lastSplitting d).inl v) := fun z v => by
    have h1 := mfderiv_comp z ((hgl z).1.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) z).mdifferentiableAt (by simp))
    rw [mfderiv_opens_val] at h1
    rw [← (hgl z).2, hjf]
    exact DFunLike.congr_fun h1 v
  have hfr : ∀ z, crossedFrame (lastSplitting d) j (fun z => crossingNormal e c (η c) z) z =
      (glueDeriv e (z, c)).comp (blockMap (lastSplitting d) 1 (scalarBlock (η c))) := fun z =>
    ContinuousLinearMap.ext fun v => by
      refine (congrArg (· + crossingNormal e c (η c) z ((lastSplitting d).snd v))
        (hdj z ((lastSplitting d).fst v))).trans ?_
      rw [ContinuousLinearMap.comp_apply, ← (lastSplitting d).inl_add_inr (blockMap
        (lastSplitting d) 1 (scalarBlock (η c)) v), fst_blockMap, snd_blockMap, map_add]
      rfl
  have himg : ∀ (z : sourceTuples d e) (G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (R L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)), scalarBlock (η c) * R = L →
      (glueDeriv e (z, c)).comp (blockMap (lastSplitting d) G L) '' realVectors (d + 1) =
        (glueDeriv e (z, c)).comp (blockMap (lastSplitting d) 1 (scalarBlock (η c))) ''
          {u | (lastSplitting d).fst u ∈ G '' realVectors d ∧
            (lastSplitting d).snd u ∈ R '' realVectors 1} := fun z G R L hR => by
    rw [← image_blockMap, ← image_comp]
    have h2 := blockMap_mul (e := lastSplitting d) (A := 1) (c := scalarBlock (η c)) (A' := G)
      (c' := R)
    rw [one_mul, hR] at h2
    refine congrArg (· '' _) (funext fun v =>
      congrArg (glueDeriv e ((z : SymmetricProductSpace S d), c)) ?_)
    exact (DFunLike.congr_fun h2 v).symm
  refine ⟨?_, ?_, fun z => ?_, h.isGeneric, fun z hz => ?_, fun z hz => ?_, fun s _ z v => ?_,
    fun s _ z w => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hjf]
    exact fun z => (hgl z).1.comp z (contMDiff_subtype_val z)
  · exact (contMDiff_crossingNormal h.contMDiffOn h.contMDiffOn_symm h.isOpen (h.lower_new hc.1)
      (η c)).congr fun p => congrArg (fun y => (⟨y, crossingNormal e c (η c) p.1 p.2⟩ :
        TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)))) (hj p.1)
  · rw [hfr]
    refine ContinuousLinearMap.isUnit_iff_bijective.2 ((bijective_glueDeriv h.contMDiffOn
      h.contMDiffOn_symm h.disjoint (hp z)).comp (bijective_blockMap Function.bijective_id ?_))
    exact ⟨fun u w h => smul_right_injective _ hη h,
      fun w => ⟨(η c)⁻¹ • w, by simp [smul_smul, hη]⟩⟩
  · rw [hj, h.torus_lower, torus_cons]
    exact ⟨(z, c), ⟨hz, hc.1⟩, rfl⟩
  · rw [hj, h.torus_upper, torus_cons]
    exact ⟨(z, c), ⟨hz, hc.2⟩, rfl⟩
  · refine (hdj z _).trans (Eq.trans ?_ (congrArg (Complex.I • ·) (hdj z v)).symm)
    exact (congrArg _ ((lastSplitting d).inl_smul_I v)).trans
      (glueDeriv_smul_I h.contMDiffOn h.contMDiffOn_symm (hp z) _)
  · refine (congrArg (glueDeriv e ((z : SymmetricProductSpace S d), c)) ?_).trans
      (glueDeriv_smul_I h.contMDiffOn h.contMDiffOn_symm (hp z) _)
    exact (congrArg (lastSplitting d).inr (smul_comm (η c) Complex.I w)).trans
      ((lastSplitting d).inr_smul_I _)
  · obtain ⟨ψ, hψ₀, hψ, hψ', hψd, hψA⟩ := h.flat_lower c hc.1
    have h1 := image_glueDeriv_blockMap h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint
      h.lower_new h.lower_source h.torus_lower (G := (F.frameα z).restrictScalars ℝ)
      (F.image_α z hz) hz hc.1 hψ₀ hψ hψ' hψd hψA
    rw [hfr, hj, ← h1, tangentVectors_preimage_val, ← F.image_α z hz]
    exact himg z _ _ _ (ContinuousLinearMap.ext fun w => by
      rw [h.cross]
      exact scalarBlock_turned _ _)
  · obtain ⟨ψ, hψ₀, hψ, hψ', hψd, hψA⟩ := h.flat_upper c hc.2
    have h1 := image_glueDeriv_blockMap h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint
      h.upper_new h.upper_source h.torus_upper (G := (F.frameβ z).restrictScalars ℝ)
      (F.image_β z hz) hz hc.2 hψ₀ hψ hψ' hψd hψA
    rw [hfr, hj, ← h1, tangentVectors_preimage_val, ← F.image_β z hz]
    have h2 := himg z ((F.frameβ z).restrictScalars ℝ) 1 (scalarBlock (η c)) (mul_one _)
    rwa [show (⇑(1 : (Fin 1 → ℂ) →L[ℝ] Fin 1 → ℂ) '' realVectors 1) = realVectors 1 from
      image_id _] at h2

/-- The coordinates but the last one are the first part of the last splitting. -/
theorem extendCoord_castSucc (v : Fin d → ℂ) :
    extendCoord Fin.castSuccEmb v = (lastSplitting d).inl v := by
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · refine (Function.extend_apply' v (0 : Fin (d + 1) → ℂ) _ ?_).trans ?_
    · rintro ⟨j, hj⟩
      exact (Fin.castSucc_lt_last j).ne hj
    · exact (Fin.snoc_last (α := fun _ => ℂ) _ _).symm
  · exact (Fin.castSuccEmb.injective.extend_apply v 0 i).trans
      (Fin.snoc_castSucc (α := fun _ => ℂ) _ _ _).symm

/-- Restriction to the coordinates but the last one. -/
theorem restrictCoord_castSucc (w : Fin (d + 1) → ℂ) :
    restrictCoord Fin.castSuccEmb w = (lastSplitting d).fst w :=
  rfl

section Curves

variable [CompactSpace S] {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
  (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b)
  (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => a k (Circle.exp t))
  (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => b k (Circle.exp t))
include ha hb hab has hbs

omit [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] [TopologicalSpace S'] in
/-- The tori of crossing families are a straight pair. -/
theorem isStraightPair_torus :
    SeidelSmith.IsStraightPair (d := d) (torus (range ∘ a)) (torus (range ∘ b)) where
  flattened_fst := FloerTheory.BorderedUniqueness.isFlattened_torus ha has
  flattened_snd := FloerTheory.BorderedUniqueness.isFlattened_torus hb hbs
  exists_chart _ hx :=
    FloerTheory.BorderedUniqueness.exists_crossingChart ha has hb hbs hab hx.1 hx.2

/-- **Products with a crossing.**  A disc in the tuples of the carried part has a product with the
crossing, and the two have representatives such that the second is the product of the first. -/
theorem IsGluedCrossing.exists_productRep
    (h : IsGluedCrossing θ e W A B c (range ∘ a) (range ∘ b) Tα Tβ ξ η)
    [T2Space (SymmetricProductSpace S d)]
    (hJ : IsTamedPath (d := d) (torus (range ∘ a)) (torus (range ∘ b)) (complexStructurePath _))
    {x y : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hue : ∀ z, u z ∈ sourceTuples d e) :
    ∃ (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1)))
      (hv : IsWhitneyDisk Tα Tβ (gluePoint e (x, c)) (gluePoint e (y, c)) v)
      (r : StripRep d (SymmetricProductSpace S d))
      (r' : StripRep (d + 1) (SymmetricProductSpace S' (d + 1))) (f : StripBorder d),
      (∀ z, v z = gluePoint e (u z, c)) ∧
      r.IsOver (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) ∧
      r'.IsOver (Quot.mk _ ⟨v, hv⟩ : WhitneyClass Tα Tβ _ _) ∧
      IsImageRep (sourceTuples d e : Set (SymmetricProductSpace S d)) (fun z => gluePoint e (z, c))
        Fin.castSuccEmb r r' ∧
      IsSplitOff Fin.castSuccEmb (r.operator (complexStructurePath _))
        (r'.operator (complexStructurePath _)) ∧
      f.IsFraming (r.operator (complexStructurePath _)) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      (extendBorder Fin.castSuccEmb f).IsFraming (r'.operator (complexStructurePath _))
        (stripSections (d + 1)) (stripTargets (d + 1)) (stripForms (d + 1)) := by
  have hc : c ∈ A ∧ c ∈ B := (Set.mem_inter_iff _ _ _).1 (h.inter_eq ▸ mem_singleton c)
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori ha hb hab has hbs
  set Z := sourceTuples d e
  -- the disc in the carried part
  have hxZ : x ∈ Z := hu.1 ⟨-Complex.I, by simp⟩ rfl ▸ hue _
  have hyZ : y ∈ Z := hu.2.1 ⟨Complex.I, by simp⟩ rfl ▸ hue _
  let u' : C(closedBall (0 : ℂ) 1, Z) := ⟨fun z => ⟨u z, hue z⟩, u.continuous.subtype_mk hue⟩
  have hu' : IsWhitneyDisk (((↑) : Z → SymmetricProductSpace S d) ⁻¹' torus (range ∘ a))
      (((↑) : Z → SymmetricProductSpace S d) ⁻¹' torus (range ∘ b)) ⟨x, hxZ⟩ ⟨y, hyZ⟩ u' :=
    ⟨fun z hz => Subtype.ext (hu.1 z hz), fun z hz => Subtype.ext (hu.2.1 z hz), hu.2.2.1,
      hu.2.2.2⟩
  have hxab : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) :=
    hu.1 ⟨-Complex.I, by simp⟩ rfl ▸
      ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  have hyab : y ∈ torus (range ∘ a) ∩ torus (range ∘ b) :=
    hu.2.1 ⟨Complex.I, by simp⟩ rfl ▸
      ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  have hcl : ∀ {a : Fin d → Circle → S}, CurveFamily.IsCurveFamily a →
      IsClosed (torus (range ∘ a)) := fun ha =>
    FloerTheory.BorderedUniqueness.isClosed_torus_of_isCompact fun i =>
      isCompact_range (ha.continuous i)
  obtain ⟨r, -, -, hr, -⟩ := ((isStraightPair_torus ha hb hab has hbs).opens Z).exists_isOver_still
    ((hcl ha).preimage continuous_subtype_val) ((hcl hb).preimage continuous_subtype_val)
    (SeidelSmith.isTamedPath_restrictPath Z hJ) (x := ⟨x, hxZ⟩) (y := ⟨y, hyZ⟩) hxab hyab
    (Quot.mk _ ⟨u', hu'⟩)
  obtain ⟨f, hf⟩ := hJ.exists_framing hF (isOver_inclRep hr)
  -- the product with the crossing
  have hgl := fun z (hz : z ∈ Z) => (contMDiffAt_gluePoint_left h.contMDiffOn h.contMDiffOn_symm
    (W := W) (x := z) (p := c) ⟨hz, h.lower_new hc.1⟩).1
  let j : C(Z, SymmetricProductSpace S' (d + 1)) := ⟨fun z => gluePoint e (z, c),
    continuous_iff_continuousAt.2 fun z => ContinuousAt.comp
      (g := fun y : SymmetricProductSpace S d => gluePoint e (y, c)) (hgl z z.2).continuousAt
        continuous_subtype_val.continuousAt⟩
  have hs := h.isCrossedSection F j fun _ => rfl
  exact ⟨j.comp u', MaslovTransport.isWhitneyDisk_comp j hs.mapsTo_fst hs.mapsTo_snd rfl rfl hu',
    inclRep r, SeidelSmith.crossedRep (lastSplitting d) (fun _ => θ) j
      (fun z => crossingNormal e c (η c) z) r, f, fun _ => rfl, isOver_inclRep hr,
    hs.isOver_crossedRep hr, isImageRep_crossedRep (W := Z) extendCoord_castSucc
      (fun z hz => (hgl z hz).mdifferentiableAt (by simp)) subset_rfl _ _ r,
    isSplitOff_crossedRep extendCoord_castSucc restrictCoord_castSucc hs r, hf,
    isFraming_extendBorder_crossedRep extendCoord_castSucc restrictCoord_castSucc hs hf⟩

/-- **Products with the crossing of an appended pair of curves.** -/
theorem IsAppendedPair.exists_productRep {n : ℕ} (hn : n = d + 1) {a' b' : Fin n → Circle → S'}
    (h : IsAppendedPair e W A B c a b a' b') [T2Space (SymmetricProductSpace S d)]
    (ha' : CurveFamily.IsCurveFamily a') (hb' : CurveFamily.IsCurveFamily b')
    (hab' : CurveFamily.Crosses a' b')
    (has' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => a' k (Circle.exp t))
    (hbs' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => b' k (Circle.exp t))
    (hJ : IsTamedPath (d := d) (torus (range ∘ a)) (torus (range ∘ b)) (complexStructurePath _))
    {x y : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hue : ∀ z, ∀ q ∈ points (u z), q ∈ e.source) {x' y' : SymmetricProductSpace S' n}
    (hx : points x' = c ::ₘ (points x).map e) (hy : points y' = c ::ₘ (points y).map e) :
    ∃ (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' n))
      (hv : IsWhitneyDisk (torus (range ∘ a')) (torus (range ∘ b')) x' y' v) (κ : Fin d ↪ Fin n)
      (r : StripRep d (SymmetricProductSpace S d)) (r' : StripRep n (SymmetricProductSpace S' n))
      (f : StripBorder d), (∀ z, points (v z) = c ::ₘ (points (u z)).map e) ∧
      r.IsOver (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) ∧
      r'.IsOver (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus (range ∘ a')) (torus (range ∘ b')) x' y') ∧
      (∀ F : SymmetricProductSpace S d → SymmetricProductSpace S' n,
        (∀ x, (∀ q ∈ points x, q ∈ e.source) → points (F x) = c ::ₘ (points x).map e) →
          IsImageRep {x | ∀ q ∈ points x, q ∈ e.source} F κ r r') ∧
      IsSplitOff κ (r.operator (complexStructurePath _)) (r'.operator (complexStructurePath _)) ∧
      f.IsFraming (r.operator (complexStructurePath _)) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      (extendBorder κ f).IsFraming (r'.operator (complexStructurePath _)) (stripSections n)
        (stripTargets n) (stripForms n) := by
  subst hn
  obtain ⟨θ, ξ, η, hg⟩ := h.exists_isGluedCrossing ha' hb' hab' has' hbs'
  obtain ⟨v, hv, r, r', f, huv, hr, hr', him, hsp, hf, hf'⟩ :=
    hg.exists_productRep ha hb hab has hbs hJ hu hue
  obtain rfl : x' = gluePoint e (x, c) :=
    SymmetricProductSpace.ext (hx.trans (points_gluePoint (x, c)).symm)
  obtain rfl : y' = gluePoint e (y, c) :=
    SymmetricProductSpace.ext (hy.trans (points_gluePoint (y, c)).symm)
  refine ⟨v, hv, _, r, r', f, fun z => by rw [huv, points_gluePoint], hr, hr', fun F hF p hp => ?_,
    hsp, hf, hf'⟩
  obtain ⟨h1, h2, h3⟩ := him p hp
  have hFe := eqOn_gluePoint hF
  refine ⟨h1, h2.trans (hFe h1), fun w => ?_⟩
  rw [h3 w, (hFe.eventuallyEq_of_mem ((sourceTuples d e).2.mem_nhds h1)).mfderiv_eq]
  rfl

end Curves

end Supplements.ContactIndependence

end
