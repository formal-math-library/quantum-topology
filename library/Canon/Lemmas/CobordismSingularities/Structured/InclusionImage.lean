import Canon.CobordismSingularities.Structured.Datum
import Canon.Lemmas.CobordismSingularities.InclusionImage

/-!
# The image of the inclusion of a shorter structured datum

An identification of a wall over a stratum at new radial coordinate `1` has its values there, so,
with that coordinate dropped, it is an identification one length less.  Hence a structured
bordism comes from the shorter datum exactly when its stratum of the greatest codimension is
empty and every other point has new radial coordinate `1`.

## Main results

* `CobordismSingularities.IsWallMap.unshift`: the converse of `IsWallMap.shift`.
* `CobordismSingularities.StructuredSingularityDatum.exists_inclusion_eq_iff`: the image of the
  inclusion of the shorter datum.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat
open scoped ContDiff

namespace CobordismSingularities

variable {n k l m : ℕ} {K : Fin n → ℕ}

/-- The first `r` terms of a sequence without the first one, and zero in the last place. -/
private def dropCLM (r : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun q =>
    if h : (q : ℕ) + 1 < r then ContinuousLinearMap.proj ⟨q + 1, h⟩ else 0

/-- Extended by zero, these are the sequence without its first term. -/
private theorem extendZero_dropCLM {r : ℕ} (v : Fin r → ℝ) :
    extendZero r (dropCLM r v) = fun q => extendZero r v (q + 1) := by
  funext q
  by_cases h : q < r <;> by_cases h' : q + 1 < r <;> simp [dropCLM, extendZero, h, h']
  omega

/-- An identification over sources at new radial coordinate `1`, with that coordinate dropped, is
one of length one less; all its triples are moved ones. -/
theorem IsWallMap.unshift {i : ℕ} (hi : i < k) {D : Set (FamilyVector n l × PointVector)}
    {W : Set (WallGraph n l)} (h : IsWallMap (k + 1) i
      ((fun p => (((shiftInf 1 p.1.1.1, p.1.1.2), (shiftInf 0 p.1.2.1, p.1.2.2)), p.2)) '' D) W) :
    IsWallMap k i D (WallGraph.shift ⁻¹' W) ∧ W ⊆ Set.range WallGraph.shift := by
  let src : FamilyVector n l × PointVector → FamilyVector n l × PointVector := fun p =>
    (((shiftInf 1 p.1.1.1, p.1.1.2), (shiftInf 0 p.1.2.1, p.1.2.2)), p.2)
  change IsWallMap (k + 1) i (src '' D) W at h
  obtain ⟨ι, hW, hc, hinj, hproj, hpt, hlin, hsm⟩ := h
  have hsrc_inj : Function.Injective src := fun p q he => Prod.ext (Prod.ext
    (Prod.ext (shiftInf_injective 1 (congrArg (fun x => x.1.1.1) he))
      (congrArg (fun x => x.1.1.2) he :))
    (Prod.ext (shiftInf_injective 0 (congrArg (fun x => x.1.2.1) he))
      (congrArg (fun x => x.1.2.2) he :))) (congrArg (fun x => x.2) he :)
  let tail : (ℕ → ℝ) → (ℕ → ℝ) := fun v q => v (q + 1)
  let ι₀ : FamilyVector n l × PointVector → PointVector := fun p =>
    (tail (ι (src p)).1, tail (ι (src p)).2)
  have hback : ∀ p ∈ D, (shiftInf 1 (ι₀ p).1, shiftInf 0 (ι₀ p).2) = ι (src p) := fun p hp => by
    obtain ⟨h1, h2, -, -⟩ := hproj _ ⟨p, hp, rfl⟩
    have h0 := zero_mem_stratumCoords (k := k) (j := i + 1) hi
    have e1 := congrFun h1 0
    have e2 := congrFun h2 0
    rw [Set.indicator_of_mem h0] at e1 e2
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;> cases q
    · exact e1.symm
    · rfl
    · exact e2.symm
    · rfl
  have hgraph : ∀ p ∈ D, WallGraph.shift (p, ι₀ p) = (src p, ι (src p)) := fun p hp =>
    Prod.ext rfl (hback p hp)
  subst hW
  refine ⟨⟨ι₀, ?_, ?_, fun p hp q hq he => ?_, fun p hp => ?_, fun p hp q hq h1 h2 => ?_,
    fun s e => ?_, fun p₀ hp₀ => ?_⟩, ?_⟩
  · ext w
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
      obtain rfl : p = w.1 := hsrc_inj (congrArg Prod.fst he :)
      refine ⟨w.1, hp, Prod.ext rfl ?_⟩
      have h2 : ι (src w.1) = (shiftInf 1 w.2.1, shiftInf 0 w.2.2) := congrArg Prod.snd he
      show (tail (ι (src w.1)).1, tail (ι (src w.1)).2) = w.2
      rw [h2]
      rfl
    · rintro ⟨p, hp, rfl⟩
      exact ⟨src p, ⟨p, hp, rfl⟩, (hgraph p hp).symm⟩
  · have htail : Continuous tail := continuous_pi fun q => continuous_apply (q + 1)
    have hshift : ∀ c : ℝ, Continuous (shiftInf c) := fun c => continuous_pi fun q => by
      cases q with
      | zero => exact continuous_const
      | succ q => exact continuous_apply q
    have hsrc : Continuous src :=
      ((((hshift 1).comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
        (((hshift 0).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk continuous_snd
    have hι : ContinuousOn (fun p => ι (src p)) D :=
      hc.comp hsrc.continuousOn fun p hp => ⟨p, hp, rfl⟩
    exact (htail.comp_continuousOn' (continuous_fst.comp_continuousOn' hι)).prodMk
      (htail.comp_continuousOn' (continuous_snd.comp_continuousOn' hι))
  · refine hsrc_inj (hinj ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ?_)
    have e1 : shiftInf 1 (ι₀ p).1 = shiftInf 1 (ι₀ q).1 :=
      congrArg (fun x => shiftInf 1 x.1.1) he
    have e2 : shiftInf 0 (ι₀ p).2 = shiftInf 0 (ι₀ q).2 :=
      congrArg (fun x => shiftInf 0 x.1.2) he
    have e : ι (src p) = ι (src q) :=
      (hback p hp).symm.trans ((Prod.ext e1 e2 : (_, _) = (_, _)).trans (hback q hq))
    exact Prod.ext e (congrArg (fun x => x.2) he :)
  · obtain ⟨h1, h2, h3, h4⟩ := hproj _ ⟨p, hp, rfl⟩
    rw [← hback p hp] at h1 h2 h3 h4
    rw [indicator_stratumCoords_shiftInf hi] at h1 h2
    rw [radialCoord_succ hi] at h3 h4
    exact ⟨shiftInf_injective 1 h1, shiftInf_injective 0 h2, h3, h4⟩
  · have ht : (src p).1.1 = (src q).1.1 :=
      congrArg (fun x : TotalInf n l => ((shiftInf 1 x.1, x.2) : TotalInf n l)) h1
    exact congrArg tail (hpt _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ ht h2)
  · obtain ⟨L, hL⟩ := hlin (shiftInf 1 s.1, s.2) e
    let shiftL : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := shiftInf 0
        map_add' := fun u v => funext fun p => by cases p <;> simp [shiftInf]
        map_smul' := fun a v => funext fun p => by cases p <;> simp [shiftInf] }
    let tailL : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := tail, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine ⟨tailL ∘ₗ L ∘ₗ (shiftL.prodMap LinearMap.id).prodMap LinearMap.id,
      fun p hp h1 h2 => ?_⟩
    subst h1
    exact congrArg tail (hL _ ⟨p, hp, rfl⟩ rfl h2)
  · obtain ⟨U, hU, hpU, r, r', Ψ, ⟨hΨ, hΨc⟩, hr⟩ := hsm _ ⟨p₀, hp₀, rfl⟩
    let lift : TotalInf n l → TotalInf n l := fun x => (shiftInf 1 x.1, x.2)
    have hlift : Continuous lift := (continuous_pi fun q => by
      cases q with
      | zero => exact continuous_const
      | succ q => exact (continuous_apply q).comp continuous_fst).prodMk continuous_snd
    let A := dropCLM r'
    refine ⟨lift ⁻¹' U, hU.preimage hlift, hpU, r, r', fun x e => A (Ψ (lift x) e),
      ⟨fun x hx => A.contDiff.comp (hΨ _ hx), fun q => ?_⟩, fun p hp hs h0 => ?_⟩
    · refine ContinuousOn.congr ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin q => Fin r → ℝ) (Fin r' → ℝ) (Fin r' → ℝ) A).continuous.comp_continuousOn
        ((hΨc q).comp (f := fun p : TotalInf n l × (Fin r → ℝ) => (lift p.1, p.2))
          ((hlift.comp continuous_fst).prodMk continuous_snd).continuousOn fun p hp => hp))
        fun p hp => ?_
      exact A.iteratedFDeriv_comp_left (hΨ _ hp.1).contDiffAt (WithTop.coe_le_coe.2 le_top)
    · have h0' : (src p).1.2 = 0 := by
        show ((shiftInf 0 p.1.2.1, p.1.2.2) : (ℕ → ℝ) × (Fin n → ℝ)) = 0
        rw [h0]
        exact Prod.ext (funext fun q => by cases q <;> rfl) rfl
      obtain ⟨e, u, he, hι⟩ := hr _ ⟨p, hp, rfl⟩ hs h0'
      refine ⟨e, u, he, ?_⟩
      have hd : fderiv ℝ (fun e => A (Ψ (lift p.1.1) e)) e u =
          A (fderiv ℝ (Ψ (lift p.1.1)) e u) :=
        congrArg (fun L : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ) => L u)
          (A.hasFDerivAt.comp e ((hΨ _ hs).differentiable (by simp) e).hasFDerivAt).fderiv
      simp only [ι₀, hι, hd, A, extendZero_dropCLM]
      rfl
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(p, ι₀ p), hgraph p hp⟩

namespace StructuredSingularityDatum

/-- A bordism comes from the shorter datum exactly when its stratum of the greatest codimension is
empty and every point of the others has new radial coordinate `1`. -/
theorem exists_toLonger_eq_iff (X : StructuredSingularityDatum n (k + 1))
    (p : X.toStructuredShape.Tuple m K l) :
    (∃ q, X.toLonger q = p) ↔ (∀ β, p.strata (Fin.last (k + 1)) β = ∅) ∧
      ∀ (j : Fin (k + 1)) (β : Fin m), ∀ z ∈ p.strata j.castSucc β, z.1.1.1 0 = 1 := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨fun β => ?_, fun j β z hz => ?_⟩
    · change X.toStructuredShape.shiftGraphs q.strata (Fin.last (k + 1)) β = ∅
      simp only [StructuredShape.shiftGraphs, Fin.lastCases_last]
    · have hz' : z ∈ X.toStructuredShape.shiftGraphs q.strata j.castSucc β := hz
      simp only [StructuredShape.shiftGraphs, Fin.lastCases_castSucc] at hz'
      obtain ⟨w, -, rfl⟩ := hz'
      rfl
  rintro ⟨htop, hone⟩
  have hs : ∀ j : Fin (k + 1),
      IsBundleStratum (k - (j : ℕ) + 1) p.intervals (p.strata j.castSucc) := fun j => by
    have h := p.2.1 j.castSucc
    rwa [show k + 1 - (j.castSucc : ℕ) = k - (j : ℕ) + 1 by
      rw [Fin.val_castSucc]
      omega] at h
  let G : ∀ j : Fin (k + 1), Fin m → Set (X.below.toStructuredShape.Graph j l) := fun j β =>
    GraphInf.shift 1 ⁻¹' p.strata j.castSucc β
  have himage : ∀ (j : Fin (k + 1)) (β : Fin m),
      GraphInf.shift 1 '' G j β = p.strata j.castSucc β := fun j β =>
    Set.image_preimage_eq_of_subset fun z hz =>
      exists_shift_eq (hone j β z hz) ((hs j).vector_apply_zero (hone j) β hz)
  let W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l) := fun i j β =>
    WallGraph.shift ⁻¹' p.walls i.castSucc j β
  have hdom : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m),
      X.toStructuredShape.wallDomain i.castSucc j (p.strata i.castSucc.succ β) =
        (fun q => (((shiftInf 1 q.1.1.1, q.1.1.2), (shiftInf 0 q.1.2.1, q.1.2.2)), q.2)) ''
          X.below.toStructuredShape.wallDomain i j (G i.succ β) := fun i j β => by
    rw [show p.strata i.castSucc.succ β = GraphInf.shift 1 '' G i.succ β
        from (himage i.succ β).symm]
    ext q
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, zE, hE, hx, rfl⟩
      exact ⟨(w.1, zE.1.1), ⟨w, hw, zE, hE, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, zE, hE, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨w, hw, rfl⟩, zE, hE, hx, rfl⟩
  have hwall : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m),
      IsWallMap k i (X.below.toStructuredShape.wallDomain i j (G i.succ β)) (W i j β) ∧
        p.walls i.castSucc j β ⊆ Set.range WallGraph.shift := fun i j β => by
    have h := p.2.2.2.1 i.castSucc j β
    rw [show p.1.2.1 i.castSucc.succ β = p.strata i.castSucc.succ β from rfl, hdom] at h
    exact IsWallMap.unshift i.isLt h
  have hWimage : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m),
      WallGraph.shift '' W i j β = p.walls i.castSucc j β := fun i j β =>
    Set.image_preimage_eq_of_subset (hwall i j β).2
  have hG : X.below.toStructuredShape.IsTuple p.intervals G W := by
    refine ⟨fun j => (hs j).unshift (hone j), fun j β z hz q hq => ?_, fun i j β => (hwall i j β).1,
      fun i j β => ?_, fun i i' j β => ?_, X.below.isDatumShape⟩
    · exact p.2.2.1 j.castSucc β _ hz (q + 1)
        fun h => hq ((succ_mem_stratumCoords_iff (Nat.le_of_lt_succ j.isLt)).1 h)
    · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.1 i.castSucc j β
      refine ⟨ε, hc, hpos, fun z hz => ?_⟩
      have hz' : (GraphInf.shift 1 z).1.1.1 (radialCoord (k + 1) (i.castSucc : ℕ)) <
          ε (GraphInf.shift 1 z).1.1.2 := by
        rw [Fin.val_castSucc, radialCoord_succ i.isLt]
        exact hz
      have e1 : p.1.2.1 i.castSucc.succ β = GraphInf.shift 1 '' G i.succ β :=
        (himage i.succ β).symm
      have e2 := X.toStructuredShape.coneGraph_shift i j (G i.succ β) (W i j β)
      have h := hε (GraphInf.shift 1 z) hz'
      rw [e1, show p.1.2.2 i.castSucc j β = WallGraph.shift '' W i j β from
        (hWimage i j β).symm] at h
      exact h.trans ((Set.ext_iff.1 e2 _).trans (GraphInf.shift_injective 1).mem_set_image)
    · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.2.1 i.castSucc i' j β
      refine ⟨ε, hc, hpos, ?_⟩
      intro zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy hq hq'
      have hsum : ∀ c t : ℝ, ∀ v : ℕ → ℝ,
          shiftInf c (Pi.single (radialCoord k i) t + v) =
            Pi.single (radialCoord (k + 1) i) t + shiftInf c v :=
        fun c t v => (single_radial_add_shiftInf i.isLt c t v).symm
      have key := hε (GraphInf.shift 1 zS) hS eS heS (shiftInf 1 y.1, shiftInf 0 y.2) e'
        (shiftInf 1 q.1, shiftInf 0 q.2) q' a a' b b' ha ha1 ha' ha'1 hv hy ?_ hq'
      · refine Set.mem_preimage.2 ?_
        convert key using 1
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
        · funext c
          show shiftInf _ _ c = _
          simp only [Pi.sub_apply, Pi.add_apply, Fin.val_castSucc,
            radialCoord_succ (i'.isLt.trans i.isLt), radialCoord_succ i.isLt]
          cases c with
          | zero => simp [shiftInf]
          | succ c => simp [shiftInf, Pi.single_apply]
      · have hq₀ := Set.mem_preimage.1 hq
        simp only [WallGraph.shift, hsum] at hq₀
        exact hq₀
  refine ⟨⟨(p.intervals, G, W), hG⟩, StructuredShape.Tuple.ext rfl (fun j β => ?_) fun i j β => ?_⟩
  · change X.toStructuredShape.shiftGraphs G j β = p.strata j β
    induction j using Fin.lastCases with
    | last =>
      simp only [StructuredShape.shiftGraphs, Fin.lastCases_last]
      exact (htop β).symm
    | cast j =>
      simp only [StructuredShape.shiftGraphs, Fin.lastCases_castSucc]
      exact himage j β
  · change StructuredShape.shiftWalls W i j β = p.walls i j β
    induction i using Fin.lastCases with
    | last =>
      simp only [StructuredShape.shiftWalls, Fin.lastCases_last]
      obtain ⟨ι, hW, -⟩ := p.2.2.2.1 (Fin.last k) j β
      refine (Set.eq_empty_of_forall_notMem fun w hw => ?_).symm
      have hw' : w ∈ p.1.2.2 (Fin.last k) j β := hw
      rw [hW] at hw'
      obtain ⟨_, ⟨zS, hS, -⟩, -⟩ := hw'
      exact Set.eq_empty_iff_forall_notMem.1 (htop β) zS hS
    | cast i =>
      simp only [StructuredShape.shiftWalls, Fin.lastCases_castSucc]
      exact hWimage i j β

variable {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The image of the inclusion of the shorter datum: the bordisms with empty stratum of the
greatest codimension and new radial coordinate `1` everywhere else. -/
theorem exists_inclusion_eq_iff (X : StructuredSingularityDatum n (k + 1))
    (p : ((X.bord.obj m).obj K).obj L) :
    (∃ q, ((X.inclusion.app m).app K).app L q = p) ↔
      (∀ β, p.1.2.1 (Fin.last (k + 1)) β = ∅) ∧
        ∀ (j : Fin (k + 1)) (β : Fin m), ∀ z ∈ p.1.2.1 j.castSucc β, z.1.1.1 0 = 1 :=
  X.exists_toLonger_eq_iff p

end StructuredSingularityDatum

end CobordismSingularities
