/-
The regions of a nice diagram of the torus as faces of its code.
-/
import Canon.Lemmas.BorderedFloer.RigidPolygons.SurfaceCorners
import Canon.Lemmas.FloerTheory.BorderedNice.EulerMeasure

/-!
# Regions and faces

In a nice diagram of the torus every region has corners, and those of a region off the basepoint
are one face of each code.  A face has two corners, and then the region has Euler measure one half,
or four corners, or three with one at the extra point, and then the measure is zero.

## Main results

* `BorderedFloer.RigidPolygons.exists_mem_cornerComponent`: every region has a corner.
* `BorderedFloer.RigidPolygons.mem_faceOf_iff`: the corners of a region are a face.
* `BorderedFloer.RigidPolygons.face_cases`: the three kinds of faces.
* `BorderedFloer.RigidPolygons.hasSmallFaces`: every code has small faces.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer Manifold3 FloerAnalysis BorderedFloer.CodeGluing BorderedFloer.Gluing
open FloerTheory.BorderedPairing FloerTheory.BorderedUniqueness FloerTheory.BorderedNice
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace BorderedFloer.RigidPolygons

variable {H : AnalyticBorderedDiagram torusCircle} {m : ℕ}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
  {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {w : H.Surface}
  (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w)
  {d : Fin m × ZMod 4} {R : Set H.Surface}

include hγ h

open Classical in
/-- A region with `k` corners has `k` corners of the code off the extra point. -/
theorem card_corners {a : H.Surface} {k : ℕ} (hk : HasCorners H.alphaSet H.betaSet k
      (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a)) :
    (Finset.univ.filter fun d : Fin m × ZMod 4 => d.1 ≠ p₀ ∧
      cornerComponent c d = connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a).card = k := by
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a
  choose pre hpre hpre' using fun y : (H.alphaSet ∩ H.betaSet : Set H.Surface) =>
    exists_eq_of_mem hγ h y.2
  have henc := hk (fun y => c (pre y)) fun y => hpre' y ▸
    CodeDomain.isCrossingChart h (hγ.union_eq H) (iUnion_range_upperCircles H) (hpre y)
  have hψ : Function.Injective fun e : (H.alphaSet ∩ H.betaSet : Set H.Surface) × ZMod 4 =>
      (pre e.1, e.2) := fun e e' he => by
    have h1 := congrArg Prod.fst he
    refine Prod.ext (Subtype.ext ?_) (congrArg Prod.snd he :)
    rw [← hpre' e.1, ← hpre' e'.1]
    exact congrArg pt h1
  rw [← hψ.encard_image] at henc
  have himg : (fun e : (H.alphaSet ∩ H.betaSet : Set H.Surface) × ZMod 4 => (pre e.1, e.2)) ''
      {e | cornerSet (c (pre e.1)) e.2 ⊆ R} =
      ((Finset.univ.filter fun d : Fin m × ZMod 4 => d.1 ≠ p₀ ∧ cornerComponent c d = R :
        Finset _) : Set _) := by
    ext d
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨hpre _,
        (connectedComponentIn_eq (he ⟨_, CornerChart.middle_mem_sector e.2, rfl⟩)).symm⟩
    · rintro ⟨hd, hR⟩
      have hp : pre ⟨pt d.1, mem_crossings hγ h hd⟩ = d.1 := h.1.1 (hpre' _)
      refine ⟨(⟨pt d.1, mem_crossings hγ h hd⟩, d.2), ?_, Prod.ext hp rfl⟩
      show cornerSet (c (pre _)) d.2 ⊆ R
      rw [hp, ← hR]
      exact cornerSet_subset_cornerComponent (isLoopPairAt_iff.2 hγ) matching_loopEnds h d
  rw [himg, encard_coe_eq_coe_finsetCard] at henc
  exact_mod_cast henc

variable (hnice : IsNiceBordered H)
include hnice

/-- **Every region has a corner.** -/
theorem exists_mem_cornerComponent {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    ∃ d, a ∈ cornerComponent c d := by
  classical
  by_cases hb : Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) H.baseRay
  · obtain ⟨k, hk0, hk⟩ : ∃ k, 0 < k ∧ HasCorners H.alphaSet H.betaSet k
        (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) := by
      rcases hnice.2 a ha hb with ⟨-, -, hk | hk⟩ | ⟨-, -, -, -, hk⟩
      exacts [⟨2, by norm_num, hk⟩, ⟨4, by norm_num, hk⟩, ⟨2, by norm_num, hk⟩]
    rw [← card_corners hγ h hk] at hk0
    obtain ⟨d, hd⟩ := Finset.card_pos.1 hk0
    exact ⟨d, (Finset.mem_filter.1 hd).2.2 ▸ mem_connectedComponentIn ha⟩
  · obtain ⟨b, hb, hbr⟩ := not_disjoint_iff.1 hb
    refine ⟨(p₀, 0), ?_⟩
    have := (sectors_subset_cornerComponent (isLoopPairAt_iff.2 hγ) matching_loopEnds h).1 hbr
    rw [← cornerComponent_eq this, ← connectedComponentIn_eq hb]
    exact mem_connectedComponentIn ha

omit hnice in
/-- The region of a corner that is not marked misses the direction of the basepoint. -/
theorem disjoint_baseRay (hd : d ∉ P) : Disjoint (cornerComponent c d) H.baseRay :=
  not_not.1 ((mem_iff_not_disjoint_baseRay (isLoopPairAt_iff.2 hγ) matching_loopEnds h
    ((h.2.2.2.2.2.2.2 (p₀, 0)).2 h.2.2.2.2.2.2.1) d).not.1 hd)

/-- The region of a corner that is not marked is a disc. -/
theorem nonempty_homeomorph_ball (hd : d ∉ P) :
    Nonempty (cornerComponent c d ≃ₜ Metric.ball (0 : ℂ) 1) := by
  rcases hnice.2 _ (quadrantPoint_notMem hγ h d) (disjoint_baseRay hγ h hd) with
    ⟨-, hdisc, -⟩ | ⟨q, q', -, ⟨F, hF, hi, himg, -⟩, -⟩
  · exact hdisc
  · have := (nonempty_homeomorph_rectangle zero_lt_one zero_lt_one hF hi).2
    rwa [himg] at this

/-- **The corners of a region off the basepoint are one face.** -/
theorem mem_faceOf_iff (hd : d ∉ P) {d' : Fin m × ZMod 4} :
    d' ∈ faceOf edge d ↔ cornerComponent c d' = cornerComponent c d := by
  refine ⟨cornerComponent_of_mem_faceOf (isLoopPairAt_iff.2 hγ) matching_loopEnds h, fun he => ?_⟩
  have hsub := cornerSet_subset_cornerComponent (isLoopPairAt_iff.2 hγ) matching_loopEnds h
  have hreg : region univ (H.alphaSet ∪ H.betaSet) (quadrantPoint (c d.1) d.2) =
      cornerComponent c d := by rw [region, ← compl_eq_univ_sdiff]; rfl
  exact FurtherTheory.BorderedCode.mem_faceOf_of_analytic hγ h
    (hreg.symm ▸ nonempty_homeomorph_ball hγ h hnice hd) (hreg.symm ▸ hsub d)
    (hreg.symm ▸ he ▸ hsub d')

omit hnice in
/-- The region of a corner is one of the diagram. -/
theorem cornerComponent_mem_regions (d : Fin m × ZMod 4) : cornerComponent c d ∈
    regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) := by
  refine ⟨quadrantPoint (c d.1) d.2, ?_, ?_⟩
  · rw [BorderedFloer.offCurves_eq]
    exact quadrantPoint_notMem hγ h d
  · rw [BorderedFloer.offCurves_eq]
    rfl

/-- **The faces off the basepoint**: bigons of measure one half, squares, and triangles with one
corner at the extra point, both of measure zero. -/
theorem face_cases (hd : d ∉ P) :
    ((faceOf edge d).filter fun e => e.1 = p₀).card = 0 ∧
        ((faceOf edge d).card = 2 ∧ regionMeasure H (cornerComponent c d) = 1 / 2 ∨
          (faceOf edge d).card = 4 ∧ regionMeasure H (cornerComponent c d) = 0) ∨
      ((faceOf edge d).filter fun e => e.1 = p₀).card = 1 ∧ (faceOf edge d).card = 3 ∧
        regionMeasure H (cornerComponent c d) = 0 := by
  classical
  have hface : ∀ {e}, e ∈ faceOf edge d ↔ cornerComponent c e = cornerComponent c d :=
    mem_faceOf_iff hγ h hnice hd
  have hreg := cornerComponent_mem_regions hγ h d
  have hcard : ∀ k, HasCorners H.alphaSet H.betaSet k (cornerComponent c d) →
      (faceOf edge d).card = ((faceOf edge d).filter fun e => e.1 = p₀).card + k := fun k hk => by
    rw [← Finset.card_filter_add_card_filter_not (s := faceOf edge d) fun e => e.1 = p₀]
    congr 1
    rw [← card_corners hγ h hk]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hface]
    exact and_comm
  rcases hnice.2 _ (quadrantPoint_notMem hγ h d) (disjoint_baseRay hγ h hd) with
    ⟨hsrc, hdisc, hk⟩ | ⟨q, q', hq, hrect, hk⟩
  · have h0 : ((faceOf edge d).filter fun e => e.1 = p₀).card = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
      rintro ⟨p, j⟩ he rfl
      exact not_disjoint_source (isLoopPairAt_iff.2 hγ) matching_loopEnds h j (hface.1 he ▸ hsrc)
    refine .inl ⟨h0, hk.imp (fun hk => ?_) fun hk => ?_⟩
    all_goals
      refine ⟨by rw [hcard _ hk, h0], ?_⟩
      rw [regionMeasure_of_disjoint hnice hreg hsrc hdisc hk]
      norm_num
  · have h1 : ((faceOf edge d).filter fun e => e.1 = p₀).card = 1 := by
      refine Finset.card_eq_one.2 ⟨(p₀, -(q'.val : ZMod 4)), ?_⟩
      have hmem : H.sectorPoint q'.castSucc ∈ cornerComponent c d :=
        (sectorPoint_mem_iff hq hrect).2 hq
      ext ⟨p, j⟩
      simp only [Finset.mem_filter, hface, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨he, rfl⟩
        refine ⟨rfl, ?_⟩
        have hj := sectorPoint_mem hγ h ⟨(-j).val, (ZMod.val_lt (-j)).trans (by norm_num)⟩
        simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, neg_neg] at hj
        rw [he, cornerComponent, sectorPoint_mem_iff hq hrect] at hj
        rw [hq, ← hj]
        simp
      · rintro ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩
        rw [← cornerComponent_eq hmem]
        exact (cornerComponent_eq (sectorPoint_mem hγ h q'.castSucc)).symm
    exact .inr ⟨h1, by rw [hcard _ hk, h1], regionMeasure_of_rectangle hnice hreg hq hrect hk⟩

/-- **Every code of a nice diagram has small faces.** -/
theorem hasSmallFaces : HasSmallFaces p₀ edge P := fun d hd => by
  have hp : p₀ ∈ (faceOf edge d).image Prod.fst ↔
      ((faceOf edge d).filter fun e => e.1 = p₀).card ≠ 0 := by
    rw [Finset.card_ne_zero]
    simp [Finset.filter_nonempty_iff]
  rcases face_cases hγ h hnice hd with ⟨h0, hk⟩ | ⟨h1, h3, -⟩
  · rw [if_neg fun hm => hp.1 hm h0]
    exact hk.imp And.left And.left
  · rw [if_pos (hp.2 (by rw [h1]; norm_num))]
    exact ⟨h3, h1⟩

end BorderedFloer.RigidPolygons

end
