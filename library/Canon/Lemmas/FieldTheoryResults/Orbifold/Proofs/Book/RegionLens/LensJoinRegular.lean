/-
The pushed book with the collar systems in the lenses is regular.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.SpiderSign
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.BandPlaced
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensJoin
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.LensPushRegular

/-!
# The pushed book filled with collar systems is regular

At a face that came apart the lifted tetrahedron and that of the band follow one straight
coordinate system: the triangle of the region at the depth of the lens, the time running on
linearly through the face, as the band is linear there with the slope of the moved time.  So the
filled book is a regular system in the complement of the handlebodies.

## Main results

* `FieldTheoryResults.Orbifold.IsLensFamily.isLocalDiffeomorphAt_seam`: the straight coordinates at a seam.
* `FieldTheoryResults.Orbifold.IsLensFamily.eventually_lift_seam`, `eventually_band_seam`: the two sides.
* `FieldTheoryResults.Orbifold.IsLensFamily.isRegular_lensJoin`: the filled book is regular.
-/

open Set Function Filter Topology RibbonGraphB
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
  (bookSchedule bookLayering bookFlips bookWord rowTable slots monodromy_bookWord after)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (bookChart laneMap toSpace straightPoint straightDomain
  IsStraightening slope simplexPoint)
open DefectTQFT.TetraSystem (inward faceWeights)
open Canon.HandlebodyProfile (edge edge_pos)
open Canon.StandardSurface (sign)

universe w' v'

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A seam face is an upper one exactly when it is just before the seam. -/
theorem IsSeamFace.isUpperFace_eq {Y : Type} [TopologicalSpace Y] {U : Set Y} {μ : Y → Y}
    {L : Layering Y U μ} {a : Fin L.flips × Fin 4} {r : Fin L.size} {s : Bool}
    (h : IsSeamFace L a r s) : L.isUpperFace a = s := by
  obtain ⟨k, j⟩ := a
  cases s
  · obtain ⟨b, rfl⟩ : ∃ b, j = lowerFace (L.order k) b :=
      isLower_of_height_zero L (k, j) Layering.barycenter_pos h.1
    exact L.isUpperFace_lowerFace k b
  · obtain ⟨b, rfl⟩ := (eq_lowerFace_or_eq_upperFace (L.order k) j).resolve_left
      (not_isLower_of_height_one L (k, j) Layering.barycenter_pos h.1)
    exact L.isUpperFace_upperFace k b

/-- The straight triangles of the row are not flat. -/
theorem cross_rowTable_ne_zero {n : ℕ} (w : List (Fin (n - 1) × Bool)) (i : Fin (4 * (n + 1))) :
    cross (position (slots n) ((rowTable n i).1 0)) (position (slots n) ((rowTable n i).1 1))
      (position (slots n) ((rowTable n i).1 2)) ≠ 0 := by
  have h := Stages.IsStage.cross_pos (T := rowTable n) (c := slots n) (triangulates_first w) i
  intro e
  rw [e] at h
  cases hb : (rowTable n i).2 <;> simp [hb] at h

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} {P : SurfacePattern S}
  {T : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}
  {face : Fin P.card → Fin T.card × Fin 4}

/-- **At the top a regular system is the product** of the triangles with the outgoing collar. -/
theorem IsTop.eventually_chart_eq_outCollar (hT : P.IsTop T face) (hreg : T.IsRegular)
    (i : Fin P.card) :
    ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] (0 : ℝ × ℝ × ℝ),
      T.chart (face i).1 (inward (face i).2 z.1 z.2.1 z.2.2) =
        (BordismB.cylinder S).outCollar
          (Manifold.halfLineMk z.2.2, P.centreGerm i (z.1, z.2.1)) := by
  obtain ⟨d, hd, h⟩ := hreg.collar_regular (face i) (hT.mate_eq_none i)
  have hend := hT.eventually_chart_eq_outEnd i
  rcases h with ⟨g, -, hg⟩ | ⟨g, -, hg⟩
  · exact absurd ((hg 0 0 0 (by simpa) (by simpa) le_rfl hd).symm.trans hend.self_of_nhds)
      ((BordismB.cylinder S).inCollar_ne_outCollar _ _)
  have hsmall : ∀ᶠ z : ℝ × ℝ in 𝓝 0, |z.1| < d ∧ |z.2| < d :=
    (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)).and
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))
  have hgerm : ∀ᶠ z : ℝ × ℝ in 𝓝 0, g z = P.centreGerm i z := by
    filter_upwards [hend, hsmall] with z hz ⟨hu, hv⟩
    exact congrArg Prod.snd ((BordismB.cylinder S).injective_outCollar
      ((hg z.1 z.2 0 hu hv le_rfl hd).symm.trans hz))
  have hproj : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hproj.eventually hgerm),
    mem_nhdsWithin_of_mem_nhds (hproj.eventually hsmall),
    mem_nhdsWithin_of_mem_nhds (ContinuousAt.eventually_lt
      (f := fun z : ℝ × ℝ × ℝ => z.2.2) (g := fun _ => d) (x₀ := 0) (by fun_prop)
      continuousAt_const hd)] with z (h₀ : 0 ≤ z.2.2) hz ⟨hu, hv⟩ hs
  rw [hg _ _ _ hu hv h₀ hs, hz]

end SurfacePattern

namespace IsLensFamily

variable {n : ℕ} {ι : Type} {X : Type v'} [TopologicalSpace X] {x₀ : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ A₀ A₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K K₀ : ι → ℝ × ℝ × ℝ → ℂ} {P : Presentation φ w t d V.orientation γ}
  {hL : IsRegionLayout w g a} {b κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)} (hΦ : IsLensFamily P hL δ K b κ ρ Φ)
include hΦ

/-- **At a seam the straight coordinates of a triangle of a region are a chart**, the time running
linearly from the depth of the lens. -/
theorem isLocalDiffeomorphAt_seam (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) (i : ι)
    (x : RegionIndex (g i)) (c : Bool) {r : ℝ} (hr : r ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun z : ℝ × ℝ × ℝ => bookChart P.quot (bookWord w) (bookSchedule w).time
        (laneMap (fun _ => slots n) (rowTable n (regionTri (hL.le i) x)).1
          (z.1, z.2.1, outward c * (κ * Real.sqrt edge - r * z.2.2)))) 0 := by
  have : BoundarylessManifold (𝓡∂ (2 + 1)) V.carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hB
  set θ : ℝ × ℝ × ℝ → ℝ := fun z => outward c * (κ * Real.sqrt edge - r * z.2.2) with hθ
  set A := laneMap (fun _ : ℝ => slots n) (rowTable n (regionTri (hL.le i) x)).1
  set τ := outward c * (κ * Real.sqrt edge) with hτ
  have hθ0 : θ 0 = τ := by simp [hθ, hτ]
  -- the middle of the triangle is inside the region
  have hdom : straightPoint (A (0, 0, τ)) ∈ straightDomain (centres (bookWord w) 0) := by
    rw [show straightPoint (A (0, 0, τ)) = regionPoint (hL.le i) x stdSimplex.barycenter by
        rw [show straightPoint (A (0, 0, τ)) = ∑ m, faceWeights 0 0 m •
          position (slots n) ((rowTable n (regionTri (hL.le i) x)).1 m) from Complex.ext rfl rfl]
        simp [regionPoint, point, Fin.sum_univ_three, faceWeights,
          show ∀ l, ((stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) l = 3⁻¹ from
            fun l => by show (Fintype.card (Fin 3) : ℝ)⁻¹ = 3⁻¹; simp],
      show centres (bookWord w) 0 = slots n from funext fun k => Braid.strand_zero _ k]
    refine (((hΦ.isChart i).profile_pos_iff x _).1 ?_).2
    rw [((hΦ.isPattern i).flat x).self_of_nhds]
    exact edge_pos
  have habs : |τ| < b := by
    have h0 := mul_nonneg hΦ.depth_pos.le (Real.sqrt_nonneg edge)
    rw [hτ, abs_mul, abs_of_nonneg h0]
    cases c <;> simpa [outward] using hΦ.depth_lt
  have hb4 := hΦ.margin_le
  obtain ⟨h₁, h₂⟩ := abs_lt.1 habs
  have hmem : straightPoint (A (0, 0, τ)) ∈ straightDomain
      (centres (bookWord w) ((bookSchedule w).time (Int.fract (A (0, 0, τ)).2.2))) := by
    show straightPoint (A (0, 0, τ)) ∈
      straightDomain (centres (bookWord w) ((bookSchedule w).time (Int.fract τ)))
    rcases le_or_gt 0 τ with h | h
    · rwa [Int.fract_eq_self.2 ⟨h, by linarith⟩, hΦ.time_start _ (by linarith)]
    · have e : Int.fract τ = τ + 1 := by
        rw [← Int.fract_add_one, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      rwa [e, hΦ.time_end _ (by linarith), Cell.centres_length, Cell.straightDomain_comp]
  have hchart := (Cell.isLocalDiffeomorphAt_bookChart P (monodromy_bookWord w) (δ := b)
    ((abs_nonneg _).trans_lt habs) hΦ.time_start hΦ.time_end (Stages.contDiff_staircase _ _)
    hmem).1
  have hA : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ A (0, 0, τ) := by
    refine isLocalDiffeomorphAt_of_det3_ne_zero (Eventually.of_forall fun v =>
      (Cell.contDiff_laneMap contDiff_const _).contDiffAt) ?_
    rw [Cell.det3_laneMap _ (differentiableAt_const _)]
    exact cross_rowTable_ne_zero w _
  have hre : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, θ z)) 0 := by
    refine Cell.isLocalDiffeomorphAt_retime (Eventually.of_forall fun v =>
      (by fun_prop : ContDiff ℝ ∞ θ).contDiffAt) ?_
    have hd : HasFDerivAt θ (-(outward c * r) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 := by
      have e : θ = fun z => τ + (-(outward c * r) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) z :=
        funext fun z => by simp [hθ, hτ]; ring
      rw [e]
      exact (ContinuousLinearMap.hasFDerivAt _).const_add τ
    rw [hd.fderiv]
    cases c <;> simp [outward, hr]
  have hAre : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (A ∘ fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, θ z)) 0 :=
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) hre
      (by simpa [hθ0] using hA)
  exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) V.carrier hAre
    (by simpa [comp_apply, hθ0] using hchart)

section Lifted

variable {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h) {cut : ℝ} (hc : 0 < cut)
  (hcF : ((bookFlips w).length : ℝ) * cut + MoveBall.rate ≤ 1 / 2)
  (hzero : ∀ s, cut ≤ s → χ s = 0) (hone : ∀ s, s ≤ cut / 2 → χ s = 1) (hcb : cut ≤ b)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {hts : ℕ → page n → ℝ}
  {hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts}
  {η : V.carrier ≃ₜ V.carrier} {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {r : Fin (bookFlips w).length × Fin 4 → ℝ}
  (hT : (heightLayering hh).IsTimed P.isBookMap_bookMap S η τ r)
  {hμ : Continuous fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))}
  {ℓ : Fin (bookFlips w).length → C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap hμ))}
  (hℓ : IsLensLift (L := heightLayering hh) P.isBookMap_bookMap η ℓ)

include hc hcF hzero hone hcb hT hℓ in
/-- **The upper side of a seam**: a lifted tetrahedron at a free face is in the straight
coordinates of its triangle, the time beyond the depth of the lens. -/
theorem eventually_lift_seam {x : Fin (bookFlips w).length × Fin 4}
    (hcut : cutMate (((heightLayering hh).system P.isBookMap_bookMap).map η
      (image_empty η)) ℓ x = none) {i : ι} {y : RegionIndex (g i)} {c : Bool}
    (hseam : IsSeamFace (heightLayering hh) x (regionTri (hL.le i) y) c) :
    ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] (0 : ℝ × ℝ × ℝ),
      (ℓ x.1 (simplexPoint (inward x.2 z.1 z.2.1 z.2.2)) : V.carrier) =
        bookChart P.quot (bookWord w) (bookSchedule w).time
          (laneMap (fun _ => slots n) (rowTable n (regionTri (hL.le i) y)).1
            (z.1, z.2.1, outward (!c) * (κ * Real.sqrt edge -
              MoveBall.rate / (bookFlips w).length * -z.2.2))) := by
  have hup := hseam.isUpperFace_eq
  obtain ⟨i', y', hy, hev⟩ := hΦ.eventually_lift_cut H hc hcF hzero hT hℓ hone hcb x hcut
  obtain ⟨rfl, hyy⟩ : i' = i ∧ regionTri (hL.le i') y' = regionTri (hL.le i) y := by
    have e : regionTri (hL.le i') y' = regionTri (hL.le i) y := by
      rcases hy with ⟨hu, e⟩ | ⟨hu, e⟩ <;> rw [hup] at hu <;> subst hu
      · exact e.trans hseam.2
      · exact e.trans hseam.2
    exact ⟨by_contra fun hne => hL.regionTri_ne hne _ _ e, e⟩
  obtain rfl := regionTri_injective _ hyy
  filter_upwards [hev,
    mem_nhdsWithin_of_mem_nhds (ContinuousAt.eventually_lt
      (f := fun z : ℝ × ℝ × ℝ => |z.1| + |z.2.1|) (g := fun _ => (1 / 6 : ℝ)) (x₀ := 0)
      (by fun_prop) continuousAt_const (by simp))] with z hz huv
  have hu : |z.1| < 1 / 6 := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) huv
  have hv : |z.2.1| < 1 / 6 := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) huv
  rw [hz ⟨_, TetraSystem.faceWeights_mem hu hv⟩ rfl, hup, mul_neg, sub_neg_eq_add]
  rfl

end Lifted

section Bands

variable {i : ι} {C : TetraSystem (BordismB.cylinder (atomSurface (g i)).surface).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface (g i)).surface).carrier)}
  {h₀ : 1 + g i ≤ g i + 2} {hK₀ : IsRegionChart h₀ (δ i) (K₀ i)}
  {face : Fin (doublePattern (hΦ.isPattern i) hK₀).card → Fin C.card × Fin 4}
  {m : ℝ} {lev : ℝ → ℝ} (hlev : IsBandLevel (g i) m lev)

/-- **The lower side of a seam**: off the face the top of a band is in the straight coordinates
of its triangle, the time short of the depth of the lens. -/
theorem eventually_band_seam (hm : 0 < m)
    (hC : (doublePattern (hΦ.isPattern i) hK₀).IsTop C face) (hreg : C.IsRegular)
    (k : Fin (doublePattern (hΦ.isPattern i) hK₀).card) :
    ∀ᶠ z in 𝓝[{z | 0 < z.2.2}] (0 : ℝ × ℝ × ℝ),
      Φ i (bandMap hlev (C.chart (face k).1 (inward (face k).2 z.1 z.2.1 z.2.2))) =
        bookChart P.quot (bookWord w) (bookSchedule w).time
          (laneMap (fun _ => slots n)
            (rowTable n (regionTri (hL.le i) ((doubleIndex (g i)).symm k).1)).1
            (z.1, z.2.1, outward (!((doubleIndex (g i)).symm k).2) *
              (κ * Real.sqrt edge - κ * m * z.2.2))) := by
  obtain ⟨⟨x, c⟩, rfl⟩ := (doubleIndex (g i)).surjective k
  rw [Equiv.symm_apply_apply]
  have hsub : {z : ℝ × ℝ × ℝ | 0 < z.2.2} ⊆ {z | 0 ≤ z.2.2} :=
    fun z hz => le_of_lt (show 0 < z.2.2 from hz)
  have ht : Tendsto (fun z : ℝ × ℝ × ℝ => z.2.2) (𝓝[{z | 0 < z.2.2}] 0) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz =>
        le_of_lt (show 0 < z.2.2 from hz)⟩
  have hflat : ∀ᶠ q in 𝓝 (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)),
      (∀ᶠ v in 𝓝 (δ i x q), planeProfile (g i) v = edge) ∧
        ∀ t, t ^ 2 ≤ edge →
          K i ((δ i x q).1, (δ i x q).2, t) = K i ((δ i x q).1, (δ i x q).2, √edge) :=
    ((δ i x).continuous.tendsto _).eventually
      (((hΦ.isPattern i).flat x).eventually_nhds.and ((hΦ.isChart i).middle x))
  filter_upwards [(hC.eventually_chart_eq_outCollar hreg (doubleIndex (g i) (x, c))).filter_mono
      (nhdsWithin_mono _ hsub),
    ht.eventually (eventually_bandMap_outCollar hlev), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_faceWeights hflat 0),
    mem_nhdsWithin_of_mem_nhds (ContinuousAt.eventually_lt
      (f := fun z : ℝ × ℝ × ℝ => m * z.2.2) (g := fun _ => √edge) (x₀ := 0)
      (by fun_prop) continuousAt_const (by simp [edge_pos])),
    mem_nhdsWithin_of_mem_nhds (ContinuousAt.eventually_lt
      (f := fun z : ℝ × ℝ × ℝ => |z.1| + |z.2.1|) (g := fun _ => (1 / 6 : ℝ)) (x₀ := 0)
      (by fun_prop) continuousAt_const (by simp))] with z hz hband (hpos : 0 < z.2.2) hq hms huv
  have hu : |z.1| < 1 / 6 := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) huv
  have hv : |z.2.1| < 1 / 6 := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) huv
  set q : stdSimplex ℝ (Fin 3) := ⟨_, TetraSystem.faceWeights_mem hu hv⟩
  obtain ⟨hfl, hmid⟩ := hq q rfl
  have hgerm : (doublePattern (hΦ.isPattern i) hK₀).centreGerm (doubleIndex (g i) (x, c))
      (z.1, z.2.1) = Canon.StandardSurface.lift (g i) c (δ i x q) := by
    unfold SurfacePattern.centreGerm
    exact (dif_pos (TetraSystem.faceWeights_mem hu hv)).trans
      (doublePattern_tri (hΦ.isPattern i) hK₀ x c q)
  rw [hgerm] at hz
  set y := bandMap hlev (C.chart (face (doubleIndex (g i) (x, c))).1
    (inward (face (doubleIndex (g i) (x, c))).2 z.1 z.2.1 z.2.2)) with hy
  have hval : y.1 = ((δ i x q).1, (δ i x q).2, sign c * (√edge - m * z.2.2)) := by
    rw [hy, hz]
    exact hband c _ hfl
  have hms' : 0 < m * z.2.2 := mul_pos hm hpos
  have hsq : (sign c * (√edge - m * z.2.2)) ^ 2 < edge := by
    have he := Real.sq_sqrt edge_pos.le
    cases c <;> simp only [sign, Bool.false_eq_true, if_false, if_true] <;> nlinarith
  have hopen : y.1 ∈ openRounded (g i) := by
    rw [hval]
    show (sign c * (√edge - m * z.2.2)) ^ 2 < planeProfile (g i) ((δ i x q).1, (δ i x q).2)
    rwa [Prod.mk.eta, hfl.self_of_nhds]
  rw [hΦ.apply_inside i y hopen, hval]
  dsimp only
  rw [hmid _ hsq.le, (hΦ.isChart i).boundary x q _
    (by rw [Real.sq_sqrt edge_pos.le, hfl.self_of_nhds])]
  refine congrArg _ ?_
  show toSpace _ _ = toSpace _ _
  refine congrArg₂ toSpace rfl ?_
  cases c <;> simp [sign, outward] <;> ring

end Bands

variable {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h) {cut : ℝ} (hc : 0 < cut)
  (hcF : ((bookFlips w).length : ℝ) * cut + MoveBall.rate ≤ 1 / 2)
  (hzero : ∀ s, cut ≤ s → χ s = 0) (hone : ∀ s, s ≤ cut / 2 → χ s = 1) (hcb : cut ≤ b)
  (hχ : ContDiff ℝ ∞ χ) (hκh : κ * Real.sqrt edge < h)
  (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {hts : ℕ → page n → ℝ}
  {hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts}
  {η : V.carrier ≃ₜ V.carrier} {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {r : Fin (bookFlips w).length × Fin 4 → ℝ}
  (hT : (heightLayering hh).IsTimed P.isBookMap_bookMap S η τ r)
  {ε : Fin (bookFlips w).length → ℝ}
  (hS : ∀ k, IsStraightening (slope ((bookSchedule w).ratios k)) (ε k) (S k))
  {hμ : Continuous fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p))}
  {ℓ : Fin (bookFlips w).length → C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap hμ))}
  (hℓ : IsLensLift (L := heightLayering hh) P.isBookMap_bookMap η ℓ)
  [Fintype ι] {W : BordismB A₀ A₁}
  {e : ∀ i, (atomSurface (g i)).surface.carrier → A₀.carrier} {j : C(W.carrier, V.carrier)}
  (hW : IsLensComplement Φ W e j) {lev : ι → ℝ → ℝ}
  (hlev : ∀ i, IsBandLevel (g i) (MoveBall.rate / (bookFlips w).length / κ) (lev i))
  {href : ∀ i, 1 + g i ≤ g i + 2} {hK₀ : ∀ i, IsRegionChart (href i) (δ i) (K₀ i)}
  {C : ∀ i, TetraSystem (BordismB.cylinder (atomSurface (g i)).surface).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface (g i)).surface).carrier)}
  {face : ∀ i, Fin (doublePattern (hΦ.isPattern i) (hK₀ i)).card → Fin (C i).card × Fin 4}
  {c : C(range (lensMap H P.bookMap hμ), V.carrier)}
  {f : C(range (lensMap H P.bookMap hμ), W.carrier)}
  {β : ∀ i, C((BordismB.cylinder (atomSurface (g i)).surface).carrier, W.carrier)}
  {att : {a // cutMate (((heightLayering hh).system P.isBookMap_bookMap).map η
      (image_empty η)) ℓ a = none} ≃
    Σ i, Fin (doublePattern (hΦ.isPattern i) (hK₀ i)).card}
  (hJ : IsAttached c (((heightLayering hh).system P.isBookMap_bookMap).map η (image_empty η)) ℓ
    (fun i => doublePattern (hΦ.isPattern i) (hK₀ i)) C face f β att)

include hc hcF hzero hone hcb hχ hκh hB hT hS hℓ hW hlev in
/-- **The pushed book filled with regular collar systems is regular** in the complement of the
handlebodies, when the slope of the bands is that of the moved time. -/
theorem isRegular_lensJoin (hCreg : ∀ i, (C i).IsRegular) (hjf : ∀ x, j (f x) = x)
    (hjβ : ∀ i z, j (β i z) = Φ i (bandMap (hlev i) z))
    (hseam : ∀ a, IsSeamFace (heightLayering hh) a.1
      (regionTri (hL.le (att a).1) ((doubleIndex (g (att a).1)).symm (att a).2).1)
      ((doubleIndex (g (att a).1)).symm (att a).2).2) :
    ((joinSystem hJ).map (Homeomorph.refl W.carrier) (B' := (𝓡∂ (2 + 1)).boundary W.carrier)
      (by simpa using
        hW.boundary_eq_bottoms (fun i => isBand_bandMap (hlev i)) hjβ)).IsRegular := by
  have hbd := hW.boundary_eq_bottoms (fun i => isBand_bandMap (hlev i)) hjβ
  have hfb : ∀ x, f x ∉ (𝓡∂ (2 + 1)).boundary W.carrier := fun x hx => by
    rw [← hbd] at hx
    obtain ⟨i, z, hz, e'⟩ := mem_iUnion.1 hx
    exact zero_ne_one (hz.symm.trans (hJ.height_eq_one i z x e'))
  have hβb : ∀ i, ∀ z ∉ (𝓡∂ (2 + 1)).boundary
      (BordismB.cylinder (atomSurface (g i)).surface).carrier,
      β i z ∉ (𝓡∂ (2 + 1)).boundary W.carrier := fun i z hz hx => by
    rw [← hbd] at hx
    obtain ⟨k, z', hz', e'⟩ := mem_iUnion.1 hx
    rcases eq_or_ne k i with rfl | hki
    · refine hz ?_
      rw [← hJ.band_injective k e',
        ← (BordismB.cylinderDiffeomorph _).symm_apply_apply z']
      exact (cylinderLevel_mem_boundary_iff _ _).2 (Or.inl hz')
    · obtain ⟨x, hx'⟩ := hJ.mem_range_of_eq k i z' z hki e'
      exact zero_ne_one (hz'.symm.trans (hJ.height_eq_one k z' x hx'.symm))
  refine isRegular_joinSystem hJ hbd (fun k p hp => ?_) (fun x y hxy => ?_) (fun x => ?_) hCreg
    (fun i z hz => ?_) (fun i => ⟨e i, hW.end_regular i,
      hW.band_bottom (hjβ i) (eventually_bandMap_inCollar (hlev i))⟩)
  · -- a lifted tetrahedron
    obtain ⟨hd, ho⟩ := hΦ.isLocalDiffeomorphAt_lift H hc hcF hzero hT hℓ hχ hκh hB hS k hp
    have e' : j ∘ (fun q => f (ℓ k (simplexPoint q))) =
        fun q => (ℓ k (simplexPoint q) : V.carrier) := funext fun q => hjf _
    exact regularAt_of_placed hW.injective hW.regular (hfb _) (e' ▸ hd) (e' ▸ ho)
  all_goals let R := joinSystem hJ
  · -- a face that stayed glued
    have hmate : R.mate (joinIndex _ C (.inl x.1), x.2) = some (joinIndex _ C (.inl y.1), y.2) := by
      show joinMate face att _ = _
      simp [joinMate, joinMateSum_cut hxy]
    have hnot := R.sew_zero_notMem hmate
    simp only [hbd] at hnot
    have h := hΦ.isLocalDiffeomorphAt_sew_lift H hc hcF hzero hT hℓ hB hS hxy
    refine Manifold.isLocalDiffeomorphAt_of_comp_left hW.injective (hW.regular _ hnot).1
      (h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))
    have hl := fun k p => congrArg Subtype.val (Cell.chart_eq_cell
      (hℓ.lensSystem P.isBookMap_bookMap hT fun i => hΦ.height_pos_or i) k p)
    simp only [TetraSystem.sew, comp_apply]
    split_ifs <;>
      exact ((congrArg j (chart_joinSystem_inl hJ _ _)).trans (hjf _)).trans (hl _ _).symm
  · -- a face that came apart
    have hmate : R.mate (joinIndex _ C (.inl x.1.1), x.1.2) =
        some (joinIndex _ C (.inr ⟨(att x).1, (face (att x).1 (att x).2).1⟩),
          (face (att x).1 (att x).2).2) := by
      show joinMate face att _ = _
      simp [joinMate, joinMateSum_free (face := face) (att := att) x]
    have hnot := R.sew_zero_notMem hmate
    simp only [hbd] at hnot
    have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 x.1.1.pos
    have hrate : 0 < MoveBall.rate / (bookFlips w).length :=
      div_pos (by norm_num [MoveBall.rate]) hF
    have hb := hΦ.eventually_band_seam (hlev (att x).1) (div_pos hrate hΦ.depth_pos)
      (hJ.isTop _) (hCreg _) (att x).2
    simp only [mul_div_cancel₀ _ hΦ.depth_pos.ne'] at hb
    refine Manifold.isLocalDiffeomorphAt_of_comp_left hW.injective (hW.regular _ hnot).1
      (TetraSystem.isLocalDiffeomorphAt_comp_sew_of_formula R _ _ j
        (hΦ.isLocalDiffeomorphAt_seam hB _ ((doubleIndex _).symm (att x).2).1
          (!((doubleIndex _).symm (att x).2).2) hrate.ne') ?_ ?_)
    · filter_upwards [hΦ.eventually_lift_seam H hc hcF hzero hone hcb hT hℓ x.2 (hseam x)] with z hz
      exact ((congrArg j (chart_joinSystem_inl hJ _ _)).trans (hjf _)).trans hz
    · filter_upwards [hb] with z hz
      exact ((congrArg j (chart_joinSystem_inr hJ _ _ _)).trans (hjβ _ _)).trans hz
  · -- a band
    obtain ⟨hd, ho⟩ := regular_bandMap (hlev i) hz
    refine hΦ.regularAt_band hW (hjβ i) hB (hβb i z hz) (not_not.1 fun hn => hz ?_) hd ho
    rw [← (BordismB.cylinderDiffeomorph _).symm_apply_apply z]
    exact (cylinderLevel_mem_boundary_iff _ _).2
      (Or.inr ((bandMap_notMem_openRounded_iff (hlev i) z).1 hn))

end IsLensFamily

end FieldTheoryResults.Orbifold

end
