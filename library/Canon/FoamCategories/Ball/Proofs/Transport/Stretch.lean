/-
A segment stretched over an arc, with its parameter.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.StubPiece

/-!
# Stretched segments

A homeomorphism of the plane stretches a segment over an arc that contains it.  The parameter of
the segment, read on the arc, grows along the segments of the arc in their order from the end, and
a point of the segment and its image are on one side of each point that stays.

## Main definitions

* `FloerLinks.Enlarging.stretchParam`: the parameter on the arc.

## Main results

* `FloerLinks.Enlarging.lt_of_prefix`, `lt_of_suffix`: the order of points on the arc.
* `FloerLinks.Enlarging.joinedIn_stretched`: points stay on their side of the fixed points.
-/

open Set
open AffineMap (lineMap)
open FloerLinks.RoundMoves (segParam continuous_segParam segParam_lineMap lineMap_segParam)

noncomputable section

namespace FloerLinks.Enlarging

variable {t h a b : ℝ × ℝ} {F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {C : Set (ℝ × ℝ)}

/-- The parameter on the segment of the point from which a point of its image comes. -/
def stretchParam (t h : ℝ × ℝ) (F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ :=
  segParam t h (F.symm x)

/-- The parameter is continuous. -/
theorem continuous_stretchParam (t h : ℝ × ℝ) (F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    Continuous (stretchParam t h F) :=
  (continuous_segParam t h).comp F.symm.continuous

variable (hth : t ≠ h)
include hth

/-- The parameter of a point of the image gives back its origin. -/
theorem lineMap_stretchParam {x : ℝ × ℝ} (hx : x ∈ F '' segment ℝ t h) :
    lineMap t h (stretchParam t h F x) = F.symm x ∧ stretchParam t h F x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [stretchParam, F.symm_apply_apply]
  exact lineMap_segParam hth hy

/-- Two points of the image with one parameter are one. -/
theorem stretchParam_injOn : InjOn (stretchParam t h F) (F '' segment ℝ t h) := fun x hx y hy e =>
  F.symm.injective (by
    rw [← (lineMap_stretchParam hth hx).1, ← (lineMap_stretchParam hth hy).1, e])

/-- **Along a segment of the image** the parameter grows if it does from end to end. -/
theorem strictMonoOn_stretchParam (hsub : segment ℝ a b ⊆ F '' segment ℝ t h)
    (hab : stretchParam t h F a < stretchParam t h F b) :
    StrictMonoOn (fun s => stretchParam t h F (lineMap a b s)) (Icc (0 : ℝ) 1) ∧
      MapsTo (fun s => stretchParam t h F (lineMap a b s)) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, lineMap a b s ∈ F '' segment ℝ t h := fun s hs =>
    hsub (segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ hs)
  have hne : a ≠ b := fun e => hab.ne (e ▸ rfl)
  refine ⟨ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_
    ((continuous_stretchParam t h F).comp AffineMap.lineMap_continuous).continuousOn
    fun s hs u hu e => AffineMap.lineMap_injective ℝ hne
      (stretchParam_injOn hth (hmem s hs) (hmem u hu) e), fun s hs =>
        (lineMap_stretchParam hth (hmem s hs)).2⟩
  simpa using hab.le

/-- **Order from the start.**  A connected part of the image that holds the image of the start
holds no point that comes after one outside it. -/
theorem lt_of_prefix (hC : IsPreconnected C) (hCsub : C ⊆ F '' segment ℝ t h) (hs : F t ∈ C)
    (ha : a ∈ C) (hb : b ∈ F '' segment ℝ t h) (hbC : b ∉ C) :
    stretchParam t h F a < stretchParam t h F b := by
  refine not_le.1 fun hle => hbC ?_
  have h0 : stretchParam t h F (F t) = 0 := by
    rw [stretchParam, F.symm_apply_apply]
    simpa using segParam_lineMap hth 0
  have hin : stretchParam t h F b ∈ Icc (stretchParam t h F (F t)) (stretchParam t h F a) :=
    ⟨h0.trans_le (lineMap_stretchParam hth hb).2.1, hle⟩
  obtain ⟨c, hc, hce⟩ :=
    (hC.image _ (continuous_stretchParam t h F).continuousOn).ordConnected.out
      (mem_image_of_mem _ hs) (mem_image_of_mem _ ha) hin
  exact stretchParam_injOn hth (hCsub hc) hb hce ▸ hc

/-- **Order from the end.**  A connected part of the image that holds the image of the end holds
no point that comes before one outside it. -/
theorem lt_of_suffix (hC : IsPreconnected C) (hCsub : C ⊆ F '' segment ℝ t h) (hs : F h ∈ C)
    (hb : b ∈ C) (ha : a ∈ F '' segment ℝ t h) (haC : a ∉ C) :
    stretchParam t h F a < stretchParam t h F b := by
  refine not_le.1 fun hle => haC ?_
  have h1 : stretchParam t h F (F h) = 1 := by
    rw [stretchParam, F.symm_apply_apply]
    simpa using segParam_lineMap hth 1
  have hin : stretchParam t h F a ∈ Icc (stretchParam t h F b) (stretchParam t h F (F h)) :=
    ⟨hle, (lineMap_stretchParam hth ha).2.2.trans_eq h1.symm⟩
  obtain ⟨c, hc, hce⟩ :=
    (hC.image _ (continuous_stretchParam t h F).continuousOn).ordConnected.out
      (mem_image_of_mem _ hb) (mem_image_of_mem _ hs) hin
  exact stretchParam_injOn hth (hCsub hc) ha hce ▸ hc

/-- **A point stays on its side.**  If the segment keeps its direction in the image, a point of it
is joined to its image in the image without the points that stay. -/
theorem joinedIn_stretched (hsub : segment ℝ t h ⊆ F '' segment ℝ t h)
    (hord : stretchParam t h F t < stretchParam t h F h) {S T : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, p ∈ F '' segment ℝ t h → p ∈ segment ℝ t h ∧ F p = p)
    (hT : F '' segment ℝ t h \ S ⊆ T) {x : ℝ × ℝ} (hx : x ∈ segment ℝ t h) (hxS : x ∉ S) :
    JoinedIn T (F x) x := by
  obtain ⟨hmono, -⟩ := strictMonoOn_stretchParam hth hsub hord
  obtain ⟨hq, hqI⟩ := lineMap_stretchParam hth (hsub hx)
  set q := stretchParam t h F x
  obtain ⟨hs, hsI⟩ := lineMap_segParam hth hx
  set s := segParam t h x
  have hIcc : uIcc s q ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hsI hqI
  set G : ℝ → ℝ × ℝ := fun u => F (lineMap t h u)
  have hGc : ContinuousOn G (uIcc s q) :=
    (F.continuous.comp AffineMap.lineMap_continuous).continuousOn
  have hGT : G '' uIcc s q ⊆ T := by
    rintro _ ⟨u, hu, rfl⟩
    have hseg : lineMap t h u ∈ segment ℝ t h :=
      segment_eq_image_lineMap ℝ t h ▸ mem_image_of_mem _ (hIcc hu)
    refine hT ⟨mem_image_of_mem F hseg, fun hGS => hxS ?_⟩
    obtain ⟨-, hfix⟩ := hS _ hGS (mem_image_of_mem F hseg)
    have hfx : lineMap t h u = G u := (F.injective hfix).symm
    rw [← hfx] at hGS hfix
    have hpar : stretchParam t h F (lineMap t h u) = u := by
      rw [stretchParam, (F.symm_apply_eq).2 hfix.symm, segParam_lineMap hth]
    have hxs : stretchParam t h F (lineMap t h s) = q := by rw [hs]
    have e : u = s := by
      rcases lt_trichotomy u s with hlt | e | hlt
      · have : u < q := hxs ▸ hpar ▸ hmono (hIcc hu) hsI hlt
        rcases mem_uIcc.1 hu with h' | h' <;> linarith [h'.1]
      · exact e
      · have : q < u := hxs ▸ hpar ▸ hmono hsI (hIcc hu) hlt
        rcases mem_uIcc.1 hu with h' | h' <;> linarith [h'.2]
    rwa [e, hs] at hGS
  have hj := ((convex_uIcc s q).isPathConnected nonempty_uIcc).image' hGc |>.joinedIn _
    (mem_image_of_mem G left_mem_uIcc) _ (mem_image_of_mem G right_mem_uIcc)
  simp only [G, hs, hq, F.apply_symm_apply] at hj
  exact hj.mono hGT

end FloerLinks.Enlarging

end
