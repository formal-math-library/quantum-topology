/-
The figure of a leaf moved from the reference region to a region of a row.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LensReading
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RegionMotion

/-!
# A leaf moved to a region

A motion of the reference region takes the reading of a lens at the reference to that at the
region.  So a figure that shows a graph in the lens at the reference goes to one that shows it at
the region.  Its straight points stay in a compact part of the domain that does not depend on the
slab at the region.

## Main results

* `FieldTheoryResults.Orbifold.IsRegionMotion.contDiffAt_regionMove`: the map of slabs is smooth inside and
  over the middles.
* `FieldTheoryResults.Orbifold.IsRegionMotion.exists_leafMoved`: the moved figure shows the same graph.
* `FieldTheoryResults.Orbifold.IsRegionMotion.exists_isCompact_straightPoint`: the compact part.
-/

open Set Filter Function Topology RibbonGraphB CategoryTheory
open scoped Manifold ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (straightPoint centroid straightDomain)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable slots restPath)
open Canon.HandlebodyProfile (edge edge_pos)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {h₀ : 1 + g ≤ g + 2} {K₀ : ℝ × ℝ × ℝ → ℂ} {h : a + g ≤ n} {W : ℝ → ℂ × ℝ → ℂ}
  {t₀ m₀ t₂ m : ℝ}

/-- The height of the fraction of a time is the height of this time. -/
theorem heightOf_slabTime (ht : t₀ < m₀) (z : ℝ) :
    heightOf ((m₀ - slabTime t₀ m₀ z) / (m₀ - t₀)) = z := by
  have hs : √edge ≠ 0 := (Real.sqrt_pos.2 edge_pos).ne'
  have hd : m₀ - t₀ ≠ 0 := (sub_pos.2 ht).ne'
  rw [heightOf, slabTime]
  field_simp
  ring

/-- The times move affinely, end to end. -/
theorem regionMove_snd_snd (ht : t₀ < m₀) (p : ℝ × ℝ × ℝ) :
    (regionMove W t₀ m₀ t₂ m p).2.2 = t₂ + (m - t₂) / (m₀ - t₀) * (p.2.2 - t₀) := by
  have hd : m₀ - t₀ ≠ 0 := (sub_pos.2 ht).ne'
  rw [regionMove]
  field_simp
  ring

namespace IsRegionMotion

/-- The map of slabs takes the reading at the reference to that at the region. -/
theorem regionMove_lensPlace (ht : t₀ < m₀) (q : ℝ × ℝ × ℝ) :
    regionMove W t₀ m₀ t₂ m (lensPlace K₀ t₀ m₀ q) =
      lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m q := by
  have e : straightPoint (lensPlace K₀ t₀ m₀ q) = K₀ q := Complex.ext rfl rfl
  have e' : heightOf ((m₀ - (lensPlace K₀ t₀ m₀ q).2.2) / (m₀ - t₀)) = q.2.2 :=
    heightOf_slabTime ht _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [regionMove, e, e']
    rfl
  · simp only [regionMove, e, e']
    rfl
  · have hs : √edge ≠ 0 := (Real.sqrt_pos.2 edge_pos).ne'
    have hd : m₀ - t₀ ≠ 0 := (sub_pos.2 ht).ne'
    show m - _ / _ * _ = slabTime t₂ m q.2.2
    simp only [lensPlace, slabTime]
    field_simp
    ring

/-- The middles go to the middles at every height. -/
theorem apply_middle (hW : IsRegionMotion (h₀ := h₀) h δ K₀ W) (x : RegionIndex g) (z : ℝ) :
    W 1 (centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)), z) =
      centroid (slots n) (rowTable n (regionTri h x)) := by
  rw [← regionPoint_barycenter, ← regionPoint_barycenter,
    (hW.middle x).self_of_nhds z 1 (right_mem_Icc.2 zero_le_one)]
  simp

/-- About the middles the height does not matter. -/
theorem eventually_middle (hW : IsRegionMotion (h₀ := h₀) h δ K₀ W) (x : RegionIndex g) :
    ∀ᶠ w in 𝓝 (centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x))),
      ∀ z, W 1 (w, z) = W 1 (w, 0) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  filter_upwards [eventually_regionPoint h₀ x (hW.middle x)] with w ⟨q, hq, hm⟩ z
  rw [← hq, hm z 1 h1, hm 0 1 h1]

variable (hδ : IsRegionPattern g δ) (hK₀ : IsRegionChart h₀ δ K₀)
  (hW : IsRegionMotion (h₀ := h₀) h δ K₀ W)

include hδ hK₀ hW in
/-- **The map of slabs is smooth** inside and over the middles. -/
theorem contDiffAt_regionMove (ht : t₀ < m₀) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ lensPlace K₀ t₀ m₀ '' openRounded g ∨ ∃ x : RegionIndex g,
      straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x))) :
    ContDiffAt ℝ ∞ (regionMove W t₀ m₀ t₂ m) p := by
  rcases hp with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
  · have hbij : ∀ q ∈ openRounded g, Bijective (fderiv ℝ (lensPlace K₀ t₀ m₀) q) := fun q hq =>
      ((LinearMap.isUnit_iff_isUnit_det _).2 (by
        have hne := (hK₀.det_lensPlace_neg ht hq).ne
        rw [← clm_det_eq_det3] at hne
        exact hne.isUnit) |> (Module.End.isUnit_iff _).1)
    obtain ⟨hO, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv (isOpen_openRounded g)
      (hK₀.contDiffOn_lensPlace t₀ m₀) (hK₀.injOn_lensPlace ht) hbij
    set Lv := invFunOn (lensPlace K₀ t₀ m₀) (openRounded g)
    have hLv : ∀ r ∈ openRounded g, Lv (lensPlace K₀ t₀ m₀ r) = r := fun r hr =>
      (hK₀.injOn_lensPlace ht).leftInvOn_invFunOn hr
    have hnhds := hO.mem_nhds (mem_image_of_mem (lensPlace K₀ t₀ m₀) hq)
    refine ((((hW.chart.contDiffOn_lensPlace t₂ m).contDiffAt ((isOpen_openRounded g).mem_nhds
      ((hLv q hq).symm ▸ hq))).comp _ (hinv.contDiffAt hnhds))).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with r hr
    obtain ⟨r, hr, rfl⟩ := hr
    rw [Function.comp_apply, hLv r hr, regionMove_lensPlace ht]
  · obtain ⟨e, he, hWs⟩ := hW.smooth
    set c := centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x))
    have hI₀ := hK₀.zeroHeight.1
    have hc : ContDiffAt ℝ ∞ (fun w => W 1 (w, 0)) c :=
      (hWs.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
        fun w hw => ⟨⟨by linarith, by linarith⟩, hw⟩).contDiffAt
          (hI₀.mem_nhds (hK₀.middle_zeroHeight hδ x))
    have hs : ContDiff ℝ ∞ straightPoint :=
      Complex.equivRealProdCLM.symm.contDiff.comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    have hB : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => W 1 (straightPoint r, 0)) p :=
      ContDiffAt.comp (g := fun w => W 1 (w, 0)) p (hx ▸ hc) hs.contDiffAt
    refine ((Complex.reCLM.contDiff.contDiffAt.comp p hB).prodMk
      ((Complex.imCLM.contDiff.contDiffAt.comp p hB).prodMk
        (show ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ =>
          m - (m₀ - r.2.2) / (m₀ - t₀) * (m - t₂)) p by fun_prop))).congr_of_eventuallyEq ?_
    have hlim := hs.continuous.tendsto p
    rw [hx] at hlim
    filter_upwards [hlim.eventually (hW.eventually_middle x)] with r hr
    simp only [regionMove, Function.comp_apply, hr _]
    rfl

/-- The points of the figures in the slab at the reference: the reading of the inside, and the
middles at the two ends. -/
private def leafPoints (h₀ : 1 + g ≤ g + 2) (K₀ : ℝ × ℝ × ℝ → ℂ) (t₀ m₀ : ℝ) :
    Set (ℝ × ℝ × ℝ) :=
  lensPlace K₀ t₀ m₀ '' openRounded g ∪ {p | ∃ x : RegionIndex g,
    straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)) ∧
      p.2.2 ∈ ({t₀, m₀} : Set ℝ)}

include hK₀ hW in
/-- On the points of the figures the map is injective. -/
private theorem injOn_regionMove (ht : t₀ < m₀) (ht' : t₂ < m) :
    InjOn (regionMove W t₀ m₀ t₂ m) (leafPoints h₀ K₀ t₀ m₀) := by
  have hc : (m - t₂) / (m₀ - t₀) ≠ 0 := (div_pos (sub_pos.2 ht') (sub_pos.2 ht)).ne'
  have htime : ∀ p p', regionMove W t₀ m₀ t₂ m p = regionMove W t₀ m₀ t₂ m p' →
      p.2.2 = p'.2.2 := fun p p' e => by
    have := congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) e
    simp only [regionMove_snd_snd ht] at this
    exact sub_left_injective (mul_left_cancel₀ hc (add_left_cancel this))
  have hend : ∀ p, (∃ x : RegionIndex g, straightPoint p =
      centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)) ∧
      p.2.2 ∈ ({t₀, m₀} : Set ℝ)) → p.2.2 ∉ Ioo t₀ m₀ := by
    rintro p ⟨x, -, hp | hp⟩ hmem
    · exact hmem.1.ne' hp
    · exact hmem.2.ne hp
  rintro p (⟨q, hq, rfl⟩ | hp) p' (⟨q', hq', rfl⟩ | hp') e
  · rw [regionMove_lensPlace ht, regionMove_lensPlace ht] at e
    rw [hW.chart.injOn_lensPlace ht' hq hq' e]
  · exact absurd (htime _ _ e ▸ (hK₀.lensPlace_mem ht hq).2) (hend _ hp')
  · exact absurd (htime _ _ e.symm ▸ (hK₀.lensPlace_mem ht hq').2) (hend _ hp)
  · have ht₁ := htime _ _ e
    obtain ⟨x, hx, -⟩ := hp
    obtain ⟨x', hx', -⟩ := hp'
    have hval : ∀ (p : ℝ × ℝ × ℝ) x, straightPoint p =
        centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)) →
        straightPoint (regionMove W t₀ m₀ t₂ m p) =
          centroid (slots n) (rowTable n (regionTri h x)) := fun p x hx => by
      refine Eq.trans ?_ (hW.apply_middle x (heightOf ((m₀ - p.2.2) / (m₀ - t₀))))
      rw [← hx]
      exact Complex.ext rfl rfl
    have hxx := (hval p x hx).symm.trans ((congrArg straightPoint e).trans (hval p' x' hx'))
    obtain rfl : x = x' := regionTri_injective h (Sum.inl_injective
      (Stages.injective_slant_restPath n (congrArg (fun z => (Coordinates.slant z).re) hxx :
        (Coordinates.slant (restPath n (.inl (regionTri h x)))).re =
          (Coordinates.slant (restPath n (.inl (regionTri h x')))).re)))
    have hs := hx.trans hx'.symm
    exact Prod.ext (congrArg Complex.re hs) (Prod.ext (congrArg Complex.im hs) ht₁)

include hδ hK₀ hW in
/-- **The straight points of a moved figure stay in a compact part of the domain**, whatever the
slab at the region. -/
theorem exists_isCompact_straightPoint (ht : t₀ < m₀) {K' : Set (ℝ × ℝ × ℝ)} (hK'c : IsCompact K')
    (hK' : ∀ p ∈ K', p ∈ lensPlace K₀ t₀ m₀ '' openRounded g ∨ ∃ x : RegionIndex g,
      straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x))) :
    ∃ Zs : Set ℂ, IsCompact Zs ∧ Zs ⊆ straightDomain (slots n) ∧
      ∀ t₂ m, ∀ p ∈ K', straightPoint (regionMove W t₀ m₀ t₂ m p) ∈ Zs := by
  have hs : Continuous straightPoint :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk continuous_snd.fst)
  refine ⟨(fun p => straightPoint (regionMove W t₀ m₀ 0 1 p)) '' K',
    hK'c.image_of_continuousOn fun p hp => (hs.continuousAt.comp
      (contDiffAt_regionMove hδ hK₀ hW ht (hK' p hp)).continuousAt).continuousWithinAt, ?_,
    fun _ _ p hp => ⟨p, hp, Complex.ext rfl rfl⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  rcases hK' p hp with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
  · obtain ⟨x, r, e, hlt⟩ := hW.chart.image_inside.subset
      (mem_image_of_mem (fun p => (W 1 (K₀ p, p.2.2), p.2.2)) hq)
    show straightPoint (regionMove W t₀ m₀ 0 1 _) ∈ straightDomain (slots n)
    rw [regionMove_lensPlace ht,
      show straightPoint (lensPlace (fun p => W 1 (K₀ p, p.2.2)) 0 1 q) = regionPoint h x r from (Complex.ext rfl rfl : _ = W 1 (K₀ q, q.2.2)).trans e.symm]
    exact ((hW.chart.profile_pos_iff x r).1 ((sq_nonneg _).trans_lt hlt)).2
  · show straightPoint (regionMove W t₀ m₀ 0 1 p) ∈ straightDomain (slots n)
    rw [show straightPoint (regionMove W t₀ m₀ 0 1 p) =
      W 1 (straightPoint p, heightOf ((m₀ - p.2.2) / (m₀ - t₀))) from Complex.ext rfl rfl, hx,
      hW.apply_middle, ← regionPoint_barycenter]
    refine ((hW.chart.profile_pos_iff x _).1 ?_).2
    rw [(hδ.flat x).self_of_nhds]
    exact edge_pos

variable {Cat : Type u} [Category.{v} Cat] {B₀ B₁ : BordismB.ClosedOrientedManifold 2}
  {N : BordismB B₀ B₁} {j : N.carrier → ℝ × ℝ × ℝ} {κ₀ : ℝ × ℝ × ℝ → N.carrier}

include hδ hK₀ hW in
/-- **The figure of a leaf moved to a region shows the same graph**: its points are in the lens
of the region or at the middles of the ends, and some inverse of the reading there takes it to
the image of the given figure. -/
theorem exists_leafMoved (ht : t₀ < m₀) (ht' : t₂ < m)
    (hj : ∀ x ∈ (𝓡∂ (2 + 1)).interior N.carrier,
      j x ∈ openRounded g ∧ κ₀ (lensPlace K₀ t₀ m₀ (j x)) = x)
    (hκ₀ : ∀ p ∈ lensPlace K₀ t₀ m₀ '' openRounded g,
      κ₀ p ∈ (𝓡∂ (2 + 1)).interior N.carrier ∧ lensPlace K₀ t₀ m₀ (j (κ₀ p)) = p)
    {F₀ : Figure Cat}
    (hpts : ∀ p, (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ q ∈ F₀.2, ∃ x, q.1 x = p) →
      p ∈ lensPlace K₀ t₀ m₀ '' openRounded g ∨ ∃ x : RegionIndex g,
        straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)) ∧
          p.2.2 ∈ ({t₀, m₀} : Set ℝ)) :
    ∃ κ : ℝ × ℝ × ℝ → N.carrier,
      (∀ x ∈ (𝓡∂ (2 + 1)).interior N.carrier,
        κ (lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m (j x)) = x) ∧
      (∀ p ∈ lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m '' openRounded g,
        κ p ∈ (𝓡∂ (2 + 1)).interior N.carrier ∧
          lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m (j (κ p)) = p) ∧
      (∀ p, (∃ z ∈ (F₀.map (regionMove W t₀ m₀ t₂ m)).1, z.1 = p) ∨
          (∃ q ∈ (F₀.map (regionMove W t₀ m₀ t₂ m)).2, ∃ x, q.1 x = p) →
        p ∈ lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m '' openRounded g ∨ ∃ x : RegionIndex g,
          straightPoint p = centroid (slots n) (rowTable n (regionTri h x)) ∧
            p.2.2 ∈ ({t₂, m} : Set ℝ)) ∧
      Figure.image (𝓡∂ (2 + 1)) κ
          (({z ∈ (F₀.map (regionMove W t₀ m₀ t₂ m)).1 | z.1.2.2 ∈ Ioo t₂ m},
            (F₀.map (regionMove W t₀ m₀ t₂ m)).2) : Figure Cat) =
        Figure.image (𝓡∂ (2 + 1)) κ₀
          (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₀ m₀}, F₀.2) : Figure Cat) := by
  classical
  set K : ℝ × ℝ × ℝ → ℂ := fun p => W 1 (K₀ p, p.2.2)
  set Θ := regionMove W t₀ m₀ t₂ m
  set L₀ := lensPlace K₀ t₀ m₀
  set L := lensPlace K t₂ m
  set Q := leafPoints h₀ K₀ t₀ m₀
  have hinjQ : InjOn Θ Q := injOn_regionMove hK₀ hW ht ht'
  have hΘL : ∀ q, Θ (L₀ q) = L q := regionMove_lensPlace ht
  set κ := κ₀ ∘ invFunOn Θ Q
  have hκΘ : ∀ p ∈ Q, κ (Θ p) = κ₀ p := fun p hp =>
    congrArg κ₀ (hinjQ.leftInvOn_invFunOn hp)
  have hκL : ∀ q ∈ openRounded g, κ (L q) = κ₀ (L₀ q) := fun q hq => by
    rw [← hΘL]
    exact hκΘ _ (Or.inl (mem_image_of_mem _ hq))
  have hbij : ∀ q ∈ openRounded g, Bijective (fderiv ℝ L q) := fun q hq =>
    ((LinearMap.isUnit_iff_isUnit_det _).2 (by
      have hne := (hW.chart.det_lensPlace_neg ht' hq).ne
      rw [← clm_det_eq_det3] at hne
      exact hne.isUnit) |> (Module.End.isUnit_iff _).1)
  obtain ⟨hO, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv (isOpen_openRounded g)
    (hW.chart.contDiffOn_lensPlace t₂ m) (hW.chart.injOn_lensPlace ht') hbij
  have hbij₀ : ∀ q ∈ openRounded g, Bijective (fderiv ℝ L₀ q) := fun q hq =>
    ((LinearMap.isUnit_iff_isUnit_det _).2 (by
      have hne := (hK₀.det_lensPlace_neg ht hq).ne
      rw [← clm_det_eq_det3] at hne
      exact hne.isUnit) |> (Module.End.isUnit_iff _).1)
  obtain ⟨hO₀, -⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv (isOpen_openRounded g)
    (hK₀.contDiffOn_lensPlace t₀ m₀) (hK₀.injOn_lensPlace ht) hbij₀
  have hpt : ∀ z ∈ F₀.1, z.1 ∈ Q := fun z hz => hpts _ (Or.inl ⟨z, hz, rfl⟩)
  have hsq : ∀ q ∈ F₀.2, ∀ x, q.1 x ∈ Q := fun q hq x => hpts _ (Or.inr ⟨q, hq, x, rfl⟩)
  have haff : ∀ p, (Θ p).2.2 = t₂ + (m - t₂) / (m₀ - t₀) * (p.2.2 - t₀) :=
    regionMove_snd_snd ht
  have hc : 0 < (m - t₂) / (m₀ - t₀) := div_pos (sub_pos.2 ht') (sub_pos.2 ht)
  have hm₀ : (m - t₂) / (m₀ - t₀) * (m₀ - t₀) = m - t₂ := by
    field_simp [(sub_pos.2 ht).ne']
  have hslab : ∀ p : ℝ × ℝ × ℝ, (Θ p).2.2 ∈ Ioo t₂ m ↔ p.2.2 ∈ Ioo t₀ m₀ := fun p => by
    rw [haff]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have hder : ∀ p ∈ L₀ '' openRounded g, ∀ v,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) κ (Θ p) (fderiv ℝ Θ p v) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) κ₀ p v := by
    rintro _ ⟨q, hq, rfl⟩ v
    have hΘd : DifferentiableAt ℝ Θ (L₀ q) := (contDiffAt_regionMove hδ hK₀ hW ht
      (Or.inl (mem_image_of_mem _ hq))).differentiableAt (by simp)
    have hcomp : κ ∘ Θ =ᶠ[𝓝 (L₀ q)] κ₀ :=
      eventually_of_mem (hO₀.mem_nhds (mem_image_of_mem _ hq)) fun r hr => hκΘ r (Or.inl hr)
    by_cases hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) κ (Θ (L₀ q))
    · rw [← hcomp.mfderiv_eq]
      refine ((mfderiv_comp_apply (L₀ q) hd hΘd.mdifferentiableAt v).trans ?_).symm
      rw [mfderiv_eq_fderiv]
      rfl
    · have hd₀ : ¬MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) κ₀ (L₀ q) := fun hd₀ => hd <| by
        rw [hΘL]
        set Lv := invFunOn L (openRounded g)
        have hLv : ∀ r ∈ openRounded g, Lv (L r) = r := fun r hr =>
          (hW.chart.injOn_lensPlace ht').leftInvOn_invFunOn hr
        have hξ : DifferentiableAt ℝ (L₀ ∘ Lv) (L q) :=
          (((hK₀.contDiffOn_lensPlace t₀ m₀).contDiffAt ((isOpen_openRounded g).mem_nhds
            ((hLv q hq).symm ▸ hq))).comp _ (hinv.contDiffAt (hO.mem_nhds
              (mem_image_of_mem _ hq)))).differentiableAt (by simp)
        have hd₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) κ₀ ((L₀ ∘ Lv) (L q)) := by
          rwa [Function.comp_apply, hLv q hq]
        refine (hd₁.comp (L q) hξ.mdifferentiableAt).congr_of_eventuallyEq ?_
        filter_upwards [hO.mem_nhds (mem_image_of_mem _ hq)] with r hr
        obtain ⟨r, hr, rfl⟩ := hr
        rw [Function.comp_apply, Function.comp_apply, hLv r hr, hκL r hr]
      rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt hd₀]
      rfl
  refine ⟨κ, fun x hx => ?_, ?_, fun p hp => ?_, ?_⟩
  · rw [hκL _ (hj x hx).1, (hj x hx).2]
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h₁, h₂⟩ := hκ₀ _ (mem_image_of_mem _ hq)
    rw [hκL q hq]
    exact ⟨h₁, congrArg L (hK₀.injOn_lensPlace ht (hj _ h₁).1 hq h₂)⟩
  · obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Q, Θ r = p := by
      rcases hp with ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, x, rfl⟩
      · exact ⟨_, hpt z hz, rfl⟩
      · exact ⟨_, hsq q hq x, rfl⟩
    rcases hr with ⟨q, hq, rfl⟩ | ⟨x, hx, hside⟩
    · exact Or.inl ⟨q, hq, (hΘL q).symm⟩
    · refine Or.inr ⟨x, ?_, ?_⟩
      · refine Eq.trans ?_ (hW.apply_middle x (heightOf ((m₀ - r.2.2) / (m₀ - t₀))))
        rw [← hx]
        exact Complex.ext rfl rfl
      · rw [haff]
        rcases hside with e | e
        · exact Or.inl (by rw [e]; ring)
        · exact Or.inr (show t₂ + _ * (r.2.2 - t₀) = m by rw [e, hm₀]; ring)
  · refine Prod.ext (Set.ext fun w => ?_) (Set.ext fun w => ?_)
    · have key : ∀ z ∈ F₀.1, z.1.2.2 ∈ Ioo t₀ m₀ → z.1 ∈ L₀ '' openRounded g := fun z hz hz' =>
        (hpt z hz).resolve_right fun ⟨_, _, hside⟩ => by
          rcases hside with e | e
          · exact hz'.1.ne' e
          · exact hz'.2.ne e
      constructor
      · rintro ⟨_, ⟨⟨z, hz, rfl⟩, hz'⟩, rfl⟩
        have hz₀ := (hslab z.1).1 hz'
        refine ⟨z, ⟨hz, hz₀⟩, ?_⟩
        simp only [hder _ (key z hz hz₀)]
        exact Sigma.ext (hκΘ _ (hpt z hz)).symm HEq.rfl
      · rintro ⟨z, ⟨hz, hz₀⟩, rfl⟩
        refine ⟨_, ⟨⟨z, hz, rfl⟩, (hslab z.1).2 hz₀⟩, ?_⟩
        simp only [hder _ (key z hz hz₀)]
        exact Sigma.ext (hκΘ _ (hpt z hz)) HEq.rfl
    · have hco : ∀ q ∈ F₀.2, κ ∘ Θ ∘ q.1 = κ₀ ∘ q.1 := fun q hq =>
        funext fun x => hκΘ _ (hsq q hq x)
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, hcol, hsame⟩
        exact ⟨q, hq, hcol, hco q hq ▸ hsame⟩
      · rintro ⟨q, hq, hcol, hsame⟩
        exact ⟨_, ⟨q, hq, rfl⟩, hcol, (hco q hq).symm ▸ hsame⟩

end IsRegionMotion

end FieldTheoryResults.Orbifold

end
