/-
The reference region moved to a region of a row, on the straight pages.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LensReading
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.MemberWindow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SeamUnwind
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SweepStrands

/-!
# The family from the reference region to a region

Straight points inside the reference region move in the plane of height zero to those of the
region from the slot `a`, and the slots of the reference move along by the shift.  Every strand of
the region moves on a straight line, and so does its framing.

## Main definitions

* `FieldTheoryResults.Orbifold.blockPoint`, `blockFraming`: a strand and its framing on the way.
* `FieldTheoryResults.Orbifold.pageVec`: the linear part of the place on the page.

## Main results

* `FieldTheoryResults.Orbifold.exists_blockFamily`: the family.
-/

open Set Filter Function Topology Real RibbonGraphB
open scoped ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (laneFraming centroid straightDomain)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos openHexagon
  isOpen_openHexagon restPath_mem_openHexagon)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand restPath slots rowTable)
open Canon.HandlebodyProfile (edge edge_pos)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ}

/-- The linear part of the place on the page. -/
def pageVec (n : ℕ) (v : ℂ) : ℝ × ℝ :=
  (-(straightScale n * v.im), 4 / 3 * (straightScale n * v.re))

/-- The place of a moved point. -/
theorem pagePlace_add (z v : ℂ) : pagePlace n (z + v) = pagePlace n z + pageVec n v := by
  refine Prod.ext ?_ ?_ <;> simp [pagePlace, pageVec] <;> ring

/-- The place is differentiable with that linear part. -/
theorem hasFDerivAt_pagePlace (z : ℂ) : ∃ L : ℂ →L[ℝ] ℝ × ℝ,
    (∀ v, L v = pageVec n v) ∧ HasFDerivAt (pagePlace n) L z := by
  let L : ℂ →L[ℝ] ℝ × ℝ := (-(straightScale n • Complex.imCLM)).prod
    ((4 / 3 * straightScale n) • Complex.reCLM)
  have hL : ∀ v, L v = pageVec n v := fun v => Prod.ext (by simp [L, pageVec])
    (by simp [L, pageVec]; ring)
  refine ⟨L, hL, ?_⟩
  have e : pagePlace n = fun w => (pagePlace n 0) + L w := funext fun w => by
    rw [hL, ← pagePlace_add, zero_add]
  rw [e]
  exact L.hasFDerivAt.const_add _

/-- A point of the simplex on the line through the middle from the last corner to the first. -/
def lineSimplex (u : ℝ) : stdSimplex ℝ (Fin 3) :=
  ⟨![1 / 3 + max (-(1 / 3)) (min (1 / 3) u), 1 / 3, 1 / 3 - max (-(1 / 3)) (min (1 / 3) u)], by
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]; ring⟩
    have h₁ : -(1 / 3) ≤ max (-(1 / 3)) (min (1 / 3) u) := le_max_left _ _
    have h₂ : max (-(1 / 3)) (min (1 / 3) u) ≤ 1 / 3 := max_le (by norm_num) (min_le_left _ _)
    fin_cases i <;> simp <;> linarith⟩

/-- The line starts at the middle and is continuous. -/
theorem tendsto_lineSimplex : Tendsto lineSimplex (𝓝 0) (𝓝 stdSimplex.barycenter) := by
  have hc : Continuous lineSimplex := by
    refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
    fin_cases i <;> simp [lineSimplex] <;> fun_prop
  have e : lineSimplex 0 = stdSimplex.barycenter := Subtype.ext (funext fun i => by
    fin_cases i <;> simp [lineSimplex, stdSimplex.barycenter])
  exact e ▸ hc.tendsto 0

/-- **The line of the framing** of a strand of a region. -/
theorem regionPoint_lineSimplex (h : a + g ≤ n) (x : RegionIndex g) {u : ℝ} (hu : |u| ≤ 1 / 3) :
    regionPoint h x (lineSimplex u) = restPath n (.inl (regionTri h x)) +
      u • restFraming n (.inl (regionTri h x)) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hu
  have e : ∀ i, (lineSimplex u : Fin 3 → ℝ) i = ![1 / 3 + u, 1 / 3, 1 / 3 - u] i := fun i => by
    show ![1 / 3 + max (-(1 / 3)) (min (1 / 3) u), 1 / 3,
      1 / 3 - max (-(1 / 3)) (min (1 / 3) u)] i = _
    rw [min_eq_right h₂, max_eq_right h₁]
  simp [regionPoint, point, restPath, restFraming, centroid, laneFraming, Fin.sum_univ_three, e]
  ring

variable {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {K₀ : ℝ × ℝ × ℝ → ℂ}
  {h₀ : 1 + g ≤ g + 2}

/-- A strand of the region on the way from the shifted reference. -/
def blockPoint (h₀ : 1 + g ≤ g + 2) (h : a + g ≤ n) (s : ℝ) (y : RegionStrand g) : ℂ :=
  (1 - s) • (restPath (g + 2) (regionEmb h₀ y) + ((a : ℝ) - 1 : ℝ)) +
    s • restPath n (regionEmb h y)

/-- Its framing. -/
def blockFraming (h₀ : 1 + g ≤ g + 2) (h : a + g ≤ n) (s : ℝ) (y : RegionStrand g) : ℂ :=
  (1 - s) • restFraming (g + 2) (regionEmb h₀ y) + s • restFraming n (regionEmb h y)

/-- The points of height zero inside are an open set without slots. -/
theorem IsRegionChart.zeroHeight (hK : IsRegionChart h₀ δ K₀) :
    IsOpen {w : ℂ | (w, (0 : ℝ)) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g} ∧
      ∀ w, (w, (0 : ℝ)) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g →
        w ∈ straightDomain (slots (g + 2)) := by
  have hsub : openRounded g ⊆ closedRounded g := fun p hp =>
    (show p.2.2 ^ 2 < planeProfile g (p.1, p.2.1) from hp).le
  refine ⟨(Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) (isOpen_openRounded g)
    (((hK.continuousOn.mono hsub)).prodMk (by fun_prop)) hK.injOn).preimage (by fun_prop),
    fun w hw => ?_⟩
  rw [hK.image_inside] at hw
  obtain ⟨x, q, rfl, hlt⟩ := hw
  exact ((hK.profile_pos_iff x q).1 ((sq_nonneg _).trans_lt hlt)).2

/-- The middles of the reference are inside at height zero. -/
theorem IsRegionChart.middle_zeroHeight (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K₀)
    (x : RegionIndex g) : (restPath (g + 2) (.inl (regionTri h₀ x)), (0 : ℝ)) ∈
      (fun p => (K₀ p, p.2.2)) '' openRounded g := by
  rw [hK.image_inside]
  refine ⟨x, stdSimplex.barycenter, regionPoint_barycenter h₀ x, ?_⟩
  rw [(hδ.flat x).self_of_nhds]
  simpa using edge_pos

/-- **The family from the reference to a region**, on a room about a compact part of the height
zero, the middles and the slots of the reference. -/
theorem exists_blockFamily (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K₀)
    (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) {W : ℝ → ℂ × ℝ → ℂ}
    (hW : IsRegionChart h δ fun p => W 1 (K₀ p, p.2.2)) (hW0 : ∀ r, W 0 r = r.1)
    (hWs : ∃ e > (0 : ℝ), ContDiffOn ℝ ∞ (uncurry W)
      (Ioo (-e) (1 + e) ×ˢ ((fun p => (K₀ p, p.2.2)) '' openRounded g)))
    (hWm : ∀ x, ∀ᶠ q in 𝓝 (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)), ∀ z,
      ∀ s ∈ Icc (0 : ℝ) 1,
        W s (regionPoint h₀ x q, z) = (1 - s) • regionPoint h₀ x q + s • regionPoint h x q)
    (hWc : ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ z, InjOn (fun w => W s (w, z))
        {w | (w, z) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g}) ∧
      ∀ r ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g,
        0 < (fderiv ℝ (fun w => W s (w, r.2)) r.1).det ∧
        (∃ x q, W s r = (1 - s) • regionPoint h₀ x q + s • regionPoint h x q ∧
          r.2 ^ 2 < planeProfile g (δ x q)) ∧
        ∀ k : Fin g, W s r - ((s * ((a : ℝ) - 1) : ℝ) : ℂ) ∉
          segment ℝ (position (slots (g + 2)) (.leftEnd ⟨k + 1, by omega⟩))
            (position (slots (g + 2)) (.rightEnd ⟨k + 1, by omega⟩)))
    {K₁ : Set ℂ} (hK₁ : IsCompact K₁)
    (hK₁I : ∀ w ∈ K₁, (w, (0 : ℝ)) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g) :
    ∃ (D : Set (ℝ × ℝ)) (F : ℝ → ℝ × ℝ → ℝ × ℝ), IsOpen D ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (univ ×ˢ D) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (F t) D openSquare ∧ InjOn (F t) D ∧
        ∀ q ∈ D, 0 < (fderiv ℝ (F t) q).det) ∧
      (∀ q ∈ D, (⟨q.1, q.2⟩ : ℂ) ∈ openHexagon (g + 2) ∧
        F 0 q = pagePlace n (⟨q.1, q.2⟩ + ((a : ℝ) - 1 : ℝ)) ∧
        ∃ z ∈ openHexagon n, F 1 q = pagePlace n z) ∧
      (∀ w ∈ K₁, ∀ᶠ q in 𝓝 ((w.re, w.im) : ℝ × ℝ),
        q ∈ D ∧ F 1 q = pagePlace n (W 1 (⟨q.1, q.2⟩, 0))) ∧
      (∀ k : Fin g, ∀ᶠ q in 𝓝 (((1 + k : ℕ) : ℝ), (0 : ℝ)),
        q ∈ D ∧ F 1 q = pagePlace n (⟨q.1, q.2⟩ + ((a : ℝ) - 1 : ℝ))) ∧
      ∀ y : RegionStrand g,
        ((restPath (g + 2) (regionEmb h₀ y)).re, (restPath (g + 2) (regionEmb h₀ y)).im) ∈ D ∧
        ∀ t, F t ((restPath (g + 2) (regionEmb h₀ y)).re,
              (restPath (g + 2) (regionEmb h₀ y)).im) =
            pagePlace n (blockPoint h₀ h (smoothTransition t) y) ∧
          fderiv ℝ (F t) ((restPath (g + 2) (regionEmb h₀ y)).re,
              (restPath (g + 2) (regionEmb h₀ y)).im)
              ((restFraming (g + 2) (regionEmb h₀ y)).re,
                (restFraming (g + 2) (regionEmb h₀ y)).im) =
            pageVec n (blockFraming h₀ h (smoothTransition t) y) := by
  classical
  obtain ⟨hI₀, hdom⟩ := hK.zeroHeight
  set I₀ := {w : ℂ | (w, (0 : ℝ)) ∈ (fun p => (K₀ p, p.2.2)) '' openRounded g}
  obtain ⟨e, he, hWs⟩ := hWs
  have hσ : ∀ t : ℝ, smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t => smoothTransition_mem t
  -- the room about the figure
  obtain ⟨O₁, hO₁, hKO₁, hO₁I, hO₁c⟩ := exists_open_between_and_isCompact_closure
    (K := K₁ ∪ range fun x => restPath (g + 2) (.inl (regionTri h₀ x)))
    (hK₁.union (finite_range _).isCompact) hI₀
    (union_subset hK₁I (range_subset_iff.2 fun x => hK.middle_zeroHeight hδ x))
  set shift : ℂ := (((a : ℝ) - 1 : ℝ) : ℂ)
  have hWcont : ContinuousOn (fun r : ℝ × ℂ => W r.1 (r.2, 0)) (Icc (0 : ℝ) 1 ×ˢ I₀) :=
    hWs.continuousOn.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const)).continuousOn
      fun r hr => ⟨⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩, hr.2⟩
  -- the rooms about the slots
  let centre : Fin g → ℂ := fun k => ((1 + k : ℕ) : ℂ)
  have hoff : ∀ (k : Fin g), ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ I₀,
      W s (w, 0) - s • shift ≠ centre k := by
    intro k s hs w hw heq
    refine ((hWc s hs).2 _ hw).2.2 k ?_
    rw [show ((s * ((a : ℝ) - 1) : ℝ) : ℂ) = s • shift by simp [shift], heq]
    obtain ⟨el, er⟩ := position_slit (n := g + 2) ⟨k + 1, by omega⟩
    have hmid : centre k = (1 / 2 : ℝ) • position (slots (g + 2)) (.leftEnd ⟨k + 1, by omega⟩) +
        (1 / 2 : ℝ) • position (slots (g + 2)) (.rightEnd ⟨k + 1, by omega⟩) := by
      rw [el, er]
      apply Complex.ext <;> simp [centre] <;> ring
    rw [hmid]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  set moved := (fun r : ℝ × ℂ => W r.1 (r.2, 0) - r.1 • shift) '' (Icc (0 : ℝ) 1 ×ˢ closure O₁)
  have hmoved : IsCompact moved := (isCompact_Icc.prod hO₁c).image_of_continuousOn
    (((hWcont.mono (prod_mono subset_rfl hO₁I))).sub
      (continuousOn_fst.smul continuousOn_const))
  set B : Set ℂ := {z | z ∈ openHexagon (g + 2) ∧ z + shift ∈ openHexagon n ∧ z ∉ moved ∧
    z ∉ closure O₁}
  have hB : IsOpen B := (isOpen_openHexagon _).inter
    (((isOpen_openHexagon n).preimage (by fun_prop : Continuous fun z : ℂ => z + shift)).inter
      (hmoved.isClosed.isOpen_compl.inter isClosed_closure.isOpen_compl))
  have hslot : ∀ k : Fin g, restPath (g + 2) (regionEmb h₀ (.inr k)) = centre k ∧
      restPath n (regionEmb h (.inr k)) = centre k + shift := fun k => by
    constructor <;> apply Complex.ext <;>
      simp [regionEmb, restPath, slots, centre, shift] <;> ring
  have hcB : ∀ k, centre k ∈ B := fun k => by
    refine ⟨(hslot k).1 ▸ restPath_mem_openHexagon _, (hslot k).2 ▸ restPath_mem_openHexagon _,
      ?_, fun hk => ?_⟩
    · rintro ⟨⟨s, w⟩, ⟨hs, hw⟩, e'⟩
      exact hoff k s hs w (hO₁I hw) e'
    · refine (hdom _ (hO₁I hk)).2 ⟨1 + k, by omega⟩ ?_
      rw [Cell.mem_slit_iff]
      simp [centre, slots, Model.frame]
  -- the family
  let toC : ℝ × ℝ → ℂ := Complex.equivRealProdCLM.symm
  have htoC : Continuous toC := Complex.equivRealProdCLM.symm.continuous
  set D : Set (ℝ × ℝ) := toC ⁻¹' O₁ ∪ toC ⁻¹' B
  let V : ℝ → ℂ → ℂ := fun s w => W s (w, 0) + (1 - s) • shift
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun t q =>
    if toC q ∈ O₁ then pagePlace n (V (smoothTransition t) (toC q))
    else pagePlace n (toC q + shift)
  have htoC_apply : ∀ q : ℝ × ℝ, toC q = ⟨q.1, q.2⟩ := fun _ => rfl
  have hF₁ : ∀ t q, toC q ∈ O₁ → F t q = pagePlace n (V (smoothTransition t) (toC q)) :=
    fun t q hq => if_pos hq
  have hF₂ : ∀ t q, toC q ∈ B → F t q = pagePlace n (toC q + shift) := fun t q hq =>
    if_neg fun hq' => hq.2.2.2 (subset_closure hq')
  have hO₁I' : O₁ ⊆ I₀ := subset_closure.trans hO₁I
  have hev₁ : ∀ t q, toC q ∈ O₁ →
      F t =ᶠ[𝓝 q] fun q' => pagePlace n (V (smoothTransition t) (toC q')) := fun t q hq =>
    eventually_of_mem ((hO₁.preimage htoC).mem_nhds hq) fun q' => hF₁ t q'
  have hev₂ : ∀ t q, toC q ∈ B → F t =ᶠ[𝓝 q] fun q' => pagePlace n (toC q' + shift) :=
    fun t q hq => eventually_of_mem ((hB.preimage htoC).mem_nhds hq) fun q' => hF₂ t q'
  have hplace : ContDiff ℝ ∞ (pagePlace n) :=
    (contDiff_const.sub (contDiff_const.mul Complex.imCLM.contDiff)).prodMk
      ((contDiff_const.mul (contDiff_const.mul (Complex.reCLM.contDiff.sub contDiff_const))).add
        contDiff_const)
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => F z.1 z.2) (univ ×ˢ D) := by
    rintro ⟨t, q⟩ ⟨-, hq | hq⟩
    · have hin : Ioo (-e) (1 + e) ×ˢ ((fun p => (K₀ p, p.2.2)) '' openRounded g) ∈
          𝓝 (smoothTransition t, (toC q, (0 : ℝ))) := by
        refine prod_mem_nhds (Ioo_mem_nhds ?_ ?_) ?_
        · linarith [(hσ t).1]
        · linarith [(hσ t).2]
        · refine (Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) (isOpen_openRounded g)
            (((hK.continuousOn.mono fun p hp =>
              (show p.2.2 ^ 2 < planeProfile g (p.1, p.2.1) from hp).le)).prodMk (by fun_prop))
            hK.injOn).mem_nhds (hO₁I' hq)
      have hσ' : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => smoothTransition z.1 :=
        smoothTransition.contDiff.comp contDiff_fst
      have hc : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => toC z.2 :=
        Complex.equivRealProdCLM.symm.contDiff.comp contDiff_snd
      have h₁ : ContDiffAt ℝ ∞ (fun z : ℝ × (ℝ × ℝ) =>
          pagePlace n (V (smoothTransition z.1) (toC z.2))) (t, q) :=
        hplace.contDiffAt.comp (t, q) (((hWs.contDiffAt hin).comp (t, q)
          (f := fun z : ℝ × (ℝ × ℝ) => (smoothTransition z.1, (toC z.2, (0 : ℝ))))
          (hσ'.prodMk (hc.prodMk contDiff_const)).contDiffAt).add
          ((contDiff_const.sub hσ').smul contDiff_const).contDiffAt)
      refine (h₁.congr_of_eventuallyEq ?_).contDiffWithinAt
      exact eventually_of_mem ((isOpen_univ.prod (hO₁.preimage htoC)).mem_nhds
        ⟨mem_univ t, hq⟩) fun z hz => hF₁ z.1 z.2 hz.2
    · have h₂ : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => pagePlace n (toC z.2 + shift) :=
        hplace.comp ((Complex.equivRealProdCLM.symm.contDiff.comp contDiff_snd).add contDiff_const)
      refine (h₂.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
      exact eventually_of_mem ((isOpen_univ.prod (hB.preimage htoC)).mem_nhds
        ⟨mem_univ t, hq⟩) fun z hz => hF₂ z.1 z.2 hz.2
  have hVin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ I₀, ∃ R₀ ∈ openHexagon (g + 2), ∃ R ∈ openHexagon n,
      V s w = (1 - s) • (R₀ + shift) + s • R := fun s hs w hw => by
    obtain ⟨x, q, ex, hlt⟩ := ((hWc s hs).2 _ hw).2.1
    have hp : 0 < planeProfile g (δ x q) := (sq_nonneg _).trans_lt hlt
    refine ⟨_, ((hK.profile_pos_iff x q).1 hp).2.1, _, ((hW.profile_pos_iff x q).1 hp).2.1, ?_⟩
    simp only [V, ex]
    module
  have hpage : ∀ (m : ℕ), ∀ z ∈ openHexagon m, pagePlace m z ∈ openSquare := fun m z hz => by
    obtain ⟨h₁, h₂⟩ := (show pagePlace m z ∈ fanDomain from pagePlace_mem_fanDomain hz)
    obtain ⟨a₁, a₂⟩ := abs_lt.1 h₁
    have h₂' : |(pagePlace m z).2 - 1 / 2| < 1 / 20 := h₂.trans_le
      (by linarith [abs_nonneg ((pagePlace m z).1 - 1 / 2)])
    obtain ⟨b₁, b₂⟩ := abs_lt.1 h₂'
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hshift : ∀ z ∈ openHexagon (g + 2), pagePlace n (z + shift) ∈ openSquare := fun z hz => by
    have := pagePlace_windowPoint_mem (n := n) (g := g + 2) (a := a - 1) (by omega) (hpage _ z hz)
    convert this using 2
    apply Complex.ext <;> simp [windowPoint, pageInv_pagePlace, shift, Nat.cast_sub ha]
  have hinjP : Injective (pagePlace n) := fun z z' e' => pagePlace_injective e'
  refine ⟨D, F, (hO₁.preimage htoC).union (hB.preimage htoC), hsm, fun t _ => ⟨?_, ?_, ?_⟩,
    fun q hq => ⟨?_, ?_, ?_⟩, fun w hw => ?_, fun k => ?_, fun y => ?_⟩
  · rintro q (hq | hq)
    · rw [hF₁ t q hq]
      obtain ⟨R₀, hR₀, R, hR, eV⟩ := hVin _ (hσ t) _ (hO₁I' hq)
      obtain ⟨L, hL, -⟩ := hasFDerivAt_pagePlace (n := n) 0
      have haff : ∀ z, pagePlace n z = pagePlace n 0 + L z := fun z => by
        rw [hL, ← pagePlace_add, zero_add]
      rw [eV, haff, map_add, map_smul, map_smul,
        show pagePlace n 0 + ((1 - smoothTransition t) • L (R₀ + shift) +
            smoothTransition t • L R) = (1 - smoothTransition t) • (pagePlace n 0 + L (R₀ + shift)) +
            smoothTransition t • (pagePlace n 0 + L R) by module, ← haff, ← haff]
      exact ((convex_Ioo 0 1).prod (convex_Ioo 0 1)) (hshift R₀ hR₀) (hpage _ R hR)
        (sub_nonneg.2 (hσ t).2) (hσ t).1 (by ring)
    · rw [hF₂ t q hq]
      exact hshift _ hq.1
  · have htoCi : Injective toC := Complex.equivRealProdCLM.symm.injective
    have hcross : ∀ q q', toC q ∈ O₁ → toC q' ∈ B → F t q ≠ F t q' := fun q q' hq hq' e' => by
      rw [hF₁ t q hq, hF₂ t q' hq'] at e'
      refine hq'.2.2.1 ⟨(smoothTransition t, toC q), ⟨hσ t, subset_closure hq⟩, ?_⟩
      have := hinjP e'
      simp only [V] at this ⊢
      linear_combination (norm := module) this
    rintro q (hq | hq) q' (hq' | hq') e'
    · rw [hF₁ t q hq, hF₁ t q' hq'] at e'
      exact htoCi ((hWc _ (hσ t)).1 0 (hO₁I' hq) (hO₁I' hq') (add_right_cancel (hinjP e')))
    · exact absurd e' (hcross q q' hq hq')
    · exact absurd e'.symm (hcross q' q hq' hq)
    · rw [hF₂ t q hq, hF₂ t q' hq'] at e'
      exact htoCi (add_right_cancel (hinjP e'))
  · intro q hq
    obtain ⟨L, hL, -⟩ := hasFDerivAt_pagePlace (n := n) 0
    let c : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm
    have hcomp : ∀ (f : ℂ → ℂ) (M : ℂ →L[ℝ] ℂ), HasFDerivAt f M (toC q) →
        0 < M.det → F t =ᶠ[𝓝 q] (fun q' => pagePlace n (f (toC q'))) →
        0 < (fderiv ℝ (F t) q).det := fun f M hf hM hev => by
      obtain ⟨L', hL', hd⟩ := hasFDerivAt_pagePlace (n := n) (f (toC q))
      have hdd : HasFDerivAt (fun q' => pagePlace n (f (toC q'))) (L'.comp (M.comp c)) q :=
        hd.comp (f := fun q' => f (toC q')) q (hf.comp q c.hasFDerivAt)
      rw [hev.fderiv_eq, hdd.fderiv, det_eq_det₂]
      rw [DefectTQFT.SurgeryHQFT.OpenBook.Model.det_eq] at hM
      have e₁ : M ⟨1, 0⟩ = M 1 := congrArg M (Complex.ext rfl rfl)
      have e₂ : M ⟨0, 1⟩ = M Complex.I := congrArg M (Complex.ext rfl rfl)
      have e₃ : c (1, 0) = 1 := Complex.ext rfl rfl
      have e₄ : c (0, 1) = Complex.I := Complex.ext rfl rfl
      simp only [det₂, ContinuousLinearMap.comp_apply, hL', pageVec, e₃, e₄]
      have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4 / 3)
        (mul_pos (straightScale_pos n) (straightScale_pos n))) hM
      nlinarith
    rcases hq with hq | hq
    · have hr := ((hWc _ (hσ t)).2 _ (hO₁I' hq)).1
      have hd : DifferentiableAt ℝ (fun w => W (smoothTransition t) (w, 0)) (toC q) := by
        by_contra hnd
        rw [fderiv_zero_of_not_differentiableAt hnd] at hr
        simp [DefectTQFT.SurgeryHQFT.OpenBook.Model.det_eq] at hr
      exact hcomp (V (smoothTransition t)) _ (hd.hasFDerivAt.add_const _) hr (hev₁ t q hq)
    · exact hcomp (· + shift) _ ((hasFDerivAt_id _).add_const shift) (by simp [ContinuousLinearMap.det])
        (hev₂ t q hq)
  · rcases hq with hq | hq
    · exact (hdom _ (hO₁I' hq)).1
    · exact hq.1
  · rcases hq with hq | hq
    · rw [hF₁ 0 q hq, smoothTransition.zero_of_nonpos le_rfl]
      simp [V, hW0, htoC_apply, shift]
    · rw [hF₂ 0 q hq]
      rfl
  · rcases hq with hq | hq
    · rw [hF₁ 1 q hq]
      obtain ⟨R₀, -, R, hR, eV⟩ := hVin _ (hσ 1) _ (hO₁I' hq)
      refine ⟨_, hR, congrArg (pagePlace n) (eV.trans ?_)⟩
      simp [smoothTransition.one_of_one_le le_rfl]
    · rw [hF₂ 1 q hq]
      exact ⟨_, hq.2.1, rfl⟩
  · have hw' : toC (w.re, w.im) = w := Complex.ext rfl rfl
    filter_upwards [(hO₁.preimage htoC).mem_nhds (show toC (w.re, w.im) ∈ O₁ from
      hw'.symm ▸ hKO₁ (Or.inl hw))] with q hq
    refine ⟨Or.inl hq, ?_⟩
    rw [hF₁ 1 q hq, smoothTransition.one_of_one_le le_rfl]
    simp [V, htoC_apply]
  · filter_upwards [(hB.preimage htoC).mem_nhds (show toC (((1 + k : ℕ) : ℝ), (0 : ℝ)) ∈ B by
      convert hcB k using 1; apply Complex.ext <;> simp [centre, toC])] with q hq
    exact ⟨Or.inr hq, hF₂ 1 q hq⟩
  have htoCr : ∀ z : ℂ, toC (z.re, z.im) = z := fun z => Complex.ext rfl rfl
  rcases y with x | k
  · set z := restPath (g + 2) (regionEmb h₀ (.inl x))
    set G := restFraming (g + 2) (regionEmb h₀ (.inl x))
    have hz : toC (z.re, z.im) ∈ O₁ := (htoCr z).symm ▸ hKO₁ (Or.inr ⟨x, rfl⟩)
    refine ⟨Or.inl hz, fun t => ?_⟩
    have hline : ∀ᶠ u : ℝ in 𝓝 0, F t (((z.re, z.im) : ℝ × ℝ) + u • (G.re, G.im)) =
        pagePlace n (blockPoint h₀ h (smoothTransition t) (.inl x)) +
          u • pageVec n (blockFraming h₀ h (smoothTransition t) (.inl x)) := by
      have hlim : Tendsto (fun u : ℝ => ((z.re, z.im) : ℝ × ℝ) + u • (G.re, G.im)) (𝓝 0)
          (𝓝 (z.re, z.im)) := by
        simpa using (show Continuous fun u : ℝ => ((z.re, z.im) : ℝ × ℝ) + u • (G.re, G.im) by
          fun_prop).tendsto 0
      filter_upwards [hlim.eventually ((hO₁.preimage htoC).mem_nhds hz),
        tendsto_lineSimplex.eventually (hWm x), continuous_abs.continuousAt.eventually_lt
          continuousAt_const (show |(0 : ℝ)| < 1 / 3 by norm_num)] with u hu hu' hu''
      have e₀ : toC (((z.re, z.im) : ℝ × ℝ) + u • (G.re, G.im)) = z + u • G :=
        Complex.ext (by simp [toC]) (by simp [toC])
      have hval := hu' 0 _ (hσ t)
      rw [regionPoint_lineSimplex h₀ x hu''.le, regionPoint_lineSimplex h x hu''.le] at hval
      obtain ⟨L, hL, -⟩ := hasFDerivAt_pagePlace (n := n) 0
      rw [hF₁ t _ hu, e₀, ← hL, ← map_smul, hL, ← pagePlace_add]
      refine congrArg (pagePlace n) ?_
      simp only [V]
      rw [show W (smoothTransition t) (z + u • G, 0) = _ from hval]
      simp only [blockPoint, blockFraming, regionEmb, Sum.map_inl, shift]
      module
    have h0 := hline.self_of_nhds
    simp only [zero_smul, add_zero] at h0
    refine ⟨h0, ?_⟩
    have hmem : ((z.re, z.im) : ℝ × ℝ) ∈ D := Or.inl hz
    have hd : DifferentiableAt ℝ (F t) (z.re, z.im) :=
      ((hsm.contDiffAt ((isOpen_univ.prod ((hO₁.preimage htoC).union (hB.preimage htoC))).mem_nhds
        (⟨mem_univ t, hmem⟩ : ((t, (z.re, z.im)) : ℝ × (ℝ × ℝ)) ∈ univ ×ˢ D))).comp (z.re, z.im)
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hl : HasDerivAt (fun u : ℝ => ((z.re, z.im) : ℝ × ℝ) + u • (G.re, G.im))
        (G.re, G.im) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((G.re, G.im) : ℝ × ℝ)).const_add
        ((z.re, z.im) : ℝ × ℝ)
    refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique
      (HasDerivAt.congr_of_eventuallyEq ?_ hline)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (pageVec n (blockFraming h₀ h (smoothTransition t) (.inl x)))).const_add
        (pagePlace n (blockPoint h₀ h (smoothTransition t) (.inl x)))
  · obtain ⟨e₁, e₂⟩ := hslot k
    have hq : toC ((restPath (g + 2) (regionEmb h₀ (.inr k))).re,
        (restPath (g + 2) (regionEmb h₀ (.inr k))).im) ∈ B := by
      rw [htoCr, e₁]
      exact hcB k
    refine ⟨Or.inr hq, fun t => ⟨?_, ?_⟩⟩
    · rw [hF₂ t _ hq, htoCr]
      refine congrArg (pagePlace n) ?_
      simp only [blockPoint, e₁, e₂]
      module
    · rw [(hev₂ t _ hq).fderiv_eq]
      obtain ⟨L, hL, hd⟩ := hasFDerivAt_pagePlace (n := n) (toC ((restPath (g + 2)
        (regionEmb h₀ (.inr k))).re, (restPath (g + 2) (regionEmb h₀ (.inr k))).im) + shift)
      let c : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm
      have hcd : HasFDerivAt (fun q' => pagePlace n (toC q' + shift)) (L.comp c)
          ((restPath (g + 2) (regionEmb h₀ (.inr k))).re,
            (restPath (g + 2) (regionEmb h₀ (.inr k))).im) :=
        hd.comp (f := fun q' => toC q' + shift) _ (c.hasFDerivAt.add_const shift)
      rw [hcd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, hL]
      refine congrArg (pageVec n) ?_
      have hfr : restFraming n (regionEmb h (.inr k)) =
        restFraming (g + 2) (regionEmb h₀ (.inr k)) := rfl
      simp only [blockFraming, hfr]
      rw [← add_smul, sub_add_cancel, one_smul]
      exact Complex.ext rfl rfl

end FieldTheoryResults.Orbifold

end
