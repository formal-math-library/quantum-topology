/-
The cores placed with the bore of the band moved are in the class of their polygons off the rims.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.BandRims
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CoreMeridians
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImageClasses
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImageRimsRun
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImageRims
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PlacedCores

/-!
# The class of the placed cores off the rims

Every point of the rims of the rectangles of the handle and of the band is at least one from the
sheet, where neither the placement nor the bundles that straighten it move anything, and the
ribbons of the cores pass beside them.  So off the rims the placed cores are isotopic to a parallel
under the map of the profiles, which runs along the image polygons, and these run to the cores.

## Main results

* `FarFloer.HaydenSundberg.exists_profileLink_offRims`.
* `FarFloer.HaydenSundberg.isRoundedWithin_pairRims`.
* `FarFloer.HaydenSundberg.eq_one_of_shelf_killed_pairCore_bandMoved`.
-/

open Set Function Knot Knot.PolygonChain
open scoped ContDiff Manifold Real

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The rims are at least one from the sheet. -/
theorem one_le_across_of_mem_pairRims {p : E3} (hp : p ∈ pairRims) :
    1 ≤ pairSheet.across p ^ 2 := by
  refine one_le_pow₀ ?_
  simp only [SheetData.across, pairSheet, div_one]
  rcases hp with ⟨h₁, h₀, -⟩ | ⟨h₁, h₀, -⟩ <;> rw [uIcc_of_le (by norm_num)] at h₀
  · rw [h₁, pairX_arch (by norm_num), rise, hump_eq_one (by norm_num) (by norm_num)]
    linarith [h₀.1]
  · rw [h₁, pairX_band (by norm_num) (by norm_num), rise,
      hump_eq_one (by norm_num) (by norm_num)]
    linarith [h₀.1]

/-- The boxes round the sides of the rims, wider than them by more than the field of the ribbons,
in units of `1/200000`. -/
def ribbonBoxes : List (Point × Point) :=
  [((-9600031, 708499969, -300031), (-9599969, 708500031, 300031)),
    ((110199969, 708499969, -300031), (110200031, 708500031, 300031)),
    ((-9600031, 708499969, -300031), (110200031, 708500031, -299969)),
    ((-9600031, 708499969, 299969), (110200031, 708500031, 300031)),
    ((66899969, 648499969, -300031), (66900031, 648500031, 300031)),
    ((94199969, 648499969, -300031), (94200031, 648500031, 300031)),
    ((66899969, 648499969, -300031), (94200031, 648500031, -299969)),
    ((66899969, 648499969, 299969), (94200031, 648500031, 300031))]

open ArchMoved in
/-- The polygons lie beside these boxes. -/
theorem clear_ribbonBoxes : ∀ i : Fin 2, ∀ k < (pairCorePolygons i).length, ∀ b ∈ ribbonBoxes,
    Clear b.1 b.2 ((pairCorePolygons i).getD (k % (pairCorePolygons i).length) (0, 0, 0))
      ((pairCorePolygons i).getD ((k + 1) % (pairCorePolygons i).length) (0, 0, 0)) := by
  have h : ∀ i : Fin 2, ribbonBoxes.all (fun b =>
      ((pairCorePolygons i).zip ((pairCorePolygons i).rotate 1)).zipIdx.all fun e =>
        false || clearB b.1 b.2 e.1.1 e.1.2) = true := by decide +kernel
  exact fun i k hk b hb => clear_of_clearB (skip := fun _ => false)
    (List.all_eq_true.1 (h i) b hb) hk rfl

open ArchMoved in
/-- The ribbons of the cores pass beside the rims. -/
theorem pairCore_add_field_notMem_pairRims (i : Fin 2) (t : ℝ) {a : ℝ} (ha : |a| ≤ 1) :
    pairCore i t + a • pairCoreField ∉ pairRims := by
  intro h
  obtain ⟨e, he, hper, hnear, -⟩ := exists_pairCore_natBreaks
  obtain ⟨k, hk, s, hs, hst⟩ := exists_break_interval (periodic_pairCore i)
    (e := e i) (m := (pairCorePolygons i).length) (by simpa using hper i 0) t
  obtain ⟨x, hx, hd⟩ := hnear i k s hs
  rw [hst] at hd
  obtain ⟨b, hb, hpb⟩ : ∃ b ∈ ribbonBoxes, pairCore i t ∈ intBox b := by
    obtain ⟨a₁, a₂⟩ := abs_le.1 ha
    simp only [ribbonBoxes, List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false,
      or_false, intBox, mem_ofPred_eq]
    rcases h with ⟨h₁, h₀, h₂, hside⟩ | ⟨h₁, h₀, h₂, hside⟩
    all_goals
      rw [uIcc_of_le (by norm_num)] at h₀ h₂
      obtain ⟨l₀, u₀⟩ := h₀
      obtain ⟨l₂, u₂⟩ := h₂
      simp [pairCoreField] at h₁ l₀ u₀ l₂ u₂ hside
      push_cast
    · rcases hside with h | h | h | h
      · left; and_intros <;> linarith
      · right; left; and_intros <;> linarith
      · right; right; left; and_intros <;> linarith
      · right; right; right; left; and_intros <;> linarith
    · rcases hside with h | h | h | h
      · right; right; right; right; left; and_intros <;> linarith
      · right; right; right; right; right; left; and_intros <;> linarith
      · right; right; right; right; right; right; left; and_intros <;> linarith
      · right; right; right; right; right; right; right; and_intros <;> linarith
  exact notMem_intBox_of_clear (clear_ribbonBoxes i k hk b hb) hx (hd.trans (by norm_num)) hpb

/-- **A family of one bore moves nothing to the rims.** -/
theorem IsBundle.eq_of_bundlePlace_mem_pairRims {b : Fin 2} {c : ℂ} {A : ℝ → ℝ → ℂ}
    {M : ℝ → ℝ → ℂ →L[ℝ] ℂ} (B : IsBundle pairSheet b c A M) {σ : ℝ} {x : E3}
    (h : bundlePlace pairSheet b c A M σ x ∈ pairRims) :
    bundlePlace pairSheet b c A M σ x = x := by
  by_cases hb : x ∈ pairSheet.boreSet b
  swap
  · exact bundlePlace_of_notMem hb
  rw [bundlePlace_of_mem hb] at h ⊢
  have h1 := one_le_across_of_mem_pairRims h
  rw [BoreMoves.across_eq, sheetCoord_bundleMove, ← BoreMoves.across_eq] at h1
  exact B.bundleMove_eq_self h1

/-- A placement moves nothing to the rims. -/
theorem eq_of_pairPlacement_mem_pairRims {s : Fin 2} {x : E3} (hx : x ∈ pairSheet.modelRegion)
    (h : pairPlacement s x ∈ pairRims) : pairPlacement s x = x := by
  rw [pairPlacement_eq_bundlePlace hx] at h ⊢
  exact (isBundle_firstStep s).eq_of_bundlePlace_mem_pairRims h

/-- **The links carried by the two ends of a family are isotopic off the rims** if the link avoids
them. -/
theorem IsBundle.isotopicWithin_pairRims {b : Fin 2} {c : ℂ} {A : ℝ → ℝ → ℂ}
    {M : ℝ → ℝ → ℂ →L[ℝ] ℂ} (B : IsBundle pairSheet b c A M) {n : ℕ}
    (K : Link 𝓘(ℝ, E3) E3 n) (hK : ∀ i t, K i t ∈ pairSheet.modelRegion)
    (hKr : ∀ i t, K i t ∉ pairRims) {L L' : Link 𝓘(ℝ, E3) E3 n}
    (hL : ∀ i t, L i t = bundlePlace pairSheet b c A M 0 (K i t))
    (hL' : ∀ i t, L' i t = bundlePlace pairSheet b c A M 1 (K i t)) :
    IsotopicWithin pairRimsᶜ L L' := by
  obtain ⟨F, hF, hsm⟩ := B.exists_link_family pairSheet_isGood K hK
  refine ⟨F, hsm, Link.ext fun i t => by rw [hF, hL], Link.ext fun i t => by rw [hF, hL'],
    fun u i t h => ?_⟩
  rw [hF] at h
  exact hKr i t (B.eq_of_bundlePlace_mem_pairRims h ▸ h)

/-- **Off the rims the placed cores are isotopic to a parallel under the map of the profiles.** -/
theorem exists_profileLink_offRims {Λ : Link 𝓘(ℝ, E3) E3 2} {s : Fin 2}
    (hΛ : ∀ i t, Λ i t = pairPlacement s (pairCore i t)) :
    ∃ L : Link 𝓘(ℝ, E3) E3 2,
      (∀ i t, L i t = profilePlace s (pairCore i t + (-1 : ℝ) • pairCoreField)) ∧
        IsotopicWithin pairRimsᶜ Λ L := by
  have hφ : ∀ u : ℝ, |(-Real.smoothTransition u)| ≤ 1 := fun u => by
    rw [abs_neg, abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact Real.smoothTransition.le_one u
  have hm : ∀ i t {a : ℝ}, |a| ≤ 1 → pairCore i t + a • pairCoreField ∈ pairSheet.modelRegion :=
    fun i t a ha => pairCore_mem_region i t (ha.trans one_le_two)
  have P := isSheetPlacement_pairPlacement s
  let Γ : ℝ → Fin 2 → ℝ → E3 := fun u i t =>
    pairPlacement s (pairCore i t + (-Real.smoothTransition u) • pairCoreField)
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 := fun i =>
    contDiff_iff_contDiffAt.2 fun p => ((P.map _ (hm i p.2 (hφ p.1))).2).comp p
      (((contDiff_pairCore i).comp contDiff_snd).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).neg.smul contDiff_const)).contDiffAt
  have hinj : ∀ u i j t t', Γ u i t = Γ u j t' →
      i = j ∧ ∃ k : ℤ, t - t' = k * (2 * π) := fun u i j t t' h => by
    obtain ⟨h₁, -, h₂⟩ := pairCore_injective i j t _ t' _ (hφ u) (hφ u) (by
      rw [← (P.map _ (hm i t (hφ u))).1, show pairPlacement s (pairCore i t +
        (-Real.smoothTransition u) • pairCoreField) = _ from h, (P.map _ (hm j t' (hφ u))).1])
    exact ⟨h₁, h₂⟩
  have hne : ∀ u i t, deriv (Γ u i) t ≠ 0 := fun u i t h => by
    have hd : HasDerivAt (Γ u i) (fderiv ℝ (pairPlacement s)
        (pairCore i t + (-Real.smoothTransition u) • pairCoreField) (deriv (pairCore i) t)) t :=
      ((P.map _ (hm i t (hφ u))).2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (((contDiff_pairCore i).differentiable (by simp) t).hasDerivAt.add_const _)
    rw [hd.deriv] at h
    refine deriv_pairCore_ne_zero i t ?_
    rw [← P.fderiv_comp pairSheet_isGood (hm i t (hφ u)) (deriv (pairCore i) t), h, map_zero]
  let F : ℝ → Link 𝓘(ℝ, E3) E3 2 := fun u => Link.ofContDiff (Γ u)
    (fun i => (hsm i).comp (f := fun t : ℝ => (u, t)) (contDiff_const.prodMk contDiff_id))
    (fun i t => by simp only [Γ, periodic_pairCore i t]) (hne u) (hinj u)
  let K : Link 𝓘(ℝ, E3) E3 2 := Link.ofContDiff
    (fun i t => pairCore i t + (-1 : ℝ) • pairCoreField)
    (fun i => (contDiff_pairCore i).add contDiff_const)
    (fun i t => by simp only [periodic_pairCore i t])
    (fun i t => by rw [deriv_add_const]; exact deriv_pairCore_ne_zero i t)
    (fun i j t t' h => by
      obtain ⟨a, -, b⟩ := pairCore_injective i j t _ t' _ (by norm_num) (by norm_num) h
      exact ⟨a, b⟩)
  have hKr : ∀ i t, K i t ∉ pairRims := fun i t =>
    pairCore_add_field_notMem_pairRims i t (by norm_num)
  have hK : ∀ i t, K i t ∈ pairSheet.modelRegion := fun i t => hm i t (by norm_num)
  obtain ⟨L₁, h₁⟩ := (isBundle_firstStep s).exists_link pairSheet_isGood K hK
  obtain ⟨L, h'⟩ := (isBundle_secondStep s).exists_link pairSheet_isGood K hK
  refine ⟨L, fun i t => by rw [h', bundlePlace_secondStep_one]; rfl, ?_⟩
  have hslide : IsotopicWithin pairRimsᶜ Λ (F 1) := by
    refine ⟨F, fun i => Link.contMDiff_prod_iff_contDiff.2 (hsm i), ?_, rfl, fun u i t h => ?_⟩
    · refine Link.ext fun i t => ?_
      show pairPlacement s _ = _
      simp [hΛ, Real.smoothTransition.zero]
    · exact pairCore_add_field_notMem_pairRims i t (hφ u)
        (eq_of_pairPlacement_mem_pairRims (hm i t (hφ u)) h ▸ h)
  refine (hslide.trans ((isBundle_firstStep s).isotopicWithin_pairRims K hK hKr (fun i t => ?_)
    h₁)).trans ((isBundle_secondStep s).isotopicWithin_pairRims K hK hKr (fun i t => ?_) h')
  · show pairPlacement s _ = _
    rw [Real.smoothTransition.one, pairPlacement_eq_bundlePlace (hm i t (by norm_num))]
    rfl
  · rw [h₁, bundlePlace_firstStep_one]

/-- **The placed cores are in the class of their polygons off the rims**, if the parallel under
the map of the profiles is in the class of the image polygons there. -/
theorem isRoundedWithin_bandMovedCores_of_imageClass
    (hE : (polyLink 2 (1 / 4000000000) (imagePolygons 0 (-1))).Embedded)
    (himage : ∀ L : Link 𝓘(ℝ, E3) E3 2,
      (∀ i t, L i t = profilePlace 0 (pairCore i t + (-1 : ℝ) • pairCoreField)) →
        IsRoundedWithin pairRimsᶜ (polyLink 2 (1 / 4000000000) (imagePolygons 0 (-1))) L)
    {Λ : Link 𝓘(ℝ, E3) E3 2} (hΛ : ∀ i t, Λ i t = pairPlacement 0 (pairCore i t)) :
    IsRoundedWithin pairRimsᶜ (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores) Λ := by
  obtain ⟨L, hL, hiso⟩ := exists_profileLink_offRims hΛ
  exact (isRoundedWithin_bandMovedCores_of_imagePolygons hE
    carrier_imagePolygons_subset_compl_pairRims (himage L hL)).trans_isotopicWithin hiso.symm

/-- **The placed cores with the bore of the band moved are in the class of their polygons off
the rims.** -/
theorem isRoundedWithin_pairRims {Λ : Link 𝓘(ℝ, E3) E3 2}
    (hΛ : ∀ i t, Λ i t = pairPlacement 0 (pairCore i t)) :
    IsRoundedWithin pairRimsᶜ (polyLink 2 (200000 : ℝ)⁻¹ bandMovedCores) Λ :=
  isRoundedWithin_bandMovedCores_of_imageClass (embedded_imagePolygons 0 (by norm_num))
    (isRoundedWithin_imagePolygons 0 ((BandMoved.isClosed_rectBoundary _ _ _ _ _).union
      (BandMoved.isClosed_rectBoundary _ _ _ _ _)).isOpen_compl
      cellSet_imageCells_subset_compl_pairRims) hΛ

/-- **The side with the band moved, for the cores**: a homomorphism of the group of the placed
cores that kills the loops of the shelf contractible in the thick sheet is trivial. -/
theorem eq_one_of_shelf_killed_pairCore_bandMoved {L : Knot.Link (𝓡 3) E3 2}
    (hL : ∀ i t, L i t = pairPlacement 0 (pairCore i t)) {G : Type*} [Group G]
    {p₀ : L.complementOf Finset.univ}
    (φ : FundamentalGroup (L.complementOf Finset.univ) p₀ →* G)
    (hφ : ∀ γ : C(Circle, L.complementOf Finset.univ), (∀ z, (γ z : E3) ∈ pairSheet.shelf) →
      ∀ γ' : C(Circle, {p : E3 | 1 ≤ pairSheet.colFun p}), (∀ z, (γ' z : E3) = γ z) →
        γ'.Nullhomotopic → FundamentalGroup.KillsLoop φ γ) :
    φ = 1 :=
  eq_one_of_shelf_killed_bandMoved hL (isRoundedWithin_pairRims hL) φ hφ

end FarFloer.HaydenSundberg

end
