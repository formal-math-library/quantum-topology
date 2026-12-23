/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Picture
import Canon.Bridge.Proofs.CGP.State.Value.Pullback
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Value

/-!
# The straight picture in the open book in space

The book points in space of straight points are carried by the surgery map to the straight
coordinates of the open book, and they are off the closed braid.  So a straight picture put at
its book points is a figure in space off the link whose image in the manifold is the picture in
straight coordinates, and an isotopy of space that carries the book points to given points carries
it to the picture at these points.

## Main results

* `Coordinates.surgery_bookSpot`: the book points are the straight coordinates.
* `Coordinates.contDiffAt_bookSpot`: they depend smoothly on the straight coordinates.
* `Coordinates.image_bookSpot`: the image of a picture at its book points.
* `Coordinates.map_bookSpot`: the moved picture.
-/

open Set Filter Function Manifold RibbonGraphB
open scoped ContDiff Topology Real
open CategoryTheory MonoidalCategory

universe w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open Model (centres)
open Cell (straightPoint straightDomain pagePoint bookChart bookSpace)

variable {n : ℕ} {l w : List (Fin (n - 1) × Bool)} {σ : ℝ → ℝ}

/-- The book point of a straight point by the open book. -/
theorem sphereChart_bookSpot {p : ℝ × ℝ × ℝ}
    (hp : straightPoint p ∈
      straightDomain (centres (Stages.excursion l ++ w) (σ (Int.fract p.2.2)))) :
    CGP.sphereChart (bookSpot l w σ p) = book w
      (pagePoint (Stages.excursion l ++ w) (σ (Int.fract p.2.2)) (straightPoint p),
        Int.fract p.2.2) := by
  have h := Cell.pagePoint_mem hp
  rw [CGP.sphereChart_eq_stereoInv, book_eq_stereoInv (pageInterior_subset_page n h) h.1, bookSpot,
    spot, Skein.ofCoords3_coords3]
  rfl

theorem bookSpot_fract (p : ℝ × ℝ × ℝ) (j : ℤ) :
    bookSpot l w σ (p - (0, 0, (j : ℝ))) = bookSpot l w σ p := by
  simp only [bookSpot, straightPoint, Prod.fst_sub, Prod.snd_sub, sub_zero, Int.fract_sub_intCast]

/-- Near a time of the turn the straight domain at the time within the turn is that at the
time. -/
theorem eventually_straightDomain_fract (hσ : ContDiff ℝ ∞ σ) {ε : ℝ} (hε : 0 < ε)
    {W : List (Fin (n - 1) × Bool)} (h₀ : ∀ t ≤ ε, σ t = 0)
    (h₁ : ∀ t, 1 - ε ≤ t → σ t = W.length) {p : ℝ × ℝ × ℝ} (hI : p.2.2 ∈ Icc (0 : ℝ) 1)
    (hp : straightPoint p ∈ straightDomain (centres W (σ p.2.2))) :
    ∀ᶠ q in 𝓝 p, straightPoint q ∈ straightDomain (centres W (σ (Int.fract q.2.2))) := by
  have hend : straightDomain (centres W W.length) = straightDomain (centres W 0) := by
    rw [Cell.centres_length, Cell.straightDomain_comp]
  have hd := Cell.eventually_mem_straightDomain
    (c := fun q : ℝ × ℝ × ℝ => centres W (σ q.2.2)) (z := straightPoint) (t := p)
    (((Model.continuous_centres W).comp
      (hσ.continuous.comp (continuous_snd.comp continuous_snd))).continuousAt)
    contDiff_straightPoint.continuous.continuousAt hp
  have hmin : 0 < min ε (1 / 2 : ℝ) := lt_min hε one_half_pos
  have hT : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, q.2.2 ∈ Ioo (-min ε (1 / 2)) (1 + min ε (1 / 2)) :=
    (continuous_snd.comp continuous_snd).continuousAt.eventually_mem
      (Ioo_mem_nhds (by show _ < p.2.2; linarith [hI.1]) (by show p.2.2 < _; linarith [hI.2]))
  filter_upwards [hd, hT] with q hq ⟨hq₀, hq₁⟩
  have hle : min ε (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have hle' : min ε (1 / 2 : ℝ) ≤ ε := min_le_left _ _
  rcases lt_or_ge q.2.2 0 with h | h
  · rw [(Int.fract_eq_iff (b := q.2.2 + 1)).2 ⟨by linarith, by linarith, -1, by push_cast; ring⟩,
      h₁ _ (by linarith), hend, ← h₀ q.2.2 (by linarith)]
    exact hq
  · rcases lt_or_ge q.2.2 1 with h' | h'
    · rwa [Int.fract_eq_self.2 ⟨h, h'⟩]
    · rw [(Int.fract_eq_iff (b := q.2.2 - 1)).2 ⟨by linarith, by linarith, 1, by push_cast; ring⟩,
        h₀ _ (by linarith), ← hend, ← h₁ q.2.2 (by linarith)]
      exact hq

section Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M] {o : Manifold.Orientation J M}
  {g : C(M, X)} {f : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  (P : Presentation φ w f d o g) {p : ℝ × ℝ × ℝ}
  (hp : straightPoint p ∈
    straightDomain (centres (Stages.excursion l ++ w) (σ (Int.fract p.2.2))))

include hp

/-- The book points are off the closed braid. -/
theorem bookSpot_ne_linkStrand (c : Fin P.m) (s : ℝ) :
    bookSpot l w σ p ≠ linkStrand P.link c s := fun e => by
  have h := Cell.pagePoint_mem hp
  refine book_ne_link P.isClosedBraidFrom (pageInterior_subset_page n h) h.2
    (t := Int.fract p.2.2) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ c (2 * π * s) ?_
  rw [← sphereChart_bookSpot hp, e, linkStrand, CGP.sphereChart_eq_stereoInv,
    Skein.ofCoords3_coords3]
  rfl

theorem sphereChart_bookSpot_mem :
    CGP.sphereChart (bookSpot l w σ p) ∈ P.link.toSphere.complement := by
  simp only [Knot.Link.mem_complement]
  intro c u e
  have h := Cell.pagePoint_mem hp
  rw [sphereChart_bookSpot hp] at e
  exact book_ne_link P.isClosedBraidFrom (pageInterior_subset_page n h) h.2
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ c u e

/-- **The book points are the straight coordinates.** -/
theorem surgery_bookSpot :
    P.surgery (CGP.sphereChart (bookSpot l w σ p)) =
      bookChart P.quot (Stages.excursion l ++ w) σ p := by
  have h := Cell.pagePoint_mem hp
  rw [sphereChart_bookSpot hp]
  rw [Cell.bookChart_of_fract P.quot (W := Stages.excursion l ++ w) (tm := σ) (p := p)
    (s := ⟨Int.fract p.2.2, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) rfl
    (pageInterior_subset_page n h)]
  exact (P.quot_eq_book (⟨pagePoint (Stages.excursion l ++ w) (σ (Int.fract p.2.2))
    (straightPoint p), pageInterior_subset_page n h⟩,
      ⟨Int.fract p.2.2, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) h.2).symm

theorem mdifferentiableAt_surgery :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) J (P.surgery ∘ CGP.sphereChart) (bookSpot l w σ p) := by
  obtain ⟨-, -, h, r, s, hemb, hsm, -, -⟩ := P.isSurgeryMap
  have hch : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ CGP.sphereChart := by
    rw [funext CGP.sphereChart_eq_stereoInv]
    exact contMDiff_stereoInv_ofCoords3
  have hs : ContMDiffAt (𝓡 3) J ∞ P.surgery (CGP.sphereChart (bookSpot l w σ p)) :=
    contMDiffAt_subtype_iff.1 (hsm ⟨_, sphereChart_bookSpot_mem P hp⟩)
  exact (hs.comp (f := CGP.sphereChart) _ (hch _)).mdifferentiableAt (by simp)

include P in
/-- **The book points depend smoothly on the straight coordinates.** -/
theorem contDiffAt_bookSpot (hσ : ContDiff ℝ ∞ σ) {ε : ℝ} (hε : 0 < ε) (h₀ : ∀ t ≤ ε, σ t = 0)
    (h₁ : ∀ t, 1 - ε ≤ t → σ t = (Stages.excursion l ++ w).length) :
    ContDiffAt ℝ ∞ (bookSpot l w σ) p := by
  set W := Stages.excursion l ++ w
  set j := ⌊p.2.2⌋
  set shift : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v => v - (0, 0, (j : ℝ)) with hshift
  have hI : (shift p).2.2 ∈ Ico (0 : ℝ) 1 := by
    simp [shift, j, Int.self_sub_floor, Int.fract_nonneg, Int.fract_lt_one]
  have hd : straightPoint (shift p) ∈ straightDomain (centres W (σ (shift p).2.2)) := by
    simpa [shift, j, straightPoint, Int.self_sub_floor] using hp
  have hev : bookSpot l w σ =ᶠ[𝓝 (shift p)] bookSpace w W σ := by
    filter_upwards [Cell.eventually_bookChart_eq P (Stages.monodromy_excursion_append l w) hε
      h₀ h₁ hσ hI hd, eventually_straightDomain_fract hσ hε h₀ h₁ (Ico_subset_Icc_self hI) hd]
      with q ⟨_, hc, hq⟩ hq'
    have e := surgery_bookSpot P hq'
    obtain ⟨-, -, h, r, s, hemb, -⟩ := P.isSurgeryMap
    have hinj := @hemb.injective ⟨_, sphereChart_bookSpot_mem P hq'⟩ ⟨_, hc⟩ (e.trans hq)
    have hv : CGP.sphereChart (bookSpot l w σ q) = CGP.sphereChart (bookSpace w W σ q) :=
      congrArg Subtype.val hinj
    rw [CGP.sphereChart_eq_stereoInv, CGP.sphereChart_eq_stereoInv] at hv
    have := congrArg Knot.coords3 (Knot.stereoInv_injective hv)
    simpa only [Skein.coords3_ofCoords3] using this
  have hs : ContDiffAt ℝ ∞ (bookSpot l w σ) (shift p) :=
    (Cell.contDiffAt_bookSpace hσ hd).1.congr_of_eventuallyEq hev
  have : bookSpot l w σ = bookSpot l w σ ∘ shift := funext fun q => (bookSpot_fract q j).symm
  rw [this]
  exact hs.comp p (contDiff_id.sub contDiff_const).contDiffAt

end Presentation

section Picture

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M] {o : Manifold.Orientation J M}
  {g : C(M, X)} {f : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  (P : Presentation φ w f d o g) (hσ : ContDiff ℝ ∞ σ) {ε : ℝ} (hε : 0 < ε)
  (h₀ : ∀ t ≤ ε, σ t = 0) (h₁ : ∀ t, 1 - ε ≤ t → σ t = (Stages.excursion l ++ w).length)
  {C : Type u} [Category.{v} C] (F : Figure C)
  (hF₁ : ∀ z ∈ F.1, z.1.2.2 ∈ Icc (0 : ℝ) 1 ∧ straightPoint z.1 ∈
    straightDomain (centres (Stages.excursion l ++ w) (σ z.1.2.2)))
  (hF₂ : ∀ q ∈ F.2, ∀ e, (q.1 e).2.2 ∈ Icc (0 : ℝ) 1 ∧ straightPoint (q.1 e) ∈
    straightDomain (centres (Stages.excursion l ++ w) (σ (q.1 e).2.2)))

include hσ hε h₀ h₁ hF₁ hF₂

omit hF₂ in
theorem fst_bookSpot_ne_linkStrand :
    ∀ z ∈ (F.map (bookSpot l w σ)).1, ∀ c s, z.1 ≠ linkStrand P.link c s := by
  rintro _ ⟨z, hz, rfl⟩
  exact bookSpot_ne_linkStrand P
    (eventually_straightDomain_fract hσ hε h₀ h₁ (hF₁ z hz).1 (hF₁ z hz).2).self_of_nhds

omit hF₁ in
theorem snd_bookSpot_ne_linkStrand :
    ∀ q ∈ (F.map (bookSpot l w σ)).2, ∀ e c s, q.1 e ≠ linkStrand P.link c s := by
  rintro _ ⟨q, hq, rfl⟩ e
  exact bookSpot_ne_linkStrand P
    (eventually_straightDomain_fract hσ hε h₀ h₁ (hF₂ q hq e).1 (hF₂ q hq e).2).self_of_nhds

/-- **A picture at its book points goes to the picture in straight coordinates.** -/
theorem image_bookSpot :
    Figure.image J (P.surgery ∘ CGP.sphereChart) (F.map (bookSpot l w σ)) =
      Figure.image J (bookChart P.quot (Stages.excursion l ++ w) σ) F :=
  have h : ∀ z ∈ F.1, straightPoint z.1 ∈ straightDomain
      (centres (Stages.excursion l ++ w) (σ (Int.fract z.1.2.2))) := fun z hz =>
    (eventually_straightDomain_fract hσ hε h₀ h₁ (hF₁ z hz).1 (hF₁ z hz).2).self_of_nhds
  Figure.image_map_of_eventuallyEq F
    (fun z hz => (contDiffAt_bookSpot P (h z hz) hσ hε h₀ h₁).differentiableAt (by simp))
    (fun z hz => mdifferentiableAt_surgery P (h z hz))
    (fun z hz => (eventually_straightDomain_fract hσ hε h₀ h₁ (hF₁ z hz).1 (hF₁ z hz).2).mono
      fun _ hq => surgery_bookSpot P hq)
    fun q hq e => surgery_bookSpot P
      (eventually_straightDomain_fract hσ hε h₀ h₁ (hF₂ q hq e).1 (hF₂ q hq e).2).self_of_nhds

omit hF₂ in
include P in
/-- **The moved picture.** -/
theorem map_bookSpot {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : IsSupportedFamily univ Φ)
    {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hK₁ : ∀ z ∈ F.1, ∀ᶠ q in 𝓝 z.1, Φ 1 (bookSpot l w σ q) = K q)
    (hK₂ : ∀ q ∈ F.2, ∀ e, Φ 1 (bookSpot l w σ (q.1 e)) = K (q.1 e)) :
    (F.map (bookSpot l w σ)).map (Φ 1) = F.map K := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    have hd : DifferentiableAt ℝ (bookSpot l w σ) z.1 :=
      (contDiffAt_bookSpot P
        (eventually_straightDomain_fract hσ hε h₀ h₁ (hF₁ z hz).1 (hF₁ z hz).2).self_of_nhds
        hσ hε h₀ h₁).differentiableAt (by simp)
    have he : (Φ 1 ∘ bookSpot l w σ) =ᶠ[𝓝 z.1] K := hK₁ z hz
    have hf : fderiv ℝ K z.1 =
        (fderiv ℝ (Φ 1) (bookSpot l w σ z.1)).comp (fderiv ℝ (bookSpot l w σ) z.1) := by
      rw [← he.fderiv_eq]
      exact fderiv_comp z.1 ((hΦ.contDiff 1).differentiable (by simp) _) hd
    rw [show Φ 1 (bookSpot l w σ z.1) = K z.1 from he.self_of_nhds, hf]
    rfl
  · show _ '' (_ '' F.2) = _ '' F.2
    rw [image_image]
    refine image_congr fun q hq => ?_
    rw [show Φ 1 ∘ bookSpot l w σ ∘ q.1 = K ∘ q.1 from funext (hK₂ q hq)]

end Picture

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end
