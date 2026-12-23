/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.CGP.PresentationLink
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Straightened
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Presentation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Layering
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The straight coordinates are charts of the open book

The straight coordinates are periodic in the time, as at the end of the word the slits are those
at the start, renumbered.  Where the straight point is inside the hexagon and off the slits they
are the open book in space of the point of the page followed by the surgery map, so they are local
diffeomorphisms, and they reverse orientation: the time runs round the axis in the positive sense
and the page is turned over in its half-plane.

## Main results

* `Cell.bookChart_toSpace`: the straight coordinates by the quotient map.
* `Cell.isLocalDiffeomorphAt_bookChart`: charts that reverse orientation.
* `Cell.laneChart_renameTri`: the strand coordinates through the seam.
* `Cell.bookChart_quad`, `Cell.laneChart_tri`: the quadrilaterals and triangles of a run in them.
-/

open Set Filter Topology RibbonGraphB
open scoped Manifold ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule InSpan after renameTri turnover
  anticlockwise anticlockwise_turnover)

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {tm : ℝ → ℝ}

/-- The straight point of a point of space. -/
def straightPoint (p : ℝ × ℝ × ℝ) : ℂ :=
  ⟨p.1, p.2.1⟩

/-- The strands end at the slots, renumbered. -/
theorem centres_length (W : List (Fin (n - 1) × Bool)) :
    centres W W.length = centres W 0 ∘ Braid.strandPerm W :=
  funext fun k => by simp [centres, Braid.strand_length, Braid.strand_zero]

/-- The straight coordinates by the quotient map, before the end of a turn. -/
theorem bookChart_of_fract {M : Type*} [TopologicalSpace M] (q : C(page n × Icc (0 : ℝ) 1, M))
    {p : ℝ × ℝ × ℝ} {s : Icc (0 : ℝ) 1} (hs : Int.fract p.2.2 = s)
    (hm : pagePoint W (tm s) (straightPoint p) ∈ page n) :
    bookChart q W tm p = q (⟨_, hm⟩, s) := by
  obtain ⟨s, hI⟩ := s
  obtain rfl : Int.fract p.2.2 = s := hs
  exact congrArg q (Prod.ext (dif_pos hm) rfl)

/-- The straight coordinates depend on the straight point and the time within a turn only. -/
theorem bookChart_congr {M : Type*} [TopologicalSpace M] (q : C(page n × Icc (0 : ℝ) 1, M))
    {p p' : ℝ × ℝ × ℝ} (hz : straightPoint p = straightPoint p')
    (ht : Int.fract p.2.2 = Int.fract p'.2.2) : bookChart q W tm p = bookChart q W tm p' := by
  obtain ⟨a, b, t⟩ := p
  obtain ⟨a', b', t'⟩ := p'
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := Complex.ext_iff.1 hz
  let s : Icc (0 : ℝ) 1 := ⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have ht' : Int.fract t' = s := ht.symm
  by_cases hm : pagePoint W (tm s) (straightPoint (a, b, t)) ∈ page n
  · exact (bookChart_of_fract q (p := (a, b, t)) (s := s) rfl hm).trans
      (bookChart_of_fract q (p := (a, b, t')) ht' hm).symm
  · refine congrArg q (Prod.ext ?_ (Subtype.ext ht))
    rw [dif_neg (show ¬ turnInv W (tm (Int.fract t)) (bookPoint (centres W (tm (Int.fract t)))
      ⟨a, b⟩) ∈ page n from hm), dif_neg (show ¬ turnInv W (tm (Int.fract t'))
      (bookPoint (centres W (tm (Int.fract t'))) ⟨a, b⟩) ∈ page n from ht.symm ▸ hm)]

/-- The straight coordinates are periodic. -/
theorem bookChart_add_int {M : Type*} [TopologicalSpace M]
    (q : C(page n × Icc (0 : ℝ) 1, M)) (z : ℂ) (t : ℝ) (j : ℤ) :
    bookChart q W tm (toSpace z (t + j)) = bookChart q W tm (toSpace z t) :=
  bookChart_congr q rfl (Int.fract_add_intCast t j)

section Values

variable {M : Type*} [TopologicalSpace M] {q : C(page n × Icc (0 : ℝ) 1, M)}
  (hq : ∀ x : page n, q (x, 1) = q (pageMonodromy W x, 0))
include hq

/-- **The straight coordinates by the quotient map.** -/
theorem bookChart_toSpace (h₀ : tm 0 = 0) (h₁ : tm 1 = W.length) {t : Icc (0 : ℝ) 1} {z : ℂ}
    (hz : z ∈ straightDomain (centres W (tm t))) :
    bookChart q W tm (toSpace z t) =
      q (⟨pagePoint W (tm t) z, pageInterior_subset_page n (pagePoint_mem hz)⟩, t) := by
  rcases t.2.2.lt_or_eq with ht | ht
  · exact bookChart_of_fract q (p := toSpace z t) (Int.fract_eq_self.2 ⟨t.2.1, ht⟩) _
  · obtain rfl : t = 1 := Subtype.ext ht
    have hz' : z ∈ straightDomain (centres W (tm 0)) := by
      rw [h₀, ← straightDomain_comp _ (Braid.strandPerm W), ← centres_length, ← h₁]
      exact hz
    rw [hq, bookChart_of_fract q (p := toSpace z ((1 : Icc (0 : ℝ) 1) : ℝ))
      (s := 0) (by simp [toSpace]) (pageInterior_subset_page n (pagePoint_mem hz'))]
    refine congrArg q (Prod.ext (Subtype.ext ?_) rfl)
    show pagePoint W (tm 0) z = monodromy W (pagePoint W (tm 1) z)
    rw [h₀, h₁, pagePoint, pagePoint, monodromy, turn_turnInv, turnInv_of_nonpos W le_rfl,
      centres_length, bookPoint_comp]

end Values

/-- The coordinates about the strand of a triangle through the seam. -/
theorem laneChart_renameTri {M : Type*} [TopologicalSpace M]
    (q : C(page n × Icc (0 : ℝ) 1, M)) (t : Ordered (Vertex n)) {u v τ : ℝ}
    (h₀ : tm (τ - 1) = 0) (h₁ : tm τ = W.length) :
    laneChart q W tm t (u, v, τ) =
      laneChart q W tm (renameTri (rename (Braid.strandPerm W)) t) (u, v, τ - 1) := by
  have e : (τ - 1) + ((1 : ℤ) : ℝ) = τ := by push_cast; ring
  conv_rhs => rw [laneChart, ← bookChart_add_int q _ _ 1]
  simp only [laneChart, h₀, h₁, renameTri, Function.comp_apply, position_rename, centres_length, e]

/-! ### Smoothness and orientation -/

section Chart

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {M : Type} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M} {g : C(M, X)}
  {w : List (Fin (n - 1) × Bool)} {f : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
  (P : Presentation φ w f d o g) (hW : ∀ z, monodromy W z = monodromy w z)
include hW

/-- The quotient map glues by the monodromy. -/
theorem quot_one (y : page n) : P.quot (y, 1) = P.quot (pageMonodromy W y, 0) :=
  (P.quot_eq_iff _ _).2 (.rel _ _ (Or.inl ⟨rfl, rfl, hW _⟩))

omit hW in
/-- The open book in space at the time of a point of space and the point of the page of its
straight point. -/
def bookSpace (w W : List (Fin (n - 1) × Bool)) (tm : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  Knot.coords3 (seamBook w (-p.2.2, pagePoint W (tm p.2.2) (straightPoint p)))

variable {δ : ℝ} (hδ : 0 < δ) (h₀ : ∀ t ≤ δ, tm t = 0)
  (h₁ : ∀ t, 1 - δ ≤ t → tm t = W.length)
include hδ h₀ h₁

/-- **Near a point of a turn the straight coordinates are the open book in space.** -/
theorem eventually_bookChart_eq (htm : ContDiff ℝ ∞ tm) {p : ℝ × ℝ × ℝ}
    (ht : p.2.2 ∈ Ico (0 : ℝ) 1) (hp : straightPoint p ∈ straightDomain (centres W (tm p.2.2))) :
    ∀ᶠ p' in 𝓝 p,
      straightPoint p' ∈ straightDomain (centres W (tm p'.2.2)) ∧
        CGP.sphereChart (bookSpace w W tm p') ∈ P.link.toSphere.complement ∧
        bookChart P.quot W tm p' = P.surgery (CGP.sphereChart (bookSpace w W tm p')) := by
  have hd : ∀ᶠ p' in 𝓝 p, straightPoint p' ∈ straightDomain (centres W (tm p'.2.2)) := by
    refine eventually_mem_straightDomain (c := fun p' : ℝ × ℝ × ℝ => centres W (tm p'.2.2))
      (z := straightPoint) ?_ ?_ hp
    · exact ((continuous_centres W).comp (htm.continuous.comp (by fun_prop))).continuousAt
    · exact (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousAt
  have hmin : 0 < min δ (1 / 2 : ℝ) := lt_min hδ one_half_pos
  have hT : ∀ᶠ p' : ℝ × ℝ × ℝ in 𝓝 p, p'.2.2 ∈ Ioo (-min δ (1 / 2 : ℝ)) 1 :=
    (continuous_snd.comp continuous_snd).continuousAt.eventually_mem
      (Ioo_mem_nhds (a := -min δ (1 / 2 : ℝ)) (by show _ < p.2.2; linarith [ht.1]) ht.2)
  filter_upwards [hd, hT] with p' hz hI
  set t := p'.2.2 with htdef
  set z := straightPoint p' with hzdef
  have hp' : p' = toSpace z t := rfl
  have link : ∀ {y : ℂ} {τ : ℝ}, y ∈ pageInterior n → τ ∈ Icc (0 : ℝ) 1 →
      book w (y, τ) ∈ P.link.toSphere.complement := fun {y τ} hy hτ => by
    simp only [Knot.Link.mem_complement]
    intro i u e
    exact book_ne_link P.isClosedBraidFrom (pageInterior_subset_page n hy) hy.2 hτ i u e
  have space : CGP.sphereChart (bookSpace w W tm p') =
      Knot.stereoInv (seamBook w (-t, pagePoint W (tm t) z)) := by
    rw [CGP.sphereChart_eq_stereoInv, bookSpace, Skein.ofCoords3_coords3]
  rcases le_or_gt 0 t with ht0 | ht0
  · have hmem := pagePoint_mem hz
    have hb : book w (pagePoint W (tm t) z, t) = CGP.sphereChart (bookSpace w W tm p') := by
      rw [space, book_eq_seamBook (pageInterior_subset_page n hmem) hmem.1 ht0]
    refine ⟨hz, hb ▸ link hmem ⟨ht0, hI.2.le⟩, ?_⟩
    rw [← hb, hp', bookChart_toSpace (quot_one P hW) (h₀ 0 hδ.le) (h₁ 1 (by linarith))
      (t := ⟨t, ht0, hI.2.le⟩) hz]
    exact P.quot_eq_book _ hmem.2
  · have hlo : -δ < t ∧ -(1 / 2) < t := by
      constructor <;> linarith [hI.1, min_le_left δ (1 / 2), min_le_right δ (1 / 2)]
    have e₁ : tm (t + 1) = W.length := h₁ _ (by linarith [hlo.1])
    have e₀ : tm t = 0 := h₀ _ (by linarith)
    have hz' : z ∈ straightDomain (centres W (tm (t + 1))) := by
      rw [e₁, centres_length, straightDomain_comp, ← e₀]
      exact hz
    have hmem := pagePoint_mem hz'
    have hmon : monodromy w (pagePoint W (tm (t + 1)) z) = pagePoint W (tm t) z := by
      rw [← hW, e₁, e₀, pagePoint, pagePoint, monodromy, turn_turnInv,
        turnInv_of_nonpos W le_rfl, centres_length, bookPoint_comp]
    have hb : book w (pagePoint W (tm (t + 1)) z, t + 1) =
        CGP.sphereChart (bookSpace w W tm p') := by
      rw [space, book_eq_seamBook_prev (pageInterior_subset_page n hmem) hmem.1 ht0.le, hmon]
    have hI' : t + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hlo.2], by linarith⟩
    refine ⟨hz, hb ▸ link hmem hI', ?_⟩
    rw [← hb, hp', ← bookChart_add_int P.quot z t 1, Int.cast_one,
      bookChart_toSpace (quot_one P hW) (h₀ 0 hδ.le) (h₁ 1 (by linarith)) (t := ⟨t + 1, hI'⟩) hz']
    exact P.quot_eq_book _ hmem.2

omit hW hδ h₀ h₁ in
/-- The open book in space is smooth and reverses orientation. -/
theorem contDiffAt_bookSpace (htm : ContDiff ℝ ∞ tm) {p : ℝ × ℝ × ℝ}
    (hp : straightPoint p ∈ straightDomain (centres W (tm p.2.2))) :
    ContDiffAt ℝ ∞ (bookSpace w W tm) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (bookSpace w W tm) p := by
  set Z : ℝ × ℝ × ℝ → ℂ := fun v => pagePoint W (tm v.2.2) (straightPoint v) with hZdef
  have hpl : ContDiff ℝ ∞ straightPoint :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hZ : ContDiffAt ℝ ∞ Z p :=
    contDiffAt_pagePoint (htm.comp (contDiff_snd.comp contDiff_snd)).contDiffAt hpl.contDiffAt hp
  set A : ℝ × ℝ × ℝ → ℝ × ℂ := fun v => (-v.2.2, Z v)
  have hA : ContDiffAt ℝ ∞ A p := (contDiffAt_snd.snd.neg).prodMk hZ
  have hS : ContDiffAt ℝ ∞ (seamBook w) (A p) := contDiffAt_seamBook (pagePoint_mem hp)
  have hB : ContDiffAt ℝ ∞ (bookSpace w W tm) p :=
    Knot.coords3.contDiff.contDiffAt.comp p (hS.comp p hA)
  refine ⟨hB, ?_⟩
  set D := fderiv ℝ (bookSpace w W tm) p with hDdef
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
    (D := D) mfderiv_eq_fderiv ?_
  set Z' := fderiv ℝ Z p
  set S := fderiv ℝ (seamBook w) (A p)
  have hD : ∀ v, D v = Knot.coords3 (S (-v.2.2, Z' v)) := fun v => by
    have h1 : HasFDerivAt A ((-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod Z') p :=
      ((hasFDerivAt_snd.snd).neg).prodMk (hZ.differentiableAt (by simp)).hasFDerivAt
    have h2 := (Knot.coords3.hasFDerivAt.comp p
      ((hS.differentiableAt (by simp)).hasFDerivAt.comp p h1))
    rw [hDdef, show fderiv ℝ (bookSpace w W tm) p = _ from h2.fderiv]
    rfl
  set L := fderiv ℝ (pagePoint W (tm p.2.2)) (straightPoint p)
  have hL : ∀ a b : ℝ, Z' (a, b, 0) = L ⟨a, b⟩ := fun a b => by
    have hl : HasDerivAt (fun r : ℝ => p + r • ((a, b, 0) : ℝ × ℝ × ℝ)) (a, b, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, b, 0) : ℝ × ℝ × ℝ)).const_add p
    have hl' : HasDerivAt (fun r : ℝ => straightPoint p + r • (⟨a, b⟩ : ℂ)) ⟨a, b⟩ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (⟨a, b⟩ : ℂ)).const_add (straightPoint p)
    have k₁ := (hZ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have k₂ := ((contDiffAt_pagePoint (d := fun _ => tm p.2.2) (z := fun y => y) contDiffAt_const
      contDiffAt_id hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl'
        (by simp)
    refine k₁.unique (k₂.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
    simp only [Function.comp_apply, hZdef, straightPoint, Prod.snd_add, Prod.smul_snd, smul_zero,
      add_zero, Prod.fst_add, Prod.smul_fst]
    exact congrArg _ (Complex.ext (by simp) (by simp))
  set u : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => S (Manifold3.realComplexBasis i) with hu
  have hlin : ∀ (s : ℝ) (c : ℂ), S (s, c) = s • u 0 + c.re • u 1 + c.im • u 2 := fun s c => by
    simp only [hu, ← map_smul, ← map_add, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
    refine congrArg S (Prod.ext (by simp) (Complex.ext ?_ ?_)) <;> simp
  have hdet := det_seamBook_pos (w := w) (x := A p) (pagePoint_mem hp)
  rw [Module.Basis.det_apply, Matrix.det_fin_three] at hdet
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr] at hdet
  have hdL := det_fderiv_pagePoint_pos hp
  rw [det_eq, ← show Z' (1, 0, 0) = L 1 from hL 1 0,
    ← show Z' (0, 1, 0) = L Complex.I from hL 0 1] at hdL
  have key : det3 (D (1, 0, 0)) (D (0, 1, 0)) (D (0, 0, 1)) =
      -(((Z' (1, 0, 0)).re * (Z' (0, 1, 0)).im - (Z' (0, 1, 0)).re * (Z' (1, 0, 0)).im) *
        (u 0 0 * u 1 1 * u 2 2 - u 0 0 * u 2 1 * u 1 2 - u 1 0 * u 0 1 * u 2 2 +
          u 1 0 * u 2 1 * u 0 2 + u 2 0 * u 0 1 * u 1 2 - u 2 0 * u 1 1 * u 0 2)) := by
    simp only [hD, hlin, det3, Knot.coords3_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hneg : det3 (D (1, 0, 0)) (D (0, 1, 0)) (D (0, 0, 1)) < 0 := by
    rw [key, neg_lt_zero]
    exact mul_pos hdL hdet
  have e := (Module.Basis.ofEquivFun spaceCoord).det_comp (D : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    (Module.Basis.ofEquivFun spaceCoord)
  rw [Module.Basis.det_self, mul_one, det_spaceBasis] at e
  simp only [Function.comp_apply, spaceBasis_apply.1, spaceBasis_apply.2.1, spaceBasis_apply.2.2,
    ContinuousLinearMap.coe_coe] at e
  rwa [← e]

omit hδ h₀ h₁ hW in
/-- Where the straight coordinates are the open book in space followed by the surgery map they
are smooth and reverse orientation. -/
theorem contMDiffAt_of_eventually {c : ℝ × ℝ × ℝ → M} (htm : ContDiff ℝ ∞ tm) {p : ℝ × ℝ × ℝ}
    (hev : ∀ᶠ v in 𝓝 p, straightPoint v ∈ straightDomain (centres W (tm v.2.2)) ∧
      CGP.sphereChart (bookSpace w W tm v) ∈ P.link.toSphere.complement ∧
        c v = P.surgery (CGP.sphereChart (bookSpace w W tm v))) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ c p ∧
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o c p := by
  obtain ⟨hdom, hcompl, -⟩ := hev.self_of_nhds
  obtain ⟨hB, hBo⟩ := contDiffAt_bookSpace (w := w) htm hdom
  obtain ⟨-, -, h, r, s, hemb, hsm, ⟨oU, hUY, hUM⟩, -⟩ := P.isSurgeryMap
  set y : P.link.toSphere.complement := ⟨_, hcompl⟩
  have hσ : ContMDiffAt (𝓡 3) J ∞ P.surgery (CGP.sphereChart (bookSpace w W tm p)) :=
    contMDiffAt_subtype_iff.1 (hsm y)
  have hσo : (Manifold.sphereOrientation 3).PreservesAt o P.surgery
      (CGP.sphereChart (bookSpace w W tm p)) :=
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hUY y).of_comp_right
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hUM y)
      (hσ.mdifferentiableAt (by simp)) (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) y)
  have hch : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ CGP.sphereChart := by
    rw [funext CGP.sphereChart_eq_stereoInv]
    exact contMDiff_stereoInv_ofCoords3
  have hcho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) CGP.sphereChart (bookSpace w W tm p) := by
    rw [funext CGP.sphereChart_eq_stereoInv]
    exact Manifold.Orientation.preserves_iff_forall_preservesAt.1 preserves_stereoInv_ofCoords3 _
  have hBo' : (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (bookSpace w W tm) p :=
    Manifold.Orientation.preservesAt_neg_left_iff.2 hBo
  set F : ℝ × ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    CGP.sphereChart ∘ bookSpace w W tm
  have hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ F p := (hch _).comp p hB.contMDiffAt
  have hFo : (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.sphereOrientation 3) F p :=
    hcho.comp hBo' (hch.mdifferentiable (by simp) _)
      (hB.differentiableAt (by simp)).mdifferentiableAt
  have e : P.surgery ∘ F =ᶠ[𝓝 p] c := hev.mono fun v hv => hv.2.2.symm
  exact ⟨(hσ.comp (f := F) p hF).congr_of_eventuallyEq e.symm,
    (Manifold.Orientation.PreservesAt.comp (f := F) hσo hFo (hσ.mdifferentiableAt (by simp))
      (hF.mdifferentiableAt (by simp))).congr_of_eventuallyEq e⟩

/-- **Near every time the straight coordinates are smooth and reverse orientation.** -/
theorem eventually_contMDiffAt_bookChart (htm : ContDiff ℝ ∞ tm) {p : ℝ × ℝ × ℝ}
    (hp : straightPoint p ∈ straightDomain (centres W (tm (Int.fract p.2.2)))) :
    ∀ᶠ v in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (bookChart P.quot W tm) v ∧
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
        (bookChart P.quot W tm) v := by
  set shift : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v => v - (0, 0, (⌊p.2.2⌋ : ℝ)) with hshift
  have hper : bookChart P.quot W tm = bookChart P.quot W tm ∘ shift := funext fun v =>
    bookChart_congr _ (by simp [shift, straightPoint]) (by simp [shift, Int.fract_sub_intCast])
  have hev := (eventually_bookChart_eq P hW hδ h₀ h₁ htm (p := shift p)
    (by simp [shift, Int.self_sub_floor, Int.fract_nonneg, Int.fract_lt_one])
    (by simpa [shift, straightPoint, Int.self_sub_floor] using hp)).eventually_nhds
  have hsh : ContDiff ℝ ∞ shift := contDiff_id.sub contDiff_const
  filter_upwards [hsh.continuous.continuousAt.eventually hev] with v hv
  obtain ⟨hc, ho⟩ := contMDiffAt_of_eventually P htm hv
  rw [hper]
  refine ⟨hc.comp v hsh.contMDiff.contMDiffAt, ho.comp ?_ (hc.mdifferentiableAt (by simp))
    (hsh.differentiable (by simp) v).mdifferentiableAt⟩
  refine Manifold.Orientation.PreservesAt.neg (preservesAt_space_of_det3_pos ?_)
  rw [hshift, fderiv_sub_const, fderiv_fun_id]
  simp [det3]

/-- **The straight coordinates are charts that reverse orientation.** -/
theorem isLocalDiffeomorphAt_bookChart [FiniteDimensional ℝ E] (htm : ContDiff ℝ ∞ tm) {p : ℝ × ℝ × ℝ}
    (hp : straightPoint p ∈ straightDomain (centres W (tm (Int.fract p.2.2)))) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (bookChart P.quot W tm) p ∧
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
        (bookChart P.quot W tm) p :=
  have h := eventually_contMDiffAt_bookChart P hW hδ h₀ h₁ htm hp
  ⟨h.self_of_nhds.2.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
    (h.mono fun _ hv => hv.1), h.self_of_nhds.2⟩

end Chart

/-! ### The quadrilaterals and triangles of a run -/

section Run

variable {T : Fin N → Ordered (Vertex n)} {l : List (Flip (Vertex n) N)}
  (hr : Schedule W T l)

/-- The depth at the start and at the end of a turn. -/
theorem time_ends : hr.time 0 = 0 ∧ hr.time 1 = W.length ∧ ∃ δ : ℝ, 0 < δ ∧
    (∀ t ≤ δ, hr.time t = 0) ∧ ∀ t, 1 - δ ≤ t → hr.time t = W.length := by
  have hS : 0 < Stages.timeScale l.length := one_pos.trans_le (le_max_right _ _)
  set δ := 1 / 10 / Stages.timeScale l.length with hδdef
  have hδ : 0 < δ := by positivity
  have e : Stages.timeScale l.length * δ = 1 / 10 := mul_div_cancel₀ _ hS.ne'
  have h₀ : ∀ t ≤ δ, hr.time t = 0 := fun t ht =>
    (Stages.staircase_of_le ((mul_le_mul_of_nonneg_left ht hS.le).trans_eq e)).trans hr.depth_zero
  have h₁ : ∀ t, 1 - δ ≤ t → hr.time t = W.length := fun t ht => by
    refine (Stages.staircase_of_ge ?_).trans hr.depth_last
    have := mul_le_mul_of_nonneg_left ht hS.le
    linarith [mul_sub (Stages.timeScale l.length) 1 δ]
  exact ⟨h₀ 0 hδ.le, h₁ 1 (by linarith), δ, hδ, h₀, h₁⟩

variable {M : Type*} [TopologicalSpace M] {q : C(page n × Icc (0 : ℝ) 1, M)}
  (hq : ∀ x : page n, q (x, 1) = q (pageMonodromy W x, 0))
include hq

/-- A point of a triangle off the boundary at a time, in straight coordinates. -/
theorem bookChart_stage {N' : ℕ} {tri : Fin N' → Fin 3 → Vertex n} {t : Icc (0 : ℝ) 1} {s : ℝ}
    (hs : hr.time t = s) (h : Triangulates (centres W s) tri) {i : Fin N'}
    {x : stdSimplex ℝ (Fin 3)} (hx : ¬ IsBound tri i x) :
    q (stage h i x, t) =
      bookChart q W hr.time (toSpace (point (position (centres W s)) tri i x) t) := by
  subst hs
  rw [bookChart_toSpace hq (time_ends hr).1 (time_ends hr).2.1 (point_mem_straightDomain h hx)]
  refine congrArg q (Prod.ext (Subtype.ext ?_) rfl)
  rw [stage_apply, stagePoint, lift_eq_bookPoint h hx]
  rfl

/-- **In the window of a flip** a point over the inside of the quadrilateral is that of its affine
image in straight coordinates. -/
theorem bookChart_quad (k : Fin l.length) {t : Icc (0 : ℝ) 1}
    (ht : |(l.length : ℝ) * t - (k.1 + 1 / 2)| ≤ 1 / 10) {y : stdSimplex ℝ (Fin 4)}
    (hy : proj l[k.1].order (hr.ratios k) y ∈ innerSquare) :
    (∑ a, y (l[k.1].order a) • flipCorner (centres W (hr.time t)) l[k.1] a) ∈
        straightDomain (centres W (hr.time t)) ∧
      q (hr.isotopy (t, hr.quad k (proj l[k.1].order (hr.ratios k) y)), t) =
        bookChart q W hr.time (toSpace
          (∑ a, y (l[k.1].order a) • flipCorner (centres W (hr.time t)) l[k.1] a) t) := by
  have hs : hr.time t = hr.depth (k.1 + 1) := Stages.staircase_of_window k.isLt ht
  obtain ⟨b, x, e⟩ := exists_proj_lowerFace l[k.1].order (hr.ratios k)
    (proj l[k.1].order (hr.ratios k) y)
  have hv := hr.valid k.isLt
  set σ := turnover (l[k.1].lower b).2
  have hface : ∀ m, anticlockwise (after T (l.take k) (l[k.1].pair b)) (σ m) =
      l[k.1].vertex ((lowerFace l[k.1].order b).succAbove m) := fun m => by
    rw [hv.eq_lower, anticlockwise_turnover]
    rfl
  have hG := (hr.isotopy_quad k ht b x).1
  rw [e] at hG
  have hnb : ¬ IsBound (fun i => anticlockwise (after T (l.take k) i)) (l[k.1].pair b)
      (stdSimplex.map σ x) := fun hb => by
    refine (isBound_iff_notMem (hr.isStage_end k.isLt.le) _ _).1 hb ?_
    rw [← hG, hr.isFixedIsotopy_isotopy.mem_innerPage_iff]
    exact hr.quad_mem k hy
  have hcut : IsCut (hr.ratios k) (flipCorner (centres W (hr.time t)) l[k.1]) := by
    rw [hs]
    exact hr.coeff_smul_position k
  have hpoint : point (position (centres W (hr.time t)))
      (fun i => anticlockwise (after T (l.take k) i)) (l[k.1].pair b) (stdSimplex.map σ x) =
        ∑ a, y (l[k.1].order a) • flipCorner (centres W (hr.time t)) l[k.1] a := by
    rw [point_face (v := l[k.1].vertex) (a := lowerFace l[k.1].order b) hface,
      ← Equiv.sum_comp l[k.1].order, ← place_eq_of_proj_eq hcut e]
    rfl
  rw [← hpoint]
  refine ⟨?_, ?_⟩
  · rw [hs]
    exact point_mem_straightDomain (hr.isStage_end k.isLt.le) hnb
  · rw [hG, bookChart_stage hr hq hs (hr.isStage_end k.isLt.le) hnb, hs]

/-- **Between two windows** a point inside a triangle is that of its strand coordinates. -/
theorem laneChart_tri {k : ℕ} (hk : k ≤ l.length) {t : Icc (0 : ℝ) 1}
    (ht : InSpan l.length k t) (i : Fin N) {x : stdSimplex ℝ (Fin 3)} (hx : ∀ m, 0 < x m) :
    q (hr.isotopy (t, hr.tri k i x), t) =
      laneChart q W hr.time (after T (l.take k) i) (x 0 - 1 / 3, x 1 - 1 / 3, t) := by
  set σ := turnover (after T (l.take k) i).2
  have hpos : ∀ m, 0 < (stdSimplex.map σ x : stdSimplex ℝ (Fin 3)) m := fun m => by
    obtain ⟨m, rfl⟩ := σ.surjective m
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    simpa [Finset.sum_filter, σ.injective.eq_iff] using hx m
  have h := hr.isStage_time hk ht
  rw [hr.isotopy_tri hk ht, bookChart_stage hr hq rfl h (h.not_isBound_of_pos hpos), laneChart]
  refine congrArg (fun z => bookChart q W hr.time (toSpace z t)) ?_
  rw [point, sum_map_smul σ x fun m => position _ (anticlockwise (after T (l.take k) i) m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [anticlockwise_turnover]
  have h3 : x 0 + x 1 + x 2 = 1 := sum_simplex x
  congr 1
  fin_cases m <;> simp [TetraSystem.faceWeights]
  linarith

end Run

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
