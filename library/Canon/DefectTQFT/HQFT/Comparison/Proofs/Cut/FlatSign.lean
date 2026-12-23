/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Oriented
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Quotient
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.BookChart
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Fibres
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.FibreHomeomorph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.SpiderSign
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.Lemmas.Manifold.LocalCyclePush

/-!
# The sign of the tetrahedron of a flip in page and time coordinates

Over the quadrilateral of a flip a tetrahedron runs up by any time that rises along the fibres.
Read on the page moved by the isotopy of the schedule, with the time as third coordinate, it is a
local cycle of space with its orientation reversed, with the sign of the flip: it is homotopic,
with the point moved along, to the spider of the flip on the page at the depth of the flip.

## Main definitions

* `FieldTheoryResults.CutOrientation.reversedSpace`: space with its orientation reversed.

## Main results

* `FieldTheoryResults.CutOrientation.isLocalCycleAt_of_homotopy_space`: local cycles of space along
  homotopies.
* `FieldTheoryResults.CutOrientation.isLocalCycleAt_model`: the model tetrahedron under a smooth map.
* `FieldTheoryResults.CutOrientation.isLocalCycleAt_moved`: the tetrahedron of a flip.
* `FieldTheoryResults.CutOrientation.isLocalCycleAt_retimed`: the same with the time changed over the page.
-/

open Set Function Filter AlgebraicTopology Module
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FieldTheoryResults.CutOrientation

open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open RibbonGraphB (spaceCoord spaceOrientation finrank_space det3 det_spaceBasis spaceBasis_apply
  outward outward_true outward_false det3_map preservesAt_space_of_det3_pos)

/-- The orientation of space opposite to the standard one. -/
abbrev reversedSpace : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation

/-- **A local cycle of space follows a homotopy** whose boundary keeps off the moving point. -/
theorem isLocalCycleAt_of_homotopy_space
    (K : C(unitInterval × stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ)) {y : stdSimplex ℝ (Fin 4)}
    (hK : ∀ s w, (∃ i, w i = 0) → K (s, w) ≠ K (s, y)) {f g : C(stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ)}
    (hf : ∀ w, K (0, w) = f w) (hg : ∀ w, K (1, w) = g w) {c : ℤ}
    (h : Manifold.IsLocalCycleAt reversedSpace (Finsupp.single (SingularSimplex.ofMap f) c) (f y)) :
    Manifold.IsLocalCycleAt reversedSpace (Finsupp.single (SingularSimplex.ofMap g) c) (g y) := by
  have htr : ∀ a v : ℝ × ℝ × ℝ, reversedSpace.PreservesAt reversedSpace (fun u => u + a) v :=
    fun a v => by
    refine Manifold.Orientation.PreservesAt.neg (preservesAt_space_of_det3_pos ?_)
    rw [fderiv_add_const, fderiv_fun_id]
    simp [det3]
  have move : ∀ (F : C(stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ)) (a : ℝ × ℝ × ℝ),
      Manifold.IsLocalCycleAt reversedSpace (Finsupp.single (SingularSimplex.ofMap F) c) (F y) →
        Manifold.IsLocalCycleAt reversedSpace (Finsupp.single (SingularSimplex.ofMap
          ((⟨fun u => u + a, by fun_prop⟩ : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)).comp F)) c) (F y + a) :=
    fun F a hF => by
      have h' := hF.push finrank_space
        (⟨fun u => u + a, by fun_prop⟩ : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ))
        BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
        (differentiableAt_id.add_const a).mdifferentiableAt (htr a _)
        fun u e => add_right_cancel e
      rwa [singularChainPush_single_ofMap] at h'
  have h₀ := move f (-f y) h
  rw [add_neg_cancel] at h₀
  have h₁ := h₀.of_homologousRel (homologousRel_of_homotopy (x := (0 : ℝ × ℝ × ℝ))
    ⟨fun q => K q - K (q.1, y), by fun_prop⟩
    (fun s w hw => sub_ne_zero.2 (hK s w hw))
    ((⟨fun u => u + -f y, by fun_prop⟩ : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)).comp f)
    ((⟨fun u => u + -g y, by fun_prop⟩ : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)).comp g)
    (fun w => by simp [hf, sub_eq_add_neg]) (fun w => by simp [hg, sub_eq_add_neg]) c)
  have h₂ := move ((⟨fun u => u + -g y, by fun_prop⟩ : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)).comp g) (g y)
    (by simpa using h₁)
  have e : (⟨fun u => u + g y, by fun_prop⟩ : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)).comp
      ((⟨fun u => u + -g y, by fun_prop⟩ : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)).comp g) = g :=
    ContinuousMap.ext fun w => by simp
  rw [e] at h₂
  simpa using h₂

/-- The determinant of a linear map of space by the images of the basis. -/
theorem det_eq_det3 (D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :
    LinearMap.det (D : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) =
      det3 (D (1, 0, 0)) (D (0, 1, 0)) (D (0, 0, 1)) := by
  have e := (Basis.ofEquivFun spaceCoord).det_comp (D : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    (Basis.ofEquivFun spaceCoord)
  rw [Basis.det_self, mul_one, det_spaceBasis] at e
  simp only [Function.comp_apply, spaceBasis_apply.1, spaceBasis_apply.2.1, spaceBasis_apply.2.2,
    ContinuousLinearMap.coe_coe] at e
  exact e.symm

/-- **The model tetrahedron under a map smooth at an inner point** that there has the sign
against `b` is, with the sign of `b`, a local cycle of space reversed. -/
theorem isLocalCycleAt_model {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ContinuousOn g {v | DualModel.bary v ∈ stdSimplex ℝ (Fin 4)}) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron)
    (hinj : ∀ v, DualModel.bary v ∈ stdSimplex ℝ (Fin 4) → g v = g p → v = p)
    (hd : DifferentiableAt ℝ g p) {b : Bool}
    (hdet : outward b * det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0))
      (fderiv ℝ g p (0, 0, 1)) < 0)
    (f : C(stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ))
    (hf : ∀ z, f z = g (∑ i, z i • DualModel.vertex i)) :
    Manifold.IsLocalCycleAt reversedSpace (Finsupp.single (SingularSimplex.ofMap f)
      (if b then (-1 : ℤ) else 1)) (g p) := by
  set D : Set (ℝ × ℝ × ℝ) := {v | DualModel.bary v ∈ stdSimplex ℝ (Fin 4)}
  have hopen : ∀ q ∈ DualModel.openTetrahedron, q ∈ D := fun q hq =>
    ⟨fun i => (hq i).le, DualModel.sum_bary q⟩
  have hD : D ∈ 𝓝 p := mem_of_superset (DualModel.isOpen_openTetrahedron.mem_nhds hp) hopen
  have ha : ∀ s : stdSimplex ℝ (Fin 4), SingularSimplex.affine DualModel.vertex s ∈ D := fun s => by
    show DualModel.bary (SingularSimplex.affine DualModel.vertex s) ∈ stdSimplex ℝ (Fin 4)
    rw [show DualModel.bary (SingularSimplex.affine DualModel.vertex s) = s from
      DualModel.bary_combination _ s.2.2]
    exact s.2
  have hsx : affineSimplexOn hg DualModel.vertex ha = SingularSimplex.ofMap f :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun s => (hf s).symm)
  set A := fderiv ℝ g p
  have hA := det_eq_det3 A
  have hne : LinearMap.det (A : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ≠ 0 := by
    intro e
    rw [hA] at e
    rw [e, mul_zero] at hdet
    exact lt_irrefl _ hdet
  let L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ :=
    LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.2 hne)
  have hL : ∀ v, L v = A v := fun v => LinearMap.equivOfIsUnitDet_apply _ v
  obtain ⟨bΔ, hbo, hbv⟩ := TetraSystem.exists_basis_vertex
  rw [← hsx]
  refine Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq finrank_space hg hD rfl
    BoundarylessManifold.isInteriorPoint (fun q hq e => hinj q hq e)
    L.toContinuousLinearEquiv ?_ DualModel.vertex ha
    ⟨DualModel.bary p, fun i => (hp i).le, DualModel.sum_bary p⟩ hp
    (DualModel.sum_bary_smul_vertex p) (bΔ.map L) (fun i k hk => ?_) _ ?_
  · refine (hd.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun v => (hL v).symm)
    exact congrArg (fun φ : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) => φ (g v))
      (chartAt_self_eq (H := ℝ × ℝ × ℝ) (x := g p))
  · exact congrArg L (hbv i k hk)
  · have ho : (bΔ.map L).orientation =
        _root_.Orientation.map _ L (-spaceOrientation) := by rw [← hbo, Basis.orientation_map]
    have hLdet : LinearMap.det (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) =
        det3 (A (1, 0, 0)) (A (0, 1, 0)) (A (0, 0, 1)) :=
      (congrArg LinearMap.det (LinearMap.ext hL)).trans hA
    have hcard : Fintype.card (Fin (finrank ℝ (ℝ × ℝ × ℝ))) = finrank ℝ (ℝ × ℝ × ℝ) :=
      Fintype.card_fin _
    cases b
    · rw [outward_false, neg_one_mul, neg_lt_zero, ← hLdet] at hdet
      exact Or.inl ⟨ho.trans ((_root_.Orientation.map_eq_iff_det_pos _ L hcard).2 hdet), rfl⟩
    · rw [outward_true, one_mul, ← hLdet] at hdet
      exact Or.inr ⟨ho.trans ((_root_.Orientation.map_eq_neg_iff_det_neg _ L hcard).2 hdet), rfl⟩

open DefectTQFT.DualModel (bary vertex)
open Cell (slot slope windowTime flipCorner straightDomain pagePoint straightPoint toSpace spider)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip Schedule)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex centres)

/-- An inner point of the simplex lies over the inside of the square. -/
theorem proj_mem_innerSquare_of_pos {ρ : Equiv.Perm (Fin 4)} {r : Ratios}
    {y : stdSimplex ℝ (Fin 4)} (hy : ∀ i, 0 < y i) : proj ρ r y ∈ innerSquare := by
  have h : ∀ a, 0 < scaled ρ r y a := fun a => div_pos (hy _) (r.pos a)
  exact (proj_mem_innerSquare ρ r y).2 (add_pos (lt_min (h 0) (h 2)) (lt_min (h 1) (h 3)))

section Moved

variable {n N : ℕ} {W : List (Fin (n - 1) × Bool)} {T : Fin N → Ordered (Vertex n)}
  {l : List (Flip (Vertex n) N)} (hr : Schedule W T l)

/-- **In the middle of the window of a flip the isotopy carries a point of the quadrilateral to
the page point of its affine image at the depth of the flip.** -/
theorem isotopy_quad_eq_pagePoint (k : Fin l.length) {t : Icc (0 : ℝ) 1}
    (ht : |(l.length : ℝ) * t - (k.1 + 1 / 2)| ≤ 1 / 10) (ht' : (t : ℝ) ∈ Ioo (0 : ℝ) 1)
    {z : stdSimplex ℝ (Fin 4)} (hz : proj l[k.1].order (hr.ratios k) z ∈ innerSquare) :
    (∑ a, z (l[k.1].order a) • flipCorner (centres W (hr.time t)) l[k.1] a) ∈
        straightDomain (centres W (hr.time t)) ∧
      (hr.isotopy (t, hr.quad k (proj l[k.1].order (hr.ratios k) z)) : ℂ) =
        pagePoint W (hr.time t)
          (∑ a, z (l[k.1].order a) • flipCorner (centres W (hr.time t)) l[k.1] a) := by
  have hglue : ∀ x : page n, cutQuot W ∅ (x, 1) = cutQuot W ∅ (pageMonodromy W x, 0) := fun x =>
    (cutQuot_eq_iff W ∅).2 (.rel _ _ (Or.inl ⟨rfl, rfl, rfl, notMem_empty _⟩))
  obtain ⟨hdom, hq⟩ := Cell.bookChart_quad hr hglue k ht hz
  refine ⟨hdom, ?_⟩
  rw [Cell.bookChart_toSpace hglue (Cell.time_ends hr).1 (Cell.time_ends hr).2.1 hdom] at hq
  rcases (eqvGen_glueOff_iff W ∅).1 ((cutQuot_eq_iff W ∅).1 hq) with e | h | h | h
  · exact congrArg (fun x : page n × Icc (0 : ℝ) 1 => (x.1 : ℂ)) e
  · exact absurd h.1 ht'.2.ne
  · exact absurd h.1 ht'.2.ne
  · exact absurd ((hr.isFixedIsotopy_isotopy.mem_innerPage_iff _ _).2 (hr.quad_mem k hz)) h.1

/-- The map of space by the page point of the straight point at a depth. -/
private theorem hasFDerivAt_pageMap {s : ℝ} {v : ℝ × ℝ × ℝ}
    (hv : straightPoint v ∈ straightDomain (centres W s)) :
    ∃ Q : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ,
      HasFDerivAt (fun u => toSpace (pagePoint W s (straightPoint u)) u.2.2) Q v ∧
        0 < det3 (Q (1, 0, 0)) (Q (0, 1, 0)) (Q (0, 0, 1)) := by
  let S : (ℝ × ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  let Tm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hS : ∀ u, S u = straightPoint u := fun u => Complex.ext (by simp [S, straightPoint])
    (by simp [S, straightPoint])
  set P := fderiv ℝ (pagePoint W s) (straightPoint v) with hP
  have hpp : HasFDerivAt (pagePoint W s) P (straightPoint v) :=
    ((Cell.contDiffAt_pagePoint (d := fun _ => s) (z := fun y => y) contDiffAt_const contDiffAt_id
      hv).differentiableAt (by simp)).hasFDerivAt
  have hz : HasFDerivAt (fun u => pagePoint W s (straightPoint u)) (P.comp S) v := by
    refine hpp.comp v (S.hasFDerivAt.congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun u => (hS u).symm
  refine ⟨(Complex.reCLM.comp (P.comp S)).prod ((Complex.imCLM.comp (P.comp S)).prod Tm),
    (Complex.reCLM.hasFDerivAt.comp v hz).prodMk
      ((Complex.imCLM.hasFDerivAt.comp v hz).prodMk Tm.hasFDerivAt), ?_⟩
  have h := Cell.det_fderiv_pagePoint_pos hv
  rw [← hP, Model.det_eq] at h
  have e₁ : S (1, 0, 0) = 1 := by rw [hS]; rfl
  have e₂ : S (0, 1, 0) = Complex.I := by rw [hS]; rfl
  simp [det3, Tm, e₁, e₂]
  linarith

open Classical in
/-- **The tetrahedron of a flip read on the moved page with a rising time as third coordinate** is,
with the sign of the flip, a local cycle of space reversed; it may be taken as small as wished. -/
theorem isLocalCycleAt_moved (k : Fin l.length) {y : stdSimplex ℝ (Fin 4)} (hy : ∀ i, 0 < y i)
    {c : stdSimplex ℝ (Fin 4) → Icc (0 : ℝ) 1}
    (hc : ∀ z, proj l[k.1].order (hr.ratios k) z ∈ innerSquare → ContinuousAt c z)
    (hmono : ∀ a b, proj l[k.1].order (hr.ratios k) a ∈ innerSquare →
      proj l[k.1].order (hr.ratios k) a = proj l[k.1].order (hr.ratios k) b →
        level l[k.1].order a < level l[k.1].order b → c a < c b)
    {V : Set (stdSimplex ℝ (Fin 4))} (hV : V ∈ 𝓝 y) :
    ∃ r₀ : unitInterval, 0 < (r₀ : ℝ) ∧ (∀ z, shrink y r₀ z ∈ V) ∧
      ∃ f : C(stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ),
        (∀ z, f z = toSpace (hr.isotopy (c (shrink y r₀ z),
            hr.quad k (proj l[k.1].order (hr.ratios k) (shrink y r₀ z))) : ℂ)
          (c (shrink y r₀ z))) ∧
        Manifold.IsLocalCycleAt reversedSpace (Finsupp.single (SingularSimplex.ofMap f)
            (if l[k.1].positive then (-1 : ℤ) else 1))
          (toSpace (hr.isotopy (c y, hr.quad k (proj l[k.1].order (hr.ratios k) y)) : ℂ)
            (c y)) := by
  set ρ := l[k.1].order
  set r := hr.ratios k
  set P : stdSimplex ℝ (Fin 4) → page n := fun z => hr.quad k (proj ρ r z) with hPdef
  set Ξ : stdSimplex ℝ (Fin 4) → ℝ × ℝ × ℝ := fun z => slot ρ (∑ i, z i • vertex i) with hΞdef
  set τ : stdSimplex ℝ (Fin 4) → ℝ := fun z => windowTime l.length k (Ξ z) with hτdef
  have hF : (0 : ℝ) < l.length := by exact_mod_cast k.pos
  have hk : (k.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast k.isLt
  have htk : ((k.1 : ℝ) + 1 / 2) / l.length ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by positivity) hF, (div_lt_one hF).2 (by linarith)⟩
  let tk : Icc (0 : ℝ) 1 := ⟨_, Ioo_subset_Icc_self htk⟩
  have hwin : |(l.length : ℝ) * tk - (k.1 + 1 / 2)| ≤ 1 / 10 := by
    show |(l.length : ℝ) * (((k.1 : ℝ) + 1 / 2) / l.length) - _| ≤ _
    rw [mul_div_cancel₀ _ hF.ne', sub_self, abs_zero]
    norm_num
  set s := hr.time tk
  obtain ⟨r₀, hr₀, hin⟩ := exists_shrink_mem (y := y) (inter_mem hV
    ((isOpen_innerSquare.preimage (continuous_proj ρ r)).mem_nhds
      (proj_mem_innerSquare_of_pos hy)))
  have hσ : ∀ z, proj ρ r (shrink y r₀ z) ∈ innerSquare := fun z => (hin z).2
  have hσy : shrink y r₀ y = y := stdSimplex.ext (funext fun i => by rw [shrink_apply]; ring)
  refine ⟨r₀, hr₀, fun z => (hin z).1, ?_⟩
  -- what is known along the fibres
  have hfib : ∀ {a b}, proj ρ r a ∈ innerSquare → P a = P b → proj ρ r a = proj ρ r b :=
    fun _ e => hr.quad_injective k e
  have hτmono : ∀ a b, proj ρ r a ∈ innerSquare → proj ρ r a = proj ρ r b →
      level ρ a < level ρ b → τ a < τ b := fun a b ha e hl => by
    obtain ⟨t, ht, hat⟩ := Cell.exists_along_of_level_lt ρ r ha e.symm hl
    have e' : (Ξ b).2.2 = (Ξ a).2.2 + t := by
      rw [hΞdef]
      simp only
      rw [← hat]
      simp [MoveBall.along]
    simp only [hτdef, windowTime, e', MoveBall.rate]
    exact div_lt_div_of_pos_right (by linarith) hF
  have hsame : ∀ u : unitInterval, ∀ a b, proj ρ r a ∈ innerSquare → P a = P b →
      (1 - (u : ℝ)) * c a + (u : ℝ) * τ a = (1 - (u : ℝ)) * c b + (u : ℝ) * τ b → a = b := by
    intro u a b ha e et
    have hp := hfib ha e
    refine eq_of_proj_eq ρ r a hp ha ?_
    rcases lt_trichotomy (level ρ a) (level ρ b) with hl | hl | hl
    · have h₁ : (c a : ℝ) < c b := hmono a b ha hp hl
      have h₂ := hτmono a b ha hp hl
      rcases u.2.1.eq_or_lt with h0 | h0 <;> nlinarith [u.2.2]
    · exact hl
    · have h₁ : (c b : ℝ) < c a := hmono b a (hp ▸ ha) hp.symm hl
      have h₂ := hτmono b a (hp ▸ ha) hp.symm hl
      rcases u.2.1.eq_or_lt with h0 | h0 <;> nlinarith [u.2.2]
  -- continuity
  have hPc : Continuous fun z => P (shrink y r₀ z) :=
    (hr.quad k).continuous.comp ((continuous_proj ρ r).comp (shrink y r₀).continuous)
  have hcc : Continuous fun z => c (shrink y r₀ z) := continuous_iff_continuousAt.2 fun z =>
    (hc _ (hσ z)).comp (shrink y r₀).continuous.continuousAt
  have hτc : Continuous τ := by
    have h := (Cell.contDiff_slot ρ).continuous.comp
      (f := fun z : stdSimplex ℝ (Fin 4) => ∑ i, z i • vertex i) (continuous_finsetSum _
        fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)
    exact (continuous_const.add (continuous_const.mul (h.snd.snd.div_const _))).div_const _
  -- the time of the isotopy goes to the middle of the window
  let mix : unitInterval × stdSimplex ℝ (Fin 4) → Icc (0 : ℝ) 1 := fun q =>
    ⟨(1 - (q.1 : ℝ)) * tk + (q.1 : ℝ) * c (shrink y r₀ q.2),
      convex_Icc (0 : ℝ) 1 tk.2 (c (shrink y r₀ q.2)).2 (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)⟩
  have hmixc : Continuous mix := by
    refine Continuous.subtype_mk ?_ _
    have h := continuous_subtype_val.comp (hcc.comp (continuous_snd (X := unitInterval)))
    have h' : Continuous fun q : unitInterval × stdSimplex ℝ (Fin 4) => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h').mul continuous_const).add (h'.mul h)
  have hto : ∀ {Z : Type} [TopologicalSpace Z] {t : Z → Icc (0 : ℝ) 1} {p : Z → page n}
      {u : Z → ℝ}, Continuous t → Continuous p → Continuous u →
        Continuous fun q => toSpace (hr.isotopy (t q, p q) : ℂ) (u q) := fun ht hp hu => by
    have h := continuous_subtype_val.comp ((map_continuous hr.isotopy).comp (ht.prodMk hp))
    exact (Complex.continuous_re.comp h).prodMk ((Complex.continuous_im.comp h).prodMk hu)
  let K₁ : C(unitInterval × stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ) :=
    ⟨fun q => toSpace (hr.isotopy (mix q, P (shrink y r₀ q.2)) : ℂ) (c (shrink y r₀ q.2)),
      hto hmixc (hPc.comp continuous_snd)
        (continuous_subtype_val.comp (hcc.comp continuous_snd))⟩
  let K₂ : C(unitInterval × stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ) :=
    ⟨fun q => toSpace (hr.isotopy (tk, P (shrink y r₀ q.2)) : ℂ)
      ((q.1 : ℝ) * c (shrink y r₀ q.2) + (1 - (q.1 : ℝ)) * τ (shrink y r₀ q.2)),
      hto continuous_const (hPc.comp continuous_snd)
        (((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (hcc.comp continuous_snd))).add
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (hτc.comp ((shrink y r₀).continuous.comp continuous_snd))))⟩
  let f : C(stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ) := ⟨fun w => K₁ (1, w), by fun_prop⟩
  let f₁ : C(stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ) := ⟨fun w => K₂ (1, w), by fun_prop⟩
  let f₀ : C(stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ) := ⟨fun w => K₂ (0, w), by fun_prop⟩
  have hmix1 : ∀ w, mix (1, w) = c (shrink y r₀ w) := fun w => Subtype.ext (by simp [mix])
  have hf : ∀ w, f w = toSpace (hr.isotopy (c (shrink y r₀ w), P (shrink y r₀ w)) : ℂ)
      (c (shrink y r₀ w)) := fun w => by simp [f, K₁, hmix1]
  refine ⟨f, hf, ?_⟩
  have hfy : f y = toSpace (hr.isotopy (c y, hr.quad k (proj ρ r y)) : ℂ) (c y) := by
    rw [hf, hσy]
  rw [← hfy]
  have hbdry : ∀ w : stdSimplex ℝ (Fin 4), (∃ i, w i = 0) → shrink y r₀ w ≠ y := fun w hw e => by
    obtain ⟨i, hi⟩ := hw
    rw [eq_of_shrink_eq hr₀ e] at hi
    exact (hy i).ne' hi
  have hboth : ∀ {a b : ℂ} {u v : ℝ}, toSpace a u = toSpace b v → a = b ∧ u = v :=
    fun e => ⟨Complex.ext (congrArg Prod.fst e) (congrArg (fun x => x.2.1) e),
      congrArg (fun x => x.2.2) e⟩
  refine isLocalCycleAt_of_homotopy_space K₁ (y := y) (fun u w hw e => hbdry w hw ?_) (f := f₁)
    (fun w => ?_) (fun w => rfl) ?_
  · obtain ⟨e₁, e₂⟩ := hboth e
    rw [hσy] at e₁ e₂
    have ec : c (shrink y r₀ w) = c y := Subtype.ext e₂
    have em : mix (u, w) = mix (u, y) := Subtype.ext (by simp [mix, ec, hσy])
    rw [em] at e₁
    refine hsame 0 _ _ (hσ w) ((hr.isFixedIsotopy_isotopy.bijective _).1 (Subtype.ext e₁)) ?_
    simp [ec]
  · have e : mix (0, w) = tk := Subtype.ext (by simp [mix])
    simp [K₁, K₂, f₁, e]
  refine isLocalCycleAt_of_homotopy_space K₂ (y := y) (fun u w hw e => hbdry w hw ?_) (f := f₀)
    (fun w => rfl) (fun w => rfl) ?_
  · obtain ⟨e₁, e₂⟩ := hboth e
    rw [hσy] at e₁ e₂
    refine hsame (unitInterval.symm u) _ _ (hσ w)
      ((hr.isFixedIsotopy_isotopy.bijective _).1 (Subtype.ext e₁)) ?_
    simpa [unitInterval.symm] using e₂
  -- the spider on the page at the depth of the flip
  set m : ℝ × ℝ × ℝ := ∑ i, y i • vertex i with hmdef
  set sp := spider (centres W s) l[k.1] id l.length k
  set σr : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v => (1 - (r₀ : ℝ)) • m + (r₀ : ℝ) • v
  set g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v =>
    toSpace (pagePoint W s (straightPoint (sp (σr v)))) (sp (σr v)).2.2
  set E : stdSimplex ℝ (Fin 4) → ℝ × ℝ × ℝ := fun z => ∑ i, z i • vertex i with hEdef
  have hbE : ∀ z : stdSimplex ℝ (Fin 4), bary (E z) = z := fun z =>
    DualModel.bary_combination _ (stdSimplex.sum_eq_one z)
  have hσr : ∀ z, σr (E z) = E (shrink y r₀ z) := fun z => by
    simp only [σr, hEdef, hmdef, shrink_apply, add_smul, mul_smul, Finset.sum_add_distrib,
      Finset.smul_sum]
  have hsp : ∀ z, sp (E z) =
      toSpace (∑ a, z (ρ a) • flipCorner (centres W s) l[k.1] a) (τ z) := fun z => by
    show toSpace (Cell.place _ (slot ρ (E z))) _ = _
    simp only [Cell.place, Cell.bary_slot, hbE]
    rfl
  have hval : ∀ z, g (E z) = f₀ z ∧ straightPoint (sp (σr (E z))) ∈
      straightDomain (centres W s) := fun z => by
    have h := isotopy_quad_eq_pagePoint hr k hwin htk (hσ z)
    have hst : ∀ (a : ℂ) (u : ℝ), straightPoint (toSpace a u) = a := fun _ _ => rfl
    simp only [g, hσr, hsp, hst]
    refine ⟨?_, h.1⟩
    show toSpace _ _ = toSpace _ (((0 : unitInterval) : ℝ) * c (shrink y r₀ z) +
      (1 - ((0 : unitInterval) : ℝ)) * τ (shrink y r₀ z))
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_mul, zero_add, sub_zero, one_mul]
    exact congrArg (toSpace · (τ (shrink y r₀ z))) h.2.symm
  have hsimp : ∀ v, bary v ∈ stdSimplex ℝ (Fin 4) → ∃ z, v = E z := fun v hv =>
    ⟨⟨bary v, hv⟩, (DualModel.sum_bary_smul_vertex v).symm⟩
  have hspd : ContDiff ℝ ∞ fun v => sp (σr v) :=
    (Cell.contDiff_spider _ _ contDiff_id _ _).comp (contDiff_const.add (contDiff_const_smul _))
  have hdiff : ∀ v, bary v ∈ stdSimplex ℝ (Fin 4) → DifferentiableAt ℝ g v := fun v hv => by
    obtain ⟨z, rfl⟩ := hsimp v hv
    obtain ⟨Q, hQ, -⟩ := hasFDerivAt_pageMap (hval z).2
    exact hQ.differentiableAt.comp (E z) (hspd.differentiable (by simp) _)
  have hmy : E y = m := rfl
  have hfy₀ : f₀ y = g m := ((hval y).1).symm
  rw [hfy₀]
  refine isLocalCycleAt_model (fun v hv => (hdiff v hv).continuousAt.continuousWithinAt)
    (fun i => by rw [← hmy, hbE]; exact hy i) (fun v hv e => ?_)
    (hdiff m (by rw [← hmy, hbE]; exact y.2)) ?_ f₀ fun z => (hval z).1.symm
  · obtain ⟨z, rfl⟩ := hsimp v hv
    rw [← hmy, (hval z).1, (hval y).1] at e
    obtain ⟨e₁, e₂⟩ := hboth e
    rw [hσy] at e₁ e₂
    have hw := hsame 1 _ _ (hσ z)
      ((hr.isFixedIsotopy_isotopy.bijective tk).1 (Subtype.ext e₁)) (by simpa using e₂)
    exact (congrArg E (eq_of_shrink_eq hr₀ hw)).trans hmy
  · obtain ⟨Q, hQ, hQpos⟩ := hasFDerivAt_pageMap (hval y).2
    have hσm : σr m = m := by simp only [σr]; module
    have hsd := (Cell.contDiff_spider (centres W s) l[k.1] contDiff_id l.length k).differentiable
      (by simp)
    have hσd : HasFDerivAt σr ((r₀ : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) m :=
      ((hasFDerivAt_id m).const_smul (r₀ : ℝ)).const_add _
    have hQ' : HasFDerivAt g (Q.comp ((fderiv ℝ sp m).comp
        ((r₀ : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)))) m := by
      have h₁ : HasFDerivAt (sp ∘ σr) ((fderiv ℝ sp m).comp
          ((r₀ : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))) m :=
        HasFDerivAt.comp m (hσm.symm ▸ (hsd m).hasFDerivAt) hσd
      exact HasFDerivAt.comp m (by rw [← hmy] at *; exact hQ) h₁
    rw [hQ'.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul]
    rw [show ∀ (a b d : ℝ × ℝ × ℝ) (t : ℝ), det3 (t • a) (t • b) (t • d) = t ^ 3 * det3 a b d from
        fun a b d t => by simp [det3]; ring, det3_map Q]
    have hstage : hr.time tk = hr.depth (k.1 + 1) := Stages.staircase_of_window k.isLt hwin
    have hneg := Cell.det3_spider_neg (c := centres W s) (hr.valid k.isLt)
      (by rw [show s = hr.depth (k.1 + 1) from hstage]; exact hr.isStage_end k.isLt.le)
      (F := l.length) k.pos k (S := id) (w := m) differentiableAt_id (by simp [det3])
    have h3 : (0 : ℝ) < (r₀ : ℝ) ^ 3 := pow_pos hr₀ 3
    have := mul_neg_of_pos_of_neg (mul_pos h3 hQpos) hneg
    linarith

/-- **The time may be changed over every point of the moved page**, keeping its order. -/
theorem isLocalCycleAt_retimed (k : Fin l.length) {y : stdSimplex ℝ (Fin 4)} (hy : ∀ i, 0 < y i)
    {c : stdSimplex ℝ (Fin 4) → Icc (0 : ℝ) 1}
    (hc : ∀ z, proj l[k.1].order (hr.ratios k) z ∈ innerSquare → ContinuousAt c z)
    (hmono : ∀ a b, proj l[k.1].order (hr.ratios k) a ∈ innerSquare →
      proj l[k.1].order (hr.ratios k) a = proj l[k.1].order (hr.ratios k) b →
        level l[k.1].order a < level l[k.1].order b → c a < c b)
    (S : C(page n × Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)) (hS : ∀ q, StrictMono fun t => S (q, t))
    {V : Set (stdSimplex ℝ (Fin 4))} (hV : V ∈ 𝓝 y) :
    ∃ r₀ : unitInterval, 0 < (r₀ : ℝ) ∧ (∀ z, shrink y r₀ z ∈ V) ∧
      ∃ f : C(stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ),
        (∀ z, f z = toSpace (hr.isotopy (c (shrink y r₀ z),
            hr.quad k (proj l[k.1].order (hr.ratios k) (shrink y r₀ z))) : ℂ)
          (S (hr.isotopy (c (shrink y r₀ z),
            hr.quad k (proj l[k.1].order (hr.ratios k) (shrink y r₀ z))), c (shrink y r₀ z)))) ∧
        Manifold.IsLocalCycleAt reversedSpace (Finsupp.single (SingularSimplex.ofMap f)
            (if l[k.1].positive then (-1 : ℤ) else 1))
          (toSpace (hr.isotopy (c y, hr.quad k (proj l[k.1].order (hr.ratios k) y)) : ℂ)
            (S (hr.isotopy (c y, hr.quad k (proj l[k.1].order (hr.ratios k) y)), c y))) := by
  set ρ := l[k.1].order
  set r := hr.ratios k
  obtain ⟨r₀, hr₀, hin, f₀, hf₀, h₀⟩ := isLocalCycleAt_moved hr k hy hc hmono (inter_mem hV
    ((isOpen_innerSquare.preimage (continuous_proj ρ r)).mem_nhds
      (proj_mem_innerSquare_of_pos hy)))
  refine ⟨r₀, hr₀, fun z => (hin z).1, ?_⟩
  have hσy : shrink y r₀ y = y := stdSimplex.ext (funext fun i => by rw [shrink_apply]; ring)
  set P : stdSimplex ℝ (Fin 4) → page n :=
    fun z => hr.isotopy (c (shrink y r₀ z), hr.quad k (proj ρ r (shrink y r₀ z))) with hP
  have hcc : Continuous fun z => c (shrink y r₀ z) := continuous_iff_continuousAt.2 fun z =>
    (hc _ (hin z).2).comp (shrink y r₀).continuous.continuousAt
  have hPc : Continuous P := (map_continuous hr.isotopy).comp (hcc.prodMk
    ((hr.quad k).continuous.comp ((continuous_proj ρ r).comp (shrink y r₀).continuous)))
  have hPq : Continuous fun q : unitInterval × stdSimplex ℝ (Fin 4) => (P q.2 : ℂ) :=
    continuous_subtype_val.comp (hPc.comp continuous_snd)
  let K : C(unitInterval × stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ) :=
    ⟨fun q => toSpace (P q.2 : ℂ) ((1 - (q.1 : ℝ)) * c (shrink y r₀ q.2) +
        (q.1 : ℝ) * S (P q.2, c (shrink y r₀ q.2))),
      (Complex.continuous_re.comp hPq).prodMk ((Complex.continuous_im.comp hPq).prodMk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (hcc.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
            ((map_continuous S).comp ((hPc.comp continuous_snd).prodMk
              (hcc.comp continuous_snd)))))))⟩
  let f : C(stdSimplex ℝ (Fin 4), ℝ × ℝ × ℝ) := ⟨fun w => K (1, w), by fun_prop⟩
  have hf : ∀ w, f w = toSpace (P w : ℂ) (S (P w, c (shrink y r₀ w))) := fun w => by
    show toSpace _ _ = _
    rw [show (((1 : unitInterval)) : ℝ) = 1 from rfl, sub_self, zero_mul, one_mul, zero_add]
  refine ⟨f, hf, ?_⟩
  have hfy : f y = toSpace (hr.isotopy (c y, hr.quad k (proj ρ r y)) : ℂ)
      (S (hr.isotopy (c y, hr.quad k (proj ρ r y)), c y)) := by
    rw [hf, hP]
    simp only [hσy]
  rw [← hfy]
  refine isLocalCycleAt_of_homotopy_space K (y := y) (f := f₀) (fun u w hw e => ?_) (fun w => ?_)
    (fun w => rfl) ?_
  · have e₁ : P w = P y := Subtype.ext (Complex.ext (congrArg Prod.fst e)
      (congrArg (fun x => x.2.1) e))
    have e₂ := congrArg (fun x => x.2.2) e
    change (1 - (u : ℝ)) * _ + (u : ℝ) * _ = (1 - (u : ℝ)) * _ + (u : ℝ) * _ at e₂
    dsimp only at e₂
    rw [e₁, hσy] at e₂
    have ec : c (shrink y r₀ w) = c y := by
      rcases lt_trichotomy (c (shrink y r₀ w)) (c y) with hl | hl | hl
      · have h₁ : (S (P y, c (shrink y r₀ w)) : ℝ) < S (P y, c y) := hS (P y) hl
        have h₂ : (c (shrink y r₀ w) : ℝ) < c y := hl
        rcases u.2.1.eq_or_lt with h0 | h0 <;> nlinarith [u.2.2]
      · exact hl
      · have h₁ : (S (P y, c y) : ℝ) < S (P y, c (shrink y r₀ w)) := hS (P y) hl
        have h₂ : (c y : ℝ) < c (shrink y r₀ w) := hl
        rcases u.2.1.eq_or_lt with h0 | h0 <;> nlinarith [u.2.2]
    simp only [hP, hσy, ec] at e₁
    have hp := hr.quad_injective k ((hr.isFixedIsotopy_isotopy.bijective _).1 e₁)
    have hw' : shrink y r₀ w = y := by
      refine eq_of_proj_eq ρ r _ hp (hin w).2 ?_
      rcases lt_trichotomy (level ρ (shrink y r₀ w)) (level ρ y) with hl | hl | hl
      · exact absurd ec (hmono _ _ (hin w).2 hp hl).ne
      · exact hl
      · exact absurd ec (hmono _ _ (proj_mem_innerSquare_of_pos hy) hp.symm hl).ne'
    obtain ⟨i, hi⟩ := hw
    rw [eq_of_shrink_eq hr₀ hw'] at hi
    exact (hy i).ne' hi
  · rw [hf₀]
    show toSpace _ _ = _
    rw [show (((0 : unitInterval)) : ℝ) = 0 from rfl, sub_zero, one_mul, zero_mul, add_zero]
  · rwa [hf₀, hσy]

end Moved

end FieldTheoryResults.CutOrientation

end
