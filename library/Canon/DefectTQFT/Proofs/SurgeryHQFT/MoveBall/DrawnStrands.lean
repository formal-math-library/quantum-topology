/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Legs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PieceFigure
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# The strands of a system in space, read by a map

In a system that is regular inside, read by a positive map of space, the leg to a free face is
followed up to a cut before its end and two legs across a common face make one curve.  These are
smooth framed curves, and their points are the points of the legs up to the cuts.

## Main definitions

* `DefectTQFT.TetraSystem.readStrand`, `DefectTQFT.TetraSystem.readFraming`: the framed curves.

## Main results

* `DefectTQFT.TetraSystem.readStrand_smooth`: they are smooth and nowhere tangent.
* `DefectTQFT.TetraSystem.exists_read_base`: their beginning at a coupon.
* `DefectTQFT.TetraSystem.exists_read_velocity`, `DefectTQFT.TetraSystem.read_crossing`: their
  velocities and framings at all points of legs and at the common faces.
* `DefectTQFT.TetraSystem.exists_readPoint`: their points.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open RibbonGraphB
open LatticeConjectures.Skein (IsPositiveMap)

noncomputable section

namespace DefectTQFT.TetraSystem

/-- A linear map of space with a nonzero determinant is injective. -/
theorem injective_of_det3_ne_zero (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    (h : det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) ≠ 0) : Injective L := by
  rcases h.lt_or_gt with hlt | hgt
  · have hinj := injective_of_det3_pos (-L) (by
      simp only [neg_apply, det3, Prod.fst_neg, Prod.snd_neg] at hlt ⊢
      linarith)
    exact fun u v e => hinj (by simp [e])
  · exact injective_of_det3_pos L hgt

/-- Two differentiable maps that agree along a line have the same derivative along it. -/
theorem fderiv_eq_of_line {G g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {w v p e : ℝ × ℝ × ℝ}
    (hG : DifferentiableAt ℝ G w) (hg : DifferentiableAt ℝ g p)
    (h : ∀ t : ℝ, G (w + t • v) = g (p + t • e)) : fderiv ℝ G w v = fderiv ℝ g p e := by
  have hline : ∀ x y : ℝ × ℝ × ℝ, HasDerivAt (fun t : ℝ => x + t • y) y 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have h₁ := hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline w v) (by simp)
  have h₂ := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline p e) (by simp)
  exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall h))

/-- A framed curve that is near `s` the image of a framed curve under a map of space is smooth
there, with the velocity and independence of that curve. -/
theorem germ_of_space {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {φ ν γ μ : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hF : ContDiffAt ℝ ∞ F (φ s))
    (hdet : det3 (fderiv ℝ F (φ s) (1, 0, 0)) (fderiv ℝ F (φ s) (0, 1, 0))
      (fderiv ℝ F (φ s) (0, 0, 1)) ≠ 0)
    (hφ : ContDiff ℝ ∞ φ) (hν : ContDiff ℝ ∞ ν)
    (hind : LinearIndependent ℝ ![deriv φ s, ν s])
    (hγ : γ =ᶠ[𝓝[Icc 0 1] s] fun u => F (φ u))
    (hμ : μ =ᶠ[𝓝[Icc 0 1] s] fun u => fderiv ℝ F (φ u) (ν u)) :
    ContDiffWithinAt ℝ ∞ γ (Icc 0 1) s ∧ ContDiffWithinAt ℝ ∞ μ (Icc 0 1) s ∧
      derivWithin γ (Icc 0 1) s = fderiv ℝ F (φ s) (deriv φ s) ∧
      LinearIndependent ℝ ![derivWithin γ (Icc 0 1) s, μ s] := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc zero_lt_one s hs
  have hv : derivWithin γ (Icc 0 1) s = fderiv ℝ F (φ s) (deriv φ s) := by
    rw [hγ.derivWithin_eq (hγ.self_of_nhdsWithin hs)]
    exact (((hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (hφ.differentiable (by simp) s).hasDerivAt).hasDerivWithinAt).derivWithin hu
  refine ⟨?_, ?_, hv, ?_⟩
  · exact ((hF.comp s hφ.contDiffAt).contDiffWithinAt).congr_of_eventuallyEq hγ
      (hγ.self_of_nhdsWithin hs)
  · refine (ContDiffAt.contDiffWithinAt ?_).congr_of_eventuallyEq hμ (hμ.self_of_nhdsWithin hs)
    exact ((hF.fderiv_right (m := ∞) (by simp)).comp s hφ.contDiffAt).clm_apply hν.contDiffAt
  · rw [hv, hμ.self_of_nhdsWithin hs]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact LinearIndependent.pair_iff.1 hind a b
      (injective_of_det3_ne_zero _ hdet (hab.trans (map_zero _).symm))

variable {K : Set (ℝ × ℝ × ℝ)} (T : TetraSystem K (Subtype.val ⁻¹' frontier K))
  (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (cut : Fin T.card × Fin 4 → ℝ)

/-- The parameter on the leg to a free face of the point `s` of its curve. -/
def freeParam (a : Fin T.card × Fin 4) (s : ℝ) : ℝ :=
  cut a * if T.outgoing a then s else 1 - s

/-- The curve through a face: the leg to a free face up to the cut, two legs at a common face. -/
def readStrand (a : Fin T.card × Fin 4) (s : ℝ) : ℝ × ℝ × ℝ :=
  (T.mate a).elim (f (T.spaceChart a.1 (DualModel.leg a.2 (T.freeParam cut a s)))) fun b =>
    if s ≤ 1 / 2 then f (T.spaceChart a.1 (DualModel.leg a.2 (2 * s)))
    else f (T.spaceChart b.1 (DualModel.leg b.2 (2 - 2 * s)))

/-- The framing of the curve through a face. -/
def readFraming (a : Fin T.card × Fin 4) (s : ℝ) : ℝ × ℝ × ℝ :=
  (T.mate a).elim (fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 (T.freeParam cut a s))
      (DualModel.legFraming a.2 (T.freeParam cut a s))) fun b =>
    if s < 1 / 2 then
      fderiv ℝ (f ∘ T.spaceChart a.1) (DualModel.leg a.2 (2 * s))
        (DualModel.legFraming a.2 (2 * s))
    else if s = 1 / 2 then fderiv ℝ (f ∘ T.spaceSew a b) 0 (1 / 2, 0, 0)
    else
      fderiv ℝ (f ∘ T.spaceChart b.1) (DualModel.leg b.2 (2 - 2 * s))
        (DualModel.legFraming b.2 (2 - 2 * s))

/-- The parameter on its curve of the point `u` of the leg to a face. -/
def readParam (c : Fin T.card × Fin 4) (u : ℝ) : ℝ :=
  (T.mate c).elim (if T.outgoing c then u / cut c else 1 - u / cut c) fun _ =>
    if T.outgoing c then u / 2 else 1 - u / 2

variable {T} {f} {cut}

theorem spaceChart_differentiable (hT : T.IsInnerRegular) (hf : IsPositiveMap f univ)
    {t : Fin T.card} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (f ∘ T.spaceChart t) p ∧
      0 < (if T.positive t then (1 : ℝ) else -1) *
        det3 (fderiv ℝ (f ∘ T.spaceChart t) p (1, 0, 0))
          (fderiv ℝ (f ∘ T.spaceChart t) p (0, 1, 0))
          (fderiv ℝ (f ∘ T.spaceChart t) p (0, 0, 1)) := by
  have hc := (hT.smooth_chart t p hp).self_of_nhds
  have hf' : ContDiffAt ℝ ∞ f (T.spaceChart t p) :=
    hf.contDiffOn.contDiffAt univ_mem
  refine ⟨hf'.comp p hc, ?_⟩
  rw [fderiv_comp p (hf'.differentiableAt (by simp)) (hc.differentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map, mul_left_comm]
  exact mul_pos (hf.det_pos _ trivial) (hT.det_chart t p hp)

theorem det3_chart_ne_zero (hT : T.IsInnerRegular) (hf : IsPositiveMap f univ)
    {t : Fin T.card} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1) :
    det3 (fderiv ℝ (f ∘ T.spaceChart t) p (1, 0, 0))
      (fderiv ℝ (f ∘ T.spaceChart t) p (0, 1, 0))
      (fderiv ℝ (f ∘ T.spaceChart t) p (0, 0, 1)) ≠ 0 :=
  right_ne_zero_of_mul (spaceChart_differentiable hT hf hp).2.ne'

theorem leg_mem_smoothSet (j : Fin 4) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    DualModel.leg j u ∈
      DualModel.square '' unitSquare ∪ ⋃ i, DualModel.leg i '' Ico (0 : ℝ) 1 :=
  Or.inr (mem_iUnion.2 ⟨j, u, hu, rfl⟩)

/-- Along a leg, run at a constant rate, the framed curve is smooth. -/
theorem germ_of_readLeg (hT : T.IsInnerRegular) (hf : IsPositiveMap f univ)
    (c : Fin T.card × Fin 4) {γ μ : ℝ → ℝ × ℝ × ℝ} {s k l : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hk : k ≠ 0) (hu : k * s + l ∈ Ico (0 : ℝ) 1)
    (hγ : γ =ᶠ[𝓝[Icc 0 1] s] fun u => f (T.spaceChart c.1 (DualModel.leg c.2 (k * u + l))))
    (hμ : μ =ᶠ[𝓝[Icc 0 1] s] fun u => fderiv ℝ (f ∘ T.spaceChart c.1)
      (DualModel.leg c.2 (k * u + l)) (DualModel.legFraming c.2 (k * u + l))) :
    ContDiffWithinAt ℝ ∞ γ (Icc 0 1) s ∧ ContDiffWithinAt ℝ ∞ μ (Icc 0 1) s ∧
      derivWithin γ (Icc 0 1) s = fderiv ℝ (f ∘ T.spaceChart c.1) (DualModel.leg c.2 (k * s + l))
        (k • deriv (DualModel.leg c.2) (k * s + l)) ∧
      LinearIndependent ℝ ![derivWithin γ (Icc 0 1) s, μ s] := by
  have haff : ContDiff ℝ ∞ fun u : ℝ => k * u + l := by fun_prop
  have hd : deriv (fun u => DualModel.leg c.2 (k * u + l)) s =
      k • deriv (DualModel.leg c.2) (k * s + l) :=
    (((DualModel.contDiff_leg c.2).differentiable (by simp) _).hasDerivAt.scomp s
      (by simpa using ((hasDerivAt_id s).const_mul k).add_const l)).deriv
  rw [← hd]
  refine germ_of_space (F := f ∘ T.spaceChart c.1)
    (φ := fun u => DualModel.leg c.2 (k * u + l)) hs
    (spaceChart_differentiable hT hf (leg_mem_smoothSet c.2 hu)).1
    (det3_chart_ne_zero hT hf (leg_mem_smoothSet c.2 hu))
    ((DualModel.contDiff_leg c.2).comp haff) ((DualModel.contDiff_legFraming c.2).comp haff) ?_
    hγ hμ
  rw [hd]
  have h := LinearIndependent.pair_iff.1
    (DualModel.linearIndependent_legFraming c.2 (Ico_subset_Icc_self hu))
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  rw [smul_smul] at hxy
  exact ⟨(mul_eq_zero.1 (h _ _ hxy).1).resolve_right hk, (h _ _ hxy).2⟩

/-- Near the face the framing of the leg moves the affine place on the face. -/
theorem inward_add_legFraming (j : Fin 4) {u : ℝ} (hu : 9 / 10 ≤ u) (t : ℝ) :
    DualModel.leg j u + t • DualModel.legFraming j u =
      inward j (t * (1 / 2)) 0 (17 / 20 * (1 - u)) := by
  rw [leg_eq_inward (by linarith), DualModel.legFraming_eq hu]
  fin_cases j <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [inward, DualModel.vertex, DualModel.firstVertex, DualModel.lastVertex, Fin.succAbove] <;>
    ring

/-- Across a common face the framed curve is the straight line of the sewn chart. -/
theorem eventually_readSew (hT : T.IsInnerRegular) (hf : IsPositiveMap f univ)
    {a b : Fin T.card × Fin 4} (h : T.mate a = some b) :
    T.readStrand f cut a =ᶠ[𝓝 (1 / 2)]
        (fun u => (f ∘ T.spaceSew a b) (0, 0, 17 / 10 * (u - 1 / 2))) ∧
      T.readFraming f cut a =ᶠ[𝓝 (1 / 2)] fun u =>
        fderiv ℝ (f ∘ T.spaceSew a b) (0, 0, 17 / 10 * (u - 1 / 2)) (1 / 2, 0, 0) := by
  have hline : Tendsto (fun u : ℝ => ((0, 0, 17 / 10 * (u - 1 / 2)) : ℝ × ℝ × ℝ)) (𝓝 (1 / 2))
      (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hnear : ∀ᶠ u : ℝ in 𝓝 (1 / 2), u ∈ Ioo (9 / 20 : ℝ) (11 / 20) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hzero : ∀ t : ℝ, ((0, 0, 0) : ℝ × ℝ × ℝ) + t • ((1 / 2, 0, 0) : ℝ × ℝ × ℝ) =
      (t * (1 / 2), 0, 0) := fun t => by simp
  refine ⟨?_, ?_⟩
  · filter_upwards [hnear] with u hu
    simp only [readStrand, h, Option.elim, comp_apply, spaceSew, sew]
    by_cases hu' : u ≤ 1 / 2
    · rw [if_pos hu', if_pos (by linarith), leg_eq_inward (by linarith [hu.1])]
      simp only [spaceChart]
      congr 4
      ring
    · rw [if_neg hu', if_neg (by linarith [not_le.1 hu']), leg_eq_inward (by linarith [hu.2])]
      simp only [spaceChart]
      congr 4
      ring
  · filter_upwards [hnear, hline.eventually (hT.smooth_sew a b h)] with u hu hsm
    have hF : DifferentiableAt ℝ (f ∘ T.spaceSew a b) (0, 0, 17 / 10 * (u - 1 / 2)) :=
      (((hf.contDiffOn.contDiffAt univ_mem).comp _ hsm).differentiableAt (by simp))
    have hline' : ∀ t : ℝ, ((0, 0, 17 / 10 * (u - 1 / 2)) : ℝ × ℝ × ℝ) +
        t • ((1 / 2, 0, 0) : ℝ × ℝ × ℝ) = (t * (1 / 2), 0, 17 / 10 * (u - 1 / 2)) := fun t => by
      simp
    simp only [readFraming, h, Option.elim]
    rcases lt_trichotomy u (1 / 2) with hlt | rfl | hgt
    · rw [if_pos hlt]
      refine (fderiv_eq_of_line hF ((spaceChart_differentiable hT hf (leg_mem_smoothSet a.2
        ⟨by linarith [hu.1], by linarith⟩)).1.differentiableAt (by simp)) fun t => ?_).symm
      rw [hline', inward_add_legFraming _ (by linarith [hu.1])]
      simp only [comp_apply, spaceSew, sew, spaceChart]
      rw [if_pos (by linarith)]
      congr 4
      ring
    · rw [if_neg (lt_irrefl _), if_pos rfl]
      simp only [sub_self, mul_zero]
      rfl
    · rw [if_neg (not_lt.2 hgt.le), if_neg hgt.ne']
      refine (fderiv_eq_of_line hF ((spaceChart_differentiable hT hf (leg_mem_smoothSet b.2
        ⟨by linarith [hu.2], by linarith⟩)).1.differentiableAt (by simp)) fun t => ?_).symm
      rw [hline', inward_add_legFraming _ (by linarith [hu.2])]
      simp only [comp_apply, spaceSew, sew, spaceChart]
      rw [if_neg (by linarith)]
      congr 4
      ring

theorem freeParam_eq (a : Fin T.card × Fin 4) :
    ∃ k l : ℝ, ∀ s, T.freeParam cut a s = k * s + l ∧ (0 < cut a → k ≠ 0) := by
  cases ho : T.outgoing a
  · exact ⟨-cut a, cut a, fun s => ⟨by simp [freeParam, ho]; ring, fun h => by linarith⟩⟩
  · exact ⟨cut a, 0, fun s => ⟨by simp [freeParam, ho], fun h => h.ne'⟩⟩

theorem freeParam_mem {a : Fin T.card × Fin 4} (hc : cut a ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    T.freeParam cut a s ∈ Icc 0 (cut a) ∧ T.freeParam cut a s ∈ Ico (0 : ℝ) 1 := by
  have h : (if T.outgoing a then s else 1 - s) ∈ Icc (0 : ℝ) 1 := by
    split <;> constructor <;> linarith [hs.1, hs.2]
  have h₁ := mul_nonneg hc.1.le h.1
  have h₂ := mul_le_of_le_one_right hc.1.le h.2
  exact ⟨⟨h₁, h₂⟩, h₁, h₂.trans_lt hc.2⟩

/-- **The curves are smooth and their framings are nowhere tangent to them.** -/
theorem readStrand_smooth (hT : T.IsInnerRegular) (hf : IsPositiveMap f univ)
    (hcut : ∀ a, T.mate a = none → cut a ∈ Ioo (0 : ℝ) 1) (a : Fin T.card × Fin 4) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ContDiffWithinAt ℝ ∞ (T.readStrand f cut a) (Icc 0 1) s ∧
      ContDiffWithinAt ℝ ∞ (T.readFraming f cut a) (Icc 0 1) s ∧
      LinearIndependent ℝ ![derivWithin (T.readStrand f cut a) (Icc 0 1) s,
        T.readFraming f cut a s] := by
  cases hm : T.mate a with
  | none =>
    obtain ⟨k, l, hkl⟩ := freeParam_eq (cut := cut) a
    have hu := (freeParam_mem (hcut a hm) hs).2
    rw [(hkl s).1] at hu
    obtain ⟨h₁, h₂, -, h₄⟩ := germ_of_readLeg hT hf a hs ((hkl s).2 (hcut a hm).1) hu
      (γ := T.readStrand f cut a) (μ := T.readFraming f cut a)
      (Eventually.of_forall fun u => by simp [readStrand, hm, (hkl u).1])
      (Eventually.of_forall fun u => by simp [readFraming, hm, (hkl u).1])
    exact ⟨h₁, h₂, h₄⟩
  | some b =>
    rcases lt_trichotomy s (1 / 2) with hlt | rfl | hgt
    · have hev : ∀ᶠ u in 𝓝[Icc 0 1] s, u < 1 / 2 :=
        mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hlt)
      obtain ⟨h₁, h₂, -, h₄⟩ := germ_of_readLeg hT hf a hs two_ne_zero (l := 0)
        ⟨by linarith [hs.1], by linarith⟩
        (γ := T.readStrand f cut a) (μ := T.readFraming f cut a)
        (hev.mono fun u hu => by
          simp only [readStrand, hm, Option.elim, if_pos hu.le, add_zero])
        (hev.mono fun u hu => by simp only [readFraming, hm, Option.elim, if_pos hu, add_zero])
      exact ⟨h₁, h₂, h₄⟩
    · obtain ⟨hev₁, hev₂⟩ := eventually_readSew (cut := cut) hT hf hm
      set φ : ℝ → ℝ × ℝ × ℝ := fun u => (0, 0, 17 / 10 * (u - 1 / 2)) with hφ
      have hφ₀ : φ (1 / 2) = 0 := by simp [hφ]
      have hd : deriv φ (1 / 2) = ((0 : ℝ), (0 : ℝ), (17 / 10 : ℝ)) := by
        refine HasDerivAt.deriv ?_
        simpa [hφ] using (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).prodMk
          ((hasDerivAt_const _ (0 : ℝ)).prodMk
            (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul (17 / 10 : ℝ)))
      have hsew := (hT.smooth_sew a b hm).self_of_nhds
      have hf0 : ContDiffAt ℝ ∞ f (T.spaceSew a b 0) := hf.contDiffOn.contDiffAt univ_mem
      obtain ⟨h₁, h₂, -, h₄⟩ := germ_of_space (F := f ∘ T.spaceSew a b) (φ := φ)
        (ν := fun _ => ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ))) hs (hφ₀.symm ▸ hf0.comp 0 hsew)
        (by
          rw [hφ₀, fderiv_comp 0 (hf0.differentiableAt (by simp))
            (hsew.differentiableAt (by simp))]
          simp only [ContinuousLinearMap.comp_apply]
          rw [det3_map]
          exact mul_ne_zero (hf.det_pos _ trivial).ne' (hT.det_sew a b hm))
        (by simp only [hφ]; fun_prop) contDiff_const
        (by
          rw [hd]
          refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
          simp at hxy
          exact ⟨hxy.2, hxy.1⟩)
        (hev₁.filter_mono nhdsWithin_le_nhds) (hev₂.filter_mono nhdsWithin_le_nhds)
      exact ⟨h₁, h₂, h₄⟩
    · have hev : ∀ᶠ u in 𝓝[Icc 0 1] s, 1 / 2 < u :=
        mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds hgt)
      obtain ⟨h₁, h₂, -, h₄⟩ := germ_of_readLeg hT hf b hs (k := -2) (l := 2) (by norm_num)
        ⟨by linarith [hs.2], by linarith⟩
        (γ := T.readStrand f cut a) (μ := T.readFraming f cut a)
        (hev.mono fun u hu => by
          simp only [readStrand, hm, Option.elim, if_neg (not_le.2 hu)]
          ring_nf)
        (hev.mono fun u hu => by
          simp only [readFraming, hm, Option.elim, if_neg (not_lt.2 hu.le), if_neg hu.ne']
          ring_nf)
      exact ⟨h₁, h₂, h₄⟩

theorem arcOf_eq_of_mate {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
    {a b : Fin T.card × Fin 4} (h : T.mate a = some b) : T.arcOf a = T.arcOf b := by
  have ho := T.outgoing_mate h
  cases hb : T.outgoing b <;> simp [hb] at ho
  · have hnb : ¬ T.IsArc b := by simp [IsArc, hb, T.mate_symm a b h]
    exact Subtype.ext (by
      rw [T.arcOf_val_of_not hnb (T.mate_symm a b h), T.arcOf_of_isArc (Or.inl ho)])
  · have hna : ¬ T.IsArc a := by simp [IsArc, ho, h]
    exact Subtype.ext (by rw [T.arcOf_val_of_not hna h, T.arcOf_of_isArc (Or.inl hb)])

/-- **The points of a curve are points of legs up to the cuts.** -/
theorem exists_readPoint (hcut : ∀ a, T.mate a = none → cut a ∈ Ioo (0 : ℝ) 1)
    {a : Fin T.card × Fin 4} (ha : T.IsArc a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ c u, u ∈ Icc (0 : ℝ) 1 ∧ (T.mate c = none → u ≤ cut c) ∧
      T.readStrand f cut a s = f (T.spaceChart c.1 (DualModel.leg c.2 u)) ∧
      T.arcOf c = ⟨a, ha⟩ ∧ s = T.readParam cut c u := by
  cases hm : T.mate a with
  | none =>
    obtain ⟨h₁, h₂⟩ := freeParam_mem (hcut a hm) hs
    refine ⟨a, T.freeParam cut a s, Ico_subset_Icc_self h₂, fun _ => h₁.2, by simp [readStrand, hm],
      T.arcOf_of_isArc ha, ?_⟩
    have hne := (hcut a hm).1.ne'
    simp only [readParam, hm, Option.elim, freeParam]
    split <;> field_simp
    ring
  | some b =>
    have ho : T.outgoing a = true := ha.resolve_right (by simp [hm])
    by_cases hs' : s ≤ 1 / 2
    · refine ⟨a, 2 * s, ⟨by linarith [hs.1], by linarith⟩, by simp [hm], ?_,
        T.arcOf_of_isArc ha, ?_⟩
      · simp only [readStrand, hm, Option.elim, if_pos hs']
      · simp [readParam, hm, ho]
    · refine ⟨b, 2 - 2 * s, ⟨by linarith [hs.2], by linarith⟩, by simp [T.mate_symm a b hm], ?_,
        ?_, ?_⟩
      · simp only [readStrand, hm, Option.elim, if_neg hs']
      · rw [← arcOf_eq_of_mate hm, T.arcOf_of_isArc ha]
      · have hb : T.outgoing b = false := by simpa [ho] using T.outgoing_mate hm
        simp only [readParam, T.mate_symm a b hm, Option.elim, hb, Bool.false_eq_true, if_false]
        ring

/-- **Near the point of a leg a curve is the leg, run at a constant rate.** -/
theorem eventually_readLeg (hcut : ∀ a, T.mate a = none → cut a ∈ Ioo (0 : ℝ) 1)
    (c : Fin T.card × Fin 4) : ∃ k l : ℝ, 0 < k * outward (T.outgoing c) ∧
      ∀ u ∈ Ico (0 : ℝ) 1, (T.mate c = none → u ≤ cut c) →
        T.readParam cut c u ∈ Icc (0 : ℝ) 1 ∧ k * T.readParam cut c u + l = u ∧
        ∀ᶠ s in 𝓝[Icc 0 1] T.readParam cut c u,
          T.readStrand f cut (T.arcOf c).1 s =
              f (T.spaceChart c.1 (DualModel.leg c.2 (k * s + l))) ∧
            T.readFraming f cut (T.arcOf c).1 s = fderiv ℝ (f ∘ T.spaceChart c.1)
              (DualModel.leg c.2 (k * s + l)) (DualModel.legFraming c.2 (k * s + l)) := by
  cases hm : T.mate c with
  | none =>
    obtain ⟨h₀, h₁⟩ := hcut c hm
    refine ⟨cut c * outward (T.outgoing c), if T.outgoing c then 0 else cut c, ?_,
      fun u hu hle => ?_⟩
    · rw [mul_assoc]
      refine mul_pos h₀ ?_
      cases T.outgoing c <;> simp [outward]
    · have hq : u / cut c ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu.1 h₀.le, (div_le_one h₀).2 (hle rfl)⟩
      have hfree : ∀ s, T.freeParam cut c s =
          cut c * outward (T.outgoing c) * s + if T.outgoing c then 0 else cut c := fun s => by
        cases ho : T.outgoing c <;> simp [freeParam, ho, outward]
        ring
      refine ⟨?_, ?_, Eventually.of_forall fun s => ?_⟩
      · simp only [readParam, hm, Option.elim]
        split
        · exact hq
        · constructor <;> linarith [hq.1, hq.2]
      · simp only [readParam, hm, Option.elim]
        cases T.outgoing c <;> simp [outward] <;> field_simp
        ring
      · rw [T.arcOf_of_isArc (Or.inr hm), ← hfree]
        simp [readStrand, readFraming, hm]
  | some d =>
    cases ho : T.outgoing c
    · refine ⟨-2, 2, by simp [outward], fun u hu _ => ?_⟩
      have hp : T.readParam cut c u = 1 - u / 2 := by simp [readParam, hm, ho]
      have hev : ∀ᶠ s in 𝓝[Icc 0 1] T.readParam cut c u, 1 / 2 < s :=
        mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds (by rw [hp]; linarith [hu.2]))
      refine ⟨?_, by rw [hp]; ring, hev.mono fun s hs => ?_⟩
      · rw [hp]
        constructor <;> linarith [hu.1, hu.2]
      · rw [T.arcOf_val_of_not (by simp [IsArc, ho, hm]) hm,
          show -2 * s + 2 = 2 - 2 * s by ring]
        simp only [readStrand, readFraming, T.mate_symm c d hm, Option.elim, if_neg (not_le.2 hs),
          if_neg (not_lt.2 hs.le), if_neg hs.ne', and_self]
    · refine ⟨2, 0, by simp [outward], fun u hu _ => ?_⟩
      have hp : T.readParam cut c u = u / 2 := by simp [readParam, hm, ho]
      have hev : ∀ᶠ s in 𝓝[Icc 0 1] T.readParam cut c u, s < 1 / 2 :=
        mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (by rw [hp]; linarith [hu.2]))
      refine ⟨?_, by rw [hp]; ring, hev.mono fun s hs => ?_⟩
      · rw [hp]
        constructor <;> linarith [hu.1, hu.2]
      · rw [T.arcOf_of_isArc (Or.inl ho), add_zero]
        simp only [readStrand, readFraming, hm, Option.elim, if_pos hs.le, if_pos hs, and_self]

/-- **At the point of a leg a curve has its velocity, up to the rate, and its framing.** -/
theorem exists_read_velocity (hT : T.IsInnerRegular) (hf : IsPositiveMap f univ)
    (hcut : ∀ a, T.mate a = none → cut a ∈ Ioo (0 : ℝ) 1) (c : Fin T.card × Fin 4) :
    ∃ k : ℝ, 0 < k * outward (T.outgoing c) ∧
      ∀ u ∈ Ico (0 : ℝ) 1, (T.mate c = none → u ≤ cut c) →
        T.readParam cut c u ∈ Icc (0 : ℝ) 1 ∧
        T.readStrand f cut (T.arcOf c).1 (T.readParam cut c u) =
            f (T.spaceChart c.1 (DualModel.leg c.2 u)) ∧
          derivWithin (T.readStrand f cut (T.arcOf c).1) (Icc 0 1) (T.readParam cut c u) =
            fderiv ℝ (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)
              (k • deriv (DualModel.leg c.2) u) ∧
          T.readFraming f cut (T.arcOf c).1 (T.readParam cut c u) =
            fderiv ℝ (f ∘ T.spaceChart c.1) (DualModel.leg c.2 u)
              (DualModel.legFraming c.2 u) := by
  obtain ⟨k, l, hk, h⟩ := eventually_readLeg (f := f) hcut c
  refine ⟨k, hk, fun u hu hle => ?_⟩
  obtain ⟨hs, hz, hev⟩ := h u hu hle
  have hk' : k ≠ 0 := fun e => by simp [e] at hk
  obtain ⟨-, -, h₃, -⟩ := germ_of_readLeg hT hf c hs hk' (l := l) (hz.symm ▸ hu)
    (hev.mono fun s hs => hs.1) (hev.mono fun s hs => hs.2)
  obtain ⟨h₁, h₂⟩ := hev.self_of_nhdsWithin hs
  rw [hz] at h₁ h₂ h₃
  exact ⟨hs, h₁, h₃, h₂⟩

/-- **At a common face a curve has the velocity and framing of the sewn chart.** -/
theorem read_crossing (hT : T.IsInnerRegular) (hf : IsPositiveMap f univ)
    {a b : Fin T.card × Fin 4} (h : T.mate a = some b) :
    T.readStrand f cut a (1 / 2) = f (T.spaceSew a b 0) ∧
      derivWithin (T.readStrand f cut a) (Icc 0 1) (1 / 2) =
        (17 / 10 : ℝ) • fderiv ℝ (f ∘ T.spaceSew a b) 0 (0, 0, 1) ∧
      T.readFraming f cut a (1 / 2) =
        (1 / 2 : ℝ) • fderiv ℝ (f ∘ T.spaceSew a b) 0 (1, 0, 0) := by
  obtain ⟨h₁, h₂⟩ := eventually_readSew (cut := cut) hT hf h
  set φ : ℝ → ℝ × ℝ × ℝ := fun u => (0, 0, 17 / 10 * (u - 1 / 2)) with hφ
  have hφ₀ : φ (1 / 2) = 0 := by simp [hφ]
  have hd : HasDerivAt φ ((17 / 10 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) (1 / 2) := by
    simpa [hφ] using (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).prodMk
      ((hasDerivAt_const _ (0 : ℝ)).prodMk
        (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul (17 / 10 : ℝ)))
  have hG : DifferentiableAt ℝ (f ∘ T.spaceSew a b) 0 :=
    ((hf.contDiffOn.contDiffAt univ_mem).comp 0
      (hT.smooth_sew a b h).self_of_nhds).differentiableAt (by simp)
  have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨h₁.self_of_nhds.trans (congrArg (f ∘ T.spaceSew a b) hφ₀), ?_, ?_⟩
  · rw [← map_smul, (h₁.filter_mono nhdsWithin_le_nhds).derivWithin_eq h₁.self_of_nhds]
    exact ((hG.hasFDerivAt.comp_hasDerivAt_of_eq (1 / 2 : ℝ) hd
      hφ₀.symm).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one _ hs)
  · rw [h₂.self_of_nhds, ← map_smul]
    simp
    rfl

/-- **At its coupon a curve leaves as the leg does.** -/
theorem exists_read_base (hT : T.IsInnerRegular) (hf : IsPositiveMap f univ)
    (hcut : ∀ a, T.mate a = none → cut a ∈ Ioo (0 : ℝ) 1) (c : Fin T.card × Fin 4) :
    ∃ m : ℝ, 0 < m ∧
      T.readStrand f cut (T.arcOf c).1 (level (!T.outgoing c)) =
        f (T.spaceChart c.1 (DualModel.leg c.2 0)) ∧
      derivWithin (T.readStrand f cut (T.arcOf c).1) (Icc 0 1) (level (!T.outgoing c)) =
        fderiv ℝ (f ∘ T.spaceChart c.1) (DualModel.leg c.2 0)
          ((m * -outward (!T.outgoing c)) • deriv (DualModel.leg c.2) 0) ∧
      T.readFraming f cut (T.arcOf c).1 (level (!T.outgoing c)) =
        fderiv ℝ (f ∘ T.spaceChart c.1) (DualModel.leg c.2 0) (DualModel.legFraming c.2 0) := by
  obtain ⟨k, hk, h⟩ := exists_read_velocity hT hf hcut c
  obtain ⟨-, h₁, h₂, h₃⟩ := h 0 ⟨le_rfl, zero_lt_one⟩ fun hm => (hcut c hm).1.le
  have hp : T.readParam cut c 0 = level (!T.outgoing c) := by
    cases hm : T.mate c <;> cases ho : T.outgoing c <;> simp [readParam, hm, ho, level]
  rw [hp] at h₁ h₂ h₃
  refine ⟨k * outward (T.outgoing c), hk, h₁, ?_, h₃⟩
  rw [h₂]
  congr 2
  cases T.outgoing c <;> simp [outward]

end DefectTQFT.TetraSystem

end
