/-
The curves of a simple multicurve read on a model of the surface.
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.CollectionCurves
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Irreducible
import Canon.Export.Skein.SimpleDiagramTangle
import Canon.Lemmas.Export.Skein.DiagramCurves
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Other.Proofs.Lemmas.Skein.TangleMap
import Canon.Skein.SimpleMulticurveClass

/-!
# Simple multicurves on a model

A simple multicurve whose arcs leave the boundary transversely and whose other points are in the
interior becomes, pulled back by a diffeomorphism from a marked surface, an irreducible diagram.

## Main definitions

* `Export.pulledDiagram`: the diagram.

## Main results

* `Export.isIrreducible_pulledDiagram`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Export

open _root_.Skein _root_.Skein.HomotopicMulticurves

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}

variable {M : Canon.MarkedSurface} {n : ℕ}
  {c : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ}

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
open Canon.MarkedSurface in
/-- The parameters of a pulled back curve. -/
lemma paramDomain_eq_domain (l : Bool) : paramDomain (!l) = MarkedCurve.domain l := by
  cases l <;> simp [paramDomain, MarkedCurve.domain]

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
open Canon.MarkedSurface in
/-- The inner parameters of a pulled back curve. -/
lemma mem_innerDomain_iff {l : Bool} {t : ℝ} :
    t ∈ innerDomain (!l) ↔ l = true ∨ t ∈ Ioo (0 : ℝ) 1 := by
  cases l <;> simp [innerDomain]

section

variable (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)

open Canon.MarkedSurface in
/-- The velocity of a pulled back curve. -/
lemma curveVelocityWithin_symm_comp (i : Fin n) {t : ℝ}
    (ht : t ∈ paramDomain (!(c i).loop)) :
    curveVelocityWithin M (!(c i).loop) (Φ.symm ∘ (c i).toFun) t =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ.symm ((c i).toFun t)
        (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (c i).toFun (MarkedCurve.domain (c i).loop) t (1 : ℝ)) := by
  rw [curveVelocityWithin, paramDomain_eq_domain] at *
  refine (DFunLike.congr_fun (mfderiv_comp_mfderivWithin t (Φ.symm.mdifferentiable (by simp) _)
    (((c i).2.2.2.1 t ht).mdifferentiableWithinAt (by simp)) ?_) (1 : ℝ)).trans rfl
  · refine UniqueDiffWithinAt.uniqueMDiffWithinAt ?_
    show UniqueDiffWithinAt ℝ (MarkedCurve.domain (c i).loop) t
    cases hl : (c i).loop <;> simp only [hl, MarkedCurve.domain, Bool.false_eq_true, if_false,
      if_true] at ht ⊢
    · exact uniqueDiffOn_Icc zero_lt_one t ht
    · exact uniqueDiffWithinAt_univ

open Canon.MarkedSurface in
/-- The end velocity of a pulled back arc is the pushed outward vector. -/
lemma endVelocity_symm_comp {i : Fin n} (hi : (c i).loop = false) (b : Bool) :
    endVelocity M (Φ.symm ∘ (c i).toFun) b =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ.symm ((c i).toFun (endParam b)) ((c i).outward (endParam b)) := by
  have hd : paramDomain (!(c i).loop) = paramDomain true := by rw [hi]; rfl
  have h := curveVelocityWithin_symm_comp Φ i (t := endParam b)
    (by rw [hd]; cases b <;> simp [paramDomain, endParam])
  rw [hi, Bool.not_false] at h
  rw [endVelocity, h]
  cases b
  · rw [show (c i).outward (endParam false) = mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (c i).toFun
      (MarkedCurve.domain (c i).loop) (endParam false) (1 : ℝ) from if_neg zero_ne_one, hi]
    exact one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))
  · rw [show (c i).outward (endParam true) = -mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (c i).toFun
      (MarkedCurve.domain (c i).loop) (endParam true) (1 : ℝ) from if_pos rfl, hi]
    exact (neg_one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).trans (map_neg _ _).symm

variable (himg : Φ '' (M.punctured : Set M.carrier) = U) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
  (hc : IsDiagramCurves c)

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
omit [IsManifold (𝓡∂ 2) ∞ S] in
include himg in
/-- A point is marked exactly when it is outside the open part. -/
lemma symm_notMem_marked_iff {x : S} : Φ.symm x ∉ M.marked ↔ x ∈ (U : Set S) := by
  constructor
  · intro h
    exact himg ▸ ⟨Φ.symm x, h, Φ.apply_symm_apply x⟩
  · intro hx hm
    rw [← himg] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hy (by rwa [Φ.symm_apply_apply] at hm)

include himg hb hc in
open Canon.MarkedSurface in
/-- The pulled back curves are a transverse multicurve. -/
lemma isTransverseMulticurve_symm_comp :
    Canon.MarkedSurface.IsTransverseMulticurve M (fun i => !(c i).loop)
      fun i => Φ.symm ∘ (c i).toFun := by
  have hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ.symm x) := fun x =>
    (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hcross : ∀ i j, ∀ s ∈ innerDomain (!(c i).loop), ∀ t ∈ innerDomain (!(c j).loop),
      (Φ.symm ∘ (c i).toFun) s = (Φ.symm ∘ (c j).toFun) t → i = j ∧ ∃ k : ℤ, t = s + k :=
    fun i j s hs t ht e => hc.eq_and_period (mem_innerDomain_iff.1 hs) (mem_innerDomain_iff.1 ht)
      (Φ.symm.injective e)
  have hend : ∀ i, (c i).loop = false → ∀ b, (c i).toFun (endParam b) ∈ (U : Set S)ᶜ := by
    intro i hi b
    cases b
    exacts [((c i).2.2.2.2.2.1 hi).1, ((c i).2.2.2.2.2.1 hi).2]
  refine ⟨fun i hi t => ?_, fun i => ?_, fun i t ht => ?_, fun i hi b => ?_, fun i t ht => ?_,
    fun i j s hs t ht e hne => absurd (hcross i j s hs t ht e) hne,
    fun i j k r hr s hs t ht e _ => .inl (hcross i j r hr s hs e),
    fun i j hi hj a b e hne r hr he => ?_⟩
  · have hl : (c i).loop = true := by simpa using hi
    exact congrArg Φ.symm ((c i).2.1 hl t)
  · rw [paramDomain_eq_domain]
    exact Φ.symm.contMDiff.comp_contMDiffOn (c i).2.2.2.1
  · rw [curveVelocityWithin_symm_comp Φ i ht]
    intro h0
    rw [paramDomain_eq_domain] at ht
    refine (c i).2.2.2.2.1 t ht ?_
    have h1 := (hbij _).1 (h0.trans (map_zero _).symm)
    exact ContinuousLinearMap.ext_ring h1
  · obtain hi : (c i).loop = false := by simpa using hi
    refine ⟨?_, fun _ => ?_⟩
    · by_contra h
      exact hend i hi b ((symm_notMem_marked_iff Φ himg).1 h)
    rw [endVelocity_symm_comp Φ hi b]
    set p := (c i).toFun (endParam b)
    have hv : ((c i).outward (endParam b) : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 :=
      hc.transverse i hi _ (by cases b <;> simp [endParam])
    have hpb : (𝓡∂ 2).IsBoundaryPoint p := hb (hend i hi b)
    have key : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 < 0 →
        (@id (EuclideanSpace ℝ (Fin 2)) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ.symm p v)) 0 < 0 := fun v hv =>
      ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1
        (((Manifold.isOutwardPointing_iff_apply_zero_neg p v).2 ⟨hpb, hv⟩).map_mfderiv
          (Φ.symm.mdifferentiable (by simp) p) (hbij p)
          ((Canon.Skein.isBoundaryPoint_diffeomorph Φ.symm p).2 hpb))).2
    rcases hv.lt_or_gt with h | h
    · exact (key _ h).ne
    · have h' := key (-(c i).outward (endParam b) : EuclideanSpace ℝ (Fin 2))
        (by simp only [PiLp.neg_apply]; linarith)
      erw [map_neg] at h'
      intro h0
      rw [show @id (EuclideanSpace ℝ (Fin 2)) (-(mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ.symm p
        ((c i).outward (endParam b)))) 0 = -(@id (EuclideanSpace ℝ (Fin 2))
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ.symm p ((c i).outward (endParam b))) 0) from rfl] at h'
      exact absurd h' (by rw [show @id (EuclideanSpace ℝ (Fin 2))
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ.symm p ((c i).outward (endParam b))) 0 = 0 from h0]; simp)
  · rw [mem_innerDomain_iff] at ht
    refine ⟨?_, (symm_notMem_marked_iff Φ himg).2 ?_⟩
    · rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun h => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hc.interior i t ht)
        ((Canon.Skein.isBoundaryPoint_diffeomorph Φ.symm _).1 h)
    · exact notMem_compl_iff.1 ((c i).2.2.2.2.2.2 t ht)
  · obtain hi : (c i).loop = false := by simpa using hi
    obtain hj : (c j).loop = false := by simpa using hj
    have e' : (c i).toFun (endParam a) = (c j).toFun (endParam b) := Φ.symm.injective e
    obtain ⟨x, y, hx, hy, hxy⟩ := IsDiagramCurves.exists_members (c := c) i j
    have hpar : ∀ (d : Bool), endParam d ∈ Icc (0 : ℝ) 1 := fun d => by
      cases d <;> simp [endParam]
    have hne' : ((x, endParam a) : _ × ℝ) ≠ (y, endParam b) := fun h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact hne ⟨hxy h1, by cases a <;> cases b <;> simp [endParam] at h2 ⊢⟩
    refine ((hc.simple.1 ((c i).toFun (endParam a))).1 _
      ⟨by rw [show x.1 = c i from hx, hi]; simpa [MarkedCurve.params] using hpar a,
        by rw [show x.1 = c i from hx]⟩ _
      ⟨by rw [show y.1 = c j from hy, hj]; simpa [MarkedCurve.params] using hpar b,
        by rw [show y.1 = c j from hy]; exact e'.symm⟩ hne').1 (hend i hi a) ?_
    rw [endVelocity_symm_comp Φ hi a, endVelocity_symm_comp Φ hj b, ← e'] at he
    erw [← map_smul] at he
    rw [show x.1 = c i from hx, show y.1 = c j from hy, (hbij _).1 he]
    exact SameRay.sameRay_pos_smul_left _ hr

/-- **The curves pulled back to the model, as a diagram.** -/
def pulledDiagram : Canon.MarkedSurface.CurveDiagram M where
  numCurves := n
  isArc i := !(c i).loop
  curve i := Φ.symm ∘ (c i).toFun
  isTransverse := isTransverseMulticurve_symm_comp Φ himg hb hc

open Canon.MarkedSurface in
/-- **The pulled back diagram is irreducible.** -/
theorem isIrreducible_pulledDiagram [T2Space S] : (pulledDiagram Φ himg hb hc).IsIrreducible := by
  have hcross : (pulledDiagram Φ himg hb hc).IsCrossingless := fun i j s hs t ht e =>
    hc.eq_and_period (mem_innerDomain_iff.1 hs) (mem_innerDomain_iff.1 ht) (Φ.symm.injective e)
  refine ⟨hcross, fun i ⟨f, hf, hcirc, _⟩ => ?_⟩
  set g : Metric.closedBall (0 : ℂ) 1 → S := fun z => Φ (f z) with hg
  have hge : Topology.IsEmbedding g := Φ.toHomeomorph.isEmbedding.comp hf
  have hrange : range (c i).toFun = (c i).toFun '' MarkedCurve.domain (c i).loop := by
    cases hl : (c i).loop
    · refine Subset.antisymm ?_ (image_subset_range _ _)
      rintro _ ⟨t, rfl⟩
      exact ⟨(projIcc 0 1 zero_le_one t : ℝ), by simp [MarkedCurve.domain],
        ((c i).2.2.1 hl t).symm⟩
    · simp [MarkedCurve.domain]
  have hgc : g '' {z | ‖(z : ℂ)‖ = 1} = range (c i).toFun := by
    rw [hg, ← image_image Φ f, hcirc, hrange, ← paramDomain_eq_domain]
    show Φ '' ((Φ.symm ∘ (c i).toFun) '' _) = _
    rw [image_image]
    exact image_congr fun t _ => Φ.apply_symm_apply _
  have hMball : ∀ z : Metric.closedBall (0 : ℂ) 1, g z ∈ (U : Set S)ᶜ →
      g z ∈ range (c i).toFun := by
    intro z hz
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
    · exact absurd (hb hz)
        (_root_.MarkedSurface.notMem_boundary_of_mem_ball hge.continuous hge.injective h)
    · exact hgc.subset (mem_image_of_mem g h)
  have hmem : c i ∈ Finset.univ.val.map c := Multiset.mem_map_of_mem c (Finset.mem_univ_val i)
  cases hl : (c i).loop
  · have hinj : InjOn (c i).toFun (Ioo 0 1) := fun s hs t ht e => by
      obtain ⟨-, k, hk⟩ := hc.eq_and_period (i := i) (j := i) (.inr hs) (.inr ht) e
      have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
      have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
      rw [Int.cast_lt] at h1 h2
      simp [hk, show k = 0 by omega]
    have hends : (c i).toFun 0 ∈ (U : Set S)ᶜ ∧ (c i).toFun 1 ∈ (U : Set S)ᶜ :=
      (c i).2.2.2.2.2.1 hl
    have hdom : MarkedCurve.domain (c i).loop = Icc (0 : ℝ) 1 := by simp [hl, MarkedCurve.domain]
    have hU : ∀ t ∈ Ioo (0 : ℝ) 1, (c i).toFun t ∈ (U : Set S) := fun t ht =>
      notMem_compl_iff.1 ((c i).2.2.2.2.2.2 t (.inr ht))
    by_cases h01 : (c i).toFun 0 = (c i).toFun 1
    · refine (hc.simple.2.2 _ hmem).2 ⟨hl, hinj, h01, g, hge, hgc, fun z hz => ?_⟩
      obtain ⟨t, ht, e⟩ := (hrange ▸ hMball z hz :)
      rw [hdom] at ht
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
      exacts [e.symm, e.symm.trans h01.symm, absurd (hU t ht') (e ▸ hz)]
    · obtain ⟨γ, hγ, hγr⟩ := Canon.MarkedSurface.exists_circle_map hf
      refine Canon.MarkedSurface.false_of_circle_subset_path
        (γ := (pulledDiagram Φ himg hb hc).curve i) (a := 0) (b := 1) ?_ γ hγ ?_ ?_
      · exact Φ.symm.continuous.comp_continuousOn (hdom ▸ (c i).2.2.2.1.continuousOn)
      · rw [hγr, hcirc, CurveDiagram.component]
        exact (image_mono (by rw [show (pulledDiagram Φ himg hb hc).isArc i = true by
          simp [pulledDiagram, hl]]; exact subset_rfl))
      · intro s hs t ht e
        have e' : (c i).toFun s = (c i).toFun t := Φ.symm.injective e
        have hout : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ ({0, 1} : Set ℝ),
            (c i).toFun u ≠ (c i).toFun v := fun u hu v hv h => by
          rcases hv with rfl | rfl
          exacts [(h ▸ hends.1) (hU u hu), (h ▸ hends.2) (hU u hu)]
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs.1 with rfl | rfl | hs' <;>
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht.1 with rfl | rfl | ht'
        exacts [rfl, absurd e' h01, absurd e'.symm (hout _ ht' _ (by simp)),
          absurd e'.symm h01, rfl, absurd e'.symm (hout _ ht' _ (by simp)),
          absurd e' (hout _ hs' _ (by simp)), absurd e' (hout _ hs' _ (by simp)),
          hinj hs' ht' e']
  · refine (hc.simple.2.2 _ hmem).1 ⟨hl, fun s hs t ht e => ?_, g, hge, hgc, fun z hz => ?_⟩
    · obtain ⟨-, k, hk⟩ := hc.eq_and_period (i := i) (j := i) (.inl hl) (.inl hl) e
      have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
      have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
      rw [Int.cast_lt] at h1 h2
      simp [hk, show k = 0 by omega]
    · obtain ⟨t, e⟩ := hMball z hz
      exact (c i).2.2.2.2.2.2 t (.inl hl) (show (c i).toFun t ∈ _ from e ▸ hz)

end

end Export

end
