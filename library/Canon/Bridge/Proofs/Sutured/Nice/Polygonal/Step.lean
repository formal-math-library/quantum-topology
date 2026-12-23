/-
An improved stage, as long as a region off the boundary is not a disc.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Charts
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Unfingered
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Winding

/-!
# An improved stage

In a region with closure in the surface that is not a disc there is a curve whose parts leave it.
Two fingers, one across the curve and one from its tip to the other family, wind once about the
curve, and improve the graph of the two families.

## Main results

* `Sutured.Nice.Stage.exists_improved`.
-/

noncomputable section

open Set Filter Topology Function Metric Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.Examples (E2)
open scoped Manifold ContDiff unitInterval

namespace Sutured.Nice.Stage

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop}

/-- The graph of the two families. -/
theorem union_union_eq (s : Stage F Q) (c : Bool) :
    s.fine.union c ∪ s.fine.union (!c) = s.fine.union false ∪ s.fine.union true := by
  cases c
  exacts [rfl, union_comm _ _]

/-- The graph has finitely many parts. -/
theorem finite_zerothHomotopy_union (s : Stage F Q) (c : Bool) :
    Finite (ZerothHomotopy (s.fine.union c ∪ s.fine.union (!c) : Set F.Closed)) := by
  have h : (⋃ b : Bool × Fin (s.diagram.size + F.num), range (s.fine.curve b.1 b.2)) =
      s.fine.union c ∪ s.fine.union (!c) := by
    rw [union_union_eq]
    ext z
    simp [FloerAnalysis.Cells.CurvePair.union, FloerAnalysis.curveUnion, Prod.exists,
      Bool.exists_bool]
  rw [← h]
  exact finite_zerothHomotopy (fun b : Bool × _ => s.fine.curve b.1 b.2)
    fun b => (s.fine.isCurveFamily b.1).continuous b.2

/-- **An improved stage.**  If a region with closure in the surface is not a disc, two fingers
lead to a crossed stage with an improved graph. -/
theorem exists_improved [PathConnectedSpace F.Closed] (hmove : HasIsotopies F Q) {s : Stage F Q}
    (hs : s.IsCrossed) {q : F.Closed} (hq : q ∈ s.fine.off)
    (hsub : closure (s.fine.regionOf q) ⊆ F.surface)
    (hdisc : IsEmpty (s.fine.regionOf q ≃ₜ ball (0 : ℂ) 1)) (x₀ : F.Closed) :
    ∃ s' : Stage F Q, s'.IsCrossed ∧
      Improves x₀ (s'.fine.union false ∪ s'.fine.union true)
        (s.fine.union false ∪ s.fine.union true) := by
  have := ChartedSpace.locallyConnectedSpace ℂ F.Closed
  obtain ⟨δ, hδ, hsep⟩ := s.exists_cutCurve hq hsub hdisc
  obtain ⟨e, he, hcore, hrange⟩ := exists_orientedBand_subset F.orientation δ
    (s.fine.isOpen_regionOf q) hδ
  have hr : (range fun t => e (t, (0 : ℝ))) = δ.range := congrArg range (funext hcore)
  have hK : IsClosed δ.range := δ.isCompact_range.isClosed
  have hRoff : range e ⊆ s.fine.off := hrange.trans (connectedComponentIn_subset _ _)
  have hband : ∀ w : ℝ × ℝ, w.2 ≠ 0 → e w ∈ s.fine.off \ δ.range := fun w hw =>
    ⟨hRoff (mem_range_self w), he.1.image_prod_subset_compl hcore
      (S := {x : ℝ | x ≠ 0}) (fun h => h rfl) ⟨w, ⟨trivial, hw⟩, rfl⟩⟩
  -- the first finger
  obtain ⟨c, p, hpcl, hp, hp', hpa⟩ := exists_free_of_cut hsub hδ hsep hs
    (hrange (mem_range_self ((0 : ℝ), (1 : ℝ)))) (hband _ one_ne_zero).2
  obtain ⟨χ, t, hχp, hχt, hχU, hχadd, hline, ht, hside⟩ :=
    s.exists_coreChart hsub he hcore hrange hpcl hp hp' hpa
  obtain ⟨s₁, Φ, K₁, hs₁, hopp₁, hΦu, -, hKχ, hΦ0, hΦK, hΦs, hgraph⟩ :=
    exists_pushed hmove hs c hχp hχt hχU hχadd (fun z hz => (hline z hz).2.1)
      (fun z hz h => absurd h (hline z hz).2.2)
  have hΦo : ∀ u, ∀ z ∉ χ.source, Φ (u, z) = z := fun u z hz => hΦK u z fun h => hz (hKχ h)
  have hout : ∀ z ∉ χ.source, z ∈ s₁.fine.union c ↔ z ∈ s.fine.union c := fun z hz => by
    rw [hΦu]
    refine ⟨fun ⟨y, hy, hyz⟩ => ?_, fun h => ⟨z, h, hΦo 1 z hz⟩⟩
    have hy' : y ∉ χ.source := fun h => hz (hyz ▸ hΦs 1 y h)
    exact ((hΦo 1 y hy').symm.trans hyz) ▸ hy
  -- the part beyond the core
  have hχs : ∀ v, χ.symm v ∈ χ.source := fun v => χ.map_target (hχt ▸ mem_univ v)
  have hχv : ∀ v, χ (χ.symm v) = v := fun v => χ.right_inv (hχt ▸ mem_univ v)
  have hχc : Continuous χ.symm := by
    rw [← continuousOn_univ, ← hχt]
    exact χ.continuousOn_symm
  have hO : ∀ z ∈ χ.source, z ∈ s.fine.off \ δ.range ↔ χ z 1 ≠ 0 ∧ χ z 1 ≠ 1 := fun z hz => by
    obtain ⟨h1, h0, hB⟩ := hline z hz
    rw [hr] at h1
    simp only [Ne, ← h0, ← h1, Set.mem_sdiff]
    rw [s.fine.mem_off_iff]
    refine and_congr_left fun _ => ⟨fun h => h c, fun h b => ?_⟩
    exact (Bool.eq_or_eq_not b c).elim (fun e => e ▸ h) fun e => e ▸ hB
  set top := χ.symm !₂[(0 : ℝ), 3]
  have htopO : top ∈ s.fine.off \ δ.range := (hO _ (hχs _)).2 (by simp [hχv])
  have htopR : top ∈ s.fine.regionOf q := by
    set f : ℝ → F.Closed := fun h => χ.symm !₂[2, 1 + h]
    have hf : Continuous f := hχc.comp (by fun_prop)
    have hf0 : f 0 ∈ s.fine.regionOf q := hδ (by
      rw [← hr, (hline _ (hχs _)).1, hχv]
      simp)
    obtain ⟨h, hh, hpos⟩ := (((hf.continuousAt (x := 0)).eventually_mem
      ((s.fine.isOpen_regionOf q).mem_nhds hf0)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    have hT : ∀ v : E2, max 1 (fingerProfile (v 0)) < v 1 → χ.symm v ∈ s.fine.off := fun v hv =>
      ((hO _ (hχs v)).2 (by
        have h1 : 1 < v 1 := (le_max_left _ _).trans_lt hv
        rw [hχv]; constructor <;> intro h <;> linarith)).1
    have hmem : f h ∈ χ.symm '' {v | max 1 (fingerProfile (v 0)) < v 1} := by
      refine ⟨_, ?_, rfl⟩
      show max 1 (fingerProfile ((!₂[2, 1 + h] : E2) 0)) < (!₂[2, 1 + h] : E2) 1
      simp [fingerProfile_eq_zero (show (49 : ℝ) / 25 ≤ 2 ^ 2 by norm_num)]
      exact hpos
    show top ∈ connectedComponentIn s.fine.off q
    rw [connectedComponentIn_eq hh]
    exact (isPreconnected_above hχt).subset_connectedComponentIn hmem
      (by rintro _ ⟨v, hv, rfl⟩; exact hT v hv)
      ⟨_, by simp; linarith [fingerProfile_le_two 0], rfl⟩
  obtain ⟨qq, hqcl, hqq, hqq'⟩ := exists_mem_closure_of_cut hδ hsep hs htopR htopO.2 (!c)
  rw [Bool.not_not] at hqq'
  have hqK : qq ∉ δ.range := fun h =>
    s.fine.mem_off_iff.1 (connectedComponentIn_subset _ _ (hδ h)) _ hqq
  -- the second finger
  obtain ⟨ψ, hψp, hψt, hψU, hψadd, hline₂, htip⟩ :=
    exists_tipChart (s := s) (s' := s₁) hK hχp hχt hχU hχadd
      (fun z hz => ⟨hr ▸ (hline z hz).1, (hline z hz).2⟩) hopp₁ hgraph hout
      (closure_cut_subset hsub htopR)
      (isPreconnected_diff_finger he.1 (s.fine.isOpen_off.sdiff hK) hband hχt
        (fun z hz => (hline z hz).1) hO top)
      hqcl hqq hqq' hqK
  obtain ⟨s₂, Ψ, K₂, hs₂, hopp₂, hΨu, -, hKψ, hΨ0, hΨK, hΨs, hgraph₂⟩ :=
    exists_pushed hmove hs₁ c hψp hψt hψU hψadd (fun z hz => (hline₂ z hz).2.1)
      (fun z hz h => (hline₂ z hz).2.2.1 h)
  refine ⟨s₂, hs₂, ?_⟩
  have hG : s₂.fine.union c = (fun z => Ψ (1, Φ (1, z))) '' s.fine.union c := by
    rw [hΨu, hΦu, image_image]
  rw [← union_union_eq s₂ c, ← union_union_eq s c, hopp₂, hopp₁, hG]
  have := s.finite_zerothHomotopy_union c
  refine improves_of_fingers x₀ (s.fine.isClosed_union c) (s.fine.isClosed_union !c) he.1 ?_ hχt
    hline ht hside Φ hΦ0 hΦo hΦs (fun z hz => hΦu ▸ hgraph z hz) hψt
    (fun z hz => ⟨hr ▸ (hline₂ z hz).1, hΦu ▸ (hline₂ z hz).2.1, hopp₁ ▸ (hline₂ z hz).2.2⟩) htip
    Ψ hΨ0 (fun u z hz => hΨK u z fun h => hz (hKψ h)) hΨs fun z hz => hG ▸ hgraph₂ z hz
  exact Set.disjoint_left.2 fun z hz hze => hz.elim (s.fine.mem_off_iff.1 (hRoff hze) c)
    (s.fine.mem_off_iff.1 (hRoff hze) (!c))

end Sutured.Nice.Stage
