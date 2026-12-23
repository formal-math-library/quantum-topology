/-
The lower circles of the diagrams of the fillings of a knot.
-/
import Canon.Bridge.Proofs.Heegaard.Moves
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition
import Canon.Lemmas.FloerAnalysis.SURG.AxesChart
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceMeridians
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LowerCircles.Core

/-!
# Lower circles in general position

The meridians of a handlebody on the surface of its collar are moved by a small translation so
that they miss given points and cross given circles transversally.  They still bound singular
discs of the handlebody and still do not separate the surface.

## Main results

* `FloerAnalysis.Surgery.exists_lower_circles`.
-/

open Set Filter Function Topology Metric Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Surgery

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- A constant curve has velocity zero. -/
theorem velocity_const (p : S) (t : Circle) :
    HeegaardFloer.velocity (fun _ : Circle => p) t = 0 :=
  deriv_const _ _

variable [CompactSpace X] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Lower circles in general position.**  On the surface of a collar with a smooth handlebody on
its non-positive side there are as many disjoint smooth circles as the genus which do not
separate, bound singular discs of the handlebody, miss given points and cross given circles
transversally, so that near each common point the two are the axes of a chart. -/
theorem exists_lower_circles {g : ℕ} {H : Set M} (hH : IsSmoothHandlebody g H) {C : X × ℝ → M}
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    (hle : ∀ x u, C (x, u) ∈ H ↔ u ≤ 0) (hr : range (Diag.level C) = frontier H)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {ι : Type*} [Finite ι] {b : ι → Circle → X}
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (b j)) {P : Set X} (hP : P.Finite) :
    ∃ a : Fin g → Circle → X, (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i)) ∧
      (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) ∧
      IsConnected (⋃ i, range (a i))ᶜ ∧
      (∀ i, Bridge.BoundsSingularDisc H (Diag.level C '' range (a i))) ∧
      (∀ i, Disjoint (range (a i)) P) ∧
      (∀ i j s t, a i s = b j t →
        ((starRingEnd ℂ) (HeegaardFloer.velocity (Φ.symm ∘ a i) s) *
          HeegaardFloer.velocity (Φ.symm ∘ b j) t).im ≠ 0) ∧
      ∀ i j s t, a i s = b j t → ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X,
        a i s ∈ c.source ∧ c (a i s) = 0 ∧ (∀ᶠ z in 𝓝 (a i s), z ∈ range (a i) ↔ c z 1 = 0) ∧
          ∀ᶠ z in 𝓝 (a i s), z ∈ range (b j) ↔ c z 0 = 0 := by
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : Finite P := hP.to_subtype
  obtain ⟨a₀, ha₀, hd₀, hcon, hdisc⟩ := exists_meridians hH hC hinj hr
  -- translate off the points, seen as constant curves, and across the circles
  obtain ⟨c, e, hc, hcd, -, -, htr, he, he0, -, he1⟩ := MOV.exists_transverse_translate
    (c := fun i => Φ.symm ∘ a₀ i)
    (fun i => Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm (ha₀ i))
    (fun i j hij => by
      simpa only [range_comp] using
        (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2 (hd₀ hij))
    (K := (∅ : Set S)) isClosed_empty (fun _ => disjoint_empty _)
    (b := Sum.elim (fun j => Φ.symm ∘ b j) fun p : P => fun _ => Φ.symm p.1)
    (fun x => by
      rcases x with j | p
      · exact Φ.symm.contMDiff.comp (hb j).contMDiff
      · exact contMDiff_const)
  have hsc : ∀ i, Φ.symm ∘ (Φ ∘ c i) = c i := fun i => funext fun u => Φ.symm_apply_apply _
  have hrange : ∀ i, range (Φ ∘ c i) = (fun x => Φ (e 1 (Φ.symm x))) '' range (a₀ i) := fun i => by
    rw [range_comp, ← he1 i, range_comp, image_image, image_image]
  refine ⟨fun i => Φ ∘ c i, fun i => isSmoothEmbedding_symm_comp Φ (hc i), fun i j hij => ?_, ?_,
    fun i => ?_, fun i => disjoint_left.2 ?_, fun i j s t h => ?_, fun i j s t h => ?_⟩
  · simpa only [range_comp] using (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (hcd hij)
  · have h : (⋃ i, range (Φ ∘ c i))ᶜ =
        ((Φ.symm.toHomeomorph.trans (e 1)).trans Φ.toHomeomorph) '' (⋃ i, range (a₀ i))ᶜ := by
      rw [image_compl_eq (Homeomorph.bijective _), image_iUnion]
      simp only [hrange]
      rfl
    rw [h]
    exact hcon.image _ (Homeomorph.continuous _).continuousOn
  · rw [hrange]
    have hι : IsEmbedding (Diag.level C) := (Continuous.isClosedEmbedding
      (contMDiff_level hC).continuous fun _ _ e => congrArg Prod.fst (hinj e)).isEmbedding
    have h := Bridge.BoundsSingularDisc.of_homotopy hι (T := H) (fun x => (hle x 0).2 le_rfl)
      (Φ := fun r x => Φ (e (Set.projIcc 0 1 zero_le_one r) (Φ.symm x)))
      (Φ.continuous.comp (he.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp
        continuous_fst).prodMk (Φ.symm.continuous.comp continuous_snd))))
      (fun x => by rw [projIcc_left, show e ⟨0, _⟩ = e 0 from rfl, he0, Φ.apply_symm_apply])
      ?_ (ha₀ i).isEmbedding rfl ?_
    · simpa using h
    · simp only [projIcc_right]
      exact ((Φ.symm.toHomeomorph.trans (e 1)).trans Φ.toHomeomorph).isEmbedding
    · obtain ⟨D, hD, hDH, hDu⟩ := hdisc i
      rw [← range_comp]
      exact .of_disc (hι.comp (ha₀ i).isEmbedding) rfl hD (fun z => hDH (mem_range_self z)) hDu
  · rintro _ ⟨u, rfl⟩ hp
    refine htr i (Sum.inr ⟨_, hp⟩) u 1 (Φ.symm_apply_apply _).symm ?_
    simp [velocity_const]
  · rw [hsc]
    exact htr i (Sum.inl j) s t (by simp [← h])
  · refine exists_axesChart_of_velocity Φ (isSmoothEmbedding_symm_comp Φ (hc i)) (hb j) h ?_
    rw [hsc]
    exact htr i (Sum.inl j) s t (by simp [← h])

end FloerAnalysis.Surgery

end
