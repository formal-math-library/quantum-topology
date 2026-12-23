/-
Two crossing systems of the middle surface of a node which bound discs on its two sides.
-/
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedExists.Node
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.DiscSystem

/-!
# Systems of the two sides of a node

The cores of the saddles of the two kinds bound the middle sections of slabs in the two closed
sides of a node.  So the surface of every node, also of genus zero, has two crossing systems
whose circles bound discs in the closed low side, respectively in its complement.

## Main results

* `FloerAnalysis.MOV.exists_crossingSystems`: the two systems.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3}

/-- A circle in the set of feet of the orbits coming from a saddle of index one bounds a disc in
the closed low side. -/
theorem exists_disc_lowSide {H : HeegaardFlow M} (m : H.MiddleSurface) {g : ℕ}
    (e : Fin g ≃ H.zeros 1) (i : Fin g) {γ : Circle → m.surface.carrier} (hγ : Continuous γ)
    (hγr : range γ ⊆ m.comingFrom (e i).1) :
    ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure m.lowSide ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = m.collar (γ u, 0) := by
  obtain ⟨s, hs, hrim, -⟩ := m.exists_slabs_sideBelow_zero e
  set ι := Complex.orthonormalBasisOneI.repr
  have hmem : ∀ ζ : closedBall (0 : ℂ) 1, ι ζ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun ζ => mem_closedBall_zero_iff.2 (by
      rw [ι.norm_map]; exact mem_closedBall_zero_iff.1 ζ.2)
  set d : closedBall (0 : ℂ) 1 → SlabDomain := fun ζ =>
    (⟨ι ζ, hmem ζ⟩, ⟨0, by norm_num⟩)
  have hdc : Continuous d :=
    ((ι.continuous.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const
  have hdi : Injective d := fun a b h => Subtype.ext
    (ι.injective (congrArg (fun w : SlabDomain => (w.1 : EuclideanSpace ℝ (Fin 2))) h))
  set r : Circle → closedBall (0 : ℂ) 1 := fun u => ⟨u, circle_mem_closedBall u⟩
  have hF : Continuous (s i ∘ d) := (hs.isEmbedding i).continuous.comp hdc
  have hrc : Continuous (d ∘ r) := hdc.comp (continuous_subtype_val.subtype_mk _)
  have hri : Injective (d ∘ r) := hdi.comp fun u v h =>
    Circle.ext (congrArg (fun ζ : closedBall (0 : ℂ) 1 => (ζ : ℂ)) h)
  have : CompactSpace Circle := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : ℂ) 1)
  have hemb : IsEmbedding (s i ∘ d ∘ r) :=
    (hs.isEmbedding i).comp (hrc.isClosedEmbedding hri).isEmbedding
  have hrim' : (fun p => m.collar (p, 0)) '' m.comingFrom (e i).1 ⊆ range (s i ∘ d ∘ r) := by
    rw [← hrim i]
    rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have hn : ‖ι.symm (w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [ι.symm.norm_map]; exact hw1
    exact ⟨⟨ι.symm w.1, mem_sphere_zero_iff_norm.2 hn⟩, congrArg (s i)
      (Prod.ext (Subtype.ext (ι.apply_symm_apply _)) (Subtype.ext hw2.symm))⟩
  refine exists_disc_of_range_eq hemb
    (m.isLocalDiffeomorph.contMDiff.continuous.comp (hγ.prodMk continuous_const))
    (range_subset_iff.2 fun u => hrim' (mem_image_of_mem _ (hγr (mem_range_self u))))
    ⟨⟨s i ∘ d, hF⟩, ?_, fun ζ u h => ?_⟩
  · rintro _ ⟨ζ, rfl⟩
    rw [← Bridge.sideBelow_zero]
    exact hs.range_subset i (mem_range_self _)
  · show s i (d ζ) = s i (d (r u))
    exact congrArg (fun ζ => s i (d ζ)) (Subtype.ext h)

/-- **The systems of the two sides.**  A surface parametrising the frontier of the low side of a
node has two crossing systems, the first bounding discs in the closed low side and the second in
its complement. -/
theorem exists_crossingSystems (N : SplittingNode M) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {e : S → M.carrier}
    (he : IsEmbedding e) (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x))
    (hr : range e = frontier N.middle.lowSide) :
    ∃ a b : Fin N.genus → Circle → S, IsSystem ∅ a ∧ IsSystem ∅ b ∧
      HeegaardFloer.CurveFamily.Crosses a b ∧
      (∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure N.middle.lowSide ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (a i u)) ∧
      ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ N.middle.lowSideᶜ ∧
        ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (b i u) := by
  have := he.t2Space
  obtain ⟨H, m⟩ := N
  obtain ⟨Φ, hΦe⟩ := exists_diffeomorph_middle m
    (Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm he.injective himm) hr
  obtain rfl : (fun p => m.collar (Φ p, 0)) = e := funext hΦe
  simp only [SplittingNode.genus]
  set g := (H.zeros 1).card
  let e₁ : Fin g ≃ H.zeros 1 := (H.zeros 1).equivFin.symm
  let e₂ : Fin g ≃ H.reverse.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans ((congrArg Finset.card
      (H.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega))).trans m.card_zeros_two))).symm
  obtain ⟨a, ha, har, had, hap⟩ := exists_coreSystem m e₁
  obtain ⟨b, hb, hbr, hbd, hbp⟩ := exists_coreSystem m.reverse e₂
  have hA : IsSystem (∅ : Set S) fun i => Φ.symm ∘ a i :=
    isSystem_pullback Φ ha had hap fun i => by simp
  have hB : IsSystem (∅ : Set S) fun i => Φ.symm ∘ b i :=
    isSystem_pullback Φ hb hbd hbp fun i => by simp
  obtain ⟨a', T, hemb, hdis, -, hiso, hx, -, -, -, hT⟩ := exists_transverse_translate
    hA.isSmoothEmbedding hA.disjoint isClosed_empty (fun i => disjoint_empty _)
    (b := fun i => Φ.symm ∘ b i) fun i => (hB.isSmoothEmbedding i).contMDiff
  have hpre : IsPreconnected (⋃ i, range (a' i))ᶜ := by
    simp only [← hT, ← image_iUnion, ← image_compl_eq (T 1).bijective]
    exact hA.isPreconnected_compl.image _ (T 1).continuous.continuousOn
  have hcl : closure m.reverse.lowSide = m.lowSideᶜ := by
    rw [← Bridge.sideBelow_zero, ← Bridge.reverse_sideBelow_zero, neg_zero]
  refine ⟨a', fun i => Φ.symm ∘ b i, ⟨hemb, hdis, fun i => disjoint_empty _, hpre⟩, hB,
    fun i j s t => hx i j s t, exists_disc_of_isSmoothCircleIsotopy he (avoid := (∅ : Set S))
      (fun x _ => frontier_subset_closure (hr.le (mem_range_self x)))
      (fun i => (hA.isSmoothEmbedding i).isEmbedding)
      (fun i => (hemb i).isEmbedding.continuous) hiso fun i => ?_, fun i => ?_⟩
  · obtain ⟨F, hF, hFc⟩ := exists_disc_lowSide m e₁ i (ha i).isEmbedding.continuous (har i).le
    exact ⟨F, hF, fun ζ u h => (hFc ζ u h).trans (by
      simp only [comp_apply, Diffeomorph.apply_symm_apply])⟩
  · obtain ⟨F, hF, hFc⟩ := exists_disc_lowSide m.reverse e₂ i (hb i).isEmbedding.continuous
      (hbr i).le
    rw [hcl] at hF
    refine ⟨F, hF, fun ζ u h => (hFc ζ u h).trans ?_⟩
    show m.reverse.collar (b i u, 0) = m.collar (Φ (Φ.symm (b i u)), 0)
    refine (m.reverse_collar (b i u) 0).trans ?_
    rw [neg_zero]
    exact congrArg (fun y => m.collar (y, (0 : ℝ))) (Φ.apply_symm_apply (b i u)).symm

end FloerAnalysis.MOV

end
