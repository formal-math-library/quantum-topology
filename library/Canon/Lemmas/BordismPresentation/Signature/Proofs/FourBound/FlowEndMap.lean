/-
Fillings of flows carried by diffeomorphisms.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.IsoAlgebra
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.FlowEnd

/-!
# Fillings of flows carried by diffeomorphisms

A diffeomorphism of invariant open parts of two flows which commutes with them after a slice
carries the filling of one to a filling of the other, with the image slice.

## Main results

* `BordismPresentation.Signature.IsFlowEnd.exists_iso_map`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Canon

noncomputable section

namespace BordismPresentation.Signature

variable {X X' : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [TopologicalSpace X'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X']
  [IsManifold (𝓡 4) ∞ X'] {o : Manifold.Orientation (𝓡 4) X}
  {o' : Manifold.Orientation (𝓡 4) X'} {V : X → EuclideanSpace ℝ (Fin 4)}
  {V' : X' → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} {φ' : ℝ → X' → X'} {A K : Set X}
  {A' : Set X'} {e : X → X'} {e' : X' → X} {Y : BordismB.ClosedOrientedManifold 3}
  {κ : Y.carrier → X}

omit [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 4) ∞ X'] in
/-- A map which carries a forward orbit to a forward orbit carries its velocity. -/
theorem differential_velocity {γ : ℝ → X} {γ' : ℝ → X'} {v : EuclideanSpace ℝ (Fin 4)}
    {v' : EuclideanSpace ℝ (Fin 4)} (he : MDifferentiableAt (𝓡 4) (𝓡 4) e (γ 0))
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hγ' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) γ' 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v'))
    (heq : ∀ t, 0 ≤ t → e (γ t) = γ' t) :
    differential (𝓡 4) (𝓡 4) e (γ 0) v = v' := by
  have h1 := ((he.hasMFDerivAt.comp (0 : ℝ) hγ).hasMFDerivWithinAt (s := Ici (0 : ℝ)))
  have h2 := (hγ'.hasMFDerivWithinAt (s := Ici (0 : ℝ))).congr_of_eventuallyEq
    (f₁ := e ∘ γ) (eventually_nhdsWithin_of_forall fun t ht => heq t ht) (heq 0 le_rfl)
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Ici (0 : ℝ)) 0 :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  have h := DFunLike.congr_fun (hU.eq h1 h2) (1 : ℝ)
  exact (congrArg (mfderiv (𝓡 4) (𝓡 4) e (γ 0)) (one_smul ℝ v)).symm.trans
    (h.trans (one_smul ℝ v'))

/-- A diffeomorphism of two invariant open parts which commutes with the flows after the slice
carries the filling of one to a filling of the other, the slice to the image slice. -/
theorem IsFlowEnd.exists_iso_map [T2Space X] [T2Space X'] [Nonempty Y.carrier]
    (h : IsFlowEnd φ V o A K κ) (hφ' : IsFlowOf φ' V') (hA' : IsOpen A')
    (hinv : ∀ x ∈ A', ∀ t, φ' t x ∈ A')
    (hmap : MapsTo e A A' ∧ MapsTo e' A' A ∧ LeftInvOn e' e A ∧ LeftInvOn e e' A')
    (he : ∀ x ∈ A, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ e x ∧ o.PreservesAt o' e x)
    (hcomm : ∀ y t, 0 ≤ t → e (φ t (κ y)) = φ' t (e (κ y))) :
    ∃ h' : IsFlowEnd φ' V' o' A' (e '' K) (e ∘ κ),
      Nonempty (Filling.Iso h.filling h'.filling) := by
  obtain ⟨hmA, hmA', hl, hr⟩ := hmap
  have hd : ∀ y, MDifferentiableAt (𝓡 4) (𝓡 4) e (κ y) := fun y =>
    (he _ (h.mem y)).1.mdifferentiableAt (by simp)
  have hsm : ContMDiff (𝓡 3) (𝓡 4) ∞ (e ∘ κ) := fun y =>
    (he _ (h.mem y)).1.contMDiffAt.comp y (h.slice.contMDiff y)
  have hV : ∀ y, differential (𝓡 4) (𝓡 4) e (κ y) (V (κ y)) = V' (e (κ y)) := fun y => by
    have h0 := h.isFlow.isIntegralCurve (κ y) 0
    have h1 := hφ'.isIntegralCurve (e (κ y)) 0
    simp only [h.isFlow.map_zero] at h0
    simp only [hφ'.map_zero] at h1
    have := differential_velocity (γ := fun t => φ t (κ y)) (γ' := fun t => φ' t (e (κ y)))
      (by simpa [h.isFlow.map_zero] using hd y) h0 h1 fun t ht => hcomm y t ht
    simpa [h.isFlow.map_zero] using this
  have hsl : IsFlowSlice o'.toOther V' Y.orientation.toOther (e ∘ κ) := by
    refine ⟨hsm, fun a ha => ?_⟩
    obtain ⟨y, h3, hy, -⟩ := id ha
    obtain ⟨x, h4, hx, hp⟩ := h.slice.oriented a ha
    obtain rfl : κ y = x := by rw [← hx (Fin.last 3), sliceTuple_last, hy 0]
    obtain ⟨hfr, hiff⟩ := (Manifold.Orientation.preservesAt_iff_other o o' e _).1
      (he _ (h.mem y)).2
    refine ⟨e (κ y), h4, fun k => ?_, (congrArg (IsPositiveFrame _) (funext fun k => ?_)).mpr
      ((hiff _).1 hp)⟩
    · refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [sliceTuple_last, hy 0]; rfl
      · rw [sliceTuple_castSucc]; exact congrArg (e ∘ κ) (hy j)
    · show (sliceTuple V' (e ∘ κ) a (Fin.cast h4 k)).2 = differential (𝓡 4) (𝓡 4) e (κ y)
        (sliceTuple V κ a (Fin.cast h4 k)).2
      refine Fin.lastCases ?_ (fun j => ?_) (Fin.cast h4 k)
      · rw [sliceTuple_last, sliceTuple_last, hy 0]
        exact (congrArg Neg.neg (hV y)).symm.trans (map_neg _ _).symm
      · rw [sliceTuple_castSucc, sliceTuple_castSucc,
          tangentMap_comp_at (a j) (by rw [hy j]; exact hd y)
            (h.slice.contMDiff.mdifferentiable (by simp) _)]
        show differential (𝓡 4) (𝓡 4) e (κ (a j).proj) _ = differential (𝓡 4) (𝓡 4) e (κ y) _
        rw [hy j]
  have hd' : e '' (A \ K) = A' \ e '' K := by
    rw [hl.injOn.image_sdiff_subset h.subset, (hmA.image_subset).antisymm fun x hx =>
      ⟨e' x, hmA' hx, hr hx⟩]
  have horb : ∀ p : ℝ × Y.carrier, 0 ≤ p.1 →
      φ' p.1 (e (κ p.2)) = e (φ p.1 (κ p.2)) := fun p hp => (hcomm _ _ hp).symm
  have h' : IsFlowEnd φ' V' o' A' (e '' K) (e ∘ κ) := by
    refine ⟨hφ', hA', hinv, hsl, ?_, h.isCompact.image_of_continuousOn fun x hx =>
      (he x (h.subset hx)).1.contMDiffAt.continuousAt.continuousWithinAt,
      hmA.mono_left h.subset |>.image_subset, ?_, ?_⟩
    · suffices ∀ s t y z, s ≤ t → φ' s (e (κ y)) = φ' t (e (κ z)) → s = t ∧ y = z by
        rintro ⟨s, y⟩ ⟨t, z⟩ (eq : φ' s (e (κ y)) = φ' t (e (κ z)))
        rcases le_total s t with hst | hst
        · obtain ⟨rfl, rfl⟩ := this s t y z hst eq; rfl
        · obtain ⟨rfl, rfl⟩ := this t s z y hst eq.symm; rfl
      intro s t y z hst eq
      have eq' : φ' (t - s) (e (κ z)) = e (κ y) := by
        rw [sub_eq_neg_add, hφ'.map_add, ← eq, hφ'.neg_apply]
      rw [← hcomm z _ (sub_nonneg.2 hst)] at eq'
      have := h.injective (a₁ := (t - s, z)) (a₂ := (0, y))
        ((hl.injOn (h.flow_mem _ (h.mem z) _) (h.mem y) eq').trans (h.isFlow.map_zero _).symm)
      simp only [Prod.mk.injEq, sub_eq_zero] at this
      exact ⟨this.1.symm, this.2.symm⟩
    · rw [← hd', h.diff_eq, ← image_comp]
      exact image_congr fun p hp => (horb p (le_of_lt hp)).symm
    · rw [range_comp, ← (hl.injOn.mono h.subset).image_sdiff_subset
        (range_subset_iff.2 h.mem_compact)]
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨Ψ, hxΨ, hΨ⟩ := (he x (h.subset hx.1)).1
      rw [hΨ hxΨ]
      refine mem_of_superset ((Ψ.toOpenPartialHomeomorph.map_nhds_eq hxΨ).ge (image_mem_map
        (inter_mem (h.isOpen_diff.mem_nhds hx) (Ψ.open_source.mem_nhds hxΨ)))) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz.1, hΨ hz.2⟩
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (I := 𝓡 4) (J := 𝓡 4) (n := ∞) (j := e)
    (V := ⟨A, h.isOpen⟩) (U := ⟨A', hA'⟩) (fun x hx => (he x hx).1) hl.injOn
    ((hmA.image_subset).antisymm fun x hx => ⟨e' x, hmA' hx, hr hx⟩)
  refine ⟨h', ⟨⟨Φ, ?_, 0, 0, fun t y ht => Subtype.ext ?_⟩⟩⟩
  · exact Manifold.Orientation.preserves_restrictOpens_of_comp hΦ
      (fun v => Φ.mdifferentiable (by simp) v)
      (fun x hx => (he x hx).1.mdifferentiableAt (by simp)) fun x hx => (he x hx).2
  · show ((Φ (h.endMap (t, y)) : (⟨A', hA'⟩ : TopologicalSpace.Opens X')) : X') =
      φ' (t + 0) (e (κ y))
    rw [hΦ, add_zero]
    exact hcomm y t ht.le

end BordismPresentation.Signature

end
