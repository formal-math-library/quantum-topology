/-
Pushing numbered basepoints back inside their regions.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.LINK.FurtherPoints
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Steps
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.DataChange
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Numbered basepoints pushed back inside their regions

When the numbered basepoints of a diagram move inside their regions, a diffeomorphism of the
surface that is supported in these regions carries them back.  It fixes the circles, so the moved
diagram, with the further points moved along, is diffeomorphic to the old one with all numbers
kept.

## Main results

* `FloerAnalysis.Link.LinkPointed.eq_of_mem_region`: different numbers have different regions.
* `FloerAnalysis.Link.LinkPointed.exists_withZ_areDiffeomorphic`: the push.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k : ℕ} (P : LinkPointed k)

/-- The regions of two different numbered basepoints are disjoint. -/
theorem eq_of_mem_region {i j : Fin k} {x : P.D.Surface}
    (hi : x ∈ connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.w i))
    (hj : x ∈ connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.w j)) :
    i = j := by
  have hA : offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) ⊆
      (⋃ l, range (P.D.lower l))ᶜ := fun p hp h => hp (Or.inl h)
  obtain ⟨m, hm⟩ := P.range_w ▸ mem_range_self (f := P.w) i
  obtain ⟨m', hm'⟩ := P.range_w ▸ mem_range_self (f := P.w) j
  have hx : x ∈ (⋃ l, range (P.D.lower l))ᶜ := hA (connectedComponentIn_subset _ _ hi)
  have key : ∀ {n : Fin P.D.k},
      x ∈ connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.D.w n) →
        P.D.w n ∈ connectedComponentIn (⋃ l, range (P.D.lower l))ᶜ x := fun {n} h => by
    rw [← connectedComponentIn_eq (connectedComponentIn_mono _ hA h)]
    exact mem_connectedComponentIn (hA (P.D.w_notMem n))
  exact P.w_injective (hm.symm.trans ((congrArg P.D.w
    ((P.D.lower_component x hx).unique (key (hm.symm ▸ hi)) (key (hm'.symm ▸ hj)))).trans hm'))

/-- **Moved basepoints are pushed back.**  If every numbered basepoint moves inside its region,
there are further points, each in the region of the old one, with which the moved diagram is
diffeomorphic to the old one, the numbers kept. -/
theorem exists_withZ_areDiffeomorphic
    (hz : ∀ i, P.z i ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (w' : Fin k → P.D.Surface) (hw' : ∀ i, w' i ∈
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.w i)) :
    ∃ z' : Fin k → P.D.Surface,
      (∀ i, z' i ∈
        connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z i)) ∧
      (Injective P.z → Injective z') ∧ ((P.moved w' hw').withZ z').AreDiffeomorphic P := by
  classical
  have : LocallyConnectedSpace P.D.Surface := ChartedSpace.locallyConnectedSpace ℂ P.D.Surface
  set Off := offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) with hOff
  set R : Fin k → Set P.D.Surface := fun i => connectedComponentIn Off (P.w i) with hR
  have hRo : ∀ i, IsOpen (R i) := fun i =>
    (isOpen_offCurves (fun l => (P.D.isClosed_circles l).1)
      fun l => (P.D.isClosed_circles l).2).connectedComponentIn
  have hwR : ∀ i, P.w i ∈ R i := fun i => mem_connectedComponentIn (P.w_mem_offCurves i)
  -- the pushes, one region at a time
  have main : ∀ s : Finset (Fin k), ∃ φ : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface,
      (∀ i ∈ s, φ (w' i) = P.w i) ∧ (∀ x, (∀ i ∈ s, x ∉ R i) → φ x = x) ∧
        (∀ i, ∀ x ∈ R i, φ x ∈ R i) ∧
        ∀ o : Manifold.Orientation 𝓘(ℝ, ℂ) P.D.Surface, o.Preserves o φ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Diffeomorph.refl _ _ _, fun i hi => absurd hi (Finset.notMem_empty i),
        fun _ _ => rfl, fun _ _ h => h, fun o x => o.preservesAt_id x⟩
    | insert a s ha ih =>
      obtain ⟨φ, hφw, hφfix, hφR, hφo⟩ := ih
      obtain ⟨ψ, hψ, hψfix, hψo, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
        (I := 𝓘(ℝ, ℂ)) (hRo a) isPreconnected_connectedComponentIn
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (hw' a) (hwR a)
      refine ⟨φ.trans ψ, fun i hi => ?_, fun x hx => ?_, fun i x hx => ?_, fun o => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · show ψ (φ (w' i)) = P.w i
          rw [hφfix _ fun n hn h => ha (P.eq_of_mem_region (hw' i) h ▸ hn), hψ]
        · show ψ (φ (w' i)) = P.w i
          rw [hφw i hi, hψfix _ fun h => ha (P.eq_of_mem_region (hwR i) h ▸ hi)]
      · show ψ (φ x) = x
        rw [hφfix x fun n hn => hx n (Finset.mem_insert_of_mem hn),
          hψfix x (hx a (Finset.mem_insert_self a s))]
      · show ψ (φ x) ∈ R i
        by_cases hia : i = a
        · subst hia
          by_contra h
          exact h ((congrArg (· ∈ R i) (ψ.injective (hψfix _ h))).mpr (hφR i x hx))
        · rw [hψfix _ fun h => hia (P.eq_of_mem_region (hφR i x hx) h)]
          exact hφR i x hx
      · exact (hψo o).comp (hφo o) (ψ.contMDiff.mdifferentiable (by simp))
          (φ.contMDiff.mdifferentiable (by simp))
  obtain ⟨φ, hφw, hφfix, hφR, hφo⟩ := main Finset.univ
  replace hφw : ∀ i, φ (w' i) = P.w i := fun i => hφw i (Finset.mem_univ i)
  replace hφfix : ∀ x, (∀ i, x ∉ R i) → φ x = x := fun x hx => hφfix x fun i _ => hx i
  -- the further points follow
  have hsymm : ∀ x ∈ Off, φ.symm x ∈ connectedComponentIn Off x := fun x hx => by
    by_cases h : ∀ i, x ∉ R i
    · rw [show φ.symm x = x from (congrArg φ.symm (hφfix x h)).symm.trans (φ.symm_apply_apply x)]
      exact mem_connectedComponentIn hx
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [← connectedComponentIn_eq hi]
      by_cases h' : ∀ j, φ.symm x ∉ R j
      · rw [← φ.apply_symm_apply x, hφfix _ h'] at hi
        exact hi
      · push Not at h'
        obtain ⟨j, hj⟩ := h'
        have := hφR j _ hj
        rw [φ.apply_symm_apply] at this
        exact P.eq_of_mem_region hi this ▸ hj
  have hfix : ∀ x, x ∉ Off → φ x = x := fun x hx =>
    hφfix x fun i h => hx (connectedComponentIn_subset _ _ h)
  refine ⟨fun i => φ.symm (P.z i), fun i => hsymm _ (hz i),
    fun h => φ.symm.injective.comp h, φ, ⟨fun x _ => ?_, ?_, ?_, ?_⟩, fun i => ⟨hφw i,
      φ.apply_symm_apply _⟩⟩
  · obtain ⟨o, ho⟩ := Diag.exists_complexPositive_orientation P.D.Surface
    exact Surgery.det_mfderiv_pos_of_preserves ho ho (hφo o x)
  · refine congrArg range (funext fun l => congrArg range (funext fun t => ?_))
    exact hfix _ fun h => h (Or.inl (mem_iUnion.2 ⟨l, t, rfl⟩))
  · refine congrArg range (funext fun l => congrArg range (funext fun t => ?_))
    exact hfix _ fun h => h (Or.inr (mem_iUnion.2 ⟨l, t, rfl⟩))
  · show φ '' range (fun m => w' (P.number m)) = range P.D.w
    rw [← range_comp]
    exact congrArg range (funext fun m => (hφw _).trans (P.w_number m))

end FloerAnalysis.Link.LinkPointed

end
