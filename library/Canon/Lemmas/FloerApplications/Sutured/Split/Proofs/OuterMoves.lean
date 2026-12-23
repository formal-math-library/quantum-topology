/-
Isotopies, handleslides, diffeomorphisms and outer stabilisations connect admissible diagrams.
-/
import Canon.Bridge.Proofs.Sutured.Moves.RealiseChain
import Canon.Bridge.Proofs.Sutured.Moves.Slides.OneSurface
import Canon.Lemmas.FloerApplications.Sutured.Split.Proofs.OuterCentre
import Canon.Lemmas.FloerApplications.Sutured.SplitStabilisation

/-!
# Outer stabilisations suffice

The bends of the lower sides that lead from one balanced diagram to another can be realised in
rooms that meet the surface in outer regions.  So a property of admissible diagrams that
isotopies, handleslides, diffeomorphisms and stabilisations in outer regions keep holds for all
of them once it holds for one.

## Main definitions

* `FarFloer.Sutured.IsKeptByOuterMoves`: the four kinds of moves keep a property.

## Main results

* `FarFloer.Sutured.exists_isOuterStabilisation_of_isBend`: a bend is an outer stabilisation.
* `FarFloer.Sutured.IsKeptByOuterMoves.holds`: the induction along the moves.
-/

open Set Metric Filter Function Canon Canon.BirthModel
open scoped Manifold ContDiff Topology
open Sutured Sutured.Moves Sutured.EndFlow

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The room has a zero of the model without critical points at which the birth does not vanish:
`(3, 0, √12)`. -/
theorem exists_flat_eq_zero_height_ne :
    ∃ z ∈ bendRoom, flat 1 (-1) z = 0 ∧ height 1 (-1) 0 z ≠ 0 := by
  have h2 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hnorm : ‖(!₂[3, 0, Real.sqrt 12] : Space)‖ ^ 2 = 21 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    simp [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h2]
    norm_num
  refine ⟨!₂[3, 0, Real.sqrt 12], interior_subset (mem_interior_bendRoom ?_), ?_, ?_⟩
  · nlinarith [norm_nonneg (!₂[3, 0, Real.sqrt 12] : Space)]
  · simp [flat, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h2]
    norm_num
  · have h1 : cutoff !₂[3, 0, Real.sqrt 12] = 1 := cutoff_eq_one (by rw [hnorm]; norm_num)
    simp [height, coeff, h1, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h2]
    norm_num

variable {P : Type} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}

omit [T2Space P] in
/-- **A bend is an outer stabilisation**: after an isotopy and a diffeomorphism, an outer
stabilisation of an admissible diagram has the bent lower side. -/
theorem exists_isOuterStabilisation_of_isBend (hι : IsInteriorModel (n := 3) ι)
    (D : BalancedDiagram γ) (hD : D.IsAdmissible) {V : Set P}
    (h : Bridge.Stable.IsBend (lowerSide ι D.height) V) :
    ∃ E D₁ D₂ : BalancedDiagram γ, E.IsAdmissible ∧ D.IsIsotopy E ∧ D₁.IsAdmissible ∧
      E.AreDiffeomorphic D₁ ∧ IsOuterStabilisation D₁ D₂ ∧ D₂.IsAdmissible ∧
      lowerSide ι D₂.height = V := by
  obtain ⟨E, D₁, Φ, a, hE, hiso, hD₁, hdiff, -, hready, hout, hV⟩ :=
    exists_isBendReady_outer hι D hD h
  obtain ⟨D₂, hstab, hroomv, hfar⟩ := hready.exists_isStabilisation
  have hsub : closedBall (0 : Space) 46 ⊆ bendRoom := fun z hz =>
    interior_subset (mem_interior_bendRoom
      ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)))
  refine ⟨E, D₁, D₂, hE, hiso, hD₁, hdiff, ⟨hstab, ?_⟩, hstab.isAdmissible hD₁,
    Set.ext fun y => ?_⟩
  · obtain ⟨z, hz, hflat, hne⟩ := exists_flat_eq_zero_height_ne
    obtain ⟨x, hx, hxz⟩ := hout z hz hflat
    refine ⟨x, hx, fun hmem => mul_ne_zero hready.pos.ne' hne ?_⟩
    rw [← hroomv z hz, ← hxz]
    exact (D₂.range_inclusion.subset hmem).2
  · show D₂.height (ι y) < 0 ↔ y ∈ V
    by_cases hy : ι y ∈ Φ.symm '' bendRoom
    · rw [(hV y).1 hy]
      obtain ⟨z, hz, hzy⟩ := hy
      rw [← hzy, hroomv z hz,
        show Φ (Φ.symm z) = z from Φ.right_inv' (hready.subset_target hz)]
      constructor <;> intro h0 <;> nlinarith [hready.pos]
    · rw [(hV y).2 hy, hfar _ fun hy' => hy (image_mono hsub hy')]

/-- Isotopies, handleslides, diffeomorphisms and outer stabilisations of admissible diagrams keep
the property `Q` in both directions. -/
structure IsKeptByOuterMoves (Q : BalancedDiagram γ → Prop) : Prop where
  /-- An isotopy or handleslide keeps the property. -/
  move : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
    D.IsIsotopy D' ∨ D.IsHandleslide D' → (Q D ↔ Q D')
  /-- An outer stabilisation keeps the property. -/
  stabilisation : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
    IsOuterStabilisation D D' → (Q D ↔ Q D')
  /-- A diffeomorphism keeps the property. -/
  diffeomorphic : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
    D.AreDiffeomorphic D' → (Q D ↔ Q D')

variable {Q : BalancedDiagram γ → Prop}

/-- A diffeomorphism from an admissible diagram ends at one with the same property. -/
theorem IsKeptByOuterMoves.of_areDiffeomorphic (hQ : IsKeptByOuterMoves Q)
    {D D' : BalancedDiagram γ} (hD : D.IsAdmissible) (h : D.AreDiffeomorphic D') :
    D'.IsAdmissible ∧ (Q D ↔ Q D') := by
  obtain ⟨-, e, σ, τ, -, hiso⟩ := h.exists_surfaceIso
  have hD' := hiso.isAdmissible_iff.2 hD
  exact ⟨hD', hQ.diffeomorphic hD hD' h⟩

/-- Admissible diagrams with one surface have the property together. -/
theorem IsKeptByOuterMoves.iff_of_range_eq (hQ : IsKeptByOuterMoves Q)
    {D D' : BalancedDiagram γ} (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : range D'.inclusion = range D.inclusion) : Q D ↔ Q D' := by
  obtain ⟨D'', hchain, hr, σ, τ, hc⟩ := BalancedDiagram.exists_joined_of_range_eq h
  have hcar : D''.IsCarriedTo D' := ⟨fun _ => Diffeomorph.refl (𝓡∂ 3) M ∞, contMDiff_snd,
    fun _ => rfl, fun _ _ _ => rfl, σ, τ, hr.symm.trans (image_id _).symm, fun i =>
      ⟨(congrArg range (hc i).1).symm.trans (image_id _).symm,
        (congrArg range (hc i).2).symm.trans (image_id _).symm⟩⟩
  obtain ⟨-, e, σ', τ', -, hsurf⟩ := hcar.areDiffeomorphic.exists_surfaceIso
  have hD'' : D''.IsAdmissible := hsurf.isAdmissible_iff.1 hD'
  suffices key : ∀ X : BalancedDiagram γ, X.IsAdmissible → D''.IsIsotopy X → (Q D ↔ Q X) from
    (key D'' hD'' (.refl D'')).trans (hQ.diffeomorphic hD'' hD' hcar.areDiffeomorphic)
  clear hr hc hcar hsurf hD'' hD' σ τ σ' τ' e
  induction hchain with
  | refl => exact fun X hX hiso => hQ.move hD hX (Or.inl hiso)
  | @tail X Y _ hstep ih =>
    intro E hE hiso
    rcases hstep with hi | hs
    · exact ih E hE (hi.trans hiso)
    · obtain ⟨E₁, E₂, h₁, h₂, hX, hY, hm⟩ := BalancedDiagram.exists_admissible_handleslide hs
      exact ((ih E₁ h₁ hX).trans (hQ.move h₁ h₂ (Or.inr hm))).trans
        (hQ.move h₂ hE (Or.inl (hY.symm.trans hiso)))

omit [T2Space P] in
/-- Bends lead to an admissible diagram with the bent side and the property of the first. -/
theorem IsKeptByOuterMoves.exists_of_bends (hQ : IsKeptByOuterMoves Q)
    (hι : IsInteriorModel (n := 3) ι) (D : BalancedDiagram γ) (hD : D.IsAdmissible) {W : Set P}
    (h : Relation.ReflTransGen Bridge.Stable.IsBend (lowerSide ι D.height) W) :
    ∃ E : BalancedDiagram γ, E.IsAdmissible ∧ (Q D ↔ Q E) ∧ lowerSide ι E.height = W := by
  induction h with
  | refl => exact ⟨D, hD, Iff.rfl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨X, hX, hDX, rfl⟩ := ih
    obtain ⟨E, D₁, D₂, hE, hiso, hD₁, hdiff, hst, hD₂, hlow⟩ :=
      exists_isOuterStabilisation_of_isBend hι X hX hstep
    exact ⟨D₂, hD₂, ((hDX.trans (hQ.move hX hE (Or.inl hiso))).trans
      (hQ.diffeomorphic hE hD₁ hdiff)).trans (hQ.stabilisation hD₁ hD₂ hst), hlow⟩

/-- **A property kept by isotopies, handleslides, diffeomorphisms and outer stabilisations holds
for all admissible diagrams once it holds for one.** -/
theorem IsKeptByOuterMoves.holds (hQ : IsKeptByOuterMoves Q) {E : BalancedDiagram γ}
    (hE : E.IsAdmissible) (h : Q E) {D : BalancedDiagram γ} (hD : D.IsAdmissible) : Q D := by
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel M
  obtain ⟨D₁, E₁, g, U, ⟨hd, -⟩, ⟨he, -⟩, -, -, ⟨hg, -⟩, hg', -⟩ := exists_common_germ D E
  obtain ⟨hD₁, hDD₁⟩ := hQ.of_areDiffeomorphic hD hd.areDiffeomorphic
  obtain ⟨hE₁, hEE₁⟩ := hQ.of_areDiffeomorphic hE he.areDiffeomorphic
  obtain ⟨W, W', hW, hW', hm⟩ := exists_bends_of_eventuallyEq hι D₁ E₁ (hg'.trans hg.symm)
  obtain ⟨X, hX, hDX, rfl⟩ := hQ.exists_of_bends hι D₁ hD₁ hW
  obtain ⟨X', hX', hEX', rfl⟩ := hQ.exists_of_bends hι E₁ hE₁ hW'
  obtain ⟨X₂, hpush, hlow, -⟩ := exists_isCarriedTo_of_isCompactlyMovable hι X hm
  obtain ⟨hX₂, hXX₂⟩ := hQ.of_areDiffeomorphic hX hpush.areDiffeomorphic
  have hr : range X'.inclusion = range X₂.inclusion := by
    rw [range_inclusion_eq_image_frontier hι, range_inclusion_eq_image_frontier hι, hlow]
  exact (((hDD₁.trans hDX).trans hXX₂).trans (hQ.iff_of_range_eq hX₂ hX' hr)).2
    (hEX'.1 (hEE₁.1 h))

end FarFloer.Sutured

end
