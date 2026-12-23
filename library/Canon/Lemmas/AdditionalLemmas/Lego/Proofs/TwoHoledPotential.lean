/-
The labels of the moves of a torus with two holes, from labels of its curves which cancel round
pentagons.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Nonseparating
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CurvePotential
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CurvePotentials

/-!
# The torus with two holes and its pentagons

One of the two curves of a marking of a torus with two holes does not separate it.  So the labels of
its two curves are the differences of a function, if the labels of curves cancel round pentagons, and
then the labels of the moves are differences too.

## Main results

* `AdditionalLemmas.Lego.isPreconnected_compl_or`: one of two curves of a marking does not separate.
* `AdditionalLemmas.Lego.IsEssentialLabel.exists_potential_of_isPentagonal`: the labels of the moves.
-/

open scoped Manifold ContDiff
open Set Surface BordismPresentation BordismPresentation.Markings BordismPresentation.CurveComplex

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {T : Type*} [TopologicalSpace T] {e : T ≃ₜ ↥(I.interior S)}

/-- The complement of the place of a set. -/
theorem isPreconnected_compl_iff {C : Set T} :
    IsPreconnected (I.interior S \ place e C) ↔ IsPreconnected Cᶜ := by
  have h : Topology.IsEmbedding fun x : T => (e x : S) := .comp .subtypeVal e.isEmbedding
  rw [← h.isInducing.isPreconnected_image, image_compl_eq_range_sdiff_image h.injective]
  exact iff_of_eq (congrArg _ (congrArg (· \ _) (by
    rw [show (fun x : T => (e x : S)) = Subtype.val ∘ e from rfl, range_comp, e.surjective.range_eq,
      image_univ, Subtype.range_val])))

variable [IsManifold I ∞ S] {X : ESurface I S}

/-- **One of two curves** of a marking of a torus with two holes does not separate it. -/
theorem isPreconnected_compl_or (hS : IsOfType S 1 2 0) {M : Marking X} {C D : Set T}
    (hC : place e C ∈ M.curves) (hD : place e D ∈ M.curves) (hne : C ≠ D) :
    IsPreconnected Cᶜ ∨ IsPreconnected Dᶜ := by
  have hI := isAdapted_interior (isConnected_interior X hS) M
  obtain ⟨c, hc, h⟩ := exists_isPreconnected_sdiff hI (hS.interior I X.finrank_eq_two) one_ne_zero
  have hsub : {place e C, place e D} ⊆ inner M (I.interior S) := by
    rintro _ (rfl | rfl)
    exacts [⟨hC, curve_subset_interior M hC⟩, ⟨hD, curve_subset_interior M hD⟩]
  have h2 := ncard_inner_interior hS M
  rw [← eq_of_subset_of_ncard_le hsub (by
    rw [ncard_pair fun h => hne (place_injective h)]
    omega) (finite_inner M _)] at hc
  rw [← isPreconnected_compl_iff (e := e), ← isPreconnected_compl_iff (e := e)]
  rcases hc with rfl | rfl
  exacts [.inl h, .inr h]

variable [FiniteDimensional ℝ E] [T2Space S] {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ} {P : Finset (standard 1)}
  {e : puncturedTorus P ≃ₜ ↥(I.interior S)}

/-- **The moves of a torus with two holes.**  Flat labels of the moves are the differences of a
function on the classes, if the labels of the essential curves cancel round pentagons. -/
theorem IsEssentialLabel.exists_potential_of_isPentagonal [CompactSpace (standard 1)]
    [ConnectedSpace (puncturedTorus P)] {L : {C : Set (puncturedTorus P) // IsEssentialCurve C} →
      {C : Set (puncturedTorus P) // IsEssentialCurve C} → Γ}
    {G : {C : Set (puncturedTorus P) // IsEssentialCurve C} → StandardMarking X → Γ}
    (hG : IsEssentialLabel θ e L G) (hθ : IsFlat θ) (h4 : IsSimplyConnectedType 0 4)
    (hS : IsOfType S 1 2 0) (hP : P.card = 2) (hL : IsPentagonal L) :
    ∃ f : StandardMarkingClass X → Γ, ∀ a b, (Surface.legoGraph X).Adj a b →
      θ a b = (f a)⁻¹ * f b := by
  obtain ⟨ψ, hψ⟩ := exists_potential_curve hP hG.isCocycle hL
  refine hG.exists_potential hθ h4 hS (by norm_num) (ψ := ψ) fun {C D M} hC hD hCD => ?_
  have hne : C.1 ≠ D.1 := fun h => by
    obtain ⟨x, hx⟩ := C.2.1.isConnected.nonempty
    exact disjoint_left.1 hCD hx (h ▸ hx)
  rcases isPreconnected_compl_or hS hC hD hne with h | h
  · exact hψ C D hCD h
  · rw [eq_inv_of_mul_eq_one_left (hG.isCocycle.mul_symm C D (literalGraph_adj_of_disjoint hCD)),
      hψ D C hCD.symm h, mul_inv_rev, inv_inv]

end AdditionalLemmas.Lego
