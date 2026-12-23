/-
Cobordisms in the cylinder with and without closed components.
-/
import Canon.Lemmas.BarNatan.Underlying.Functor

/-!
# Closed components of embedded cobordisms

A closed component of one of several surfaces is one of their stack.  So a surface without closed
components is not isotopic to a stack of surfaces, one of which has a closed component.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_strictMono_arg`: finitely many points of the unit circle may be
  numbered counterclockwise.
* `RefinedNotions.EmbeddedLocal.comp_homMk_comp_ne`: no stack with a closed component is isotopic to a
  surface without closed components.
-/

open Set Metric CategoryTheory BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open BarNatan.Underlying FurtherNotions AlgebraicTopology

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- Finitely many points of the unit circle may be numbered counterclockwise. -/
theorem exists_strictMono_arg {B : Set ℂ} (hB : B.Finite) (h : B ⊆ sphere 0 1) :
    ∃ (k : ℕ) (b : Fin k → ℂ), (StrictMono fun i => (b i).arg) ∧ range b = B := by
  set s : Finset ℝ := hB.toFinset.image Complex.arg
  have key : ∀ i, ∃ z ∈ B, z.arg = s.orderEmbOfFin rfl i := fun i => by
    obtain ⟨z, hz, hi⟩ := Finset.mem_image.1 (s.orderEmbOfFin_mem rfl i)
    exact ⟨z, hB.mem_toFinset.1 hz, hi⟩
  choose b hb hbi using key
  refine ⟨_, b, fun i j hij => ?_, Subset.antisymm (range_subset_iff.2 hb) fun z hz => ?_⟩
  · simp only [hbi]
    exact (s.orderEmbOfFin rfl).strictMono hij
  · have h1 : z.arg ∈ range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hB.mem_toFinset.2 hz))
    obtain ⟨i, hi⟩ := h1
    refine ⟨i, Complex.ext_norm_arg ?_ ((hbi i).trans hi)⟩
    rw [mem_sphere_zero_iff_norm.1 (h (hb i)), mem_sphere_zero_iff_norm.1 (h hz)]

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C : Set (ℂ × ℝ)}
  {hb : StrictMono fun i => (b i).arg} {hS : IsSmoothing (range b) S}
  {hS' : IsSmoothing (range b) S'}

/-- The underlying cobordism has closed components exactly if the surface has. -/
theorem closed_eq_zero_iff (hC : IsCobordism (range b) S' S C)
    {X : Cobordism (smoothing hb hS) (smoothing hb hS')} (hX : IsUnderlying hb hS hS' C X) :
    X.closed = 0 ↔ closedPieces C = ∅ := by
  have hfin : (closedPieces C).Finite := by
    have := locallyConnectedSpace_of_isNeatSurface hC.2.2.2.2.1 hC.2.2.1.isClosed hC.2.2.2.1
    exact (finite_pieces hC.2.2.1).subset fun _ h => h.1
  constructor
  · intro h
    refine eq_empty_of_forall_notMem fun P hP => ?_
    have := locallyConnectedSpace_of_isNeatSurface hC.2.2.2.2.1 hC.2.2.1.isClosed hC.2.2.2.1
    have hPC := subset_of_mem_pieces hP.1
    obtain ⟨x, hx, e⟩ := id hP.1
    obtain ⟨g, hg⟩ := exists_genus (isNeatSurface_of_isClosed_sdiff hC.2.2.2.2.1 hPC
        (isClosed_sdiff_of_mem_pieces hC.2.2.1.isClosed hP.1))
      (hC.2.2.1.of_isClosed_subset (isClosed_of_mem_pieces hC.2.2.1.isClosed hP.1) hPC)
      (e ▸ isConnected_connectedComponentIn_iff.2 hx) (hPC.trans hC.2.2.2.1)
    have h0 : pieces (border P) = ∅ := by rw [border, sdiff_eq_empty.2 hP.2, pieces, image_empty]
    rw [h0, ncard_empty] at hg
    have h1 := hX.count_closed g
    rw [h, Multiset.count_zero, eq_comm, ncard_eq_zero (hfin.subset fun _ h => h.1)] at h1
    exact notMem_empty P (h1.subset ⟨hP, by simpa using hg⟩)
  · intro h
    refine Multiset.ext.2 fun g => ?_
    rw [hX.count_closed, h]
    simp

/-- A closed component of one of three cobordisms is one of their composite. -/
theorem closed_le_closed_comp_comp {k : ℕ} {O₁ O₂ O₃ O₄ : Smoothing k} (X : Cobordism O₁ O₂)
    (Y : Cobordism O₂ O₃) (Z : Cobordism O₃ O₄) : Y.closed ≤ (X.comp (Y.comp Z)).closed := by
  have h : ∀ a y z c d : Multiset ℕ, y ≤ a + (y + z + c) + d := fun a y z c d =>
    (((Multiset.le_add_right y z).trans (Multiset.le_add_right _ c)).trans
      (Multiset.le_add_left _ a)).trans (Multiset.le_add_right _ d)
  exact h _ _ _ _ _

/-- **Stacks with closed components.** If one of three surfaces has a closed component, then their
stack is not isotopic to a surface without closed components. -/
theorem comp_homMk_comp_ne {B : Set ℂ} {S S' T T' : EmbeddedCob3 B} (f : T ⟶ S) (g : S' ⟶ T')
    {C D : Set (ℂ × ℝ)} (hC : IsCobordism B (curve S') (curve S) C) (hv : IsVertical C)
    (hD : IsCobordism B (curve T') (curve T) D) (hv' : IsVertical D)
    (h : (closedPieces C).Nonempty) (h' : closedPieces D = ∅) :
    f ≫ homMk C hC hv ≫ g ≠ homMk D hD hv' := by
  obtain ⟨k, b, hb, rfl⟩ := exists_strictMono_arg hC.1.1 (hC.1.2.2.2.2 ▸ inter_subset_right)
  intro e
  have e' := congrArg (forget hb rfl).map e
  rw [Functor.map_comp, Functor.map_comp] at e'
  have h1 := (closed_eq_zero_iff hC ((forget_map_homMk_eq_iff hb rfl).1
    (Cob3.homMk_cob ((forget hb rfl).map (homMk C hC hv))).symm)).not.2 h.ne_empty
  have h2 := (closed_eq_zero_iff hD ((forget_map_homMk_eq_iff hb rfl).1
    (Cob3.homMk_cob ((forget hb rfl).map (homMk D hD hv'))).symm)).2 h'
  refine h1 (Multiset.le_zero.1 ?_)
  rw [← h2, ← e']
  exact closed_le_closed_comp_comp _ _ _

end RefinedNotions.EmbeddedLocal
