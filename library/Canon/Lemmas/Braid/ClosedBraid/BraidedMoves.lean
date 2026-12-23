/-
Closed braids of conjugate braids are joined through closed braids.
-/
import Canon.Lemmas.Braid.BlackboardClosure
import Canon.Lemmas.Braid.BraidedFamily
import Canon.Lemmas.Braid.ClosedBraid.WellDefined

/-!
# Closed braids of conjugate braids

The moves that connect the words of conjugate braids deform their closed braids without leaving
the closed braids about the axis.  So closed braids of words of conjugate braids are joined, after
a renumbering of the components, by a family of closed braids.

## Main definitions and results

* `Braid.BraidIsotopic L L'`: joined through braided links after a renumbering.
* `Braid.braidIsotopyClass_eq_of_mk_eq`: for two words of one braid.
* `Braid.IsClosedBraid.exists_braidIsotopic_conj`: for conjugate braids.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Braid

open ClosedBraid Knot.Link

variable {n m : ℕ}

/-- The links `L` and `L'` are joined through braided links, the components being renumbered. -/
def BraidIsotopic
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), JoinedThrough IsBraided (L.reindex σ) L'

variable {L L' L'' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Links joined through braided links are braid isotopic. -/
theorem braidIsotopic_of_joinedThrough (h : JoinedThrough IsBraided L L') : BraidIsotopic L L' :=
  ⟨1, h⟩

/-- A braided link is braid isotopic to itself. -/
theorem IsBraided.braidIsotopic_refl (h : IsBraided L) : BraidIsotopic L L :=
  ⟨1, JoinedThrough.refl h⟩

/-- Braid isotopy is symmetric. -/
theorem BraidIsotopic.symm (h : BraidIsotopic L L') : BraidIsotopic L' L := by
  obtain ⟨σ, h⟩ := h
  refine ⟨σ⁻¹, ?_⟩
  have := (h.symm).reindex σ⁻¹ fun K hK => hK.reindex σ⁻¹
  rwa [reindex_reindex, mul_inv_cancel, show L.reindex 1 = L from rfl] at this

/-- Braid isotopy is transitive. -/
theorem BraidIsotopic.trans (h : BraidIsotopic L L') (h' : BraidIsotopic L' L'') :
    BraidIsotopic L L'' := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨τ, h'⟩ := h'
  have := h.reindex τ fun K hK => hK.reindex τ
  rw [reindex_reindex] at this
  exact ⟨σ * τ, this.trans h'⟩

/-- Closed braids of one word are braid isotopic. -/
theorem IsClosedBraid.braidIsotopic {w : List (Fin (n - 1) × Bool)} (h : IsClosedBraid w L)
    (h' : IsClosedBraid w L') : BraidIsotopic L L' := by
  have hb := h.isBraided
  obtain ⟨f, hf, hL⟩ := h
  obtain ⟨f', hf', hL'⟩ := h'
  obtain ⟨σ, s, hs⟩ := exists_perm_shift_of_strands (strandPerm w) (strandPos w)
    (strandPos_add_two_pi w) hf hf' L L' hL hL'
  have hd : ∀ i t, HasDerivAt (fun t : ℝ => t + s i) 1 t := fun i t =>
    (hasDerivAt_id t).add_const (s i)
  refine ⟨σ, ?_⟩
  have hj := joinedThrough_reparam (L := L.reindex σ) (P := IsBraided)
    (fun φ hφ hp hq => (hb.reindex σ).reparam φ hφ hp hq) (fun i t => t + s i)
    (fun i => contDiff_id.add contDiff_const) (fun i t => by rw [(hd i t).deriv]; exact one_pos)
    (fun i t => by ring)
  convert hj using 1
  ext i t
  rw [hs i t]
  rfl

/-- A change of a layered end of the word is a braid isotopy. -/
theorem IsClosedBraid.exists_braidIsotopic_append {u x y : List (Fin (n - 1) × Bool)}
    {ρ : Fin n → ℤ} (hx : StrictLayered x ρ) (hy : StrictLayered y ρ)
    (hperm : strandPerm x = strandPerm y) (hL : IsClosedBraid (u ++ x) L) :
    ∃ L', IsClosedBraid (u ++ y) L' ∧ BraidIsotopic L L' := by
  obtain ⟨f, hf, hLf⟩ := hL
  have hσ : strandPerm (u ++ y) = strandPerm (u ++ x) := by
    rw [strandPerm_append, strandPerm_append, hperm]
  refine ⟨closedBraid (u ++ y) f (hσ ▸ hf), isClosedBraid_closedBraid _ _ _,
    braidIsotopic_of_joinedThrough (joinedThrough_braided_of_confHomotopic
      (confHomotopic_strandPos_append u hx hy hperm) f hf L _ hLf fun c t => ?_)⟩
  rw [closedBraid_apply, hσ]

/-- A cyclic rotation of the word is a braid isotopy. -/
theorem IsClosedBraid.exists_braidIsotopic_rotate (x : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) (hL : IsClosedBraid (w ++ [x]) L) :
    ∃ L', IsClosedBraid (x :: w) L' ∧ BraidIsotopic L L' := by
  obtain ⟨f, hf⟩ := hL
  obtain ⟨hf', hform⟩ := hf.apply_rotate x w
  have H := ConfHomotopic.comp_reparam (isConfLoop_strandPos (x :: w))
    (φ := fun θ : ℝ => θ + 2 * Real.pi / (w.length + 1)) (contDiff_id.add contDiff_const)
    (fun θ => by ring)
  exact ⟨closedBraid (x :: w) (fun c => BraidGroup.adjSwap n x.1 (f c)) hf',
    isClosedBraid_closedBraid _ _ _,
    (braidIsotopic_of_joinedThrough (joinedThrough_braided_of_confHomotopic H _ hf' _ L
      (fun c t => closedBraid_apply _ _ _ c t) hform)).symm⟩

/-- The links braid isotopic to a closed braid of a word. -/
def braidIsotopyClass (w : List (Fin (n - 1) × Bool)) :
    Set (Σ m : ℕ, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :=
  {p | ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) p.1,
    IsClosedBraid w L ∧ BraidIsotopic L p.2}

/-- A closed braid of a word is in the class of the word. -/
theorem IsClosedBraid.mem_braidIsotopyClass {w : List (Fin (n - 1) × Bool)}
    (h : IsClosedBraid w L) : ⟨m, L⟩ ∈ braidIsotopyClass w :=
  ⟨L, h, h.isBraided.braidIsotopic_refl⟩

/-- If every closed braid of `v` is braid isotopic to one of `v'`, the classes agree. -/
theorem braidIsotopyClass_eq_of_forall {v v' : List (Fin (n - 1) × Bool)}
    (H : ∀ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosedBraid v L → ∃ L', IsClosedBraid v' L' ∧ BraidIsotopic L L') :
    braidIsotopyClass v = braidIsotopyClass v' := by
  ext ⟨m, K⟩
  constructor
  · rintro ⟨L₀, h₀, e₀⟩
    obtain ⟨L₁, h₁, e₁⟩ := H _ L₀ h₀
    exact ⟨L₁, h₁, e₁.symm.trans e₀⟩
  · rintro ⟨L₀, h₀, e₀⟩
    obtain ⟨Lv, hLv⟩ := exists_isClosedBraid v
    obtain ⟨Lv', hLv', e⟩ := H _ Lv hLv
    obtain rfl : m = numCycles (strandPerm v) := h₀.eq_numCycles.trans hLv'.eq_numCycles.symm
    exact ⟨Lv, hLv, e.trans ((hLv'.braidIsotopic h₀).trans e₀)⟩

/-- The first letter of a word may be moved to its end. -/
theorem braidIsotopyClass_rotate (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    braidIsotopyClass (x :: w) = braidIsotopyClass (w ++ [x]) :=
  (braidIsotopyClass_eq_of_forall fun _ _ hL => hL.exists_braidIsotopic_rotate x w).symm

/-- **The class depends only on the braid.** -/
theorem braidIsotopyClass_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    braidIsotopyClass w = braidIsotopyClass w' := by
  have happend : ∀ (u : List (Fin (n - 1) × Bool)) {x y : List (Fin (n - 1) × Bool)}
      {ρ : Fin n → ℤ}, StrictLayered x ρ → StrictLayered y ρ → strandPerm x = strandPerm y →
      braidIsotopyClass (u ++ x) = braidIsotopyClass (u ++ y) := fun u _ _ _ hx hy hp =>
    braidIsotopyClass_eq_of_forall fun _ _ hL => hL.exists_braidIsotopic_append hx hy hp
  refine BraidGroup.wordInvariant braidIsotopyClass braidIsotopyClass_rotate
    (fun u i b => ?_) (fun u i j hij => ?_) (fun u i j hij => ?_) hw
  · have h := happend u (strictLayered_cancel i b) (strictLayered_nil _) (strandPerm_cancel i b)
    rwa [List.append_nil] at h
  · exact happend u (strictLayered_far hij) (strictLayered_far' hij) (strandPerm_far hij)
  · exact happend u (strictLayered_braid hij) (strictLayered_braid' hij) (strandPerm_braid hij)

/-- **Closed braids of conjugate braids are braid isotopic**, and have equally many
components. -/
theorem IsClosedBraid.exists_braidIsotopic_conj {w w' : List (Fin (n - 1) × Bool)}
    (γ : BraidGroup n)
    (hw : BraidGroup.mk n (FreeGroup.mk w') = γ * BraidGroup.mk n (FreeGroup.mk w) * γ⁻¹)
    (h : IsClosedBraid w L) {m' : ℕ}
    {C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}
    (h' : IsClosedBraid w' C) : ∃ e : m = m', BraidIsotopic (e ▸ L) C := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n γ
  obtain ⟨u, rfl⟩ : ∃ u, FreeGroup.mk u = x := Quot.exists_rep x
  have hword : BraidGroup.mk n (FreeGroup.mk w') =
      BraidGroup.mk n (FreeGroup.mk (u ++ (w ++ FreeGroup.invRev u))) := by
    rw [hw, ← map_inv, ← map_mul, ← map_mul, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk,
      List.append_assoc]
  have hback : BraidGroup.mk n (FreeGroup.mk ((w ++ FreeGroup.invRev u) ++ u)) =
      BraidGroup.mk n (FreeGroup.mk w) := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, inv_mul_cancel_right]
  have hclass : braidIsotopyClass w' = braidIsotopyClass w :=
    (braidIsotopyClass_eq_of_mk_eq hword).trans
      ((BraidGroup.wordInvariant_rotate _ braidIsotopyClass_rotate u _).trans
        (braidIsotopyClass_eq_of_mk_eq hback))
  obtain ⟨L₁, h₁, e₁⟩ := hclass.symm ▸ h.mem_braidIsotopyClass
  obtain rfl : m = m' := h₁.eq_numCycles.trans h'.eq_numCycles.symm
  exact ⟨rfl, e₁.symm.trans (h₁.braidIsotopic h')⟩

end Braid
