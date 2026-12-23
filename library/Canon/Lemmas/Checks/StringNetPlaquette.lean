/-
The plaquette term of the Levin-Wen model with a boundary is determined by the loops.
-/
import Canon.Lemmas.StringNet.GappedBoundary.PlaquetteTerm

/-!
# The terms of the Levin-Wen model with a boundary

The term of a plaquette is a combination of the loops in it with the simple colours. Here the
weights are recovered from what the source says about the terms: they are projectors, and a loop
next to one changes it by the dimension of its colour only. The terms of the vertices follow from
those of the plaquettes.

## Main results

* `Checks.plaquetteLoop_mul_plaquetteTerm`, `Checks.plaquetteTerm_mul_plaquetteLoop`: a loop is
  absorbed by the term of its plaquette.
* `Checks.eq_plaquetteTerm_of_absorbs`: the term is the only projector, not zero, among the
  combinations of the loops that absorb the loops.
* `Checks.commute_term_plaquetteLoop`: the terms of the vertices and of the other plaquettes
  commute with every loop.
* `Checks.forall_term_apply_eq_iff`: a state fixed by the terms of all plaquettes is fixed by
  those of all vertices.
-/

universe w v u v₂ u₂

noncomputable section

namespace Checks

open CategoryTheory MonoidalCategory TensorCat StringNet StringNet.SurfaceLattice
open PivotalCategoryB (scalarDim)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C] [IsSpherical C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [IsModuleCategory k C M] [IsSemisimple M]
  {V W E : Type*} {L : SurfaceLattice V W E}
  [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

/-- A loop on the left of the term of its plaquette changes it by the dimension of its colour. -/
theorem plaquetteLoop_mul_plaquetteTerm (p : L.Plaquette) (X : C) :
    L.plaquetteLoop k C M p X * L.plaquetteTerm k C M p =
      scalarDim k X • L.plaquetteTerm k C M p := by
  rw [plaquetteTerm_eq_loopProjector]
  refine mul_loopProjector_of_forall k (fun X : C => L.plaquetteLoop k C M p X) (fun X => ?_) X
    (Or.inl fun b => plaquetteLoop_mul p _ _)
  simp only [plaquetteLoop_eq_onePlaquette]
  exact colourOperator_onePlaquette_eq_sum p (fun _ => id) (fun _ => id) X

/-- A loop on the right of the term of its plaquette changes it by the dimension of its colour. -/
theorem plaquetteTerm_mul_plaquetteLoop (p : L.Plaquette) (X : C) :
    L.plaquetteTerm k C M p * L.plaquetteLoop k C M p X =
      scalarDim k X • L.plaquetteTerm k C M p := by
  rw [plaquetteTerm_eq_loopProjector]
  refine loopProjector_mul_of_forall k (fun X : C => L.plaquetteLoop k C M p X) (fun X => ?_) X
    (Or.inl fun b => plaquetteLoop_mul p _ _)
  simp only [plaquetteLoop_eq_onePlaquette]
  exact colourOperator_onePlaquette_eq_sum p (fun _ => id) (fun _ => id) X

/-- **The weights of the loops.** Let `T` be a combination of the loops of the simple colours in a
plaquette. If it is a projector, is not zero, and every loop next to it changes it by the dimension
of its colour, then it is the term of the plaquette. -/
theorem eq_plaquetteTerm_of_absorbs [CharZero k] {p : L.Plaquette} {c : SimpleClass C → k}
    {T : Module.End k (L.Space k C M)} (hT : T = ∑ a, c a • L.plaquetteLoop k C M p a.out)
    (hi : IsIdempotentElem T) (h0 : T ≠ 0)
    (hl : ∀ b : SimpleClass C, L.plaquetteLoop k C M p b.out * T = scalarDim k b.out • T) :
    T = L.plaquetteTerm k C M p := by
  have hD : ∑ a : SimpleClass C, scalarDim k a.out ^ 2 ≠ 0 := by
    have h := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
    rwa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at h
  have h1 : L.plaquetteTerm k C M p * T = T := by
    rw [plaquetteTerm, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, smul_mul_assoc,
      Finset.sum_mul]
    simp_rw [smul_mul_assoc, hl, smul_smul, ← pow_two]
    rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hD, one_smul]
  have h2 : L.plaquetteTerm k C M p * T =
      (∑ a, c a * scalarDim k a.out) • L.plaquetteTerm k C M p := by
    rw [hT, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_smul_comm, plaquetteTerm_mul_plaquetteLoop, smul_smul]
  set z := ∑ a, c a * scalarDim k a.out
  have h3 : T = z • L.plaquetteTerm k C M p := h1.symm.trans h2
  have h4 : T * T = z • T := by
    conv_lhs => lhs; rw [h3]
    rw [smul_mul_assoc, h1]
  have h5 : (z - 1) • T = 0 := by rw [sub_smul, one_smul, ← h4, hi.eq, sub_self]
  rw [h3, sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right h0), one_smul]

/-- A loop commutes with the terms of all vertices and with those of the other plaquettes. -/
theorem commute_term_plaquetteLoop (p : L.Plaquette) (X : C) (i : V ⊕ W ⊕ L.Plaquette)
    (hi : i ≠ .inr (.inr p)) : Commute (L.term k C M i) (L.plaquetteLoop k C M p X) := by
  rcases i with v | w | q
  · exact commute_vertexTerm_plaquetteLoop p X v
  · exact commute_boundaryVertexTerm_plaquetteLoop p X w
  · have hq : q ≠ p := fun h => hi (by rw [h])
    change Commute (L.plaquetteTerm k C M q) _
    simp only [plaquetteTerm, finsum_eq_sum_of_fintype]
    exact (Commute.sum_left _ _ _ fun a _ =>
      (commute_plaquetteLoop hq a.out X).smul_left _).smul_left _

omit [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W] in
/-- An operator that keeps the loops in a plaquette on its left keeps the term of the plaquette. -/
theorem mul_plaquetteTerm_eq {T : Module.End k (L.Space k C M)} {p : L.Plaquette}
    (h : ∀ X : C, T * L.plaquetteLoop k C M p X = L.plaquetteLoop k C M p X) :
    T * L.plaquetteTerm k C M p = L.plaquetteTerm k C M p := by
  simp only [plaquetteTerm, finsum_eq_sum_of_fintype, mul_smul_comm, Finset.mul_sum, h]

omit [DecidableEq E] [DecidableEq W] in
/-- **The conditions of the plaquettes imply those of the vertices.** A loop kills the states with
an unstable spin at a corner of its plaquette, so a state that the terms of all plaquettes fix is
fixed by the terms of all vertices. -/
theorem forall_term_apply_eq_iff (ψ : L.Space k C M) :
    (∀ i, L.term k C M i ψ = ψ) ↔ ∀ p : L.Plaquette, L.plaquetteTerm k C M p ψ = ψ := by
  refine ⟨fun h p => h (.inr (.inr p)), fun h i => ?_⟩
  have key : ∀ (T : Module.End k (L.Space k C M)) (p : L.Plaquette),
      (∀ X : C, T * L.plaquetteLoop k C M p X = L.plaquetteLoop k C M p X) → T ψ = ψ :=
    fun T p hT => by
      conv_lhs => rw [← h p]
      rw [← Module.End.mul_apply, mul_plaquetteTerm_eq hT, h p]
  rcases i with v | w | p
  · exact key _ (L.plaquetteAt (L.cornerSides (.inl (v, 0))).1) fun X =>
      vertexTerm_mul_plaquetteLoop _ X ⟨0, rfl⟩
  · exact key _ (L.plaquetteAt (L.cornerSides (.inr (w, true))).1) fun X =>
      boundaryVertexTerm_mul_plaquetteLoop _ X ⟨true, rfl⟩
  · exact h p

end Checks
