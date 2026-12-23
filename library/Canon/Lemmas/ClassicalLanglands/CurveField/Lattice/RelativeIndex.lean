/-
The relative index of commensurable subspaces.
-/
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The relative index

For subspaces `M`, `N` with finite-dimensional quotients by their intersection, the index is the
difference of the two dimensions.  It may be computed over any smaller common subspace, adds up,
and is invariant under isomorphisms.

## Main definitions

* `CurveField.IsCommensurable`, `CurveField.relIndex`.

## Main results

* `CurveField.relIndex_eq_of_le`, `CurveField.IsCommensurable.trans`, `CurveField.relIndex_add`.
-/

open Module

namespace CurveField

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The dimension of `M` modulo its intersection with `N`. -/
noncomputable def quotDim (M N : Submodule k V) : ℕ :=
  finrank k (M ⧸ N.comap M.subtype)

/-- `M / (M ⊓ N)` is finite dimensional. -/
def IsFiniteOver (M N : Submodule k V) : Prop :=
  FiniteDimensional k (M ⧸ N.comap M.subtype)

/-- Two subspaces are commensurable. -/
def IsCommensurable (M N : Submodule k V) : Prop :=
  IsFiniteOver M N ∧ IsFiniteOver N M

/-- The relative index. -/
noncomputable def relIndex (M N : Submodule k V) : ℤ :=
  (quotDim M N : ℤ) - quotDim N M

/-- A subspace modulo a larger one. -/
theorem isFiniteOver_of_le {M N : Submodule k V} (h : M ≤ N) :
    IsFiniteOver M N ∧ quotDim M N = 0 := by
  have : Subsingleton (M ⧸ N.comap M.subtype) := Submodule.Quotient.subsingleton_iff.2
    (eq_top_iff.2 fun v _ => h v.2)
  exact ⟨Module.Finite.of_finite, finrank_zero_of_subsingleton⟩

/-- Only the intersection matters. -/
theorem comap_inf_subtype (M N : Submodule k V) :
    (M ⊓ N).comap M.subtype = N.comap M.subtype := by
  ext v
  simp

/-- **The tower.** -/
theorem isFiniteOver_trans {C D M : Submodule k V} (hCD : C ≤ D) (hDM : D ≤ M) :
    (IsFiniteOver M C ↔ IsFiniteOver M D ∧ IsFiniteOver D C) ∧
      (IsFiniteOver M C → quotDim M C = quotDim M D + quotDim D C) := by
  let f : D ⧸ C.comap D.subtype →ₗ[k] M ⧸ C.comap M.subtype :=
    Submodule.mapQ _ _ (Submodule.inclusion hDM) fun v hv => hv
  let g : M ⧸ C.comap M.subtype →ₗ[k] M ⧸ D.comap M.subtype :=
    Submodule.mapQ _ _ LinearMap.id fun v hv => hCD hv
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun z hz => ?_
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    have hz' : (Submodule.Quotient.mk (Submodule.inclusion hDM v) : M ⧸ C.comap M.subtype) = 0 := hz
    exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.Quotient.mk_eq_zero _).1 hz' :)
  have hg : Function.Surjective g := fun z => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hker : LinearMap.ker g = f.range := by
    refine le_antisymm (fun z hz => ?_) ?_
    · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
      rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply,
        Submodule.Quotient.mk_eq_zero] at hz
      exact ⟨Submodule.Quotient.mk ⟨v, hz⟩, rfl⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
      exact (Submodule.Quotient.mk_eq_zero _).2 v.2
  have hiff : IsFiniteOver M C ↔ IsFiniteOver M D ∧ IsFiniteOver D C := by
    constructor
    · intro h
      have : FiniteDimensional k (M ⧸ C.comap M.subtype) := h
      exact ⟨Module.Finite.of_surjective g hg, Module.Finite.of_injective f hf⟩
    · rintro ⟨h1, h2⟩
      have : FiniteDimensional k (M ⧸ D.comap M.subtype) := h1
      have : FiniteDimensional k (D ⧸ C.comap D.subtype) := h2
      have : Module.Finite k (LinearMap.ker g) := hker ▸ Module.Finite.range f
      have : Module.Finite k ((M ⧸ C.comap M.subtype) ⧸ LinearMap.ker g) :=
        Module.Finite.equiv (g.quotKerEquivOfSurjective hg).symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker g)
  refine ⟨hiff, fun h => ?_⟩
  have : FiniteDimensional k (M ⧸ C.comap M.subtype) := h
  have h1 := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hg, finrank_top, hker, LinearMap.finrank_range_of_inj hf] at h1
  exact h1.symm

/-- The intersection in place of the smaller space. -/
theorem quotDim_inf (M N : Submodule k V) :
    (IsFiniteOver M (M ⊓ N) ↔ IsFiniteOver M N) ∧ quotDim M (M ⊓ N) = quotDim M N := by
  rw [IsFiniteOver, IsFiniteOver, quotDim, quotDim, comap_inf_subtype]
  exact ⟨Iff.rfl, rfl⟩

/-- **The index over a smaller common subspace.** -/
theorem relIndex_eq_of_le {C M N : Submodule k V} (hM : C ≤ M) (hN : C ≤ N)
    (hfM : IsFiniteOver M C) (hfN : IsFiniteOver N C) :
    IsCommensurable M N ∧ relIndex M N = (quotDim M C : ℤ) - quotDim N C := by
  obtain ⟨h1, h1'⟩ := isFiniteOver_trans (le_inf hM hN) (inf_le_left : M ⊓ N ≤ M)
  obtain ⟨h2, h2'⟩ := isFiniteOver_trans (le_inf hN hM) (inf_le_left : N ⊓ M ≤ N)
  refine ⟨⟨(quotDim_inf M N).1.1 (h1.1 hfM).1, (quotDim_inf N M).1.1 (h2.1 hfN).1⟩, ?_⟩
  rw [relIndex, h1' hfM, h2' hfN, (quotDim_inf M N).2, (quotDim_inf N M).2, inf_comm N M]
  push_cast
  ring

/-- Intersections keep finiteness. -/
theorem IsFiniteOver.inf_right {M N P : Submodule k V} (h : IsFiniteOver M N) (hP : P ≤ M) :
    IsFiniteOver P N := by
  have : FiniteDimensional k (M ⧸ N.comap M.subtype) := h
  refine Module.Finite.of_injective
    (Submodule.mapQ (N.comap P.subtype) (N.comap M.subtype) (Submodule.inclusion hP) fun v hv => hv)
    ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
  have hz' : (Submodule.Quotient.mk (Submodule.inclusion hP v) : M ⧸ N.comap M.subtype) = 0 := hz
  exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.Quotient.mk_eq_zero _).1 hz' :)

/-- A common subspace of finite codimension. -/
theorem IsCommensurable.isFiniteOver_inf {M N P : Submodule k V} (h : IsCommensurable M N)
    (h' : IsCommensurable N P) : IsFiniteOver M (M ⊓ N ⊓ P) := by
  refine ((isFiniteOver_trans (inf_le_left : M ⊓ N ⊓ P ≤ M ⊓ N) inf_le_left).1).2
    ⟨(quotDim_inf M N).1.2 h.1, ?_⟩
  exact (quotDim_inf (M ⊓ N) P).1.2 (h'.1.inf_right inf_le_right)

/-- Commensurability is symmetric. -/
theorem IsCommensurable.symm {M N : Submodule k V} (h : IsCommensurable M N) :
    IsCommensurable N M :=
  ⟨h.2, h.1⟩

/-- **The index adds up.** -/
theorem relIndex_add {M N P : Submodule k V} (h : IsCommensurable M N) (h' : IsCommensurable N P) :
    IsCommensurable M P ∧ relIndex M P = relIndex M N + relIndex N P := by
  set C := M ⊓ N ⊓ P with hC
  have hM : IsFiniteOver M C := h.isFiniteOver_inf h'
  have hP : IsFiniteOver P C := by
    have := h'.symm.isFiniteOver_inf h.symm
    rwa [show P ⊓ N ⊓ M = C by rw [hC]; ac_rfl] at this
  have hN : IsFiniteOver N C := by
    refine ((isFiniteOver_trans (C := C) (D := M ⊓ N) (M := N) inf_le_left inf_le_right).1).2
      ⟨?_, (quotDim_inf (M ⊓ N) P).1.2 (h'.1.inf_right inf_le_right)⟩
    rw [inf_comm]
    exact (quotDim_inf N M).1.2 h.2
  have h1 := relIndex_eq_of_le (C := C) (inf_le_left.trans inf_le_left)
    (inf_le_left.trans inf_le_right) hM hN
  have h2 := relIndex_eq_of_le (C := C) (inf_le_left.trans inf_le_right) inf_le_right hN hP
  have h3 := relIndex_eq_of_le (C := C) (inf_le_left.trans inf_le_left) inf_le_right hM hP
  exact ⟨h3.1, by rw [h1.2, h2.2, h3.2]; ring⟩

/-- A subspace against itself. -/
theorem relIndex_self (M : Submodule k V) : IsCommensurable M M ∧ relIndex M M = 0 :=
  ⟨⟨(isFiniteOver_of_le le_rfl).1, (isFiniteOver_of_le le_rfl).1⟩, sub_self _⟩

/-- Exchanging the two. -/
theorem relIndex_swap (M N : Submodule k V) : relIndex N M = -relIndex M N := by
  rw [relIndex, relIndex]
  ring

/-- **The index is invariant under isomorphisms.** -/
theorem relIndex_map {W : Type*} [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] W) {M N : Submodule k V} (h : IsCommensurable M N) :
    IsCommensurable (M.map e.toLinearMap) (N.map e.toLinearMap) ∧
      relIndex (M.map e.toLinearMap) (N.map e.toLinearMap) = relIndex M N := by
  have key : ∀ M N : Submodule k V, Nonempty ((M ⧸ N.comap M.subtype) ≃ₗ[k]
      M.map e.toLinearMap ⧸ (N.map e.toLinearMap).comap (M.map e.toLinearMap).subtype) :=
    fun M N => ⟨Submodule.Quotient.equiv _ _ (e.submoduleMap M) <| by
      ext ⟨w, hw⟩
      constructor
      · rintro ⟨v, hv, hvw⟩
        rw [← hvw]
        exact ⟨_, hv, rfl⟩
      · rintro ⟨v, hv, hvw⟩
        obtain ⟨u, hu, huw⟩ := hw
        have huv : u = v := e.injective (huw.trans hvw.symm)
        exact ⟨⟨u, hu⟩, huv ▸ hv, Subtype.ext huw⟩⟩
  obtain ⟨e₁⟩ := key M N
  obtain ⟨e₂⟩ := key N M
  have : FiniteDimensional k (M ⧸ N.comap M.subtype) := h.1
  have : FiniteDimensional k (N ⧸ M.comap N.subtype) := h.2
  refine ⟨⟨Module.Finite.equiv e₁, Module.Finite.equiv e₂⟩, ?_⟩
  rw [relIndex, relIndex, quotDim, quotDim, quotDim, quotDim, ← e₁.finrank_eq, ← e₂.finrank_eq]

/-- One step of codimension one. -/
theorem relIndex_eq_one {M N : Submodule k V} (hle : N ≤ M) {v : V} (hv : v ∈ M) (hvN : v ∉ N)
    (hspan : ∀ w ∈ M, ∃ c : k, w - c • v ∈ N) : IsCommensurable M N ∧ relIndex M N = 1 := by
  have hne : (N.comap M.subtype).mkQ ⟨v, hv⟩ ≠ 0 := fun h =>
    hvN ((Submodule.Quotient.mk_eq_zero (N.comap M.subtype)).1 h)
  have hone : finrank k (M ⧸ N.comap M.subtype) = 1 := by
    refine (finrank_eq_one_iff_of_nonzero' _ hne).2 fun z => ?_
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨c, hc⟩ := hspan w w.2
    refine ⟨c, ?_⟩
    rw [← map_smul]
    exact ((Submodule.Quotient.eq (N.comap M.subtype)).2 hc).symm
  refine ⟨⟨Module.finite_of_finrank_pos (by omega), (isFiniteOver_of_le hle).1⟩, ?_⟩
  rw [relIndex, (isFiniteOver_of_le hle).2, show quotDim M N = 1 from hone]
  rfl

end CurveField
