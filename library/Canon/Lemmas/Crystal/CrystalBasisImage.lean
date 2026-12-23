/-
Crystal bases of the modules of a quantum group and their images in the whole module modulo `q L`.
-/
import Canon.Crystal.CrystalBasis
import Canon.Lemmas.Crystal.CrystalBasisSign
import Canon.Lemmas.Crystal.Residue

/-!
# Crystal bases of a module and the classes in the whole module modulo `q L`

A crystal basis `(L, B)` of a module `M` over a quantum group (`QuantumGroup.IsCrystalBasis`) has
`B` in `L / q L`.  The lemmas of the library on crystal bases are proved for sets of classes in
the quotient `M / q L` of the whole module (`Crystal.IsCrystalBasis`).  The two are linked by the
injective map `Crystal.toAmbient L` from `L / q L` to `M / q L`:
`QuantumGroup.isCrystalBasis_iff_ambient`.  Through this link the sign lemmas are read in
`L / q L`: `QuantumGroup.IsCrystalBasis.neg`, `QuantumGroup.IsCrystalBasis.neg_notMem`.
-/

namespace QuantumGroup

open scoped Pointwise

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M] [Module ℚ M]
  [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
  [IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
variable {L : Submodule Crystal.regularAtZero M}
variable {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}

/-- A pair `(L, B)`, with `B` a set of elements of `L / q L`, is a crystal basis of the module `M`
exactly when `L` and the image of `B` in `M / q L` satisfy the conditions on a crystal basis
written for classes in `M / q L`, for the weight spaces and Kashiwara's operators of `M`. -/
theorem isCrystalBasis_iff_ambient :
    IsCrystalBasis R M L B ↔
      Crystal.IsCrystalBasis
        (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M)
        (Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M)
        (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M) L
        (Crystal.toAmbient L '' B) := by
  constructor
  · intro h
    refine
      { lattice := h.lattice
        basis_indep := Crystal.linearIndependent_image_toAmbient_iff.mpr h.basis_indep
        basis_span := Crystal.span_eq_top_iff_forall_mk_mem_span.mp h.basis_span
        basis_mem := ?_
        weight_sum := h.weight_sum
        stable_e := h.stable_e
        stable_f := h.stable_f
        e_basis := ?_
        f_basis := ?_
        f_eq_iff := ?_ }
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨wt, x, hx, rfl⟩ := h.basis_mem c hc
      exact ⟨wt, x, x.2, hx, rfl⟩
    · intro i x hx hxB
      rcases h.e_basis i ⟨x, hx⟩ ((Crystal.mk_mem_image_toAmbient_iff (⟨x, hx⟩ : L)).mp hxB)
        with h2 | h2
      · exact Or.inl ((Crystal.mk_mem_image_toAmbient_iff _).mpr h2)
      · exact Or.inr ((Crystal.mk_eq_zero_iff _).mp h2)
    · intro i x hx hxB
      rcases h.f_basis i ⟨x, hx⟩ ((Crystal.mk_mem_image_toAmbient_iff (⟨x, hx⟩ : L)).mp hxB)
        with h2 | h2
      · exact Or.inl ((Crystal.mk_mem_image_toAmbient_iff _).mpr h2)
      · exact Or.inr ((Crystal.mk_eq_zero_iff _).mp h2)
    · intro i x hx y hy hxB hyB
      have h3 := h.f_eq_iff i ⟨x, hx⟩ ⟨y, hy⟩
        ((Crystal.mk_mem_image_toAmbient_iff (⟨x, hx⟩ : L)).mp hxB)
        ((Crystal.mk_mem_image_toAmbient_iff (⟨y, hy⟩ : L)).mp hyB)
      rw [Crystal.mk_eq_mk_iff, Crystal.mk_eq_mk_iff] at h3
      exact h3
  · intro h
    refine
      { lattice := h.lattice
        basis_indep := Crystal.linearIndependent_image_toAmbient_iff.mp h.basis_indep
        basis_span := Crystal.span_eq_top_iff_forall_mk_mem_span.mpr h.basis_span
        basis_mem := ?_
        weight_sum := h.weight_sum
        stable_e := h.stable_e
        stable_f := h.stable_f
        e_basis := ?_
        f_basis := ?_
        f_eq_iff := ?_ }
    · intro b hb
      obtain ⟨wt, x, hx, hxW, hxb⟩ := h.basis_mem (Crystal.toAmbient L b) ⟨b, hb, rfl⟩
      exact ⟨wt, ⟨x, hx⟩, hxW, Crystal.toAmbient_injective L hxb⟩
    · intro i x hxB
      rcases h.e_basis i x x.2 ((Crystal.mk_mem_image_toAmbient_iff x).mpr hxB) with h2 | h2
      · exact Or.inl ((Crystal.mk_mem_image_toAmbient_iff _).mp h2)
      · exact Or.inr ((Crystal.mk_eq_zero_iff _).mpr h2)
    · intro i x hxB
      rcases h.f_basis i x x.2 ((Crystal.mk_mem_image_toAmbient_iff x).mpr hxB) with h2 | h2
      · exact Or.inl ((Crystal.mk_mem_image_toAmbient_iff _).mp h2)
      · exact Or.inr ((Crystal.mk_eq_zero_iff _).mpr h2)
    · intro i x y hxB hyB
      rw [Crystal.mk_eq_mk_iff, Crystal.mk_eq_mk_iff]
      exact h.f_eq_iff i x x.2 y y.2 ((Crystal.mk_mem_image_toAmbient_iff x).mpr hxB)
        ((Crystal.mk_mem_image_toAmbient_iff y).mpr hyB)

namespace IsCrystalBasis

/-- With `(L, B)` also `(L, -B)` is a crystal basis of a module: the conditions do not fix the
signs of the members of `B`. -/
theorem neg (h : IsCrystalBasis R M L B) : IsCrystalBasis R M L (-B) := by
  rw [isCrystalBasis_iff_ambient, Set.image_neg]
  exact (isCrystalBasis_iff_ambient.mp h).neg

/-- The negative of a member of a crystal basis of a module is not a member. -/
theorem neg_notMem (h : IsCrystalBasis R M L B)
    {b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)} (hb : b ∈ B) : -b ∉ B := by
  intro hb'
  refine (isCrystalBasis_iff_ambient.mp h).neg_notMem (b := Crystal.toAmbient L b)
    ⟨b, hb, rfl⟩ ?_
  rw [← map_neg]
  exact ⟨-b, hb', rfl⟩

end IsCrystalBasis

end QuantumGroup
