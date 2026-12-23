/-
Crystal bases of the negative part of a quantum group: the link with the classes in the whole
space, and first consequences of the definition.
-/
import Canon.Crystal.Infinity
import Canon.Lemmas.Crystal.CrystalBasisSign
import Canon.Lemmas.Crystal.KashiwaraOperator
import Canon.Lemmas.Crystal.MonomialSpan
import Canon.Lemmas.Crystal.Residue

/-!
# Crystal bases of the negative part

Let `(L, B)` be a crystal basis of the negative part `f` of a quantum group, in the sense of
`QuantumGroup.LusztigAlgebraB.IsCrystalBasis`: `B` is a set of elements of `L / q L`.  The lemmas
of the library on crystal bases are proved for sets of classes in the quotient `f / q L` of the
whole space (`Crystal.IsCrystalBasis`); the two are linked by the injective map
`Crystal.toAmbient L` from `L / q L` to `f / q L`.

* `isCrystalBasis_iff_ambient`: `(L, B)` is a crystal basis of `f` exactly when `L` and the image
  of `B` in `f / q L` satisfy the conditions of a crystal basis in the generic sense, for the
  weight spaces of `f` and Kashiwara's operators of `f`.
* `IsCrystalBasis.zero_notMem`: the zero class is not a member of `B`.
* `IsCrystalBasis.mk_kashiwaraF_eq_iff`: for `b`, `b'` in `B` one has `f̃_i b = b'` if and only if
  `ẽ_i b' = b`.
* `IsCrystalBasis.neg`, `IsCrystalBasis.neg_notMem`: with `(L, B)` also `(L, -B)` is a crystal
  basis, and it is another one.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I} {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
  {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}

/-- A pair `(L, B)`, with `B` a set of elements of `L / q L`, is a crystal basis of the negative
part `f` exactly when `L` and the image of `B` in `f / q L` satisfy the conditions of a crystal
basis in the generic sense, for the weight spaces of `f` and Kashiwara's operators of `f`.  In
the generic conditions `f̃_i` may send a member of `B` to zero and the last one reads `f̃_i b = b'`
if and only if `ẽ_i b' = b`; on `f` the two forms agree because `ẽ_i f̃_i` is the identity. -/
theorem isCrystalBasis_iff_ambient :
    IsCrystalBasis C L B ↔
      Crystal.IsCrystalBasis (weightSpace C) (kashiwaraE C) (kashiwaraF C) L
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
      obtain ⟨ν, x, hx, rfl⟩ := h.basis_mem c hc
      exact ⟨ν, x, x.2, hx, rfl⟩
    · intro i x hx hxB
      rcases h.e_basis i ⟨x, hx⟩ ((Crystal.mk_mem_image_toAmbient_iff (⟨x, hx⟩ : L)).mp hxB)
        with h2 | h2
      · exact Or.inl ((Crystal.mk_mem_image_toAmbient_iff _).mpr h2)
      · exact Or.inr ((Crystal.mk_eq_zero_iff _).mp h2)
    · intro i x hx hxB
      exact Or.inl ((Crystal.mk_mem_image_toAmbient_iff _).mpr
        (h.f_basis i ⟨x, hx⟩ ((Crystal.mk_mem_image_toAmbient_iff (⟨x, hx⟩ : L)).mp hxB)))
    · intro i x hx y hy hxB hyB
      constructor
      · intro hf
        rw [Submodule.Quotient.eq] at hf ⊢
        have h1 := Crystal.apply_mem_X_smul (kashiwaraE C i) (h.stable_e i) hf
        rw [map_sub, kashiwaraE_kashiwaraF_apply] at h1
        rw [← neg_sub]
        exact neg_mem h1
      · intro he
        have hxB' := (Crystal.mk_mem_image_toAmbient_iff (⟨x, hx⟩ : L)).mp hxB
        have hyB' := (Crystal.mk_mem_image_toAmbient_iff (⟨y, hy⟩ : L)).mp hyB
        have hne : (Submodule.Quotient.mk (⟨kashiwaraE C i y, h.stable_e i y hy⟩ : L) :
            ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) ≠ 0 := by
          intro h3
          have h4 : (Submodule.Quotient.mk (⟨x, hx⟩ : L) :
              ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = 0 :=
            (Crystal.mk_eq_zero_iff _).mpr (he ▸ (Crystal.mk_eq_zero_iff _).mp h3)
          exact h.basis_indep.ne_zero ⟨_, hxB'⟩ h4
        have h5 := (Crystal.mk_eq_mk_iff _ _).mp (h.f_e_basis i ⟨y, hy⟩ hyB' hne)
        refine Eq.trans ?_ h5
        rw [Submodule.Quotient.eq]
        have h2 := Crystal.apply_mem_X_smul (kashiwaraF C i) (h.stable_f i)
          ((Submodule.Quotient.eq _).mp he)
        rw [map_sub] at h2
        rw [← neg_sub]
        exact neg_mem h2
  · intro h
    refine
      { lattice := h.lattice
        basis_indep := Crystal.linearIndependent_image_toAmbient_iff.mp h.basis_indep
        basis_span := Crystal.span_eq_top_iff_forall_mk_mem_span.mpr h.basis_span
        stable_e := h.stable_e
        stable_f := h.stable_f
        e_basis := ?_
        f_basis := ?_
        weight_sum := h.weight_sum
        basis_mem := ?_
        f_e_basis := ?_ }
    · intro i x hxB
      rcases h.e_basis i x x.2 ((Crystal.mk_mem_image_toAmbient_iff x).mpr hxB) with h2 | h2
      · exact Or.inl ((Crystal.mk_mem_image_toAmbient_iff _).mp h2)
      · exact Or.inr ((Crystal.mk_eq_zero_iff _).mpr h2)
    · intro i x hxB
      have hxB' := (Crystal.mk_mem_image_toAmbient_iff x).mpr hxB
      refine (Crystal.mk_mem_image_toAmbient_iff _).mp
        ((h.f_basis i x x.2 hxB').resolve_right fun h0 => ?_)
      have h1 := Crystal.apply_mem_X_smul (kashiwaraE C i) (h.stable_e i)
        ((Submodule.Quotient.mk_eq_zero _).mp h0)
      rw [kashiwaraE_kashiwaraF_apply] at h1
      exact h.basis_indep.ne_zero ⟨_, hxB'⟩ ((Submodule.Quotient.mk_eq_zero _).mpr h1)
    · intro b hb
      obtain ⟨ν, x, hx, hxW, hxb⟩ := h.basis_mem (Crystal.toAmbient L b) ⟨b, hb, rfl⟩
      exact ⟨ν, ⟨x, hx⟩, hxW, Crystal.toAmbient_injective L hxb⟩
    · intro i x hxB hne
      have hxB' := (Crystal.mk_mem_image_toAmbient_iff x).mpr hxB
      rw [Crystal.mk_eq_mk_iff]
      exact (h.f_eq_iff i _ (h.stable_e i x x.2) x x.2
        ((h.e_basis i x x.2 hxB').resolve_right fun h3 => hne ((Crystal.mk_eq_zero_iff _).mpr h3))
        hxB').mpr rfl

namespace IsCrystalBasis

/-- The zero class is not a member of a crystal basis of `f`. -/
theorem zero_notMem (h : IsCrystalBasis C L B) :
    (0 : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) ∉ B :=
  fun h0 => h.basis_indep.ne_zero ⟨0, h0⟩ rfl

/-- For members `b`, `b'` of a crystal basis of `f`, with representatives `x`, `y` in `L`:
`f̃_i b = b'` if and only if `ẽ_i b' = b`. -/
theorem mk_kashiwaraF_eq_iff (h : IsCrystalBasis C L B) (i : I) (x y : L)
    (hbx : Submodule.Quotient.mk x ∈ B) (hby : Submodule.Quotient.mk y ∈ B) :
    (Submodule.Quotient.mk (⟨kashiwaraF C i x, h.stable_f i x x.2⟩ : L) :
        ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) =
          Submodule.Quotient.mk y ↔
      (Submodule.Quotient.mk (⟨kashiwaraE C i y, h.stable_e i y y.2⟩ : L) :
        ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) =
          Submodule.Quotient.mk x := by
  rw [Crystal.mk_eq_mk_iff, Crystal.mk_eq_mk_iff]
  exact (isCrystalBasis_iff_ambient.mp h).f_eq_iff i x x.2 y y.2
    ((Crystal.mk_mem_image_toAmbient_iff x).mpr hbx)
    ((Crystal.mk_mem_image_toAmbient_iff y).mpr hby)

/-- With `(L, B)` also `(L, -B)` is a crystal basis of `f`: the conditions do not fix the signs
of the members of `B`. -/
theorem neg (h : IsCrystalBasis C L B) : IsCrystalBasis C L (-B) := by
  rw [isCrystalBasis_iff_ambient, Set.image_neg]
  exact (isCrystalBasis_iff_ambient.mp h).neg

/-- The negative of a member of a crystal basis of `f` is not a member. -/
theorem neg_notMem (h : IsCrystalBasis C L B)
    {b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)} (hb : b ∈ B) : -b ∉ B := by
  intro hb'
  refine (isCrystalBasis_iff_ambient.mp h).neg_notMem (b := Crystal.toAmbient L b)
    ⟨b, hb, rfl⟩ ?_
  rw [← map_neg]
  exact ⟨-b, hb', rfl⟩

end IsCrystalBasis

end LusztigAlgebraB

end QuantumGroup
