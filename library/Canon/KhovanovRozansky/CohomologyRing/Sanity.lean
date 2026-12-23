import Canon.KhovanovRozansky.CohomologyRing
import Canon.Lemmas.KhovanovRozansky.CohomologyRingGrading
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Tactic

/-!
# Tests for the graded algebra `ℚ[X]/(Xⁿ)`

The algebra `(CohomologyRing n).1` is `ℚ[X]/(Xⁿ)`: it is the universal commutative `ℚ`-algebra
with an element of vanishing `n`-th power, and has dimension `n`.  Its parts
`(CohomologyRing n).2.1.1 d` span it and make it a graded algebra: the unit has degree `0`,
the generator `X` has degree `2`, the power `Xⁱ` with `i < n` has degree `2 i` and no other, and
the part of degree `d` is a line if `d` is one of `0, 2, …, 2 n - 2` and zero otherwise, as the
Betti numbers of the complex projective space of dimension `n - 1` ask; no other grading of the
algebra has `X` in degree `2`.  The unit map is `q ↦ q · 1`, onto the part of degree `0`.  The
Milnor ring of `x^{n+1}` has the parts `(CohomologyRing n).2.2.2.1.1 d`, the only grading with `x`
in degree `2`, and is carried onto the graded algebra by `xⁱ ↦ Xⁱ`, part onto part, in the only
possible way.  For `n = 2` the parts are those of the cohomology of the 2-sphere, for `n = 1` the
algebra is `ℚ` in degree `0`, and for `n = 0` everything is zero.
-/

namespace KhovanovRozansky

open Polynomial

open scoped DirectSum

namespace CohomologyRing

/-- Value. The first component is the algebra `ℚ[X]/(Xⁿ)`, with its generator in the part of
degree `2`: it has an element `x` of that part with `xⁿ = 0`, and an element `y` with `yⁿ = 0` of
any commutative `ℚ`-algebra is the image of `x` under exactly one map of algebras. -/
theorem exists_generator (n : ℕ) :
    ∃ x : (CohomologyRing n).1, x ^ n = 0 ∧ x ∈ (CohomologyRing n).2.1.1 2 ∧
      ∀ (B : Type) [CommRing B] [Algebra ℚ B] (y : B), y ^ n = 0 →
        ∃! f : (CohomologyRing n).1 →ₐ[ℚ] B, f x = y := by
  refine ⟨AdjoinRoot.root (Polynomial.X ^ n : ℚ[X]), root_pow_self n, ?_, ?_⟩
  · have h := root_pow_mem n 1
    rw [pow_one, Nat.cast_one, mul_one] at h
    exact h
  · intro B _ _ y hy
    refine ⟨AdjoinRoot.liftAlgHom (Polynomial.X ^ n : ℚ[X]) (Algebra.ofId ℚ B) y (by simp [hy]),
      AdjoinRoot.liftAlgHom_root _ _ _ _, fun g hg => AdjoinRoot.algHom_ext ?_⟩
    rw [AdjoinRoot.liftAlgHom_root]
    exact hg

/-- Property. The first component alone is the algebra `ℚ[X]/(Xⁿ)`: it has an element `x` with
`xⁿ = 0`, and an element `y` with `yⁿ = 0` of any commutative `ℚ`-algebra is the image of `x`
under exactly one map of algebras. -/
theorem exists_universal_element (n : ℕ) :
    ∃ x : (CohomologyRing n).1, x ^ n = 0 ∧
      ∀ (B : Type) [CommRing B] [Algebra ℚ B] (y : B), y ^ n = 0 →
        ∃! f : (CohomologyRing n).1 →ₐ[ℚ] B, f x = y := by
  obtain ⟨x, h1, -, h3⟩ := exists_generator n
  exact ⟨x, h1, h3⟩

/-- Property. The parts are subspaces of the first component and span it: every element of the
algebra is a sum of homogeneous elements. -/
theorem mem_iSup_parts (n : ℕ) (a : (CohomologyRing n).1) :
    a ∈ ⨆ d : ℤ, (CohomologyRing n).2.1.1 d := by
  have h : ∀ b : AdjoinRoot (Polynomial.X ^ n : ℚ[X]),
      b ∈ ⨆ d : ℤ, (CohomologyRing n).2.1.1 d := fun b => by
    rw [(isInternal n).submodule_iSup_eq_top]
    exact Submodule.mem_top
  exact h a

/-- Value. The algebra has dimension `n`, the sum of the Betti numbers of the complex projective
space of dimension `n - 1`. -/
theorem finrank_algebra (n : ℕ) : Module.finrank ℚ (CohomologyRing n).1 = n := by
  have h : Module.finrank ℚ (AdjoinRoot (Polynomial.X ^ n : ℚ[X])) = n := by
    rw [Module.finrank_eq_card_basis (powBasis n), Fintype.card_fin]
  exact h

/-- Value. The unit of `ℚ[X]/(Xⁿ)` has degree `0`. -/
theorem one_mem_zero (n : ℕ) :
    (1 : AdjoinRoot (Polynomial.X ^ n : ℚ[X])) ∈ (CohomologyRing n).2.1.1 0 := by
  simpa using root_pow_mem n 0

/-- Value. The power `Xⁱ` with `i < n` lies in the part of degree `d` exactly when `d = 2 i`: it
has degree `2 i`, so that `X` has degree `2`, and no other degree. -/
theorem root_pow_mem_iff (n i : ℕ) (hi : i < n) (d : ℤ) :
    AdjoinRoot.root (Polynomial.X ^ n : ℚ[X]) ^ i ∈ (CohomologyRing n).2.1.1 d ↔ d = 2 * i := by
  constructor
  · intro h
    rw [eq_span_powBasis, ← powBasis_apply n ⟨i, hi⟩, Module.Basis.mem_span_image,
      Module.Basis.repr_self] at h
    have hmem : (⟨i, hi⟩ : Fin n) ∈ {a : Fin n | 2 * ((a : ℕ) : ℤ) = d} := h (by simp)
    exact hmem.symm
  · rintro rfl
    exact root_pow_mem n i

/-- Property. The grading is multiplicative: a product of elements of degrees `d` and `e` has
degree `d + e`. -/
theorem mul_mem_add (n : ℕ) {d e : ℤ} {x y : AdjoinRoot (Polynomial.X ^ n : ℚ[X])}
    (hx : x ∈ (CohomologyRing n).2.1.1 d) (hy : y ∈ (CohomologyRing n).2.1.1 e) :
    x * y ∈ (CohomologyRing n).2.1.1 (d + e) :=
  SetLike.GradedMul.mul_mem hx hy

/-- Property. The ring is the direct sum of its parts: every element is, in one way, a sum of
homogeneous elements. -/
theorem isInternal_parts (n : ℕ) : DirectSum.IsInternal (CohomologyRing n).2.1.1 :=
  isInternal n

/-- Property. The grading is the only one with `X` in degree `2`: a family of subspaces that makes
`ℚ[X]/(Xⁿ)` a graded algebra and has the generator in its part of degree `2` is this one. -/
theorem eq_of_gradedAlgebra_of_root_mem (n : ℕ)
    (𝒜 : ℤ → Submodule ℚ (AdjoinRoot (Polynomial.X ^ n : ℚ[X]))) [GradedAlgebra 𝒜]
    (h : AdjoinRoot.root (Polynomial.X ^ n : ℚ[X]) ∈ 𝒜 2) : 𝒜 = (CohomologyRing n).2.1.1 := by
  classical
  refine eq_of_le_of_iSupIndep_of_iSup_eq_top (fun d => Submodule.span_le.2 ?_)
    (DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep
    (isInternal n).submodule_iSup_eq_top
  rintro _ ⟨i, rfl, rfl⟩
  have hi := SetLike.pow_mem_graded i h
  rwa [nsmul_eq_mul, mul_comm] at hi

/-- Value. The Betti numbers of the complex projective space of dimension `n - 1`: the part of
degree `d` has dimension `1` if `d` is one of `0, 2, …, 2 n - 2`, and `0` otherwise. -/
theorem finrank_eq (n : ℕ) (d : ℤ) :
    Module.finrank ℚ ((CohomologyRing n).2.1.1 d)
      = if ∃ i : Fin n, d = 2 * (i : ℤ) then 1 else 0 := by
  classical
  have hli : LinearIndependent ℚ
      (fun a : {a : Fin n // 2 * ((a : ℕ) : ℤ) = d} => powBasis n a) :=
    (powBasis n).linearIndependent.comp _ Subtype.val_injective
  have hr : Set.range (fun a : {a : Fin n // 2 * ((a : ℕ) : ℤ) = d} => powBasis n a)
      = powBasis n '' {a | 2 * ((a : ℕ) : ℤ) = d} := by
    ext t
    simp
  rw [eq_span_powBasis, ← hr, finrank_span_eq_card hli]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨i, hi.symm⟩, fun a => Subtype.ext (Fin.ext ?_)⟩
    have ha : 2 * (((a : Fin n) : ℕ) : ℤ) = d := a.2
    show ((a : Fin n) : ℕ) = (i : ℕ)
    omega
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun a => h ⟨a.1, a.2.symm⟩⟩

/-- Value. The part of degree `2 i` is the line of `Xⁱ`. -/
theorem eq_span_root_pow (n i : ℕ) :
    (CohomologyRing n).2.1.1 (2 * i)
      = Submodule.span ℚ {AdjoinRoot.root (Polynomial.X ^ n : ℚ[X]) ^ i} := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro y ⟨i', hi', rfl⟩
    have e : i' = i := by omega
    rw [e]
    exact Set.mem_singleton _
  · rintro _ rfl
    exact root_pow_mem n i

/-- Value. The part of degree `d` is zero unless `d` is one of `0, 2, …, 2 n - 2`. -/
theorem eq_bot_of_forall_ne (n : ℕ) (d : ℤ) (h : ∀ i : ℕ, i < n → d ≠ 2 * i) :
    (CohomologyRing n).2.1.1 d = ⊥ := by
  have hempty : {a : Fin n | 2 * ((a : ℕ) : ℤ) = d} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ha => h a a.2 ha.symm
  rw [eq_span_powBasis, hempty, Set.image_empty, Submodule.span_empty]

/-- Value. There is nothing in odd degrees. -/
theorem eq_bot_of_odd (n : ℕ) (d : ℤ) (hd : Odd d) : (CohomologyRing n).2.1.1 d = ⊥ :=
  eq_bot_of_forall_ne n d fun i _ h => by
    obtain ⟨c, hc⟩ := hd
    omega

/-- Value. The relation `Xⁿ = 0`: there is nothing in degree `2 n`, where `Xⁿ` would be. -/
theorem eq_bot_two_mul (n : ℕ) : (CohomologyRing n).2.1.1 (2 * n) = ⊥ :=
  eq_bot_of_forall_ne n _ fun i hi h => by omega

/-- Value. The unit map `ι : ℚ → A` takes `q` to `q · 1`; in particular `ι(1) = 1`. -/
theorem unit_apply (n : ℕ) (q : ℚ) :
    (CohomologyRing n).2.2.1 q = q • (1 : AdjoinRoot (Polynomial.X ^ n : ℚ[X])) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  rfl

/-- Property. The unit map is the only map of `ℚ`-algebras from `ℚ` to the ring. -/
theorem unit_unique (n : ℕ) (f : ℚ →ₐ[ℚ] AdjoinRoot (Polynomial.X ^ n : ℚ[X])) :
    f = (CohomologyRing n).2.2.1 :=
  Subsingleton.elim _ _

/-- Value. The unit map is onto the part of degree `0`. -/
theorem range_unit (n : ℕ) :
    LinearMap.range (CohomologyRing n).2.2.1.toLinearMap = (CohomologyRing n).2.1.1 0 := by
  have h := eq_span_root_pow n 0
  rw [Nat.cast_zero, mul_zero, pow_zero] at h
  rw [h]
  ext x
  rw [Submodule.mem_span_singleton, LinearMap.mem_range]
  exact exists_congr fun q => by rw [AlgHom.toLinearMap_apply, unit_apply]

/-- Value. The sum of the Betti numbers: the direct sum of the parts has dimension `n`, the Euler
characteristic of the complex projective space of dimension `n - 1`. -/
theorem finrank_directSum (n : ℕ) : Module.finrank ℚ (⨁ d : ℤ, (CohomologyRing n).2.1.1 d) = n := by
  have e : (⨁ d : ℤ, (CohomologyRing n).2.1.1 d) ≃ₗ[ℚ] AdjoinRoot (Polynomial.X ^ n : ℚ[X]) :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap (CohomologyRing n).2.1.1) (isInternal n)
  rw [e.finrank_eq, Module.finrank_eq_card_basis (powBasis n), Fintype.card_fin]

/-- Value. The identification of the Milnor ring of `x^{n+1}` with the ring takes `xⁱ` to `Xⁱ`. -/
theorem milnor_root_pow (n i : ℕ) :
    (CohomologyRing n).2.2.2.2.1 (AdjoinRoot.root _ ^ i) = AdjoinRoot.root _ ^ i := by
  rw [map_pow, (CohomologyRing n).2.2.2.2.2.1]

/-- Property. The identification takes `xⁱ` into the part of degree `2 i`. -/
theorem milnor_root_pow_mem (n i : ℕ) :
    (CohomologyRing n).2.2.2.2.1 (AdjoinRoot.root _ ^ i) ∈ (CohomologyRing n).2.1.1 (2 * i) := by
  rw [milnor_root_pow]
  exact root_pow_mem n i

/-- Property. The identification is the only isomorphism of algebras from the Milnor ring that
takes `x` to `X`. -/
theorem milnor_unique (n : ℕ)
    (e : AdjoinRoot (derivative (Polynomial.X ^ (n + 1) : ℚ[X])) ≃ₐ[ℚ]
      AdjoinRoot (Polynomial.X ^ n : ℚ[X]))
    (he : e (AdjoinRoot.root _) = AdjoinRoot.root _) : e = (CohomologyRing n).2.2.2.2.1 := by
  have h : (e : AdjoinRoot (derivative (Polynomial.X ^ (n + 1) : ℚ[X])) →ₐ[ℚ]
      AdjoinRoot (Polynomial.X ^ n : ℚ[X])) = (CohomologyRing n).2.2.2.2.1 :=
    AdjoinRoot.algHom_ext (by
      rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, he, (CohomologyRing n).2.2.2.2.2.1])
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

/-- Value. In the Milnor ring of `x^{n+1}` the power `xⁿ` vanishes, as `Xⁿ` does in the ring: the
identification is injective and takes `xⁿ` to `Xⁿ = 0`. -/
theorem milnor_root_pow_self (n : ℕ) :
    (AdjoinRoot.root (derivative (Polynomial.X ^ (n + 1) : ℚ[X]))) ^ n = 0 := by
  apply (CohomologyRing n).2.2.2.2.1.injective
  rw [milnor_root_pow, map_zero, root_pow_self]

/-- Value. The Milnor ring is graded with `x` in degree `2`: the power `xⁱ` with `i < n` lies in
its part of degree `d` exactly when `d = 2 i`. -/
theorem milnor_root_pow_mem_iff (n i : ℕ) (hi : i < n) (d : ℤ) :
    AdjoinRoot.root (derivative (Polynomial.X ^ (n + 1) : ℚ[X])) ^ i
      ∈ (CohomologyRing n).2.2.2.1.1 d ↔ d = 2 * i := by
  rw [(CohomologyRing n).2.2.2.2.2.2, milnor_root_pow, root_pow_mem_iff n i hi]

/-- Property. The Milnor ring is the direct sum of its parts. -/
theorem milnor_isInternal (n : ℕ) : DirectSum.IsInternal (CohomologyRing n).2.2.2.1.1 := by
  classical
  obtain ⟨h⟩ := (CohomologyRing n).2.2.2.1.2
  exact DirectSum.Decomposition.isInternal _

/-- Property. The grading of the Milnor ring is the only one with `x` in degree `2`. -/
theorem milnor_eq_of_gradedAlgebra_of_root_mem (n : ℕ)
    (ℬ : ℤ → Submodule ℚ (AdjoinRoot (derivative (Polynomial.X ^ (n + 1) : ℚ[X]))))
    [GradedAlgebra ℬ]
    (h : AdjoinRoot.root (derivative (Polynomial.X ^ (n + 1) : ℚ[X])) ∈ ℬ 2) :
    ℬ = (CohomologyRing n).2.2.2.1.1 := by
  classical
  refine eq_of_le_of_iSupIndep_of_iSup_eq_top (fun d => Submodule.span_le.2 ?_)
    (DirectSum.Decomposition.isInternal ℬ).submodule_iSupIndep
    (milnor_isInternal n).submodule_iSup_eq_top
  rintro _ ⟨i, rfl, rfl⟩
  have hi := SetLike.pow_mem_graded i h
  rwa [nsmul_eq_mul, mul_comm] at hi

/-- Property. The identification is an isomorphism of graded algebras: it takes the part of
degree `d` of the Milnor ring onto the part of degree `d` of the ring. -/
theorem milnor_map_eq (n : ℕ) (d : ℤ) :
    ((CohomologyRing n).2.2.2.1.1 d).map (CohomologyRing n).2.2.2.2.1.toLinearMap
      = (CohomologyRing n).2.1.1 d := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ((CohomologyRing n).2.2.2.2.2.2 d a).1 ha
  · intro hb
    obtain ⟨a, rfl⟩ := (CohomologyRing n).2.2.2.2.1.surjective b
    exact ⟨a, ((CohomologyRing n).2.2.2.2.2.2 d a).2 hb, rfl⟩

/-- Value. The parts of the Milnor ring have the dimensions of the parts of the ring: `1` in the
degrees `0, 2, …, 2 n - 2`, and `0` in the others. -/
theorem milnor_finrank_eq (n : ℕ) (d : ℤ) :
    Module.finrank ℚ ((CohomologyRing n).2.2.2.1.1 d)
      = if ∃ i : Fin n, d = 2 * (i : ℤ) then 1 else 0 := by
  rw [← finrank_eq, ← milnor_map_eq]
  exact (LinearEquiv.finrank_map_eq (CohomologyRing n).2.2.2.2.1.toLinearEquiv _).symm

/-- Example. For `n = 2`, the cohomology of the 2-sphere: a line in each of the degrees `0` and
`2`, and nothing in the degrees `1` and `4`. -/
theorem sphere :
    Module.finrank ℚ ((CohomologyRing 2).2.1.1 0) = 1 ∧
      Module.finrank ℚ ((CohomologyRing 2).2.1.1 2) = 1 ∧
      (CohomologyRing 2).2.1.1 1 = ⊥ ∧ (CohomologyRing 2).2.1.1 4 = ⊥ := by
  refine ⟨?_, ?_, eq_bot_of_odd 2 1 (by decide), eq_bot_two_mul 2⟩
  · rw [finrank_eq, if_pos ⟨0, by simp⟩]
  · rw [finrank_eq, if_pos ⟨1, by simp⟩]

/-- Example. For `n = 3`, the cohomology of the complex projective plane: a line in each of the
degrees `0`, `2` and `4`, and nothing in the degrees `3` and `6`. -/
theorem projectivePlane :
    Module.finrank ℚ ((CohomologyRing 3).2.1.1 0) = 1 ∧
      Module.finrank ℚ ((CohomologyRing 3).2.1.1 2) = 1 ∧
      Module.finrank ℚ ((CohomologyRing 3).2.1.1 4) = 1 ∧ (CohomologyRing 3).2.1.1 3 = ⊥ ∧
      (CohomologyRing 3).2.1.1 6 = ⊥ := by
  refine ⟨?_, ?_, ?_, eq_bot_of_odd 3 3 (by decide), eq_bot_two_mul 3⟩
  · rw [finrank_eq, if_pos ⟨0, by simp⟩]
  · rw [finrank_eq, if_pos ⟨1, by simp⟩]
  · rw [finrank_eq, if_pos ⟨2, by simp⟩]

/-- Degenerate case. For `n = 1` the algebra is `ℚ`, all of it in degree `0`. -/
theorem one_zero_eq_top : (CohomologyRing 1).2.1.1 0 = ⊤ := by
  have : Module.Finite ℚ (AdjoinRoot (Polynomial.X ^ 1 : ℚ[X])) :=
    Module.Finite.of_basis (powBasis 1)
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_eq, if_pos ⟨0, by simp⟩, Module.finrank_eq_card_basis (powBasis 1), Fintype.card_fin]

/-- Degenerate case. For `n = 0` the ring is zero, and so are all its parts. -/
theorem zero_eq_bot (d : ℤ) : (CohomologyRing 0).2.1.1 d = ⊥ :=
  eq_bot_of_forall_ne 0 d fun i hi => absurd hi (Nat.not_lt_zero i)

/-- Non-example. For `n = 2` the element `1 + X` is not homogeneous: it lies in no part. -/
theorem one_add_root_notMem (d : ℤ) :
    1 + AdjoinRoot.root (Polynomial.X ^ 2 : ℚ[X]) ∉ (CohomologyRing 2).2.1.1 d := by
  intro h
  have e : (1 : AdjoinRoot (Polynomial.X ^ 2 : ℚ[X])) + AdjoinRoot.root (Polynomial.X ^ 2 : ℚ[X])
      = powBasis 2 0 + powBasis 2 1 := by
    simp [powBasis_apply]
  rw [eq_span_powBasis, e, Module.Basis.mem_span_image, map_add, Module.Basis.repr_self,
    Module.Basis.repr_self] at h
  have h0 : (0 : Fin 2) ∈ {a : Fin 2 | 2 * ((a : ℕ) : ℤ) = d} :=
    h (by simp [Finsupp.mem_support_iff])
  have h1 : (1 : Fin 2) ∈ {a : Fin 2 | 2 * ((a : ℕ) : ℤ) = d} :=
    h (by simp [Finsupp.mem_support_iff])
  simp only [Set.mem_ofPred_eq, Fin.val_zero, Fin.val_one] at h0 h1
  omega

/-- Non-example. For `n = 2` the element `1 + x` of the Milnor ring of `x³` is not homogeneous. -/
theorem milnor_one_add_root_notMem (d : ℤ) :
    1 + AdjoinRoot.root (derivative (Polynomial.X ^ (2 + 1) : ℚ[X]))
      ∉ (CohomologyRing 2).2.2.2.1.1 d := by
  rw [(CohomologyRing 2).2.2.2.2.2.2, map_add, map_one, (CohomologyRing 2).2.2.2.2.2.1]
  exact one_add_root_notMem d

end CohomologyRing

end KhovanovRozansky
