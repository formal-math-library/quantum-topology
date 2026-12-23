/-
Tests for the crystal lattice `L(∞)` and the crystal basis `B(∞)`.
-/
import Canon.Crystal.CrystalBasis
import Canon.Crystal.HighestWeight
import Canon.Crystal.Infinity
import Canon.Lemmas.Crystal.CrystalBasisRootForm
import Canon.Lemmas.Crystal.Infinity
import Canon.Lemmas.Crystal.InfinityString
import Canon.Lemmas.Crystal.BasisCrystal
import Canon.Lemmas.Crystal.CrystalImage
import Canon.Lemmas.Crystal.Loop.NegativeBasis
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.Loop.Residues
import Canon.Lemmas.Crystal.NegativeCrystalBasis
import Canon.Lemmas.Crystal.ResidueSign
import Canon.Lemmas.Crystal.TorusCrystal
import Canon.Crystal.Witnesses.RankOne

/-!
# Tests for crystal bases of the negative part, `L(∞)` and `B(∞)`

The tests are stated for `L(∞) = LusztigAlgebraB.crystalLattice C` and
`B(∞) = LusztigAlgebraB.crystal C`, a set of classes in `L(∞) / q L(∞)`, on Lusztig's algebra `f`,
with `f̃_i = kashiwaraF C i`, `ẽ_i = kashiwaraE C i` and `θ_i^(n)` the divided power at
`q_i = q ^ d i`.

For the notion of a crystal basis `(L, B)` of `f` (`LusztigAlgebraB.IsCrystalBasis`), whose set `B`
lies in `L / q L`:

* `(L(∞), B(∞))` is a crystal basis of `f`, for every Cartan datum, and a crystal basis `(L, B)`
  with `1` in `L` and the class of `1` in `B` is `(L(∞), B(∞))`;
* with `(L, B)` also `(L, -B)` is a crystal basis, so the conditions do not fix the signs;
* for `b`, `b'` in `B` one has `f̃_i b = b'` if and only if `ẽ_i b' = b`, and the conditions are
  those of the generic predicate `Crystal.IsCrystalBasis` for the weight spaces and Kashiwara's
  operators of `f`, read on the image of `B` in `f / q L`;
* the link with the crystal bases of modules (`QuantumGroup.IsCrystalBasis`): for `(L, B)` with `1`
  in `L` and the class of `1` in `B`, and every integrable highest weight module `V(lam)`, the
  vectors `x u_lam`, `x` in `L`, with their nonzero classes for the class of `x` in `B` form a
  crystal basis of `V(lam)`;
* the source decomposes `f` into the spaces `θ_i^(n) Ker e'_i`, `n ≥ 0`; the lattice of a crystal
  basis is the sum of its parts in them: every element of `L` is a sum of elements `θ_i^(n) u`
  lying in `L` with `u` in `L` killed by `e'_i`, and `L` is the span of these strings; so is
  `L(∞)`;
* the zero lattice with the empty set, `L(∞)` with the empty set, `L(∞)` with `B(∞) ∪ -B(∞)` and,
  when there is a generator, `L(∞)` with the class of `1` alone are not crystal bases.
-/

namespace QuantumGroup

namespace CrystalInfinitySanity

open LusztigAlgebraB

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I)

/-- `1` lies in `L(∞)`. -/
theorem one_mem : (1 : LusztigAlgebraB C) ∈ crystalLattice C :=
  Crystal.mem_monomialSpan_self (kashiwaraF C) 1

/-- Every monomial `f̃_{i₁} ⋯ f̃_{iᵣ} 1` lies in `L(∞)`. -/
theorem monomial_mem (l : List I) : (l.map (kashiwaraF C)).prod 1 ∈ crystalLattice C :=
  Crystal.monomial_mem_monomialSpan (kashiwaraF C) 1 l

/-- `L(∞)` is stable under the operators `f̃_i`. -/
theorem kashiwaraF_stable (i : I) (x : LusztigAlgebraB C) (hx : x ∈ crystalLattice C) :
    kashiwaraF C i x ∈ crystalLattice C :=
  Crystal.apply_mem_monomialSpan (kashiwaraF C) 1 i hx

/-- The divided powers `θ_i^(n)` lie in `L(∞)`. -/
theorem dividedPower_theta_mem (i : I) (n : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n ∈
      crystalLattice C :=
  dividedPower_theta_mem_monomialSpan C i n

/-- The product `θ_i θ_j`, `j ≠ i`, lies in `L(∞)`: it is `f̃_i f̃_j 1`. -/
theorem theta_mul_theta_mem (i j : I) (h : j ≠ i) : theta C i * theta C j ∈ crystalLattice C := by
  have h1 := Crystal.monomial_mem_monomialSpan (kashiwaraF C) 1 [i, j]
  rwa [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one, Module.End.mul_apply, kashiwaraF_kashiwaraF_one_of_ne C h] at h1

/-- The square `θ_i²` does not lie in `L(∞)`: the lattice contains the divided power
`θ_i^(2)`, and `θ_i² = (q_i + q_i⁻¹) θ_i^(2)`. -/
theorem theta_sq_not_mem (i : I) : theta C i ^ 2 ∉ crystalLattice C :=
  theta_sq_not_mem_monomialSpan C i

/-- `L(∞)` is a module over `A₀` only: `q⁻¹ · 1` does not lie in it. -/
theorem inv_X_smul_one_not_mem :
    (RatFunc.X : RatFunc ℚ)⁻¹ • (1 : LusztigAlgebraB C) ∉ crystalLattice C :=
  inv_X_smul_one_not_mem_monomialSpan C

/-- The elements of `L(∞)` have constant term in `A₀`: the form against `1` maps `L(∞)` into
`A₀`. -/
theorem form_one_mem (x : LusztigAlgebraB C) (hx : x ∈ crystalLattice C) :
    form C 1 x ∈ Crystal.regularAtZero :=
  form_one_mem_regularAtZero C hx

/-- For the quantum group of `𝔰𝔩₂` (type `A₁`), `L(∞)` is the `A₀`-span of the divided powers
`θ^(n)`. -/
theorem typeA_one_crystalLattice_eq :
    crystalLattice (CartanDatum.typeA 1) =
      Submodule.span Crystal.regularAtZero (Set.range fun n : ℕ =>
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 1) 0) n) := by
  have h := RankOne.crystalLattice_eq (CartanDatum.typeA 1)
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  rwa [hd, pow_one] at h

/-! ### The crystal `B(∞)` inside `L(∞) / q L(∞)` -/

/-- The class of `1` in `L(∞) / q L(∞)` belongs to `B(∞)`. -/
theorem mk_one_mem_crystal :
    Submodule.Quotient.mk (⟨1, one_mem C⟩ : crystalLattice C) ∈ crystal C :=
  (mk_mem_crystal_iff C _).mpr (mk_one_mem_monomialResidues C)

/-- The classes in `L(∞) / q L(∞)` of the divided powers `θ_i^(n)` belong to `B(∞)`. -/
theorem mk_dividedPower_theta_mem_crystal (i : I) (n : ℕ) :
    Submodule.Quotient.mk (⟨_, dividedPower_theta_mem C i n⟩ : crystalLattice C) ∈ crystal C :=
  (mk_mem_crystal_iff C _).mpr (mk_dividedPower_theta_mem_monomialResidues C i n)

/-- The classes of `θ_i^(m)` and `θ_i^(n)` in `L(∞) / q L(∞)` are different for `m ≠ n`. -/
theorem mk_dividedPower_theta_ne_crystal (i : I) (m n : ℕ) (h : m ≠ n) :
    (Submodule.Quotient.mk (⟨_, dividedPower_theta_mem C i m⟩ : crystalLattice C) :
      ↥(crystalLattice C) ⧸ Submodule.comap (crystalLattice C).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice C)) ≠
      Submodule.Quotient.mk ⟨_, dividedPower_theta_mem C i n⟩ := fun h0 =>
  mk_dividedPower_theta_ne C i h ((Crystal.mk_eq_mk_iff _ _).mp h0)

/-- `f̃_i` maps `B(∞)` into `B(∞)`: it sends no member to zero. -/
theorem mk_kashiwaraF_mem_crystal (i : I) (x : crystalLattice C)
    (hx : Submodule.Quotient.mk x ∈ crystal C) :
    Submodule.Quotient.mk
      (⟨kashiwaraF C i x, kashiwaraF_stable C i x x.2⟩ : crystalLattice C) ∈ crystal C := by
  have hb := (mk_mem_crystal_iff C x).mp hx
  refine (mk_mem_crystal_iff C _).mpr ((LusztigAlgebraB.f_basis C i hb).resolve_right fun h0 => ?_)
  have h1 := Crystal.apply_mem_X_smul (kashiwaraE C i)
    (fun y hy => (IntegrableModule.RootForm.loopOutput C).kashiwaraE_mem_crystalLattice i hy)
    ((Submodule.Quotient.mk_eq_zero _).mp h0)
  rw [kashiwaraE_kashiwaraF_apply] at h1
  exact hb.1 ((Submodule.Quotient.mk_eq_zero _).mpr h1)

/-- The class of every monomial `f̃_{i₁} ⋯ f̃_{iᵣ} 1` belongs to `B(∞)`: none of these classes is
zero, so `B(∞)` is the set of all the classes of the monomials. -/
theorem mk_monomial_mem_crystal (l : List I) :
    Submodule.Quotient.mk (⟨_, monomial_mem C l⟩ : crystalLattice C) ∈ crystal C := by
  induction l with
  | nil => exact mk_one_mem_crystal C
  | cons i l ih => exact mk_kashiwaraF_mem_crystal C i _ ih

/-- The zero class of `L(∞) / q L(∞)` does not belong to `B(∞)`. -/
theorem zero_not_mem_crystal :
    (0 : ↥(crystalLattice C) ⧸ Submodule.comap (crystalLattice C).subtype
      ((RatFunc.X : RatFunc ℚ) • crystalLattice C)) ∉ crystal C := fun h =>
  Crystal.zero_not_mem_monomialResidues (kashiwaraF C) 1 ((mk_mem_crystal_iff C 0).mp h)

/-- The class in `L(∞) / q L(∞)` of `q · 1` is zero, so it does not belong to `B(∞)`. -/
theorem mk_X_smul_one_not_mem_crystal (x : crystalLattice C)
    (hx : (x : LusztigAlgebraB C) = (RatFunc.X : RatFunc ℚ) • (1 : LusztigAlgebraB C)) :
    Submodule.Quotient.mk x ∉ crystal C := by
  have h0 : (Submodule.Quotient.mk x : ↥(crystalLattice C) ⧸
      Submodule.comap (crystalLattice C).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice C)) = 0 :=
    (Crystal.mk_eq_zero_iff x).mpr ((Submodule.Quotient.mk_eq_zero _).mpr
      (hx ▸ Submodule.smul_mem_pointwise_smul _ _ _ (one_mem C)))
  rw [h0]
  exact zero_not_mem_crystal C

/-- The class in `L(∞) / q L(∞)` of `2 · 1` does not belong to `B(∞)`, although `2 · 1` lies in
`L(∞)` and its class is not zero. -/
theorem mk_two_smul_one_not_mem_crystal (x : crystalLattice C)
    (hx : (x : LusztigAlgebraB C) = (2 : RatFunc ℚ) • (1 : LusztigAlgebraB C)) :
    Submodule.Quotient.mk x ∉ crystal C := fun h =>
  mk_two_smul_one_not_mem_monomialResidues C (hx ▸ (mk_mem_crystal_iff C x).mp h)

/-- The members of `B(∞)` are linearly independent over `ℚ` in `L(∞) / q L(∞)`. -/
theorem linearIndependent_crystal :
    LinearIndependent ℚ (fun b : crystal C =>
      (b : ↥(crystalLattice C) ⧸ Submodule.comap (crystalLattice C).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice C))) := by
  have h := (IntegrableModule.RootForm.loopOutput C).basis_indep
  rw [← image_toAmbient_crystal] at h
  exact Crystal.linearIndependent_image_toAmbient_iff.mp h

/-- The members of `B(∞)` span the `ℚ`-vector space `L(∞) / q L(∞)`: with the linear independence,
`B(∞)` is a basis of it. -/
theorem span_crystal : Submodule.span ℚ (crystal C) = ⊤ := by
  rw [Crystal.span_eq_top_iff_forall_mk_mem_span, image_toAmbient_crystal]
  exact fun x hx => Crystal.mk_mem_span_monomialResidues (kashiwaraF C) 1 hx

/-- The negative of a member of `B(∞)` is not a member of `B(∞)`. -/
theorem neg_not_mem_crystal
    (b : ↥(crystalLattice C) ⧸ Submodule.comap (crystalLattice C).subtype
      ((RatFunc.X : RatFunc ℚ) • crystalLattice C)) (hb : b ∈ crystal C) : -b ∉ crystal C :=
  Crystal.neg_notMem_of_linearIndependent (linearIndependent_crystal C) hb

/-- `ẽ_i` maps `B(∞)` into `B(∞) ∪ {0}`: for a member `b` with representative `x`, the class of
`ẽ_i x`, which lies in `L(∞)`, is a member of `B(∞)` or zero. -/
theorem mk_kashiwaraE_mem_crystal_or (i : I) (x y : crystalLattice C)
    (hy : (y : LusztigAlgebraB C) = kashiwaraE C i x)
    (hx : Submodule.Quotient.mk x ∈ crystal C) :
    Submodule.Quotient.mk y ∈ crystal C ∨
      (Submodule.Quotient.mk y : ↥(crystalLattice C) ⧸
        Submodule.comap (crystalLattice C).subtype
          ((RatFunc.X : RatFunc ℚ) • crystalLattice C)) = 0 := by
  rcases (IntegrableModule.RootForm.loopOutput C).e_basis i
    ((mk_mem_crystal_iff C x).mp hx) with h | h
  · exact Or.inl ((mk_mem_crystal_iff C y).mpr (hy ▸ h))
  · exact Or.inr ((Crystal.mk_eq_zero_iff y).mpr (hy ▸ h))

/-- For a member `b` of `B(∞)` with `ẽ_i b ≠ 0` one has `f̃_i ẽ_i b = b`: for a representative `x`
of `b` and the element `y = ẽ_i x` of `L(∞)`, if the class of `y` is not zero then the class of
`f̃_i y` is `b`. -/
theorem mk_kashiwaraF_kashiwaraE_eq_crystal (i : I) (x y : crystalLattice C)
    (hy : (y : LusztigAlgebraB C) = kashiwaraE C i x)
    (hx : Submodule.Quotient.mk x ∈ crystal C)
    (hy0 : (Submodule.Quotient.mk y : ↥(crystalLattice C) ⧸
      Submodule.comap (crystalLattice C).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice C)) ≠ 0) :
    (Submodule.Quotient.mk
        (⟨kashiwaraF C i y, kashiwaraF_stable C i y y.2⟩ : crystalLattice C) :
      ↥(crystalLattice C) ⧸ Submodule.comap (crystalLattice C).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice C)) = Submodule.Quotient.mk x := by
  have hby := (mk_mem_crystal_iff C y).mp
    ((mk_kashiwaraE_mem_crystal_or C i x y hy hx).resolve_right hy0)
  have hbx := (mk_mem_crystal_iff C x).mp hx
  refine (Crystal.mk_eq_mk_iff _ x).mpr
    (((IntegrableModule.RootForm.loopOutput C).f_eq_iff i hby hbx).mpr ?_)
  rw [hy]

/-- Every member of `B(∞)` is the class of an element of `L(∞)` that lies in a weight space of
the negative part. -/
theorem exists_mem_weightSpace_of_mem_crystal
    (b : ↥(crystalLattice C) ⧸ Submodule.comap (crystalLattice C).subtype
      ((RatFunc.X : RatFunc ℚ) • crystalLattice C)) (hb : b ∈ crystal C) :
    ∃ ν, ∃ x : crystalLattice C, (x : LusztigAlgebraB C) ∈ LusztigAlgebraB.weightSpace C ν ∧
      Submodule.Quotient.mk x = b := by
  obtain ⟨-, l, x, hx, rfl⟩ := hb
  exact ⟨LusztigFree.weight l, x, hx ▸ mono_mem_weightSpace C l, rfl⟩

/-- The class of `1` is the only member of `B(∞)` of weight zero. -/
theorem mk_eq_mk_one_of_mem_crystal (x : crystalLattice C)
    (hx : (x : LusztigAlgebraB C) ∈ LusztigAlgebraB.weightSpace C 0)
    (hb : Submodule.Quotient.mk x ∈ crystal C) :
    (Submodule.Quotient.mk x : ↥(crystalLattice C) ⧸
      Submodule.comap (crystalLattice C).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice C)) =
      Submodule.Quotient.mk ⟨1, one_mem C⟩ := by
  obtain ⟨hne, l, y, hy, hyx⟩ := hb
  have hyw : (y : LusztigAlgebraB C) ∈ LusztigAlgebraB.weightSpace C (LusztigFree.weight l) :=
    hy ▸ mono_mem_weightSpace C l
  have h0 : (Submodule.Quotient.mk (x : LusztigAlgebraB C) :
      LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ≠ 0 := fun h =>
    hne ((Crystal.mk_eq_zero_iff x).mpr h)
  have hw := Crystal.eq_of_mk_eq_of_mem (LusztigAlgebraB.iSupIndep_weightSpace C)
    (crystalLattice_eq_iSup_inf_weightSpace C).le hx hyw
    ((Crystal.mk_eq_mk_iff x y).mp hyx.symm) h0
  have hl : l = [] := IntegrableModule.eq_nil_of_weight_eq_zero hw.symm
  subst hl
  rw [← hyx]
  exact congrArg _ (Subtype.ext hy)

/-- For the quantum group of `𝔰𝔩₂` (type `A₁`), `B(∞)` is the set of the classes in
`L(∞) / q L(∞)` of the divided powers `θ^(n)`; by `mk_dividedPower_theta_ne_crystal` these classes
are pairwise different. -/
theorem typeA_one_crystal_eq :
    crystal (CartanDatum.typeA 1) = Set.range fun n : ℕ =>
      (Submodule.Quotient.mk
        (⟨_, dividedPower_theta_mem (CartanDatum.typeA 1) 0 n⟩ :
          crystalLattice (CartanDatum.typeA 1)) :
        ↥(crystalLattice (CartanDatum.typeA 1)) ⧸
          Submodule.comap (crystalLattice (CartanDatum.typeA 1)).subtype
            ((RatFunc.X : RatFunc ℚ) • crystalLattice (CartanDatum.typeA 1))) := by
  ext b
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [mk_mem_crystal_iff, RankOne.crystalImage_eq, Set.mem_range, Set.mem_range]
  exact exists_congr fun n => (Crystal.mk_eq_mk_iff
    (⟨_, dividedPower_theta_mem (CartanDatum.typeA 1) 0 n⟩ :
      crystalLattice (CartanDatum.typeA 1)) x).symm

/-- In type `A₂` (the quantum group of `𝔰𝔩₃`) the monomials `f̃_0 f̃_1 f̃_0 1` and
`f̃_1 f̃_0 f̃_0 1` are different elements of `L(∞)`. -/
theorem typeA_two_monomial_ne :
    kashiwaraF (CartanDatum.typeA 2) 0
        (kashiwaraF (CartanDatum.typeA 2) 1 (kashiwaraF (CartanDatum.typeA 2) 0 1)) ≠
      kashiwaraF (CartanDatum.typeA 2) 1
        (kashiwaraF (CartanDatum.typeA 2) 0 (kashiwaraF (CartanDatum.typeA 2) 0 1)) :=
  typeA_two_kashiwaraF_monomial_ne

/-- In type `A₂` the monomials `f̃_0 f̃_1 f̃_0 1` and `f̃_1 f̃_0 f̃_0 1`, two different elements of
`L(∞)`, have the same class in `L(∞) / q L(∞)`: they give one member of `B(∞)`. -/
theorem typeA_two_mk_monomial_eq_crystal :
    (Submodule.Quotient.mk
        (⟨_, monomial_mem (CartanDatum.typeA 2) [0, 1, 0]⟩ :
          crystalLattice (CartanDatum.typeA 2)) :
      ↥(crystalLattice (CartanDatum.typeA 2)) ⧸
        Submodule.comap (crystalLattice (CartanDatum.typeA 2)).subtype
          ((RatFunc.X : RatFunc ℚ) • crystalLattice (CartanDatum.typeA 2))) =
      Submodule.Quotient.mk ⟨_, monomial_mem (CartanDatum.typeA 2) [1, 0, 0]⟩ :=
  (Crystal.mk_eq_mk_iff _ _).mpr typeA_two_mk_kashiwaraF_monomial_eq

/-! ### Crystal bases of the negative part -/

/-- `(L(∞), B(∞))` is a crystal basis of the negative part of the quantum group, for every Cartan
datum. -/
theorem isCrystalBasis_crystalLattice :
    LusztigAlgebraB.IsCrystalBasis C (crystalLattice C) (crystal C) :=
  (IntegrableModule.RootForm.loopOutput C).lusztigIsCrystalBasis

/-- A crystal basis `(L, B)` of the negative part with `1` in `L` and the class of `1` in `B` is
`(L(∞), B(∞))`: the lattices are equal, and an element has its class in `B` exactly when it has
its class in `B(∞)`. -/
theorem eq_crystalLattice_of_isCrystalBasis
    {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (h : LusztigAlgebraB.IsCrystalBasis C L B) (h1 : (1 : LusztigAlgebraB C) ∈ L)
    (hB : Submodule.Quotient.mk (⟨1, h1⟩ : L) ∈ B) :
    L = crystalLattice C ∧ ∀ (x : L) (y : crystalLattice C), (x : LusztigAlgebraB C) = y →
      (Submodule.Quotient.mk x ∈ B ↔ Submodule.Quotient.mk y ∈ crystal C) :=
  LusztigAlgebraB.eq_crystalLattice_of_image_toAmbient C
    (IntegrableModule.RootForm.loopOutput C).isCrystalBasis
    (LusztigAlgebraB.isCrystalBasis_iff_ambient.mp h)
    ⟨⟨1, h1⟩, rfl, hB⟩

/-- With `(L, B)` also `(L, -B)` is a crystal basis of the negative part: the conditions do not
fix the signs of the members of `B`. -/
theorem isCrystalBasis_neg {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (h : LusztigAlgebraB.IsCrystalBasis C L B) : LusztigAlgebraB.IsCrystalBasis C L (-B) :=
  h.neg

/-- The zero class is not a member of a crystal basis of the negative part. -/
theorem zero_not_mem_of_isCrystalBasis {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (h : LusztigAlgebraB.IsCrystalBasis C L B) :
    (0 : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) ∉ B :=
  h.zero_notMem

/-- For members `b`, `b'` of a crystal basis of the negative part, given by representatives `x`,
`y` in the lattice and representatives `x'` of `f̃_i x` and `y'` of `ẽ_i y` there: `f̃_i b = b'`
if and only if `ẽ_i b' = b`. -/
theorem mk_kashiwaraF_eq_iff {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (h : LusztigAlgebraB.IsCrystalBasis C L B) (i : I) (x y x' y' : L)
    (hx' : (x' : LusztigAlgebraB C) = kashiwaraF C i x)
    (hy' : (y' : LusztigAlgebraB C) = kashiwaraE C i y)
    (hbx : Submodule.Quotient.mk x ∈ B) (hby : Submodule.Quotient.mk y ∈ B) :
    (Submodule.Quotient.mk x' :
        ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) =
          Submodule.Quotient.mk y ↔
      (Submodule.Quotient.mk y' :
        ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) =
          Submodule.Quotient.mk x := by
  obtain rfl : x' = ⟨_, h.stable_f i x x.2⟩ := Subtype.ext hx'
  obtain rfl : y' = ⟨_, h.stable_e i y y.2⟩ := Subtype.ext hy'
  exact h.mk_kashiwaraF_eq_iff i x y hbx hby

/-- The link with the classes in the whole of `f`: `(L, B)` is a crystal basis of the negative
part exactly when `L` and the image of `B` in `f / q L` satisfy the conditions of the generic
predicate for the weight spaces of `f` and Kashiwara's operators of `f`: there `f̃_i` may send a
member of `B` to zero and the last condition reads `f̃_i b = b'` if and only if `ẽ_i b' = b`; on
`f` the two forms agree because `ẽ_i f̃_i` is the identity.  On a representative `x` in `L`, the
image of `B` contains the class of `x` in `f / q L` exactly when `B` contains the class of `x` in
`L / q L`. -/
theorem isCrystalBasis_iff {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))} :
    (LusztigAlgebraB.IsCrystalBasis C L B ↔
      Crystal.IsCrystalBasis (LusztigAlgebraB.weightSpace C) (kashiwaraE C) (kashiwaraF C) L
        (Crystal.toAmbient L '' B)) ∧
      ∀ x : L, (Submodule.Quotient.mk (x : LusztigAlgebraB C) :
          LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈ Crystal.toAmbient L '' B ↔
        Submodule.Quotient.mk x ∈ B :=
  ⟨LusztigAlgebraB.isCrystalBasis_iff_ambient, fun x => Crystal.mk_mem_image_toAmbient_iff x⟩

/-- The link with the crystal bases of modules: a crystal basis `(L, B)` of the negative part with
`1` in `L` and the class of `1` in `B` gives one of every integrable module `V(lam)`, by the map
`x ↦ x u_lam`.  The vectors `x u_lam`, `x` in `L`, form a lattice `L'`, and `L'` with the nonzero
classes of the `x u_lam` for which the class of `x` is in `B` is a crystal basis of `V(lam)`. -/
theorem isCrystalBasis_image_integrableModule {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
    (lam : P) (hlam : W.IsDominant lam) {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (h : LusztigAlgebraB.IsCrystalBasis C L B) (h1 : (1 : LusztigAlgebraB C) ∈ L)
    (hB : Submodule.Quotient.mk (⟨1, h1⟩ : L) ∈ B) :
    ∃ L' : Submodule Crystal.regularAtZero (IntegrableModule W lam hlam),
      (∀ y, y ∈ L' ↔ ∃ x ∈ L, x • IntegrableModule.vector W lam hlam = y) ∧
        QuantumGroup.IsCrystalBasis W.torusDatum (IntegrableModule W lam hlam) L'
          {b | b ≠ 0 ∧ ∃ (x : L) (y : L'), Submodule.Quotient.mk x ∈ B ∧
            (x : LusztigAlgebraB C) • IntegrableModule.vector W lam hlam = y ∧
              Submodule.Quotient.mk y = b} := by
  obtain ⟨rfl, hBB⟩ := eq_crystalLattice_of_isCrystalBasis C h h1 hB
  refine ⟨_, IntegrableModule.crystal_induction W lam hlam
    (motive := fun L' B' =>
      (∀ y, y ∈ L' ↔ ∃ x ∈ crystalLattice C, x • IntegrableModule.vector W lam hlam = y) ∧
      QuantumGroup.IsCrystalBasis W.torusDatum (IntegrableModule W lam hlam) L'
          {b | b ≠ 0 ∧ ∃ (x : crystalLattice C) (y : L'), Submodule.Quotient.mk x ∈ B ∧
            (x : LusztigAlgebraB C) • IntegrableModule.vector W lam hlam = y ∧
              Submodule.Quotient.mk y = b}) ?_⟩
  have hout := IntegrableModule.RootForm.loopOutput C
  obtain ⟨π, hπ, hinto, honto, -, -, -, -⟩ := hout.exists_inducedMap (IntegrableModule.labels W lam)
  refine ⟨hout.mem_crystalLattice_iff (IntegrableModule.labels W lam), ?_⟩
  have hset : IntegrableModule.RootForm.crystal C (IntegrableModule.labels W lam) =
      {b | b ≠ 0 ∧ ∃ (x : crystalLattice C)
        (y : IntegrableModule.RootForm.crystalLattice C (IntegrableModule.labels W lam)),
        Submodule.Quotient.mk x ∈ B ∧
          (x : LusztigAlgebraB C) •
            IntegrableModule.RootForm.vector C (IntegrableModule.labels W lam) = y ∧
          Submodule.Quotient.mk y = b} := by
    ext b
    constructor
    · intro hb
      obtain ⟨c, hc, rfl⟩ := honto b hb
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      exact ⟨hb.1, x, ⟨_, (hout.mem_crystalLattice_iff _ _).mpr ⟨x, x.2, rfl⟩⟩,
        (hBB x x rfl).mpr hc, rfl, (hπ x _ rfl).symm⟩
    · rintro ⟨hb, x, y, hx, hxy, rfl⟩
      rw [← hπ x y hxy.symm] at hb ⊢
      exact (hinto _ ((hBB x x rfl).mp hx)).resolve_right hb
  have key := hout.isCrystalBasis_uqModule (IntegrableModule.labels W lam) W.torusDatum
    (IntegrableModule.eval_torus_root W lam hlam)
  rw [hset] at key
  exact key

/-- The string decomposition of the source, in the lattice: if `(L, B)` is a crystal basis of
the negative part, every element `x` of `L` is a finite sum `∑ n, θ_i^(n) u_n` in which every
`u_n` lies in `L` and is killed by `e'_i`, and every term `θ_i^(n) u_n` lies in `L`.  Here
`e'_i = LusztigAlgebraB.der C i`. -/
theorem exists_string_decomposition {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (h : LusztigAlgebraB.IsCrystalBasis C L B) (i : I) (x : LusztigAlgebraB C) (hx : x ∈ L) :
    ∃ (N : ℕ) (u : ℕ → LusztigAlgebraB C),
      x = ∑ n ∈ Finset.range N,
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u n ∧
      ∀ n, u n ∈ L ∧ der C i (u n) = 0 ∧
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) n *
          u n ∈ L :=
  h.exists_string i hx

/-- The lattice of a crystal basis of the negative part is the sum of its strings: for every
`i`, `L` is the `A₀`-span of the elements `θ_i^(n) u`, `n ≥ 0`, with `u` in `L` killed by
`e'_i`. -/
theorem eq_span_string {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (h : LusztigAlgebraB.IsCrystalBasis C L B) (i : I) :
    L = Submodule.span Crystal.regularAtZero
      {y : LusztigAlgebraB C | ∃ (n : ℕ) (u : LusztigAlgebraB C), u ∈ L ∧ der C i u = 0 ∧
        y = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n * u} :=
  h.eq_span_string i

/-- `L(∞)` is the sum of its strings: for every `i` it is the `A₀`-span of the elements
`θ_i^(n) u`, `n ≥ 0`, with `u` in `L(∞)` killed by `e'_i`. -/
theorem crystalLattice_eq_span_string (i : I) :
    crystalLattice C = Submodule.span Crystal.regularAtZero
      {y : LusztigAlgebraB C | ∃ (n : ℕ) (u : LusztigAlgebraB C), u ∈ crystalLattice C ∧
        der C i u = 0 ∧
        y = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n * u} :=
  (isCrystalBasis_crystalLattice C).eq_span_string i

/-- The zero lattice with the empty set is not a crystal basis: the lattice of a crystal basis
spans `f` over `ℚ(q)`. -/
theorem not_isCrystalBasis_bot :
    ¬ LusztigAlgebraB.IsCrystalBasis C
      (⊥ : Submodule Crystal.regularAtZero (LusztigAlgebraB C)) ∅ := by
  intro h
  obtain ⟨S, -, hS, hL⟩ := h.lattice
  have h0 : ∀ x ∈ S, x = 0 := fun x hx =>
    (Submodule.mem_bot _).mp (hL ▸ Submodule.subset_span hx)
  have h1 : (1 : LusztigAlgebraB C) ∈ Submodule.span (RatFunc ℚ) S := hS ▸ Submodule.mem_top
  have h2 : Submodule.span (RatFunc ℚ) S ≤ ⊥ := Submodule.span_le.mpr fun x hx => by
    rw [h0 x hx]
    exact zero_mem _
  exact one_ne_zero ((Submodule.mem_bot _).mp (h2 h1))

/-- `L(∞)` with the empty set is not a crystal basis: the class of `1` is not zero, so the
empty set does not span `L(∞) / q L(∞)`. -/
theorem not_isCrystalBasis_empty : ¬ LusztigAlgebraB.IsCrystalBasis C (crystalLattice C) ∅ := by
  intro h
  have h1 : Submodule.Quotient.mk (⟨1, one_mem C⟩ : crystalLattice C) ∈
      Submodule.span ℚ (∅ : Set (↥(crystalLattice C) ⧸
        Submodule.comap (crystalLattice C).subtype
          ((RatFunc.X : RatFunc ℚ) • crystalLattice C))) := by
    rw [h.basis_span]
    exact Submodule.mem_top
  rw [Submodule.span_empty, Submodule.mem_bot] at h1
  exact (mk_one_mem_crystal C).1 h1

/-- `L(∞)` with the union of `B(∞)` and `-B(∞)` is not a crystal basis: the class of `1` and its
negative are two members with sum zero. -/
theorem not_isCrystalBasis_union_neg :
    ¬ LusztigAlgebraB.IsCrystalBasis C (crystalLattice C) (crystal C ∪ -crystal C) := fun h =>
  h.neg_notMem (Or.inl (mk_one_mem_crystal C))
    (Or.inr (Set.mem_neg.mpr (by
      rw [neg_neg]
      exact mk_one_mem_crystal C)))

/-- When there is a generator `θ_i`, `L(∞)` with the class of `1` alone is not a crystal basis:
`f̃_i` sends the class of `1` to the class of `θ_i`, which is another class. -/
theorem not_isCrystalBasis_singleton (i : I) :
    ¬ LusztigAlgebraB.IsCrystalBasis C (crystalLattice C)
      {Submodule.Quotient.mk (⟨1, one_mem C⟩ : crystalLattice C)} := by
  intro h
  have h1 := h.f_basis i ⟨1, one_mem C⟩ rfl
  rw [Set.mem_singleton_iff, Crystal.mk_eq_mk_iff] at h1
  have h2 := mk_dividedPower_theta_ne C i (m := 1) (n := 0) one_ne_zero
  rw [dividedPower_one, dividedPower_zero] at h2
  exact h2 ((congrArg Submodule.Quotient.mk (kashiwaraF_one C i)).symm.trans h1)

end CrystalInfinitySanity

end QuantumGroup
