/-
Tests for the crystal lattice `L(λ)` and the crystal `B(λ)`.
-/
import Canon.Crystal.HighestWeight
import Canon.Crystal.CrystalBasis
import Canon.Crystal.WeightLattice.Sanity
import Canon.Lemmas.Crystal.WeightLatticeExamples
import Canon.Lemmas.Crystal.HighestWeight
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.ResidueSign
import Canon.Lemmas.Crystal.TorusCrystal
import Canon.Lemmas.Crystal.ModuleCrystalBasis
import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice

/-!
# Tests for `L(λ)` and `B(λ)`

The tests are stated for `L(lam) = IntegrableModule.crystalLattice W lam hlam` and
`B(lam) = IntegrableModule.crystal W lam hlam`, a set of classes in `L(lam) / q L(lam)`, on the
integrable module `V(lam) = IntegrableModule W lam hlam` of a weight lattice `W` and a dominant
weight `lam`, with `f̃_i`, `ẽ_i` Kashiwara's operators of `V(lam)` as a module over the quantum
group with the torus `q ^ h`, `h` in `P*`, the highest weight vector
`u_lam = vector W lam hlam` and `θ_i^(k)` the divided power at `q_i = q ^ d i`.
-/

namespace QuantumGroup

namespace CrystalHighestWeightSanity

open IntegrableModule

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- The highest weight vector lies in `L(lam)`. -/
theorem vector_mem : vector W lam hlam ∈ crystalLattice W lam hlam := by
  rw [crystalLattice_eq]
  exact RootForm.vector_mem_crystalLattice C (labels W lam)

/-- Every monomial `f̃_{i₁} ⋯ f̃_{iᵣ} u_lam` lies in `L(lam)`. -/
theorem monomial_mem (l : List I) :
    (l.map (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
      (IntegrableModule W lam hlam))).prod (vector W lam hlam) ∈ crystalLattice W lam hlam :=
  Submodule.subset_span ⟨l, rfl⟩

/-- `L(lam)` is stable under the operators `f̃_i`. -/
theorem kashiwaraF_stable (i : I) (x : IntegrableModule W lam hlam)
    (hx : x ∈ crystalLattice W lam hlam) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
      (IntegrableModule W lam hlam) i x ∈ crystalLattice W lam hlam := by
  rw [crystalLattice_eq] at hx ⊢
  rw [kashiwaraF_eq]
  exact RootForm.kashiwaraF_mem_crystalLattice C (labels W lam) i hx

/-- The vectors `θ_i^(k) u_lam` lie in `L(lam)`. -/
theorem dividedPower_theta_smul_vector_mem (i : I) (k : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) k • vector W lam hlam ∈ crystalLattice W lam hlam := by
  rw [crystalLattice_eq]
  exact RootForm.dividedPower_theta_smul_vector_mem_crystalLattice C (labels W lam) i k

/-- The vector `θ_i θ_j u_lam`, `j ≠ i`, lies in `L(lam)`: it is `f̃_i f̃_j u_lam`. -/
theorem theta_mul_theta_smul_vector_mem (i j : I) (h : j ≠ i) :
    (LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j) • vector W lam hlam ∈
      crystalLattice W lam hlam := by
  rw [crystalLattice_eq]
  have h1 := RootForm.monomial_mem_crystalLattice C (labels W lam) [i, j]
  rwa [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one, Module.End.mul_apply, RootForm.kashiwaraF_vector,
    RootForm.kashiwaraF_theta_smul_vector_of_ne C (labels W lam) h] at h1

/-- `L(lam)` is a module over `A₀` only: `q⁻¹ u_lam` does not lie in it. -/
theorem inv_X_smul_vector_not_mem :
    (RatFunc.X : RatFunc ℚ)⁻¹ • vector W lam hlam ∉ crystalLattice W lam hlam := by
  rw [crystalLattice_eq]
  exact RootForm.inv_X_smul_vector_not_mem_crystalLattice C (labels W lam)

/-- A multiple `c u_lam` of the highest weight vector by a rational function lies in `L(lam)`
exactly when `c` is regular at `q = 0`. -/
theorem smul_vector_mem_iff (c : RatFunc ℚ) :
    c • vector W lam hlam ∈ crystalLattice W lam hlam ↔ c ∈ Crystal.regularAtZero := by
  rw [crystalLattice_eq]
  exact RootForm.ratFunc_smul_vector_mem_crystalLattice_iff C (labels W lam) c

/-- `L(lam)` is spanned by the monomials in Kashiwara's operators, not in the generators: the
square `θ_i ^ 2 u_lam` does not lie in it when `⟨h_i, lam⟩ ≥ 2`. -/
theorem theta_sq_smul_vector_not_mem (i : I) (hn : 2 ≤ W.coroot i lam) :
    LusztigAlgebraB.theta C i ^ 2 • vector W lam hlam ∉ crystalLattice W lam hlam := by
  rw [crystalLattice_eq]
  exact RootForm.theta_sq_smul_vector_not_mem_crystalLattice C (labels W lam) i
    ((le_labels_iff W hlam i 2).mpr hn)

/-- The monomial `f̃_{i₁} ⋯ f̃_{iᵣ} u_lam` is a weight vector for the torus `q ^ h`, `h` in `P*`:
`q ^ h` multiplies it by `q` to the power `⟨h, lam⟩ - ⟨h, α_{i₁}⟩ - ⋯ - ⟨h, α_{iᵣ}⟩`. -/
theorem monomial_mem_weightSpace (l : List I) :
    (l.map (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
      (IntegrableModule W lam hlam))).prod (vector W lam hlam) ∈
      weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam)
        (AddMonoidHom.eval lam -
          (LusztigFree.weight l).sum fun j k => (k : ℤ) • AddMonoidHom.eval (W.root j)) := by
  rw [kashiwaraF_eq]
  exact weightSpace_le_uq_weightSpace C (labels W lam) W.torusDatum (eval_torus_root W lam hlam)
    (LusztigFree.weight l) (RootForm.monomial_mem_weightSpace C (labels W lam) l)

/-- `L(lam)` is the sum of its parts in the weight spaces of `V(lam)` for the torus `q ^ h`,
`h` in `P*`. -/
theorem lattice_eq_iSup_weightSpace :
    crystalLattice W lam hlam = ⨆ μ : (P →+ ℤ) →+ ℤ, crystalLattice W lam hlam ⊓
      (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) μ).restrictScalars Crystal.regularAtZero := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun _ => inf_le_left)
  rintro _ ⟨l, rfl⟩
  exact Submodule.mem_iSup_of_mem _
    ⟨monomial_mem W lam hlam l, monomial_mem_weightSpace W lam hlam l⟩

/-- For a weight `lam` killed by all simple coroots the lattice `L(lam)` is the `A₀`-line
through the highest weight vector. -/
theorem lattice_eq_of_eq_zero (h0 : ∀ i, W.coroot i lam = 0) :
    crystalLattice W lam hlam = Submodule.span Crystal.regularAtZero {vector W lam hlam} := by
  rw [crystalLattice_eq]
  exact RootForm.crystalLattice_eq_of_eq_zero C (labels W lam) fun i => by
    rw [labels, h0 i, Int.toNat_zero]

/-- For the quantum group of `𝔰𝔩₂` (a Cartan datum on a one-element index set) the lattice
`L(lam)` is the `A₀`-span of the vectors `θ^(k) u_lam`. -/
theorem rank_one_lattice_eq [Unique I] :
    crystalLattice W lam hlam = Submodule.span Crystal.regularAtZero (Set.range fun k : ℕ =>
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d default)
        (LusztigAlgebraB.theta C default) k • vector W lam hlam) := by
  rw [crystalLattice_eq]
  exact RootForm.crystalLattice_eq_of_unique C (labels W lam)

/-! ### The crystal `B(lam)` inside `L(lam) / q L(lam)` -/

/-- The class in `L(lam) / q L(lam)` of the highest weight vector belongs to `B(lam)`. -/
theorem mk_vector_mem_crystal :
    Submodule.Quotient.mk (⟨vector W lam hlam, vector_mem W lam hlam⟩ : crystalLattice W lam hlam) ∈
      crystal W lam hlam :=
  (mk_mem_crystal_iff W lam hlam _).mpr (RootForm.mk_vector_mem_crystalImage C (labels W lam))

/-- The classes in `L(lam) / q L(lam)` of the vectors `θ_i^(k) u_lam`, `k ≤ ⟨h_i, lam⟩`, belong
to `B(lam)`. -/
theorem mk_dividedPower_theta_smul_vector_mem_crystal (i : I) (k : ℕ)
    (hk : (k : ℤ) ≤ W.coroot i lam) :
    Submodule.Quotient.mk
      (⟨_, dividedPower_theta_smul_vector_mem W lam hlam i k⟩ : crystalLattice W lam hlam) ∈
        crystal W lam hlam :=
  (mk_mem_crystal_iff W lam hlam _).mpr
    (RootForm.mk_dividedPower_theta_smul_vector_mem_crystalImage C (labels W lam) i
      ((le_labels_iff W hlam i k).mpr hk))

/-- The classes in `L(lam) / q L(lam)` of `θ_i^(k) u_lam` and `θ_i^(m) u_lam` are different for
`k ≠ m` and `k ≤ ⟨h_i, lam⟩`. -/
theorem mk_dividedPower_theta_smul_vector_ne_crystal (i : I) (k m : ℕ)
    (hk : (k : ℤ) ≤ W.coroot i lam) (h : k ≠ m) :
    (Submodule.Quotient.mk
        (⟨_, dividedPower_theta_smul_vector_mem W lam hlam i k⟩ : crystalLattice W lam hlam) :
      ↥(crystalLattice W lam hlam) ⧸ Submodule.comap (crystalLattice W lam hlam).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) ≠
      Submodule.Quotient.mk ⟨_, dividedPower_theta_smul_vector_mem W lam hlam i m⟩ :=
  fun h0 => RootForm.mk_dividedPower_theta_smul_vector_ne C (labels W lam) i
    ((le_labels_iff W hlam i k).mpr hk) h ((mk_eq_mk_iff W lam hlam _ _).mp h0)

/-- The zero class of `L(lam) / q L(lam)` does not belong to `B(lam)`. -/
theorem zero_not_mem_crystal :
    (0 : ↥(crystalLattice W lam hlam) ⧸ Submodule.comap (crystalLattice W lam hlam).subtype
      ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) ∉ crystal W lam hlam :=
  fun h => h.1 rfl

/-- The monomial `f̃_i^(⟨h_i, lam⟩ + 1) u_lam` has the class zero in `L(lam) / q L(lam)`, so its
class is not a member of `B(lam)`: the classes of the monomials do take the value that `B(lam)`
leaves out. -/
theorem mk_kashiwaraF_pow_vector_not_mem_crystal (i : I) (x : crystalLattice W lam hlam)
    (hx : (x : IntegrableModule W lam hlam) =
      (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i ^ ((W.coroot i lam).toNat + 1)) (vector W lam hlam)) :
    Submodule.Quotient.mk x ∉ crystal W lam hlam := by
  intro h
  have h0 := (mk_eq_zero_iff W lam hlam x).mpr (by
    rw [hx, kashiwaraF_eq]
    exact RootForm.mk_kashiwaraF_pow_vector_eq_zero C (labels W lam) i)
  exact zero_not_mem_crystal W lam hlam (h0 ▸ h)

/-- The class in `L(lam) / q L(lam)` of `q u_lam` is zero, so it does not belong to `B(lam)`. -/
theorem mk_X_smul_vector_not_mem_crystal (x : crystalLattice W lam hlam)
    (hx : (x : IntegrableModule W lam hlam) = (RatFunc.X : RatFunc ℚ) • vector W lam hlam) :
    Submodule.Quotient.mk x ∉ crystal W lam hlam := by
  intro h
  have h0 := (mk_eq_zero_iff W lam hlam x).mpr ((Submodule.Quotient.mk_eq_zero _).mpr
    (hx ▸ Submodule.smul_mem_pointwise_smul _ _ _
      (RootForm.vector_mem_crystalLattice C (labels W lam))))
  exact zero_not_mem_crystal W lam hlam (h0 ▸ h)

/-- The class in `L(lam) / q L(lam)` of `2 u_lam` does not belong to `B(lam)`, although
`2 u_lam` lies in `L(lam)` and its class is not zero. -/
theorem mk_two_smul_vector_not_mem_crystal (x : crystalLattice W lam hlam)
    (hx : (x : IntegrableModule W lam hlam) = (2 : RatFunc ℚ) • vector W lam hlam) :
    Submodule.Quotient.mk x ∉ crystal W lam hlam := fun h =>
  RootForm.mk_two_smul_vector_not_mem_crystalImage C (labels W lam)
    (hx ▸ (mk_mem_crystal_iff W lam hlam x).mp h)

/-- The members of `B(lam)` are linearly independent over `ℚ` in `L(lam) / q L(lam)`. -/
theorem linearIndependent_crystal :
    LinearIndependent ℚ (fun b : crystal W lam hlam =>
      (b : ↥(crystalLattice W lam hlam) ⧸ Submodule.comap (crystalLattice W lam hlam).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam))) := by
  refine crystal_induction W lam hlam
    (motive := fun L B => LinearIndependent ℚ (fun b : B =>
      (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)))) ?_
  have h := ((RootForm.loopOutput C).basis (labels W lam)).basis_indep
  rw [← RootForm.image_toAmbient_crystal] at h
  exact Crystal.linearIndependent_image_toAmbient_iff.mp h

/-- The members of `B(lam)` span the `ℚ`-vector space `L(lam) / q L(lam)`: with the linear
independence, `B(lam)` is a basis of it. -/
theorem span_crystal : Submodule.span ℚ (crystal W lam hlam) = ⊤ := by
  have h : Submodule.span ℚ (RootForm.crystal C (labels W lam)) = ⊤ := by
    rw [Crystal.span_eq_top_iff_forall_mk_mem_span, RootForm.image_toAmbient_crystal]
    exact fun x hx => RootForm.mk_mem_span_crystalImage C (labels W lam) hx
  exact crystal_induction W lam hlam (motive := fun L B => Submodule.span ℚ B = ⊤) h

/-- The negative of a member of `B(lam)` is not a member of `B(lam)`. -/
theorem neg_not_mem_crystal
    (b : ↥(crystalLattice W lam hlam) ⧸ Submodule.comap (crystalLattice W lam hlam).subtype
      ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) (hb : b ∈ crystal W lam hlam) :
    -b ∉ crystal W lam hlam :=
  Crystal.neg_notMem_of_linearIndependent (linearIndependent_crystal W lam hlam) hb

/-- `f̃_i` maps `B(lam)` into `B(lam) ∪ {0}`: for a member with representative `x`, the class of
`f̃_i x`, which lies in `L(lam)`, is a member of `B(lam)` or zero. -/
theorem mk_kashiwaraF_mem_crystal_or (i : I) (x y : crystalLattice W lam hlam)
    (hy : (y : IntegrableModule W lam hlam) =
      Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i x)
    (hx : Submodule.Quotient.mk x ∈ crystal W lam hlam) :
    Submodule.Quotient.mk y ∈ crystal W lam hlam ∨
      (Submodule.Quotient.mk y : ↥(crystalLattice W lam hlam) ⧸
        Submodule.comap (crystalLattice W lam hlam).subtype
          ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) = 0 := by
  rw [mk_mem_crystal_iff, mk_eq_zero_iff, hy, kashiwaraF_eq]
  exact ((RootForm.loopOutput C).basis (labels W lam)).f_basis i x.1
    (crystalLattice_eq W lam hlam ▸ x.2) ((mk_mem_crystal_iff W lam hlam x).mp hx)

/-- `ẽ_i` maps `B(lam)` into `B(lam) ∪ {0}`: for a member with representative `x`, the class of
`ẽ_i x`, which lies in `L(lam)`, is a member of `B(lam)` or zero. -/
theorem mk_kashiwaraE_mem_crystal_or (i : I) (x y : crystalLattice W lam hlam)
    (hy : (y : IntegrableModule W lam hlam) =
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i x)
    (hx : Submodule.Quotient.mk x ∈ crystal W lam hlam) :
    Submodule.Quotient.mk y ∈ crystal W lam hlam ∨
      (Submodule.Quotient.mk y : ↥(crystalLattice W lam hlam) ⧸
        Submodule.comap (crystalLattice W lam hlam).subtype
          ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) = 0 := by
  rw [mk_mem_crystal_iff, mk_eq_zero_iff, hy, kashiwaraE_eq]
  exact ((RootForm.loopOutput C).basis (labels W lam)).e_basis i x.1
    (crystalLattice_eq W lam hlam ▸ x.2) ((mk_mem_crystal_iff W lam hlam x).mp hx)

/-- For members `b`, `b'` of `B(lam)` with representatives `x`, `y`, and the elements
`x' = f̃_i x` and `y' = ẽ_i y` of `L(lam)`: `f̃_i b = b'` if and only if `ẽ_i b' = b`. -/
theorem mk_kashiwaraF_eq_iff_crystal (i : I) (x y x' y' : crystalLattice W lam hlam)
    (hx' : (x' : IntegrableModule W lam hlam) =
      Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i x)
    (hy' : (y' : IntegrableModule W lam hlam) =
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i y)
    (hx : Submodule.Quotient.mk x ∈ crystal W lam hlam)
    (hy : Submodule.Quotient.mk y ∈ crystal W lam hlam) :
    (Submodule.Quotient.mk x' : ↥(crystalLattice W lam hlam) ⧸
        Submodule.comap (crystalLattice W lam hlam).subtype
          ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) = Submodule.Quotient.mk y ↔
      (Submodule.Quotient.mk y' : ↥(crystalLattice W lam hlam) ⧸
        Submodule.comap (crystalLattice W lam hlam).subtype
          ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) = Submodule.Quotient.mk x := by
  rw [mk_eq_mk_iff, mk_eq_mk_iff, hx', hy', kashiwaraF_eq, kashiwaraE_eq]
  exact ((RootForm.loopOutput C).basis (labels W lam)).f_eq_iff i x.1
    (crystalLattice_eq W lam hlam ▸ x.2) y.1 (crystalLattice_eq W lam hlam ▸ y.2)
    ((mk_mem_crystal_iff W lam hlam x).mp hx) ((mk_mem_crystal_iff W lam hlam y).mp hy)

/-- Every member of `B(lam)` is the class of a vector `p u_lam` of `L(lam)` with `p` in a weight
space `f_ν` of the negative part: a vector of weight `lam - ν`. -/
theorem exists_smul_vector_of_mem_crystal
    (b : ↥(crystalLattice W lam hlam) ⧸ Submodule.comap (crystalLattice W lam hlam).subtype
      ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) (hb : b ∈ crystal W lam hlam) :
    ∃ ν, ∃ p ∈ LusztigAlgebraB.weightSpace C ν, ∃ x : crystalLattice W lam hlam,
      (x : IntegrableModule W lam hlam) = p • vector W lam hlam ∧
        Submodule.Quotient.mk x = b := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨ν, x, hx, hxν, hxy⟩ := RootForm.exists_mem_weightSpace_of_mem_crystalImage C
    (labels W lam) ((mk_mem_crystal_iff W lam hlam y).mp hb)
  obtain ⟨p, hp, rfl⟩ := exists_smul_vector_of_mem_weightSpace C (labels W lam) hxν
  exact ⟨ν, p, hp, ⟨_, (crystalLattice_eq W lam hlam).symm ▸ hx⟩, rfl,
    (mk_eq_mk_iff W lam hlam _ y).mpr hxy⟩

/-- The weight of a member of `B(lam)` is well defined: if `p u_lam` and `p' u_lam`, with `p` in
`f_μ` and `p'` in `f_ν`, are vectors of `L(lam)` whose classes are the same member of `B(lam)`,
then `μ = ν`. -/
theorem weight_unique_crystal (μ ν : I →₀ ℕ) (p p' : LusztigAlgebraB C)
    (hp : p ∈ LusztigAlgebraB.weightSpace C μ) (hp' : p' ∈ LusztigAlgebraB.weightSpace C ν)
    (x y : crystalLattice W lam hlam)
    (hx : (x : IntegrableModule W lam hlam) = p • vector W lam hlam)
    (hy : (y : IntegrableModule W lam hlam) = p' • vector W lam hlam)
    (hxy : (Submodule.Quotient.mk x : ↥(crystalLattice W lam hlam) ⧸
      Submodule.comap (crystalLattice W lam hlam).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) = Submodule.Quotient.mk y)
    (hb : Submodule.Quotient.mk x ∈ crystal W lam hlam) : μ = ν :=
  RootForm.eq_of_mk_eq_of_mem_weightSpace C (labels W lam)
    (hx ▸ smul_vector_mem_weightSpace C (labels W lam) hp)
    (hy ▸ smul_vector_mem_weightSpace C (labels W lam) hp')
    ((mk_eq_mk_iff W lam hlam x y).mp hxy) ((mk_mem_crystal_iff W lam hlam x).mp hb).1

/-- The class of the highest weight vector is the only member of `B(lam)` of weight `lam`. -/
theorem mk_eq_mk_vector_of_mem_crystal (x : crystalLattice W lam hlam) (p : LusztigAlgebraB C)
    (hp : p ∈ LusztigAlgebraB.weightSpace C 0)
    (hx : (x : IntegrableModule W lam hlam) = p • vector W lam hlam)
    (hb : Submodule.Quotient.mk x ∈ crystal W lam hlam) :
    (Submodule.Quotient.mk x : ↥(crystalLattice W lam hlam) ⧸
      Submodule.comap (crystalLattice W lam hlam).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) =
      Submodule.Quotient.mk ⟨vector W lam hlam, vector_mem W lam hlam⟩ := by
  obtain ⟨hne, l, hl⟩ := (mk_mem_crystal_iff W lam hlam x).mp hb
  have hw := RootForm.eq_of_mk_eq_of_mem_weightSpace C (labels W lam)
    (hx ▸ smul_vector_mem_weightSpace C (labels W lam) hp)
    (RootForm.monomial_mem_weightSpace C (labels W lam) l) hl hne
  have hl0 : l = [] := eq_nil_of_weight_eq_zero hw.symm
  subst hl0
  exact (mk_eq_mk_iff W lam hlam x _).mpr hl

/-- For a weight `lam` killed by all simple coroots the set `B(lam)` has exactly one member, the
class of the highest weight vector. -/
theorem crystal_eq_of_eq_zero (h0 : ∀ i, W.coroot i lam = 0) :
    crystal W lam hlam = {Submodule.Quotient.mk
      (⟨vector W lam hlam, vector_mem W lam hlam⟩ : crystalLattice W lam hlam)} := by
  ext b
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [mk_mem_crystal_iff, RootForm.crystalImage_eq_of_eq_zero C (labels W lam) fun i => by
    rw [labels, h0 i, Int.toNat_zero], Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact (mk_eq_mk_iff W lam hlam x ⟨vector W lam hlam, vector_mem W lam hlam⟩).symm

/-- For the quantum group of `𝔰𝔩₂` the set `B(lam)` consists of the classes in
`L(lam) / q L(lam)` of the vectors `θ^(k) u_lam` with `k ≤ ⟨h, lam⟩`. -/
theorem rank_one_crystal_eq [Unique I] :
    crystal W lam hlam = (fun k : ℕ => (Submodule.Quotient.mk
        (⟨_, dividedPower_theta_smul_vector_mem W lam hlam default k⟩ :
          crystalLattice W lam hlam) :
        ↥(crystalLattice W lam hlam) ⧸ Submodule.comap (crystalLattice W lam hlam).subtype
          ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam))) ''
      {k | (k : ℤ) ≤ W.coroot default lam} := by
  ext b
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [mk_mem_crystal_iff, RootForm.crystalImage_eq_of_unique, Set.mem_image, Set.mem_image]
  exact exists_congr fun k => and_congr (le_labels_iff W hlam default k)
    (mk_eq_mk_iff W lam hlam ⟨_, dividedPower_theta_smul_vector_mem W lam hlam default k⟩ x).symm

/-- For the quantum group of `𝔰𝔩₂` the set `B(lam)` has exactly `⟨h, lam⟩ + 1` elements. -/
theorem rank_one_card_crystal [Unique I] :
    (Nat.card (crystal W lam hlam) : ℤ) = W.coroot default lam + 1 := by
  have h : Nat.card (RootForm.crystalImage C (labels W lam)) = labels W lam default + 1 := by
    rw [RootForm.crystalImage_eq_of_unique, Nat.card_coe_set_eq, Set.InjOn.ncard_image]
    · rw [show {k | k ≤ labels W lam default} = ((Finset.Iic (labels W lam default) : Finset ℕ) :
        Set ℕ) from (Finset.coe_Iic _).symm, Set.ncard_coe_finset, Nat.card_Iic]
    · intro k hk m _ hkm
      by_contra hne
      exact RootForm.mk_dividedPower_theta_smul_vector_ne C (labels W lam) default hk hne hkm
  have h1 : Nat.card (crystal W lam hlam) = labels W lam default + 1 := by
    refine crystal_induction W lam hlam
      (motive := fun _ B => Nat.card B = labels W lam default + 1) ?_
    rw [← h, ← RootForm.image_toAmbient_crystal]
    exact (Nat.card_image_of_injective (Crystal.toAmbient_injective _) _).symm
  rw [h1, Nat.cast_add, Nat.cast_one, natCast_labels W hlam]

/-- For `𝔰𝔩₂` with the weight lattice `ℤ`, on which the simple coroot is the identity, and a
highest weight `m ≥ 0`, the crystal `B(m)` has `m + 1` elements. -/
theorem typeAOne_card_crystal (m : ℤ) (hm : WeightLattice.typeAOne.IsDominant m) :
    (Nat.card (crystal WeightLattice.typeAOne m hm) : ℤ) = m + 1 :=
  rank_one_card_crystal WeightLattice.typeAOne m hm

/-! ### Kashiwara's theorem

The pair `(L(lam), B(lam))` is a crystal basis of `V(lam)` in the sense of
`QuantumGroup.IsCrystalBasis`, for the torus `q ^ h`, `h` in `P*`, and for the torus generated by
the `K_i`. -/

/-- Kashiwara's theorem: `(L(lam), B(lam))` is a crystal basis of `V(lam)`, a module over the
quantum group with the torus `q ^ h`, `h` in `P*`. -/
theorem isCrystalBasis :
    IsCrystalBasis W.torusDatum (IntegrableModule W lam hlam) (crystalLattice W lam hlam)
      (crystal W lam hlam) := by
  have key : ∀ e f : I → Module.End (RatFunc ℚ) (IntegrableModule W lam hlam),
      e = RootForm.kashiwaraE C (labels W lam) → f = RootForm.kashiwaraF C (labels W lam) →
      Crystal.IsCrystalBasis
        (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
          (IntegrableModule W lam hlam)) e f (RootForm.crystalLattice C (labels W lam))
        (Crystal.toAmbient (RootForm.crystalLattice C (labels W lam)) ''
          RootForm.crystal C (labels W lam)) := by
    rintro _ _ rfl rfl
    have h0 : Crystal.IsCrystalBasis (RootForm.weightSpace C (labels W lam))
        (RootForm.kashiwaraE C (labels W lam)) (RootForm.kashiwaraF C (labels W lam))
        (RootForm.crystalLattice C (labels W lam))
        (Crystal.toAmbient (RootForm.crystalLattice C (labels W lam)) ''
          RootForm.crystal C (labels W lam)) := by
      rw [RootForm.image_toAmbient_crystal]
      exact (RootForm.loopOutput C).basis (labels W lam)
    exact h0.mono_weight fun ν => ⟨_, weightSpace_le W lam hlam ν⟩
  exact isCrystalBasis_iff_ambient.mpr (crystal_induction W lam hlam
    (motive := fun L B => Crystal.IsCrystalBasis
      (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam))
      (Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam))
      (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam)) L (Crystal.toAmbient L '' B))
    (key _ _ (kashiwaraE_eq W lam hlam) (kashiwaraF_eq W lam hlam)))

/-- Kashiwara's theorem for the small torus: `(L(lam), B(lam))` is a crystal basis of `V(lam)` as
a module over the quantum group of the root lattice datum, whose torus is generated by the
`K_i`. -/
theorem isCrystalBasis_rootLattice :
    IsCrystalBasis (RootDatum.rootLattice C) (IntegrableModule W lam hlam)
      (crystalLattice W lam hlam) (crystal W lam hlam) :=
  crystal_induction W lam hlam
    (motive := fun L B => IsCrystalBasis (RootDatum.rootLattice C) (IntegrableModule W lam hlam)
      L B)
    ((RootForm.loopOutput C).uqIsCrystalBasis (labels W lam))

/-! ### The root lattice form

The same space with the torus generated by the `K_i` alone is the root lattice form
`IntegrableModule.RootForm C n` of `V(lam)`, with `n i = ⟨h_i, lam⟩`; its lattice and its crystal
are those of `V(lam)`. -/

/-- `L(lam)` is the crystal lattice of the root lattice form of `V(lam)`. -/
theorem lattice_eq_rootForm :
    crystalLattice W lam hlam = RootForm.crystalLattice C (labels W lam) :=
  crystalLattice_eq W lam hlam

/-- A vector of `L(lam)` has its class in `B(lam)` exactly when its class modulo `q` in the
lattice of the root lattice form belongs to the crystal of that form. -/
theorem mk_mem_crystal_iff_rootForm (x : IntegrableModule W lam hlam)
    (hx : x ∈ crystalLattice W lam hlam) (hx' : x ∈ RootForm.crystalLattice C (labels W lam)) :
    Submodule.Quotient.mk (⟨x, hx⟩ : crystalLattice W lam hlam) ∈ crystal W lam hlam ↔
      Submodule.Quotient.mk (⟨x, hx'⟩ : RootForm.crystalLattice C (labels W lam)) ∈
        RootForm.crystal C (labels W lam) :=
  (mk_mem_crystal_iff W lam hlam ⟨x, hx⟩).trans
    (RootForm.mk_mem_crystal_iff C (labels W lam) ⟨x, hx'⟩).symm

/-- Every root lattice form is a module `V(lam)`: every family `n` of natural numbers is the
family of the numbers `⟨h_i, lam⟩` of a dominant weight `lam` of the standard weight lattice of
the Cartan datum, and the crystal lattice of the root lattice form `IntegrableModule.RootForm C n`
is then `L(lam)`. -/
theorem exists_lattice_eq_rootForm (C : CartanDatum I) (n : I → ℕ) :
    ∃ (lam : ((I → ℤ) →₀ ℤ) × (I →₀ ℤ)) (hlam : (WeightLattice.standard C).IsDominant lam),
      labels (WeightLattice.standard C) lam = n ∧
        crystalLattice (WeightLattice.standard C) lam hlam =
          RootForm.crystalLattice C (labels (WeightLattice.standard C) lam) :=
  ⟨(Finsupp.single (fun i => (n i : ℤ)) 1, 0),
    (WeightLattice.standard_isDominant_iff C _).mpr fun i => Int.natCast_nonneg (n i),
    funext fun i => by rw [labels, WeightLattice.standard_coroot_apply, Int.toNat_natCast],
    crystalLattice_eq (WeightLattice.standard C) _ _⟩

end CrystalHighestWeightSanity

end QuantumGroup
