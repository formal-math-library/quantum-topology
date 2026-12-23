/-
Kashiwara's equivalence in a differential frame.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Lift
import Canon.Lemmas.ClassicalLanglands.Holonomic.KashiwaraSubspace
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Order.Bounds.OrderIso
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Kashiwara's equivalence for a slice of a differential frame

A slice of a frame of `D` over `R` in `r + s` derivations is a quotient `R₀` of `R` by `s`
functions `y` dual to the last `s` derivations, with a frame of `D₀` induced by the first `r`.
For a `D`-module `M` in which every element is killed by powers of all `y`, the common kernel of
the `y` is a `D₀`-module `N`, `M` is the direct sum of the `∂ᵃ N` over the multi-exponents `a` of
the last `s` derivations, and submodules of `M` and of `N` correspond.

## Main results

* `DifferentialFrame.Slice.components`: `M ≃ N[∂]`.
* `DifferentialFrame.Slice.submoduleOrderIso`: submodules of `M` are those of `N`.
* `DifferentialFrame.Slice.finite_iff`: `M` is finitely generated exactly when `N` is.
-/

noncomputable section

open MvPolynomial

universe u v u' v' w

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {R₀ : Type u'} {D₀ : Type v'}
  [CommRing R₀] [Ring D₀] {r s : ℕ}

/-- Functions cutting out a subspace, dual to the last derivations of a frame, and the frame
induced on it by the first ones. -/
structure Slice (Φ : DifferentialFrame R D (r + s)) (Φ₀ : DifferentialFrame R₀ D₀ r) where
  /-- Restriction of functions to the subspace. -/
  proj : R →+* R₀
  proj_surjective : Function.Surjective proj
  /-- The functions cutting out the subspace. -/
  coord : Fin s → R
  ker_proj : RingHom.ker proj = Ideal.span (Set.range coord)
  der_coord : ∀ i j, Φ.der i (coord j) = if i = Fin.natAdd r j then 1 else 0
  proj_der : ∀ i f, proj (Φ.der (Fin.castAdd s i) f) = Φ₀.der i (proj f)

namespace Slice

variable {Φ : DifferentialFrame R D (r + s)} {Φ₀ : DifferentialFrame R₀ D₀ r} (S : Φ.Slice Φ₀)
variable (M : Type w) [AddCommGroup M] [Module D M]

/-- The elements killed by the functions cutting out the subspace. -/
def kernel : AddSubgroup M where
  carrier := {m | ∀ j, Φ.coeff (S.coord j) • m = 0}
  zero_mem' _ := smul_zero _
  add_mem' ha hb j := by rw [smul_add, ha j, hb j, add_zero]
  neg_mem' ha j := by rw [smul_neg, ha j, neg_zero]

/-- Every element is killed by a power of each function cutting out the subspace. -/
def IsTorsion : Prop := ∀ (m : M) (j : Fin s), ∃ p : ℕ, Φ.coeff (S.coord j ^ p) • m = 0

variable {M}

theorem mem_kernel {m : M} : m ∈ S.kernel M ↔ ∀ j, Φ.coeff (S.coord j) • m = 0 :=
  Iff.rfl

theorem coeff_smul_mem_kernel (f : R) {m : M} (hm : m ∈ S.kernel M) :
    Φ.coeff f • m ∈ S.kernel M :=
  fun j => by rw [← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul, hm j, smul_zero]

theorem op_castAdd_mul_coeff_coord (i : Fin r) (j : Fin s) :
    Φ.op (Fin.castAdd s i) * Φ.coeff (S.coord j) =
      Φ.coeff (S.coord j) * Φ.op (Fin.castAdd s i) := by
  rw [Φ.op_coeff, S.der_coord, if_neg (fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega), map_zero, add_zero]

theorem op_smul_mem_kernel (i : Fin r) {m : M} (hm : m ∈ S.kernel M) :
    Φ.op (Fin.castAdd s i) • m ∈ S.kernel M :=
  fun j => by rw [← mul_smul, ← S.op_castAdd_mul_coeff_coord, mul_smul, hm j, smul_zero]

variable (M)

/-- Functions acting on the kernel. -/
def kernelCoeff : R →+* AddMonoid.End (S.kernel M) where
  toFun f := AddMonoidHom.mk' (fun u => ⟨Φ.coeff f • (u : M), S.coeff_smul_mem_kernel f u.2⟩)
    fun a b => Subtype.ext (smul_add _ (a : M) b)
  map_one' := AddMonoidHom.ext fun u => Subtype.ext
    (show Φ.coeff 1 • (u : M) = u by rw [map_one, one_smul])
  map_mul' f g := AddMonoidHom.ext fun u => Subtype.ext
    (show Φ.coeff (f * g) • (u : M) = Φ.coeff f • Φ.coeff g • (u : M) by rw [map_mul, mul_smul])
  map_zero' := AddMonoidHom.ext fun u => Subtype.ext
    (show Φ.coeff 0 • (u : M) = 0 by rw [map_zero, zero_smul])
  map_add' f g := AddMonoidHom.ext fun u => Subtype.ext
    (show Φ.coeff (f + g) • (u : M) = Φ.coeff f • (u : M) + Φ.coeff g • (u : M) by
      rw [map_add, add_smul])

/-- The tangent operators acting on the kernel. -/
def kernelOp (i : Fin r) : AddMonoid.End (S.kernel M) :=
  AddMonoidHom.mk'
    (fun u => ⟨Φ.op (Fin.castAdd s i) • (u : M), S.op_smul_mem_kernel i u.2⟩)
    fun a b => Subtype.ext (smul_add _ (a : M) b)

theorem ker_proj_le_ker_kernelCoeff :
    RingHom.ker S.proj ≤ RingHom.ker (S.kernelCoeff M) := by
  rw [S.ker_proj, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact AddMonoidHom.ext fun u => Subtype.ext (u.2 j)

theorem kernelOp_commute (i j : Fin r) : Commute (S.kernelOp M i) (S.kernelOp M j) :=
  AddMonoidHom.ext fun u => Subtype.ext <| by
    show Φ.op (Fin.castAdd s i) • Φ.op (Fin.castAdd s j) • (u : M) =
      Φ.op (Fin.castAdd s j) • Φ.op (Fin.castAdd s i) • (u : M)
    rw [← mul_smul, ← mul_smul, (Φ.op_commute _ _).eq]

/-- The operators of the subspace acting on the kernel. -/
def kernelAction : D₀ →+* AddMonoid.End (S.kernel M) :=
  Φ₀.lift (RingHom.liftOfSurjective S.proj S.proj_surjective
      ⟨S.kernelCoeff M, S.ker_proj_le_ker_kernelCoeff M⟩) (S.kernelOp M)
    (S.kernelOp_commute M)
    fun i f₀ => by
      obtain ⟨f, rfl⟩ := S.proj_surjective f₀
      rw [← S.proj_der, RingHom.liftOfSurjective_comp_apply, RingHom.liftOfSurjective_comp_apply]
      refine AddMonoidHom.ext fun u => Subtype.ext ?_
      show Φ.op (Fin.castAdd s i) • Φ.coeff f • (u : M) =
        Φ.coeff f • Φ.op (Fin.castAdd s i) • (u : M) +
          Φ.coeff (Φ.der (Fin.castAdd s i) f) • (u : M)
      rw [← mul_smul, Φ.op_coeff, add_smul, mul_smul]

instance : Module D₀ (S.kernel M) := Module.compHom (S.kernel M) (S.kernelAction M)

variable {M}

@[simp]
theorem coe_coeff_smul (f : R) (u : S.kernel M) :
    ((Φ₀.coeff (S.proj f) • u : S.kernel M) : M) = Φ.coeff f • (u : M) := by
  show ((S.kernelAction M (Φ₀.coeff (S.proj f)) u : S.kernel M) : M) = _
  rw [kernelAction, lift_coeff, RingHom.liftOfSurjective_comp_apply]
  rfl

@[simp]
theorem coe_op_smul (i : Fin r) (u : S.kernel M) :
    ((Φ₀.op i • u : S.kernel M) : M) = Φ.op (Fin.castAdd s i) • (u : M) := by
  show ((S.kernelAction M (Φ₀.op i) u : S.kernel M) : M) = _
  rw [kernelAction, lift_op]
  rfl

/-- The monomials in the normal derivations. -/
def normalOp (_S : Φ.Slice Φ₀) (a : Fin s →₀ ℕ) : D :=
  Φ.opMonomial (a.mapDomain (Fin.natAdd r))

theorem normalOp_zero : S.normalOp 0 = 1 := by
  rw [normalOp, Finsupp.mapDomain_zero, opMonomial_zero]

theorem normalOp_single_add (j : Fin s) (a : Fin s →₀ ℕ) :
    S.normalOp (a + Finsupp.single j 1) = Φ.op (Fin.natAdd r j) * S.normalOp a := by
  rw [normalOp, normalOp, op_mul_opMonomial, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    add_comm (a.mapDomain (Fin.natAdd r))]

theorem op_castAdd_mul_normalOp (i : Fin r) (a : Fin s →₀ ℕ) :
    Φ.op (Fin.castAdd s i) * S.normalOp a = S.normalOp a * Φ.op (Fin.castAdd s i) := by
  rw [normalOp, ← opMonomial_single, ← opMonomial_add,
    add_comm (Finsupp.single (Fin.castAdd s i) 1), opMonomial_add]

variable (M) in
/-- The sum `∑ ∂ᵃ uₐ`. -/
def sum : ((Fin s →₀ ℕ) →₀ S.kernel M) →+ M :=
  Finsupp.liftAddHom fun a =>
    (DistribSMul.toAddMonoidHom M (S.normalOp a)).comp (S.kernel M).subtype

@[simp]
theorem sum_single (a : Fin s →₀ ℕ) (u : S.kernel M) :
    S.sum M (Finsupp.single a u) = S.normalOp a • (u : M) :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem op_natAdd_smul_sum (j : Fin s) (v : (Fin s →₀ ℕ) →₀ S.kernel M) :
    Φ.op (Fin.natAdd r j) • S.sum M v =
      S.sum M (v.mapDomain (· + Finsupp.single j 1)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, smul_add, hx, hy, Finsupp.mapDomain_add, map_add]
  | single a u =>
    rw [sum_single, Finsupp.mapDomain_single, sum_single, normalOp_single_add, mul_smul]

theorem op_castAdd_smul_sum (i : Fin r) (v : (Fin s →₀ ℕ) →₀ S.kernel M) :
    Φ.op (Fin.castAdd s i) • S.sum M v =
      S.sum M (Finsupp.mapRange (Φ₀.op i • ·) (smul_zero _) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, smul_add, hx, hy, Finsupp.mapRange_add fun a b => smul_add _ a b, map_add]
  | single a u =>
    rw [sum_single, Finsupp.mapRange_single, sum_single, coe_op_smul, ← mul_smul,
      op_castAdd_mul_normalOp, mul_smul]

section Rat

variable [Module ℚ M]

variable (M) in
/-- The coordinates and the derivations dual to them, as an action of the Weyl algebra. -/
def weyl : WeylAction ℚ s M where
  X j := (DistribSMul.toAddMonoidHom M (Φ.coeff (S.coord j))).toRatLinearMap
  D j := (DistribSMul.toAddMonoidHom M (Φ.op (Fin.natAdd r j))).toRatLinearMap
  commute_X i j := LinearMap.ext fun m => by
    show Φ.coeff (S.coord i) • Φ.coeff (S.coord j) • m =
      Φ.coeff (S.coord j) • Φ.coeff (S.coord i) • m
    rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_comm]
  commute_D i j := LinearMap.ext fun m => by
    show Φ.op (Fin.natAdd r i) • Φ.op (Fin.natAdd r j) • m =
      Φ.op (Fin.natAdd r j) • Φ.op (Fin.natAdd r i) • m
    rw [← mul_smul, ← mul_smul, (Φ.op_commute _ _).eq]
  commutator i j := LinearMap.ext fun m => by
    show Φ.op (Fin.natAdd r i) • Φ.coeff (S.coord j) • m -
      Φ.coeff (S.coord j) • Φ.op (Fin.natAdd r i) • m = _
    rw [← mul_smul, Φ.op_coeff, add_smul, mul_smul, add_sub_cancel_left, S.der_coord]
    rcases eq_or_ne i j with rfl | h
    · simp
    · rw [if_neg fun he => h (Fin.natAdd_injective _ _ he), if_neg h]
      simp

theorem weyl_X_apply (j : Fin s) (m : M) :
    (S.weyl M).X j m = Φ.coeff (S.coord j) • m :=
  rfl

theorem mem_weyl_kernelX {m : M} : m ∈ (S.weyl M).kernelX ↔ m ∈ S.kernel M :=
  (S.weyl M).mem_kernelX

theorem isTorsionX_weyl (h : S.IsTorsion M) : (S.weyl M).IsTorsionX := fun m j => by
  obtain ⟨p, hp⟩ := h m j
  refine ⟨p, ?_⟩
  rw [← hp]
  clear hp
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, ih, weyl_X_apply, ← mul_smul, ← map_mul, pow_succ']

theorem dPoly_monomial_apply (a : Fin s →₀ ℕ) : ∀ m : M,
    (S.weyl M).dPoly (monomial a 1) m = S.normalOp a • m := by
  induction hd : a.degree generalizing a with
  | zero =>
    intro m
    rw [(Finsupp.degree_eq_zero_iff a).1 hd, monomial_zero', map_one, map_one, normalOp_zero,
      one_smul, Module.End.one_apply]
  | succ d ih =>
    intro m
    obtain ⟨β, j, rfl⟩ := exists_eq_add_single (α := a) (by rintro rfl; simp at hd)
    rw [map_add, Finsupp.degree_single] at hd
    rw [normalOp_single_add, mul_smul, ← ih β (by omega),
      show (monomial (β + Finsupp.single j 1) (1 : ℚ)) = X j * monomial β 1 by
        rw [X, monomial_mul, one_mul, add_comm],
      map_mul, WeylAction.dPoly_X, Module.End.mul_apply]
    rfl

variable (M) in
/-- The kernel as the kernel of the coordinates of the Weyl action. -/
def toKernelX : S.kernel M ≃+ (S.weyl M).kernelX where
  toFun u := ⟨u, S.mem_weyl_kernelX.2 u.2⟩
  invFun u := ⟨u, S.mem_weyl_kernelX.1 u.2⟩
  map_add' _ _ := rfl

theorem sum_eq_derivationMap (v : (Fin s →₀ ℕ) →₀ S.kernel M) :
    S.sum M v = (S.weyl M).derivationMap (Finsupp.mapRange.addEquiv (S.toKernelX M) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | single a u =>
    rw [sum_single, Finsupp.mapRange.addEquiv_apply, Finsupp.mapRange_single,
      WeylAction.derivationMap_single, dPoly_monomial_apply]
    rfl

/-- **Kashiwara's equivalence**: the module is the direct sum of the `∂ᵃ N`. -/
def components (h : S.IsTorsion M) : M ≃+ ((Fin s →₀ ℕ) →₀ S.kernel M) :=
  (AddEquiv.ofBijective (S.sum M) <| by
    rw [show ⇑(S.sum M) = (S.weyl M).derivationMap ∘ Finsupp.mapRange.addEquiv (S.toKernelX M)
      from funext S.sum_eq_derivationMap]
    exact ((S.isTorsionX_weyl h).derivationEquiv.bijective).comp (AddEquiv.bijective _)).symm

variable {S} (h : S.IsTorsion M)

@[simp]
theorem sum_components (m : M) : S.sum M (S.components h m) = m :=
  (S.components h).symm_apply_apply m

@[simp]
theorem components_sum (v : (Fin s →₀ ℕ) →₀ S.kernel M) : S.components h (S.sum M v) = v :=
  (S.components h).apply_symm_apply v

theorem components_normalOp_smul (a : Fin s →₀ ℕ) (u : S.kernel M) :
    S.components h (S.normalOp a • (u : M)) = Finsupp.single a u := by
  rw [← sum_single, components_sum]

theorem components_coe (u : S.kernel M) : S.components h (u : M) = Finsupp.single 0 u := by
  simpa [normalOp_zero] using components_normalOp_smul h 0 u

theorem components_op_natAdd_smul (j : Fin s) (m : M) :
    S.components h (Φ.op (Fin.natAdd r j) • m) =
      (S.components h m).mapDomain (· + Finsupp.single j 1) := by
  conv_lhs => rw [← sum_components h m, op_natAdd_smul_sum, components_sum]

theorem components_op_natAdd_smul_add (j : Fin s) (m : M) (b : Fin s →₀ ℕ) :
    S.components h (Φ.op (Fin.natAdd r j) • m) (b + Finsupp.single j 1) =
      S.components h m b := by
  rw [components_op_natAdd_smul, Finsupp.mapDomain_apply (add_left_injective _)]

theorem components_op_natAdd_smul_eq_zero (j : Fin s) (m : M) {b : Fin s →₀ ℕ} (hb : b j = 0) :
    S.components h (Φ.op (Fin.natAdd r j) • m) b = 0 := by
  rw [components_op_natAdd_smul]
  refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨c, hc⟩ => ?_
  rw [← hc] at hb
  simp at hb

theorem components_op_castAdd_smul (i : Fin r) (m : M) (a : Fin s →₀ ℕ) :
    S.components h (Φ.op (Fin.castAdd s i) • m) a = Φ₀.op i • S.components h m a := by
  conv_lhs => rw [← sum_components h m, op_castAdd_smul_sum, components_sum]
  rw [Finsupp.mapRange_apply]

/-- Multiplication by a function cutting out the subspace lowers the exponent. -/
theorem coe_components_coord_smul (j : Fin s) (m : M) (b : Fin s →₀ ℕ) :
    (S.components h (Φ.coeff (S.coord j) • m) b : M) =
      -((b j + 1 : ℕ) : ℚ) • (S.components h m (b + Finsupp.single j 1) : M) := by
  set e := Finsupp.mapRange.addEquiv (ι := Fin s →₀ ℕ) (S.toKernelX M)
  have hc : Φ.coeff (S.coord j) • m =
      S.sum M (e.symm ((WeylAction.model ℚ s _).X j (e (S.components h m)))) := by
    rw [sum_eq_derivationMap, AddEquiv.apply_symm_apply, WeylAction.X_derivationMap,
      ← sum_eq_derivationMap, sum_components, weyl_X_apply]
  rw [hc, components_sum]
  show (((WeylAction.model ℚ s _).X j (e (S.components h m)) b : (S.weyl M).kernelX) : M) = _
  rw [WeylAction.model_X_apply, Submodule.coe_smul]
  rfl

/-- Functions do not raise exponents, and keep every subgroup that they keep on the kernel. -/
theorem components_coeff_smul_single_mem {P : AddSubgroup (S.kernel M)}
    (hP : ∀ f₀, ∀ u ∈ P, Φ₀.coeff f₀ • u ∈ P) (a : Fin s →₀ ℕ) :
    ∀ (f : R), ∀ u ∈ P, ∀ b, S.components h (Φ.coeff f • S.normalOp a • (u : M)) b ∈ P ∧
      (a.degree < b.degree → S.components h (Φ.coeff f • S.normalOp a • (u : M)) b = 0) := by
  classical
  induction hd : a.degree generalizing a with
  | zero =>
    intro f u hu b
    rw [(Finsupp.degree_eq_zero_iff a).1 hd, normalOp_zero, one_smul,
      ← S.coe_coeff_smul f u, components_coe, Finsupp.single_apply]
    split_ifs with hb
    · exact ⟨hP _ _ hu, fun hlt => by rw [← hb] at hlt; simp at hlt⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  | succ d ih =>
    intro f u hu b
    obtain ⟨β, j, rfl⟩ := exists_eq_add_single (α := a) (by rintro rfl; simp at hd)
    rw [map_add, Finsupp.degree_single] at hd
    have hfj : Φ.coeff f • S.normalOp (β + Finsupp.single j 1) • (u : M) =
        Φ.op (Fin.natAdd r j) • Φ.coeff f • S.normalOp β • (u : M) -
          Φ.coeff (Φ.der (Fin.natAdd r j) f) • S.normalOp β • (u : M) := by
      rw [← mul_smul (Φ.op _) (Φ.coeff f), Φ.op_coeff, add_smul, mul_smul, add_sub_cancel_right,
        normalOp_single_add, mul_smul]
    rw [hfj, map_sub, Finsupp.sub_apply]
    obtain ⟨h2, h2'⟩ := ih β (by omega) (Φ.der (Fin.natAdd r j) f) u hu b
    by_cases hb : b j = 0
    · rw [components_op_natAdd_smul_eq_zero h j _ hb, zero_sub]
      exact ⟨neg_mem h2, fun hlt => by rw [h2' (by omega), neg_zero]⟩
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + Finsupp.single j 1 :=
        ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hb))).symm⟩
      rw [components_op_natAdd_smul_add]
      obtain ⟨h1, h1'⟩ := ih β (by omega) f u hu c
      refine ⟨sub_mem h1 h2, fun hlt => ?_⟩
      rw [map_add, Finsupp.degree_single] at hlt h2'
      rw [h1' (by omega), h2' (by omega), sub_zero]

theorem components_coeff_smul_mem {P : AddSubgroup (S.kernel M)}
    (hP : ∀ f₀, ∀ u ∈ P, Φ₀.coeff f₀ • u ∈ P) {m : M} (b : Fin s →₀ ℕ)
    (hm : ∀ a, b.degree ≤ a.degree → S.components h m a ∈ P) (f : R) :
    S.components h (Φ.coeff f • m) b ∈ P := by
  classical
  rw [← sum_components h m, ← Finsupp.sum_single (S.components h m), Finsupp.sum, map_sum,
    Finset.smul_sum, map_sum, Finsupp.finsetSum_apply]
  refine sum_mem fun a _ => ?_
  rw [sum_single]
  by_cases hab : b.degree ≤ a.degree
  · exact (components_coeff_smul_single_mem h hP a f _ (hm a hab) b).1
  · rw [(components_coeff_smul_single_mem h (P := ⊤) (fun _ _ _ => trivial) a f _ trivial b).2
      (by omega)]
    exact zero_mem _

/-- The submodule of the elements with all components in a submodule of the kernel. -/
def expand (N₀ : Submodule D₀ (S.kernel M)) : Submodule D M where
  carrier := {m | ∀ a, S.components h m a ∈ N₀}
  zero_mem' a := by simp
  add_mem' hm hm' a := by rw [map_add, Finsupp.add_apply]; exact add_mem (hm a) (hm' a)
  smul_mem' P m hm := by
    let L : AddSubgroup M :=
      { carrier := {m | ∀ a, S.components h m a ∈ N₀}
        zero_mem' := fun a => by simp
        add_mem' := fun hm hm' a => by rw [map_add, Finsupp.add_apply]; exact add_mem (hm a) (hm' a)
        neg_mem' := fun hm a => by rw [map_neg, Finsupp.neg_apply]; exact neg_mem (hm a) }
    refine Φ.smul_mem_of_forall (N := L) (fun f m hm b => ?_) (fun i m hm b => ?_) P hm
    · exact components_coeff_smul_mem h (P := N₀.toAddSubgroup)
        (fun f₀ u hu => N₀.smul_mem _ hu) b (fun a _ => hm a) f
    · induction i using Fin.addCases with
      | left i => rw [components_op_castAdd_smul]; exact N₀.smul_mem _ (hm b)
      | right j =>
        by_cases hb : b j = 0
        · rw [components_op_natAdd_smul_eq_zero h j _ hb]
          exact zero_mem _
        · obtain ⟨c, rfl⟩ : ∃ c, b = c + Finsupp.single j 1 :=
            ⟨_, (tsub_add_cancel_of_le
              (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hb))).symm⟩
          rw [components_op_natAdd_smul_add]
          exact hm c

theorem mem_expand {N₀ : Submodule D₀ (S.kernel M)} {m : M} :
    m ∈ expand h N₀ ↔ ∀ a, S.components h m a ∈ N₀ :=
  Iff.rfl

omit [Module ℚ M] in
variable (S) in
/-- The part of a submodule in the kernel. -/
def restrict (N : Submodule D M) : Submodule D₀ (S.kernel M) where
  __ := N.toAddSubgroup.comap (S.kernel M).subtype
  smul_mem' P u hu := by
    refine Φ₀.smul_mem_of_forall (N := N.toAddSubgroup.comap (S.kernel M).subtype)
      (fun f₀ u hu => ?_) (fun i u hu => ?_) P hu
    · obtain ⟨f, rfl⟩ := S.proj_surjective f₀
      show ((Φ₀.coeff (S.proj f) • u : S.kernel M) : M) ∈ N
      rw [coe_coeff_smul]
      exact N.smul_mem _ hu
    · show ((Φ₀.op i • u : S.kernel M) : M) ∈ N
      rw [coe_op_smul]
      exact N.smul_mem _ hu

omit [Module ℚ M] in
theorem mem_restrict {N : Submodule D M} {u : S.kernel M} :
    u ∈ S.restrict N ↔ (u : M) ∈ N :=
  Iff.rfl

variable [Algebra ℚ R]

theorem components_mem {N : Submodule D M} : ∀ (d : ℕ) {m : M}, m ∈ N →
    (∀ a ∈ (S.components h m).support, a.degree ≤ d) →
      ∀ a, S.components h m a ∈ S.restrict N := by
  classical
  have hzero : ∀ {m : M}, m ∈ N → (∀ a, a ≠ 0 → S.components h m a ∈ S.restrict N) →
      ∀ a, S.components h m a ∈ S.restrict N := by
    intro m hm hne a
    rcases eq_or_ne a 0 with rfl | ha
    · have key : S.sum M ((S.components h m).erase 0) ∈ N := by
        rw [← Finsupp.sum_single ((S.components h m).erase 0), Finsupp.sum, map_sum]
        refine sum_mem fun a ha => ?_
        rw [Finsupp.support_erase, Finset.mem_erase] at ha
        rw [sum_single, Finsupp.erase_ne ha.1]
        exact N.smul_mem _ (hne a ha.1)
      have hsplit := congrArg (S.sum M) (Finsupp.single_add_erase 0 (S.components h m))
      rw [map_add, sum_components, sum_single, normalOp_zero, one_smul] at hsplit
      show (S.components h m 0 : M) ∈ N
      rw [eq_sub_of_add_eq hsplit]
      exact sub_mem hm key
    · exact hne a ha
  intro d
  induction d with
  | zero =>
    intro m hm hd
    refine hzero hm fun a ha => ?_
    rw [Finsupp.notMem_support_iff.1 fun hs => ha ((Finsupp.degree_eq_zero_iff a).1
      (Nat.le_zero.1 (hd a hs)))]
    exact zero_mem _
  | succ d ih =>
    intro m hm hd
    refine hzero hm fun a ha => ?_
    obtain ⟨b, j, rfl⟩ := exists_eq_add_single ha
    have h1 := ih (N.smul_mem (Φ.coeff (S.coord j)) hm) (fun c hc => ?_) b
    · rw [mem_restrict, coe_components_coord_smul] at h1
      have hne : -((b j + 1 : ℕ) : ℚ) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
      have h2 := N.smul_mem (Φ.coeff (algebraMap ℚ R (-((b j + 1 : ℕ) : ℚ))⁻¹)) h1
      rw [← Φ.rat_smul_eq_coeff, inv_smul_smul₀ hne] at h2
      exact h2
    · by_contra hlt
      refine Finsupp.mem_support_iff.1 hc (Subtype.ext ?_)
      rw [coe_components_coord_smul]
      have : S.components h m (c + Finsupp.single j 1) = 0 :=
        Finsupp.notMem_support_iff.1 fun hs => by
          have := hd _ hs
          rw [map_add, Finsupp.degree_single] at this
          omega
      rw [this]
      simp

theorem expand_restrict (N : Submodule D M) : expand h (S.restrict N) = N := by
  classical
  refine le_antisymm (fun m hm => ?_) fun m hm => ?_
  · rw [← sum_components h m, ← Finsupp.sum_single (S.components h m), Finsupp.sum, map_sum]
    exact sum_mem fun a _ => by rw [sum_single]; exact N.smul_mem _ (hm a)
  · exact components_mem h _ hm fun a ha => Finset.le_sup ha

omit [Algebra ℚ R] in
theorem restrict_expand (N₀ : Submodule D₀ (S.kernel M)) : S.restrict (expand h N₀) = N₀ := by
  classical
  ext u
  rw [mem_restrict, mem_expand, components_coe]
  refine ⟨fun hu => by simpa using hu 0, fun hu a => ?_⟩
  rw [Finsupp.single_apply]
  split_ifs
  exacts [hu, zero_mem _]

/-- Submodules of the module are the submodules of the kernel. -/
def submoduleOrderIso : Submodule D M ≃o Submodule D₀ (S.kernel M) where
  toFun := S.restrict
  invFun := expand h
  left_inv := expand_restrict h
  right_inv := restrict_expand h
  map_rel_iff' {N N'} := by
    refine ⟨fun hle => ?_, fun hle u hu => hle hu⟩
    rw [← expand_restrict h N, ← expand_restrict h N']
    exact fun m hm a => hle (hm a)

include h in
/-- The module is finitely generated exactly when the kernel is. -/
theorem finite_iff : Module.Finite D M ↔ Module.Finite D₀ (S.kernel M) := by
  have key {α β : Type _} [CompleteLattice α] [CompleteLattice β] (e : α ≃o β)
      (ha : IsCompactElement (⊤ : α)) : IsCompactElement (⊤ : β) := by
    intro t u hne hdir hlub htu
    obtain ⟨x, hx, hxtop⟩ := ha (e.symm '' t) (e.symm u) (hne.image _)
      (directedOn_image.2 (hdir.mono fun {a b} (hab : a ≤ b) => e.symm.monotone hab))
      ((OrderIso.isLUB_image' _).2 hlub)
      (by rw [top_le_iff.1 htu, map_top])
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, e.symm.le_iff_le.1 (le_top.trans hxtop)⟩
  rw [Module.finite_def, Module.finite_def, Submodule.fg_iff_compact, Submodule.fg_iff_compact]
  exact ⟨key (submoduleOrderIso h), key (submoduleOrderIso h).symm⟩

end Rat

end Slice

end DifferentialFrame
