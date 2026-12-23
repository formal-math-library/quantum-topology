/-
The Fox–Crowell presentation of the Alexander module of a finitely generated group.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.Alexander.GroupPolynomial
import Canon.Lemmas.RingTheory.FittingMatrix
import Canon.Lemmas.RingTheory.ModuleOrderLaurent
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The Alexander module as the cokernel of an Alexander matrix

Let `G` be a group with generators `x_j` and relators `r_i`, and let `φ` be a homomorphism from `G`
onto the infinite cyclic group `⟨t⟩`.  The abelianised Fox differential
`w ↦ (∂w/∂x_j)_j ∈ ℤ[t, t⁻¹]^α` is a crossed homomorphism of the free group, and modulo the rows of
the Alexander matrix it descends to `G`.  Restricted to the kernel of `φ` it becomes a linear map
from the Alexander module, and after adding to the relations the differential of one word `w₀`
with `φ w₀ = t` this map is an isomorphism (`Alexander.Module.presentationEquiv`): the Alexander
module of `(G, φ)` is presented by the Alexander matrix with one more row.  In particular the
Alexander module of a finitely generated group is finitely generated
(`Alexander.Module.finite_of_surjective`).
-/

namespace Alexander

open LaurentPolynomial

section CrossedHom

variable {α : Type*} [DecidableEq α] {V : Type*} [AddCommGroup V] [_root_.Module ℤ[T;T⁻¹] V]
  (ψ : FreeGroup α →* Multiplicative ℤ)

omit [DecidableEq α] in
/-- A crossed homomorphism vanishes at the identity. -/
theorem crossedHom_one (c : FreeGroup α → V)
    (hc : ∀ u v, c (u * v) = c u + (T (Multiplicative.toAdd (ψ u)) : ℤ[T;T⁻¹]) • c v) :
    c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, map_one, toAdd_one, T_zero, one_smul] at h
  exact left_eq_add.mp h

omit [DecidableEq α] in
/-- The value of a crossed homomorphism at an inverse. -/
theorem crossedHom_inv (c : FreeGroup α → V)
    (hc : ∀ u v, c (u * v) = c u + (T (Multiplicative.toAdd (ψ u)) : ℤ[T;T⁻¹]) • c v)
    (u : FreeGroup α) :
    c u⁻¹ = -((T (Multiplicative.toAdd (ψ u⁻¹)) : ℤ[T;T⁻¹]) • c u) := by
  have h := hc u⁻¹ u
  rw [inv_mul_cancel, crossedHom_one ψ c hc] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A crossed homomorphism on a free group is determined by its values on the generators, through
the abelianised Fox differential: `c w = ∑_j (d w)_j • c x_j`. -/
theorem crossedHom_eq_sum_laurentRow [Fintype α] (c : FreeGroup α → V)
    (hc : ∀ u v, c (u * v) = c u + (T (Multiplicative.toAdd (ψ u)) : ℤ[T;T⁻¹]) • c v)
    (w : FreeGroup α) :
    c w = ∑ j, laurentRow ψ w j • c (FreeGroup.of j) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [crossedHom_one ψ c hc, laurentRow_one]; simp
  | of a =>
    rw [laurentRow_of, Finset.sum_eq_single a]
    · rw [Pi.single_eq_same, one_smul]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_smul]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  | inv_of a ih =>
    rw [crossedHom_inv ψ c hc, laurentRow_inv, ih, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_smul, mul_smul]
  | mul x y ihx ihy =>
    rw [hc, laurentRow_mul, ihx, ihy, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]

end CrossedHom

section Kernel

variable {α : Type*} [DecidableEq α] (ψ : FreeGroup α →* Multiplicative ℤ)
  (N : Submodule ℤ[T;T⁻¹] (α → ℤ[T;T⁻¹]))

/-- The elements `w` of the kernel of `ψ` whose abelianised Fox differential lies in a given
submodule `N` form a subgroup. -/
noncomputable def foxKernel : Subgroup (FreeGroup α) where
  carrier := {w | ψ w = 1 ∧ laurentRow ψ w ∈ N}
  one_mem' := ⟨map_one ψ, by rw [laurentRow_one]; exact N.zero_mem⟩
  mul_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨by rw [map_mul, hu, hv, one_mul], ?_⟩
    rw [laurentRow_mul, hu, toAdd_one, T_zero, one_smul]
    exact N.add_mem hu' hv'
  inv_mem' := by
    rintro u ⟨hu, hu'⟩
    refine ⟨by rw [map_inv, hu, inv_one], ?_⟩
    rw [laurentRow_inv, map_inv, hu, inv_one, toAdd_one, T_zero, one_smul]
    exact N.neg_mem hu'

theorem mem_foxKernel {w : FreeGroup α} : w ∈ foxKernel ψ N ↔ ψ w = 1 ∧ laurentRow ψ w ∈ N :=
  Iff.rfl

/-- Conjugation multiplies the abelianised Fox differential of an element of the kernel of `ψ`
by a power of `t`. -/
theorem laurentRow_conj (g u : FreeGroup α) (hu : ψ u = 1) :
    laurentRow ψ (g * u * g⁻¹) = (T (Multiplicative.toAdd (ψ g)) : ℤ[T;T⁻¹]) • laurentRow ψ u := by
  rw [laurentRow_mul, laurentRow_mul, laurentRow_inv, map_mul, hu, mul_one, map_inv, toAdd_inv,
    smul_neg, smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]
  abel

instance foxKernel_normal : (foxKernel ψ N).Normal where
  conj_mem := by
    rintro u ⟨hu, hu'⟩ g
    refine ⟨by rw [map_mul, map_mul, hu, mul_one, map_inv, mul_inv_cancel], ?_⟩
    rw [laurentRow_conj ψ g u hu]
    exact N.smul_mem _ hu'

/-- If the abelianised Fox differential of `u` lies in a submodule, so do those of the powers of
`u`. -/
theorem laurentRow_zpow_mem {u : FreeGroup α} (hu : laurentRow ψ u ∈ N) (m : ℤ) :
    laurentRow ψ (u ^ m) ∈ N := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, laurentRow_one]; exact N.zero_mem
  | succ m ih =>
    rw [zpow_add_one, laurentRow_mul]
    exact N.add_mem ih (N.smul_mem _ hu)
  | pred m ih =>
    rw [zpow_sub_one, laurentRow_mul, laurentRow_inv]
    exact N.add_mem ih (N.smul_mem _ (N.neg_mem (N.smul_mem _ hu)))

/-- If `ψ` kills the relators `r i` and their abelianised Fox differentials lie in `N`, the
differentials of two words that differ by an element of the normal closure of the relators are
congruent modulo `N`. -/
theorem laurentRow_sub_mem {ι : Type*} (r : ι → FreeGroup α) (hr : ∀ i, ψ (r i) = 1)
    (hN : ∀ i, laurentRow ψ (r i) ∈ N) {w w' : FreeGroup α}
    (h : w⁻¹ * w' ∈ Subgroup.normalClosure (Set.range r)) :
    laurentRow ψ w' - laurentRow ψ w ∈ N := by
  have hle : Subgroup.normalClosure (Set.range r) ≤ foxKernel ψ N := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨hr i, hN i⟩
  have h2 := (hle h).2
  have h3 : laurentRow ψ w' = laurentRow ψ w +
      (T (Multiplicative.toAdd (ψ w)) : ℤ[T;T⁻¹]) • laurentRow ψ (w⁻¹ * w') := by
    rw [← laurentRow_mul, mul_inv_cancel_left]
  rw [h3, add_sub_cancel_left]
  exact N.smul_mem _ h2

end Kernel

section Presentation

variable {α ι : Type*} [DecidableEq α] {G : Type*} [Group G]
  (r : ι → FreeGroup α) (π : FreeGroup α →* G) (φ : G →* Multiplicative ℤ) (w₀ : FreeGroup α)

/-- The submodule of `ℤ[t, t⁻¹]^α` spanned by the rows of the Alexander matrix of the relators
`r` and by the abelianised Fox differential of the word `w₀`. -/
noncomputable def relSubmodule : Submodule ℤ[T;T⁻¹] (α → ℤ[T;T⁻¹]) :=
  Submodule.span ℤ[T;T⁻¹]
    (Set.range fun o : Option ι =>
      Matrix.withRow (laurentRow (φ.comp π) w₀) (laurentMatrix r (φ.comp π)) o)

theorem laurentRow_relator_mem (i : ι) : laurentRow (φ.comp π) (r i) ∈ relSubmodule r π φ w₀ := by
  refine Submodule.subset_span ⟨some i, ?_⟩
  exact laurentMatrix_row r (φ.comp π) i

theorem laurentRow_base_mem : laurentRow (φ.comp π) w₀ ∈ relSubmodule r π φ w₀ :=
  Submodule.subset_span ⟨none, rfl⟩

variable (hπ : Function.Surjective π) (hker : π.ker = Subgroup.normalClosure (Set.range r))

omit [DecidableEq α] in
include hker in
theorem map_relator_eq_one (i : ι) : π (r i) = 1 := by
  have h : r i ∈ π.ker := by
    rw [hker]
    exact Subgroup.subset_normalClosure ⟨i, rfl⟩
  exact MonoidHom.mem_ker.1 h

include hker in
/-- Words with the same image in the presented group have the same abelianised Fox differential
modulo the relations. -/
theorem quotMk_laurentRow_eq {w w' : FreeGroup α} (h : π w = π w') :
    (Submodule.Quotient.mk (laurentRow (φ.comp π) w) : (α → ℤ[T;T⁻¹]) ⧸ relSubmodule r π φ w₀) =
      Submodule.Quotient.mk (laurentRow (φ.comp π) w') := by
  rw [Submodule.Quotient.eq]
  refine laurentRow_sub_mem (φ.comp π) _ r (fun i => ?_) (laurentRow_relator_mem r π φ w₀) ?_
  · rw [MonoidHom.comp_apply, map_relator_eq_one r π hker, map_one]
  · rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]

/-- The homomorphism from the kernel of `φ` to the quotient of `ℤ[t, t⁻¹]^α` by the relations:
the class of the abelianised Fox differential of any word representing the element. -/
noncomputable def kerToQuot :
    φ.ker →* Multiplicative ((α → ℤ[T;T⁻¹]) ⧸ relSubmodule r π φ w₀) where
  toFun k := Multiplicative.ofAdd
    (Submodule.Quotient.mk (laurentRow (φ.comp π) (Function.surjInv hπ (k : G))))
  map_one' := by
    have h := quotMk_laurentRow_eq r π φ w₀ hker
      (w := Function.surjInv hπ ((1 : φ.ker) : G)) (w' := 1)
      (by rw [Function.surjInv_eq hπ, map_one]; rfl)
    rw [h, laurentRow_one, Submodule.Quotient.mk_zero, ofAdd_zero]
  map_mul' k k' := by
    have h := quotMk_laurentRow_eq r π φ w₀ hker
      (w := Function.surjInv hπ ((k * k' : φ.ker) : G))
      (w' := Function.surjInv hπ (k : G) * Function.surjInv hπ (k' : G))
      (by rw [Function.surjInv_eq hπ, map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ]; rfl)
    have hk : (φ.comp π) (Function.surjInv hπ (k : G)) = 1 := by
      rw [MonoidHom.comp_apply, Function.surjInv_eq hπ]
      exact k.2
    rw [h, laurentRow_mul, hk, toAdd_one, T_zero, one_smul, Submodule.Quotient.mk_add, ofAdd_add]

include hker in
/-- The homomorphism `kerToQuot` is computed on any word representing the element. -/
theorem kerToQuot_apply (w : FreeGroup α) (hw : π w ∈ φ.ker) :
    kerToQuot r π φ w₀ hπ hker ⟨π w, hw⟩ =
      Multiplicative.ofAdd (Submodule.Quotient.mk (laurentRow (φ.comp π) w)) := by
  change Multiplicative.ofAdd (Submodule.Quotient.mk
    (laurentRow (φ.comp π) (Function.surjInv hπ (π w)))) = _
  rw [quotMk_laurentRow_eq r π φ w₀ hker (Function.surjInv_eq hπ (π w))]

variable (hφ : Function.Surjective φ)

include hker in
/-- Conjugation by `g` acts on the image of `kerToQuot` as multiplication by `t ^ φ g`. -/
theorem kerToQuot_conj (g : G) (k : φ.ker) :
    (kerToQuot r π φ w₀ hπ hker
        ⟨g * k * g⁻¹, (MonoidHom.normal_ker φ).conj_mem k k.2 g⟩).toAdd =
      (T (φ g).toAdd : ℤ[T;T⁻¹]) • (kerToQuot r π φ w₀ hπ hker k).toAdd := by
  obtain ⟨u, rfl⟩ := hπ g
  obtain ⟨k, hk⟩ := k
  obtain ⟨v, rfl⟩ := hπ k
  have h1 : π u * π v * (π u)⁻¹ = π (u * v * u⁻¹) := by rw [map_mul, map_mul, map_inv]
  have hmem : π (u * v * u⁻¹) ∈ φ.ker := by
    rw [← h1]
    exact (MonoidHom.normal_ker φ).conj_mem _ hk _
  have e : (⟨π u * π v * (π u)⁻¹, (MonoidHom.normal_ker φ).conj_mem _ hk _⟩ : φ.ker) =
      ⟨π (u * v * u⁻¹), hmem⟩ := Subtype.ext h1
  have hv : (φ.comp π) v = 1 := hk
  change (kerToQuot r π φ w₀ hπ hker
    ⟨π u * π v * (π u)⁻¹, (MonoidHom.normal_ker φ).conj_mem _ hk _⟩).toAdd = _
  rw [e, kerToQuot_apply r π φ w₀ hπ hker _ hmem, kerToQuot_apply r π φ w₀ hπ hker v hk,
    toAdd_ofAdd, toAdd_ofAdd, laurentRow_conj (φ.comp π) u v hv, Submodule.Quotient.mk_smul]
  rfl

/-- The linear map from the Alexander module of `(G, φ)` to the quotient of `ℤ[t, t⁻¹]^α` by the
relations, induced by the abelianised Fox differential. -/
noncomputable def moduleToQuot :
    Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] (α → ℤ[T;T⁻¹]) ⧸ relSubmodule r π φ w₀ :=
  Module.liftLinear φ hφ (kerToQuot r π φ w₀ hπ hker) (kerToQuot_conj r π φ w₀ hπ hker)

/-- The map `moduleToQuot` sends the class of the image of a word `w` to the class of the
abelianised Fox differential of `w`. -/
theorem moduleToQuot_mk (w : FreeGroup α) (hw : π w ∈ φ.ker) :
    moduleToQuot r π φ w₀ hπ hker hφ (Module.mk φ hφ ⟨π w, hw⟩) =
      Submodule.Quotient.mk (laurentRow (φ.comp π) w) := by
  change (kerToQuot r π φ w₀ hπ hker ⟨π w, hw⟩).toAdd = _
  rw [kerToQuot_apply r π φ w₀ hπ hker w hw, toAdd_ofAdd]

variable (hw₀ : φ (π w₀) = Multiplicative.ofAdd 1)

include hw₀ in
omit [DecidableEq α] in
theorem map_mul_zpow_neg (w : FreeGroup α) :
    φ (π w * π w₀ ^ (-(Multiplicative.toAdd (φ (π w))))) = 1 := by
  rw [map_mul, map_zpow, hw₀]
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, Int.toAdd_zpow, toAdd_ofAdd, toAdd_one]
  ring

/-- The element `π w * g₀ ^ (-φ (π w))` of the kernel of `φ`, where `g₀ = π w₀` is sent by `φ` to
the generator. -/
def kerOfWord (w : FreeGroup α) : φ.ker :=
  ⟨π w * π w₀ ^ (-(Multiplicative.toAdd (φ (π w)))),
    MonoidHom.mem_ker.2 (map_mul_zpow_neg π φ w₀ hw₀ w)⟩

omit [DecidableEq α] in
/-- The class of `kerOfWord w` is a crossed homomorphism in `w`. -/
theorem mk_kerOfWord_mul (u v : FreeGroup α) :
    Module.mk φ hφ (kerOfWord π φ w₀ hw₀ (u * v)) =
      Module.mk φ hφ (kerOfWord π φ w₀ hw₀ u) +
        (T (Multiplicative.toAdd ((φ.comp π) u)) : ℤ[T;T⁻¹]) •
          Module.mk φ hφ (kerOfWord π φ w₀ hw₀ v) := by
  rw [MonoidHom.comp_apply, T_smul_mk φ hφ (π u) (kerOfWord π φ w₀ hw₀ v), add_comm,
    ← Module.mk_mul]
  congr 1
  apply Subtype.ext
  change π (u * v) * π w₀ ^ (-(Multiplicative.toAdd (φ (π (u * v))))) =
    π u * (π v * π w₀ ^ (-(Multiplicative.toAdd (φ (π v))))) * (π u)⁻¹ *
      (π u * π w₀ ^ (-(Multiplicative.toAdd (φ (π u)))))
  rw [map_mul, map_mul, toAdd_mul, neg_add_rev, zpow_add]
  group

variable [Fintype α]

/-- The linear map from `ℤ[t, t⁻¹]^α` to the Alexander module that sends the basis vector of the
generator `x_j` to the class of `π x_j * g₀ ^ (-φ (π x_j))`. -/
noncomputable def freeToModule : (α → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] Alexander.Module φ hφ :=
  Fintype.linearCombination ℤ[T;T⁻¹]
    (fun j => Module.mk φ hφ (kerOfWord π φ w₀ hw₀ (FreeGroup.of j)))

/-- The map `freeToModule` sends the abelianised Fox differential of a word `w` to the class of
`π w * g₀ ^ (-φ (π w))`. -/
theorem freeToModule_laurentRow (w : FreeGroup α) :
    freeToModule π φ w₀ hφ hw₀ (laurentRow (φ.comp π) w) =
      Module.mk φ hφ (kerOfWord π φ w₀ hw₀ w) := by
  rw [freeToModule, Fintype.linearCombination_apply]
  exact (crossedHom_eq_sum_laurentRow (φ.comp π) (fun w => Module.mk φ hφ (kerOfWord π φ w₀ hw₀ w))
    (mk_kerOfWord_mul π φ w₀ hφ hw₀) w).symm

include hker in
/-- The map `freeToModule` kills the relations. -/
theorem relSubmodule_le_ker_freeToModule :
    relSubmodule r π φ w₀ ≤ LinearMap.ker (freeToModule π φ w₀ hφ hw₀) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨o, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  cases o with
  | none =>
    change freeToModule π φ w₀ hφ hw₀ (laurentRow (φ.comp π) w₀) = 0
    rw [freeToModule_laurentRow]
    have h1 : kerOfWord π φ w₀ hw₀ w₀ = 1 := by
      apply Subtype.ext
      change π w₀ * π w₀ ^ (-(Multiplicative.toAdd (φ (π w₀)))) = 1
      rw [hw₀, toAdd_ofAdd, zpow_neg, zpow_one, mul_inv_cancel]
    rw [h1]
    rfl
  | some i =>
    change freeToModule π φ w₀ hφ hw₀ (laurentMatrix r (φ.comp π) i) = 0
    rw [laurentMatrix_row, freeToModule_laurentRow]
    have h1 : kerOfWord π φ w₀ hw₀ (r i) = 1 := by
      apply Subtype.ext
      change π (r i) * π w₀ ^ (-(Multiplicative.toAdd (φ (π (r i))))) = 1
      rw [map_relator_eq_one r π hker, map_one, toAdd_one, neg_zero, zpow_zero, mul_one]
    rw [h1]
    rfl

/-- The linear map from the quotient of `ℤ[t, t⁻¹]^α` by the relations to the Alexander
module. -/
noncomputable def quotToModule :
    ((α → ℤ[T;T⁻¹]) ⧸ relSubmodule r π φ w₀) →ₗ[ℤ[T;T⁻¹]] Alexander.Module φ hφ :=
  (relSubmodule r π φ w₀).liftQ (freeToModule π φ w₀ hφ hw₀)
    (relSubmodule_le_ker_freeToModule r π φ w₀ hker hφ hw₀)

omit [Fintype α] in
/-- The map `moduleToQuot` sends the class of `π w * g₀ ^ (-φ (π w))` to the class of the
abelianised Fox differential of `w`. -/
theorem moduleToQuot_mk_kerOfWord (w : FreeGroup α) :
    moduleToQuot r π φ w₀ hπ hker hφ (Module.mk φ hφ (kerOfWord π φ w₀ hw₀ w)) =
      Submodule.Quotient.mk (laurentRow (φ.comp π) w) := by
  have h1 : π w * π w₀ ^ (-(Multiplicative.toAdd (φ (π w)))) =
      π (w * w₀ ^ (-(Multiplicative.toAdd (φ (π w))))) := by
    rw [map_mul, map_zpow]
  have hmem : π (w * w₀ ^ (-(Multiplicative.toAdd (φ (π w))))) ∈ φ.ker := by
    rw [← h1]
    exact (kerOfWord π φ w₀ hw₀ w).2
  have e : kerOfWord π φ w₀ hw₀ w = ⟨π (w * w₀ ^ (-(Multiplicative.toAdd (φ (π w))))), hmem⟩ :=
    Subtype.ext h1
  rw [e, moduleToQuot_mk, Submodule.Quotient.eq, laurentRow_mul, add_sub_cancel_left]
  exact Submodule.smul_mem _ _
    (laurentRow_zpow_mem (φ.comp π) _ (laurentRow_base_mem r π φ w₀) _)

/-- **Fox–Crowell presentation of the Alexander module.**  Let `G` be the group presented by
generators `x_j` and relators `r_i` (`π` is the map from the free group, surjective with kernel
the normal closure of the relators), `φ` a homomorphism from `G` onto the infinite cyclic group,
and `w₀` a word that `φ ∘ π` sends to the generator.  Then the Alexander module of `(G, φ)` is the
quotient of `ℤ[t, t⁻¹]^α` by the rows of the Alexander matrix of the presentation together with
the abelianised Fox differential of `w₀`. -/
noncomputable def Module.presentationEquiv :
    Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] (α → ℤ[T;T⁻¹]) ⧸ relSubmodule r π φ w₀ :=
  LinearEquiv.ofLinearMap (moduleToQuot r π φ w₀ hπ hker hφ) (quotToModule r π φ w₀ hker hφ hw₀)
    (by
      refine Submodule.linearMap_qext _ ?_
      refine (Pi.basisFun ℤ[T;T⁻¹] α).ext fun j => ?_
      rw [Pi.basisFun_apply]
      change moduleToQuot r π φ w₀ hπ hker hφ (freeToModule π φ w₀ hφ hw₀ (Pi.single j 1)) =
        Submodule.Quotient.mk (Pi.single j 1)
      rw [← laurentRow_of (φ.comp π) j, freeToModule_laurentRow, moduleToQuot_mk_kerOfWord])
    (by
      refine Module.linearMap_ext φ hφ fun k => ?_
      obtain ⟨k, hk⟩ := k
      obtain ⟨w, rfl⟩ := hπ k
      change quotToModule r π φ w₀ hker hφ hw₀
        (moduleToQuot r π φ w₀ hπ hker hφ (Module.mk φ hφ ⟨π w, hk⟩)) = Module.mk φ hφ ⟨π w, hk⟩
      rw [moduleToQuot_mk]
      change freeToModule π φ w₀ hφ hw₀ (laurentRow (φ.comp π) w) = _
      rw [freeToModule_laurentRow]
      congr 1
      apply Subtype.ext
      change π w * π w₀ ^ (-(Multiplicative.toAdd (φ (π w)))) = π w
      rw [MonoidHom.mem_ker.1 hk, toAdd_one, neg_zero, zpow_zero, mul_one])

include hπ in
/-- The Alexander module of a finitely generated group is finitely generated. -/
theorem Module.finite_of_surjective : _root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ) := by
  obtain ⟨g₀, hg₀⟩ := hφ (Multiplicative.ofAdd 1)
  obtain ⟨w₁, rfl⟩ := hπ g₀
  let N : Subgroup (FreeGroup α) := π.ker
  have hker' : π.ker = Subgroup.normalClosure (Set.range fun k : N => (k : FreeGroup α)) := by
    rw [Subtype.range_coe_subtype]
    exact (Subgroup.normalClosure_eq_self π.ker).symm
  exact _root_.Module.Finite.equiv
    (Module.presentationEquiv (fun k : N => (k : FreeGroup α)) π φ w₁ hπ hker' hφ hg₀).symm

end Presentation

end Alexander

/-!
# The first elementary ideal of an Alexander matrix

Let `A` be the Alexander matrix of a presentation of a group `G` with respect to a homomorphism
`φ` from `G` onto the infinite cyclic group.  The columns of `A` satisfy a linear relation whose
coefficients are the Laurent polynomials `(t ^ n - 1) / (t - 1)`, `n = φ x_j`; by the cofactor
identity the first elementary ideal of `A` is therefore the zeroth elementary ideal of `A` with the
abelianised Fox differential of a word `w₀` with `φ w₀ = t` added as a row.  By the Fox–Crowell
presentation this matrix presents the Alexander module, so:

* the first elementary ideal `E₁(A)` does not depend on the presentation
  (`Alexander.elementaryIdeal_one_laurentMatrix_eq_of_presentations`);
* the orders of the Alexander module are the generators of the smallest principal ideal that
  contains `E₁(A)` (`Alexander.isOrder_module_iff_elementaryIdeal_one`).
-/

namespace Alexander

open LaurentPolynomial

section Geom

/-- The Laurent polynomial `(t ^ n - 1) / (t - 1)`, defined as the Fox derivative of `x ^ n` in
the free group on one generator `x`, with `x ↦ t`. -/
noncomputable def geom (n : ℤ) : ℤ[T;T⁻¹] :=
  laurentRow (FreeGroup.lift fun _ : Unit => Multiplicative.ofAdd (1 : ℤ)) (FreeGroup.of () ^ n) ()

theorem geom_zero : geom 0 = 0 := by
  rw [geom, zpow_zero, laurentRow_one]
  rfl

theorem geom_one : geom 1 = 1 := by
  rw [geom, zpow_one, laurentRow_of, Pi.single_eq_same]

theorem geom_add (m n : ℤ) : geom (m + n) = geom m + T m * geom n := by
  have h : Multiplicative.toAdd
      ((FreeGroup.lift fun _ : Unit => Multiplicative.ofAdd (1 : ℤ)) (FreeGroup.of () ^ m)) =
        m := by
    rw [map_zpow, FreeGroup.lift_apply_of, Int.toAdd_zpow, toAdd_ofAdd, one_mul]
  rw [geom, zpow_add, laurentRow_mul, h]
  rfl

/-- `(t - 1) * ((t ^ n - 1) / (t - 1)) = t ^ n - 1`. -/
theorem geom_mul (n : ℤ) : geom n * (T 1 - 1) = T n - 1 := by
  have h := sum_laurentRow_mul (FreeGroup.lift fun _ : Unit => Multiplicative.ofAdd (1 : ℤ))
    (FreeGroup.of () ^ n)
  rw [Fintype.sum_unique, map_zpow, FreeGroup.lift_apply_of, Int.toAdd_zpow, toAdd_ofAdd,
    one_mul] at h
  exact h

/-- `(t⁻¹ - 1) / (t - 1) = -t⁻¹`. -/
theorem geom_neg_one : geom (-1) = -T (-1) := by
  have h := geom_add (-1) 1
  rw [neg_add_cancel, geom_zero, geom_one, mul_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem isUnit_geom_one : IsUnit (geom 1) := by
  rw [geom_one]
  exact isUnit_one

theorem isUnit_geom_neg_one : IsUnit (geom (-1)) := by
  rw [geom_neg_one]
  exact (isUnit_T (-1)).neg

end Geom

section Cofactor

variable {α ι : Type*} [DecidableEq α] [Fintype α] (ψ : FreeGroup α →* Multiplicative ℤ)

/-- The abelianised Fox differential of `w`, paired with the vector of the polynomials
`(t ^ n_j - 1) / (t - 1)`, `n_j = ψ x_j`, gives `(t ^ n - 1) / (t - 1)`, `n = ψ w`. -/
theorem laurentRow_dotProduct_geom (w : FreeGroup α) :
    laurentRow ψ w ⬝ᵥ (fun j => geom (Multiplicative.toAdd (ψ (FreeGroup.of j)))) =
      geom (Multiplicative.toAdd (ψ w)) := by
  have h := crossedHom_eq_sum_laurentRow ψ (fun w => geom (Multiplicative.toAdd (ψ w)))
    (fun u v => by rw [map_mul, toAdd_mul, geom_add, smul_eq_mul]) w
  rw [h]
  rfl

/-- The columns of the Alexander matrix of relators killed by `ψ` satisfy the linear relation
with coefficients `(t ^ n_j - 1) / (t - 1)`, `n_j = ψ x_j`. -/
theorem laurentMatrix_mulVec_geom (r : ι → FreeGroup α) (hr : ∀ i, ψ (r i) = 1) :
    (laurentMatrix r ψ).mulVec (fun j => geom (Multiplicative.toAdd (ψ (FreeGroup.of j)))) = 0 := by
  funext i
  change laurentMatrix r ψ i ⬝ᵥ _ = 0
  rw [laurentMatrix_row, laurentRow_dotProduct_geom, hr, toAdd_one, geom_zero]

/-- The first elementary ideal of the Alexander matrix of relators killed by `ψ` is the zeroth
elementary ideal of the matrix with one more row, the abelianised Fox differential of a word that
`ψ` sends to the generator `t`. -/
theorem elementaryIdeal_one_laurentMatrix (r : ι → FreeGroup α) (hr : ∀ i, ψ (r i) = 1)
    (w₀ : FreeGroup α) (hw₀ : ψ w₀ = Multiplicative.ofAdd 1) :
    (laurentMatrix r ψ).elementaryIdeal 1 =
      (Matrix.withRow (laurentRow ψ w₀) (laurentMatrix r ψ)).elementaryIdeal 0 := by
  refine Matrix.elementaryIdeal_one_eq_zero_withRow _ _
    (fun j => geom (Multiplicative.toAdd (ψ (FreeGroup.of j))))
    (laurentMatrix_mulVec_geom ψ r hr) ?_
  rw [laurentRow_dotProduct_geom, hw₀, toAdd_ofAdd, geom_one]

/-- For `n` relators killed by `ψ` on `n + 1` generators, the first elementary ideal of the
Alexander matrix is principal, generated by the determinant of the matrix with one column deleted,
the column of any generator that `ψ` sends to `t` or to `t⁻¹`. -/
theorem elementaryIdeal_one_laurentMatrix_eq_span_det {n : ℕ}
    (ψ : FreeGroup (Fin (n + 1)) →* Multiplicative ℤ) (r : Fin n → FreeGroup (Fin (n + 1)))
    (hr : ∀ i, ψ (r i) = 1) (j₀ : Fin (n + 1))
    (hj₀ : IsUnit (geom (Multiplicative.toAdd (ψ (FreeGroup.of j₀))))) :
    (laurentMatrix r ψ).elementaryIdeal 1 =
      Ideal.span {((laurentMatrix r ψ).submatrix id j₀.succAbove).det} :=
  Matrix.elementaryIdeal_one_eq_span_det_succAbove _ _ (laurentMatrix_mulVec_geom ψ r hr) j₀ hj₀

end Cofactor

section Presentation

variable {α ι : Type*} [DecidableEq α] [Fintype α] {G : Type*} [Group G]
  (r : ι → FreeGroup α) (π : FreeGroup α →* G) (hπ : Function.Surjective π)
  (hker : π.ker = Subgroup.normalClosure (Set.range r))
  (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)

include hπ hker in
/-- The orders of the Alexander module of `(G, φ)` are the generators of the smallest principal
ideal containing the first elementary ideal of the Alexander matrix of a finite presentation of
`G`. -/
theorem isOrder_module_iff_elementaryIdeal_one [Finite ι] (d : ℤ[T;T⁻¹]) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) d ↔
      (laurentMatrix r (φ.comp π)).elementaryIdeal 1 ≤ Ideal.span {d} ∧
        ∀ e : ℤ[T;T⁻¹],
          (laurentMatrix r (φ.comp π)).elementaryIdeal 1 ≤ Ideal.span {e} → e ∣ d := by
  obtain ⟨g₀, hg₀⟩ := hφ (Multiplicative.ofAdd 1)
  obtain ⟨w₀, rfl⟩ := hπ g₀
  have hr : ∀ i, (φ.comp π) (r i) = 1 := fun i => by
    rw [MonoidHom.comp_apply, map_relator_eq_one r π hker, map_one]
  rw [elementaryIdeal_one_laurentMatrix (φ.comp π) r hr w₀ hg₀]
  exact _root_.Module.isOrder_iff_of_presentation
    (Matrix.withRow (laurentRow (φ.comp π) w₀) (laurentMatrix r (φ.comp π)))
    (Module.presentationEquiv r π φ w₀ hπ hker hφ hg₀).symm d

include hπ hker in
/-- The first elementary ideal of the Alexander matrix does not depend on the presentation of the
group. -/
theorem elementaryIdeal_one_laurentMatrix_eq_of_presentations {α' ι' : Type*} [DecidableEq α']
    [Fintype α'] (r' : ι' → FreeGroup α') (π' : FreeGroup α' →* G)
    (hπ' : Function.Surjective π') (hker' : π'.ker = Subgroup.normalClosure (Set.range r'))
    (hφ : Function.Surjective φ) :
    (laurentMatrix r (φ.comp π)).elementaryIdeal 1 =
      (laurentMatrix r' (φ.comp π')).elementaryIdeal 1 := by
  obtain ⟨g₀, hg₀⟩ := hφ (Multiplicative.ofAdd 1)
  obtain ⟨w₀, hw₀⟩ := hπ g₀
  obtain ⟨w₀', hw₀'⟩ := hπ' g₀
  have hr : ∀ i, (φ.comp π) (r i) = 1 := fun i => by
    rw [MonoidHom.comp_apply, map_relator_eq_one r π hker, map_one]
  have hr' : ∀ i, (φ.comp π') (r' i) = 1 := fun i => by
    rw [MonoidHom.comp_apply, map_relator_eq_one r' π' hker', map_one]
  have h0 : φ (π w₀) = Multiplicative.ofAdd 1 := by rw [hw₀, hg₀]
  have h0' : φ (π' w₀') = Multiplicative.ofAdd 1 := by rw [hw₀', hg₀]
  rw [elementaryIdeal_one_laurentMatrix (φ.comp π) r hr w₀ h0,
    elementaryIdeal_one_laurentMatrix (φ.comp π') r' hr' w₀' h0']
  exact Matrix.elementaryIdeal_eq_of_linearEquiv _ _
    ((Module.presentationEquiv r π φ w₀ hπ hker hφ h0).symm.trans
      (Module.presentationEquiv r' π' φ w₀' hπ' hker' hφ h0')) 0

include hπ hker in
/-- If the first elementary ideal of the Alexander matrix of a finite presentation is principal,
it is generated by every order of the Alexander module. -/
theorem elementaryIdeal_one_laurentMatrix_eq_span_of_isOrder [Finite ι]
    (hp : ((laurentMatrix r (φ.comp π)).elementaryIdeal 1).IsPrincipal) {d : ℤ[T;T⁻¹]}
    (hd : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) d) :
    (laurentMatrix r (φ.comp π)).elementaryIdeal 1 = Ideal.span {d} := by
  obtain ⟨g, hg⟩ := hp
  have hg' : (laurentMatrix r (φ.comp π)).elementaryIdeal 1 = Ideal.span {g} := hg
  obtain ⟨h1, h2⟩ := (isOrder_module_iff_elementaryIdeal_one r π hπ hker φ hφ d).1 hd
  refine le_antisymm h1 ?_
  rw [hg', Ideal.span_singleton_le_span_singleton]
  exact h2 g hg'.le

end Presentation

section PresentedGroup

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)

theorem surjective_comp_presentedGroup_mk {α : Type*} (rels : Set (FreeGroup α))
    (e : PresentedGroup rels ≃* G) :
    Function.Surjective (e.toMonoidHom.comp (PresentedGroup.mk rels)) :=
  e.surjective.comp (PresentedGroup.mk_surjective rels)

theorem ker_comp_presentedGroup_mk {α : Type*} (rels : Set (FreeGroup α))
    (e : PresentedGroup rels ≃* G) :
    (e.toMonoidHom.comp (PresentedGroup.mk rels)).ker = Subgroup.normalClosure rels := by
  ext w
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.map_eq_one_iff, ← MonoidHom.mem_ker]
  exact (QuotientGroup.ker_mk' (Subgroup.normalClosure rels)) ▸ Iff.rfl

/-- Let `G` be a group with a homomorphism `φ` onto the infinite cyclic group and two finite
presentations, with Alexander matrices `A` and `A'`.  Then the Alexander module is finitely
generated and has an order, and `E₁(A) = E₁(A')`.  If moreover `E₁(A)` is principal, every order
of the Alexander module generates it, and its generators are the orders, which differ by
factors `± t ^ k`. -/
theorem elementaryIdeal_one_laurentMatrix_of_isPrincipal {n m : ℕ} (r : Fin m → FreeGroup (Fin n))
    (e : PresentedGroup (Set.range r) ≃* G) {n' m' : ℕ} (r' : Fin m' → FreeGroup (Fin n'))
    (e' : PresentedGroup (Set.range r') ≃* G)
    (hp : (Matrix.elementaryIdeal 1 (laurentMatrix r
      (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r)))))).IsPrincipal) :
    _root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ) ∧
      (∃ Δ : ℤ[T;T⁻¹], _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ) ∧
      (Matrix.elementaryIdeal 1 (laurentMatrix r
        (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r)))))).IsPrincipal ∧
      Matrix.elementaryIdeal 1
          (laurentMatrix r (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r))))) =
        Matrix.elementaryIdeal 1
          (laurentMatrix r' (φ.comp (e'.toMonoidHom.comp (PresentedGroup.mk (Set.range r'))))) ∧
      (∀ Δ : ℤ[T;T⁻¹], _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ →
        Matrix.elementaryIdeal 1
            (laurentMatrix r (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r))))) =
          Ideal.span {Δ}) ∧
      ∀ Δ Δ' : ℤ[T;T⁻¹], _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ →
        Matrix.elementaryIdeal 1
            (laurentMatrix r (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r))))) =
          Ideal.span {Δ'} →
        ∃ k : ℤ, Δ' = T k * Δ ∨ Δ' = -(T k * Δ) := by
  have hπ := surjective_comp_presentedGroup_mk (Set.range r) e
  have hker := ker_comp_presentedGroup_mk (Set.range r) e
  have hπ' := surjective_comp_presentedGroup_mk (Set.range r') e'
  have hker' := ker_comp_presentedGroup_mk (Set.range r') e'
  have hspan : ∀ Δ : ℤ[T;T⁻¹], _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ →
      Matrix.elementaryIdeal 1
          (laurentMatrix r (φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r))))) =
        Ideal.span {Δ} := fun Δ hΔ =>
    elementaryIdeal_one_laurentMatrix_eq_span_of_isOrder r _ hπ hker φ hφ hp hΔ
  refine ⟨Module.finite_of_surjective _ φ hπ hφ, _root_.Module.exists_isOrder_laurent_int _, hp,
    elementaryIdeal_one_laurentMatrix_eq_of_presentations r _ hπ hker φ r' _ hπ' hker' hφ,
    hspan, ?_⟩
  intro Δ Δ' hΔ hΔ'
  rw [hspan Δ hΔ, Ideal.span_singleton_eq_span_singleton] at hΔ'
  obtain ⟨u, hu⟩ := hΔ'
  obtain ⟨k, hk | hk⟩ := LaurentPolynomial.int_isUnit_iff.1 u.isUnit
  · exact ⟨k, Or.inl (by rw [← hu, hk, mul_comm])⟩
  · exact ⟨k, Or.inr (by rw [← hu, hk, mul_neg, mul_comm])⟩

end PresentedGroup

section DeficiencyOne

/-- For `n` relators on `n + 1` generators, killed by a homomorphism `ψ` of the free group onto
the infinite cyclic group, the first elementary ideal of the Alexander matrix is principal: it is
generated by the determinant of the square matrix with one more row, the abelianised Fox
differential of a word that `ψ` sends to the generator `t`. -/
theorem isPrincipal_elementaryIdeal_one_laurentMatrix {n : ℕ}
    (ψ : FreeGroup (Fin (n + 1)) →* Multiplicative ℤ) (hψ : Function.Surjective ψ)
    (r : Fin n → FreeGroup (Fin (n + 1))) (hr : ∀ i, ψ (r i) = 1) :
    ((laurentMatrix r ψ).elementaryIdeal 1).IsPrincipal := by
  obtain ⟨w₀, hw₀⟩ := hψ (Multiplicative.ofAdd 1)
  rw [Matrix.elementaryIdeal_one_eq_span_det _ (laurentRow ψ w₀)
    (fun j => geom (Multiplicative.toAdd (ψ (FreeGroup.of j))))
    (laurentMatrix_mulVec_geom ψ r hr)
    (by rw [laurentRow_dotProduct_geom, hw₀, toAdd_ofAdd, geom_one]) (finSuccEquiv n).symm]
  exact ⟨⟨_, rfl⟩⟩

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)

/-- Let `G` be a group with a homomorphism `φ` onto the infinite cyclic group and a presentation
with one more generator than relators.  Then for every finite presentation of `G` the first
elementary ideal of the Alexander matrix, read in `ℤ[t, t⁻¹]` along `φ`, is principal; it does not
depend on the presentation; the Alexander module is finitely generated and has an order; every
order generates the ideal, and the generators of the ideal differ from an order by factors
`± t ^ k`. -/
theorem elementaryIdeal_one_matrix_of_deficiency_one
    {n₀ : ℕ} (r₀ : Fin n₀ → FreeGroup (Fin (n₀ + 1))) (e₀ : PresentedGroup (Set.range r₀) ≃* G)
    {n m : ℕ} (r : Fin m → FreeGroup (Fin n)) (e : PresentedGroup (Set.range r) ≃* G)
    {n' m' : ℕ} (r' : Fin m' → FreeGroup (Fin n')) (e' : PresentedGroup (Set.range r') ≃* G) :
    _root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ) ∧
      (∃ Δ : ℤ[T;T⁻¹], _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ) ∧
      (Matrix.elementaryIdeal 1 ((matrix r).map
        (groupRingHom (Abelianization.lift (φ.comp e.toMonoidHom))))).IsPrincipal ∧
      Matrix.elementaryIdeal 1 ((matrix r).map
          (groupRingHom (Abelianization.lift (φ.comp e.toMonoidHom)))) =
        Matrix.elementaryIdeal 1 ((matrix r').map
          (groupRingHom (Abelianization.lift (φ.comp e'.toMonoidHom)))) ∧
      (∀ Δ : ℤ[T;T⁻¹], _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ →
        Matrix.elementaryIdeal 1 ((matrix r).map
            (groupRingHom (Abelianization.lift (φ.comp e.toMonoidHom)))) = Ideal.span {Δ}) ∧
      ∀ Δ Δ' : ℤ[T;T⁻¹], _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ →
        Matrix.elementaryIdeal 1 ((matrix r).map
            (groupRingHom (Abelianization.lift (φ.comp e.toMonoidHom)))) = Ideal.span {Δ'} →
        ∃ k : ℤ, Δ' = T k * Δ ∨ Δ' = -(T k * Δ) := by
  rw [map_groupRingHom_matrix_of_mulEquiv, map_groupRingHom_matrix_of_mulEquiv]
  refine elementaryIdeal_one_laurentMatrix_of_isPrincipal φ hφ r e r' e' ?_
  have hπ := surjective_comp_presentedGroup_mk (Set.range r) e
  have hker := ker_comp_presentedGroup_mk (Set.range r) e
  have hπ₀ := surjective_comp_presentedGroup_mk (Set.range r₀) e₀
  have hker₀ := ker_comp_presentedGroup_mk (Set.range r₀) e₀
  rw [elementaryIdeal_one_laurentMatrix_eq_of_presentations r _ hπ hker φ r₀ _ hπ₀ hker₀ hφ]
  refine isPrincipal_elementaryIdeal_one_laurentMatrix _ (hφ.comp hπ₀) r₀ fun i => ?_
  rw [MonoidHom.comp_apply, map_relator_eq_one r₀ _ hker₀, _root_.map_one]

end DeficiencyOne

section MaximalMinor

variable {n : ℕ}

/-- A generator sent to `t` or `t⁻¹` has a unit for its polynomial `(t ^ n - 1) / (t - 1)`. -/
theorem isUnit_geom_of_eq_or (z : Multiplicative ℤ)
    (hz : z = Multiplicative.ofAdd 1 ∨ z = Multiplicative.ofAdd (-1)) :
    IsUnit (geom (Multiplicative.toAdd z)) := by
  rcases hz with rfl | rfl
  · exact isUnit_geom_one
  · exact isUnit_geom_neg_one

/-- For relators killed by `ψ`, one more generator than relators, and two generators sent to `t`
or `t⁻¹`, the determinants left after deleting either of the two columns of the Alexander matrix
differ by a factor `± t ^ k`. -/
theorem det_submatrix_succAbove_eq_T_mul (ψ : FreeGroup (Fin (n + 1)) →* Multiplicative ℤ)
    (r : Fin n → FreeGroup (Fin (n + 1))) (hr : ∀ i, ψ (r i) = 1) (j₀ j₁ : Fin (n + 1))
    (h₀ : ψ (FreeGroup.of j₀) = Multiplicative.ofAdd 1 ∨
      ψ (FreeGroup.of j₀) = Multiplicative.ofAdd (-1))
    (h₁ : ψ (FreeGroup.of j₁) = Multiplicative.ofAdd 1 ∨
      ψ (FreeGroup.of j₁) = Multiplicative.ofAdd (-1)) :
    ∃ k : ℤ,
      ((laurentMatrix r ψ).submatrix id j₁.succAbove).det =
          T k * ((laurentMatrix r ψ).submatrix id j₀.succAbove).det ∨
        ((laurentMatrix r ψ).submatrix id j₁.succAbove).det =
          -(T k * ((laurentMatrix r ψ).submatrix id j₀.succAbove).det) := by
  have e₀ := elementaryIdeal_one_laurentMatrix_eq_span_det ψ r hr j₀ (isUnit_geom_of_eq_or _ h₀)
  have e₁ := elementaryIdeal_one_laurentMatrix_eq_span_det ψ r hr j₁ (isUnit_geom_of_eq_or _ h₁)
  rw [e₀, Ideal.span_singleton_eq_span_singleton] at e₁
  obtain ⟨u, hu⟩ := e₁
  obtain ⟨k, hk | hk⟩ := LaurentPolynomial.int_isUnit_iff.1 u.isUnit
  · exact ⟨k, Or.inl (by rw [← hu, hk, mul_comm])⟩
  · exact ⟨k, Or.inr (by rw [← hu, hk, mul_neg, mul_comm])⟩

/-- For a presentation with one more generator than relators, the determinant left after deleting
from the Alexander matrix the column of a generator sent to `t` or `t⁻¹` is an order of the
Alexander module. -/
theorem isOrder_module_det_submatrix {G : Type*} [Group G]
    (r : Fin n → FreeGroup (Fin (n + 1))) (π : FreeGroup (Fin (n + 1)) →* G)
    (hπ : Function.Surjective π) (hker : π.ker = Subgroup.normalClosure (Set.range r))
    (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) (j₀ : Fin (n + 1))
    (hj₀ : φ (π (FreeGroup.of j₀)) = Multiplicative.ofAdd 1 ∨
      φ (π (FreeGroup.of j₀)) = Multiplicative.ofAdd (-1)) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ)
      ((laurentMatrix r (φ.comp π)).submatrix id j₀.succAbove).det := by
  have hr : ∀ i, (φ.comp π) (r i) = 1 := fun i => by
    have hmem : r i ∈ π.ker := by
      rw [hker]
      exact Subgroup.subset_normalClosure ⟨i, rfl⟩
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hmem, map_one]
  rw [isOrder_module_iff_elementaryIdeal_one r π hπ hker φ hφ,
    elementaryIdeal_one_laurentMatrix_eq_span_det (φ.comp π) r hr j₀ (isUnit_geom_of_eq_or _ hj₀)]
  exact ⟨le_rfl, fun e he => Ideal.span_singleton_le_span_singleton.1 he⟩

end MaximalMinor

section Principal

variable {α ι : Type*} [DecidableEq α] [Fintype α] {G : Type*} [Group G]
  (r : ι → FreeGroup α) (π : FreeGroup α →* G) (hπ : Function.Surjective π)
  (hker : π.ker = Subgroup.normalClosure (Set.range r))
  (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)

include hπ hker in
/-- When the first elementary ideal of the Alexander matrix of a presentation is generated by
`d₀`, the orders of the Alexander module are the associates of `d₀`. -/
theorem isOrder_module_iff_associated [Finite ι] {d₀ : ℤ[T;T⁻¹]}
    (h : (laurentMatrix r (φ.comp π)).elementaryIdeal 1 = Ideal.span {d₀}) (d : ℤ[T;T⁻¹]) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) d ↔ Associated d d₀ := by
  rw [isOrder_module_iff_elementaryIdeal_one r π hπ hker φ hφ d, h,
    Ideal.span_singleton_le_span_singleton, ← dvd_dvd_iff_associated]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2 d₀ le_rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun e he => (Ideal.span_singleton_le_span_singleton.1 he).trans h2⟩

end Principal

section Kernel

variable {α : Type*}

/-- If the exponents of all generators under `ψ` are multiples of `k`, so are the exponents of all
elements. -/
theorem dvd_toAdd_of_forall_generator (ψ : FreeGroup α →* Multiplicative ℤ) (k : ℤ)
    (h : ∀ a, k ∣ Multiplicative.toAdd (ψ (FreeGroup.of a))) (w : FreeGroup α) :
    k ∣ Multiplicative.toAdd (ψ w) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one, toAdd_one]; exact dvd_zero k
  | of a => exact h a
  | inv_of a ih => rw [map_inv, toAdd_inv]; exact (dvd_neg).2 ih
  | mul u v hu hv => rw [map_mul, toAdd_mul]; exact dvd_add hu hv

/-- If `ψ` is onto the infinite cyclic group and the exponents of all generators are multiples of
`k`, then `k = ± 1`. -/
theorem eq_one_or_neg_one_of_forall_generator (ψ : FreeGroup α →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) (k : ℤ)
    (h : ∀ a, k ∣ Multiplicative.toAdd (ψ (FreeGroup.of a))) : k = 1 ∨ k = -1 := by
  obtain ⟨w, hw⟩ := hψ (Multiplicative.ofAdd 1)
  have h1 := dvd_toAdd_of_forall_generator ψ k h w
  rw [hw, toAdd_ofAdd] at h1
  exact Int.isUnit_iff.1 (isUnit_of_dvd_one h1)

end Kernel

section Braid

variable {G : Type*} [Group G] (π : FreeGroup (Fin 2) →* G)
  (hker : π.ker = Subgroup.normalClosure
    {FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹})
  (φ : G →* Multiplicative ℤ)

include hker in
/-- In a group with generators `x`, `y` and the braid relation `x y x = y x y`, a homomorphism to
the infinite cyclic group takes the same value on the two generators. -/
theorem map_generator_eq_of_braidRelation :
    φ (π (FreeGroup.of 0)) = φ (π (FreeGroup.of 1)) := by
  have hmem : FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹ ∈ π.ker := by
    rw [hker]
    exact Subgroup.subset_normalClosure rfl
  have h := congrArg φ (MonoidHom.mem_ker.1 hmem)
  simp only [map_mul, map_inv, map_one] at h
  have h2 : φ (π (FreeGroup.of 0)) * (φ (π (FreeGroup.of 1)))⁻¹ = 1 := by
    rw [← h]
    simp only [mul_inv_rev]
    rw [mul_comm (φ (π (FreeGroup.of 0)) * φ (π (FreeGroup.of 1))) (φ (π (FreeGroup.of 0)))]
    group
  exact mul_inv_eq_one.1 h2

include hker in
/-- The first elementary ideal of the Alexander matrix of the presentation
`⟨x, y | x y x = y x y⟩` of the trefoil group is generated by `t² - t + 1`, for each of the two
homomorphisms onto the infinite cyclic group. -/
theorem elementaryIdeal_one_laurentMatrix_braidRelation (hψ : Function.Surjective (φ.comp π)) :
    (laurentMatrix (fun _ : Unit => FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹) (φ.comp π)).elementaryIdeal 1 =
        Ideal.span {T 2 - T 1 + 1} := by
  have hxy := map_generator_eq_of_braidRelation π hker φ
  have hx : (φ.comp π) (FreeGroup.of 0) =
      Multiplicative.ofAdd (Multiplicative.toAdd (φ (π (FreeGroup.of 0)))) := rfl
  have hy : (φ.comp π) (FreeGroup.of 1) =
      Multiplicative.ofAdd (Multiplicative.toAdd (φ (π (FreeGroup.of 0)))) := by
    rw [MonoidHom.comp_apply, ← hxy]
    rfl
  have ha := eq_one_or_neg_one_of_forall_generator (φ.comp π) hψ
    (Multiplicative.toAdd (φ (π (FreeGroup.of 0)))) (fun i => by
      fin_cases i
      · exact dvd_of_eq (congrArg Multiplicative.toAdd hx).symm
      · exact dvd_of_eq (congrArg Multiplicative.toAdd hy).symm)
  rw [Matrix.elementaryIdeal_eq_span_entries 1 _ (by simp)]
  rcases ha with ha | ha
  · rw [ha] at hx hy
    have hrow : laurentRow (φ.comp π) (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
        (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹) =
          ![T 2 - T 1 + 1, -(T 2 - T 1 + 1)] := by
      simp only [laurentRow_mul, laurentRow_inv, laurentRow_of, map_mul, map_inv, hx, hy, toAdd_mul,
        toAdd_inv, toAdd_ofAdd]
      funext j
      fin_cases j
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul,
          Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one, mul_add, mul_neg, ← T_add,
          ← mul_assoc]
        norm_num
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul,
          Fin.mk_one, Fin.isValue, ↓reduceIte, mul_one, mul_add, mul_neg, ← T_add,
          ← mul_assoc]
        norm_num
        ring
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro z ⟨⟨i, j⟩, rfl⟩
      change laurentMatrix _ (φ.comp π) i j ∈ _
      rw [laurentMatrix_row, hrow]
      fin_cases j
      · exact Ideal.subset_span rfl
      · exact (Ideal.neg_mem_iff _).2 (Ideal.subset_span rfl)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      refine Ideal.subset_span ⟨((), 0), ?_⟩
      change laurentMatrix _ (φ.comp π) () 0 = _
      rw [laurentMatrix_row, hrow]
      rfl
  · rw [ha] at hx hy
    have hrow : laurentRow (φ.comp π) (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
        (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹) =
          ![T (-2) * (T 2 - T 1 + 1), -(T (-2) * (T 2 - T 1 + 1))] := by
      simp only [laurentRow_mul, laurentRow_inv, laurentRow_of, map_mul, map_inv, hx, hy, toAdd_mul,
        toAdd_inv, toAdd_ofAdd]
      funext j
      fin_cases j
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul,
          Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one, mul_add, mul_sub, mul_neg, ← T_add,
          ← mul_assoc]
        norm_num
        ring
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul,
          Fin.mk_one, Fin.isValue, ↓reduceIte, mul_one, mul_add, mul_sub, mul_neg, ← T_add,
          ← mul_assoc]
        norm_num
        ring
    rw [← Ideal.span_singleton_mul_left_unit (isUnit_T (-2)) (T 2 - T 1 + 1)]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro z ⟨⟨i, j⟩, rfl⟩
      change laurentMatrix _ (φ.comp π) i j ∈ _
      rw [laurentMatrix_row, hrow]
      fin_cases j
      · exact Ideal.subset_span rfl
      · exact (Ideal.neg_mem_iff _).2 (Ideal.subset_span rfl)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      refine Ideal.subset_span ⟨((), 0), ?_⟩
      change laurentMatrix _ (φ.comp π) () 0 = _
      rw [laurentMatrix_row, hrow]
      rfl

include hker in
/-- The orders of the Alexander module of a group with the presentation
`⟨x, y | x y x = y x y⟩` (the trefoil group), for any homomorphism onto the infinite cyclic
group, are the associates of `t² - t + 1`. -/
theorem isOrder_module_braidRelation_iff (hπ : Function.Surjective π)
    (hφ : Function.Surjective φ) (d : ℤ[T;T⁻¹]) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) d ↔
      Associated d (T 2 - T 1 + 1) :=
  isOrder_module_iff_associated (fun _ : Unit => FreeGroup.of 0 * FreeGroup.of 1 *
    FreeGroup.of 0 * (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹) π hπ
    (by rw [Set.range_const]; exact hker) φ hφ
    (elementaryIdeal_one_laurentMatrix_braidRelation π hker φ (hφ.comp hπ)) d

end Braid

end Alexander
