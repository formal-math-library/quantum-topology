/-
Duality between the curves of a surface with several boundary curves and the loops of its
complement, in algebraic form.
-/
import Canon.Lemmas.Alexander.LinkingCoordinates
import Canon.Lemmas.Alexander.TrivialQuotient
import Canon.Lemmas.Knot.SeifertUnimodular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Duality for a surface with several boundary curves, in algebraic form

Let a connected oriented surface in `ℝ³` be bounded by a link with `q + 1` components.  The
first homology `H` of the complement of the surface is dual to the first homology `HF` of the
surface: the linking numbers with the curves of a basis of `HF` identify `H` with a free abelian
group of the same rank.  For a knot this follows from the cyclic first homology of the knot
complement; for a link the first homology of the complement has rank `q + 1`, and the argument
goes through the Alexander module.  This file contains the algebra of that argument.

The setting is the following: `n` is a surjection of a group `G` (the group of the link) onto
the integers, `j` is a homomorphism from a group `Γ` (the group of the complement of the surface)
to the kernel of `n`, and `Ip`, `Im` are additive maps from an abelian group `HF` to the
abelianisation of `Γ` (the two push-offs) such that the Alexander module of `n` is universal
among the modules receiving the abelianisation of `Γ` by a map `f` with
`f (Im x) = T • f (Ip x)`.

## Main results

* `Alexander.mem_range_sub_of_abelianization_eq_one`,
  `Alexander.exists_abelianization_eq_of_mem_ker`: the sequence
  `HF → Γ^ab → G^ab → ℤ`, with maps `Im - Ip`, `j` and `n`, is exact at `Γ^ab` and at `G^ab`.
* `Alexander.exists_int_forall_sum_mul_toAdd_eq_of_relation`: a relation in `HF` among classes
  `x i` on which the antisymmetrised linking form is unimodular and classes `d k` with
  `Im (d k) = Ip (d k)` (the boundary curves) has no term in the `x i`, and the corresponding
  combination of the linking homomorphisms with the boundary curves is a multiple of `n`.
* `Alexander.apply_eq_ofAdd_one_or_neg_one_of_closure_eq_top`: so `n` takes the value `±1` on an
  element that links one boundary curve once and the others not at all.
* `Alexander.exists_basis_of_boundary_meridians`: the `x i` and all the `d k` but one form a
  basis of `HF`.
* `Alexander.bijective_linking_of_boundary_meridians`: the linking numbers with these basis
  elements form a bijection from `Γ^ab`.
* `Alexander.duality_of_linking_matrix`: the three statements together, for a family of curves
  given with its matrix of linking numbers; the last one for the linking numbers with any basis
  of `HF` taken from the family.
-/

open LaurentPolynomial

namespace Alexander

variable {G Γ : Type} [Group G] [Group Γ] (n : G →* Multiplicative ℤ)
  (hn : Function.Surjective n) (j : Γ →* G) (hj : ∀ γ, j γ ∈ n.ker)
  {HF : Type} [AddCommGroup HF] (Ip Im : HF →+ Additive (Abelianization Γ))

/-- **Exactness at the abelianisation of `Γ`.**  Let `n` be a surjection of a group `G` onto the
integers and `j` a homomorphism from a group `Γ` to the kernel of `n`; let `Ip`, `Im` be additive
maps from an abelian group `HF` to the abelianisation of `Γ` such that the Alexander module of
`n` is universal among the modules receiving the abelianisation of `Γ` by a map `f` with
`f (Im x) = T • f (Ip x)`.  If the image under `j` of an element `γ` of `Γ` is trivial in the
abelianisation of `G`, then the class of `γ` lies in the range of `Im - Ip`. -/
theorem mem_range_sub_of_abelianization_eq_one
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization Γ) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M,
          ∀ γ : Γ, F (Module.mk n hn ⟨j γ, hj γ⟩) =
            f (Additive.ofMul (Abelianization.of γ)))
    {γ : Γ} (hγ : Abelianization.of (j γ) = 1) :
    Additive.ofMul (Abelianization.of γ) ∈ (Im - Ip).range := by
  let : _root_.Module ℤ[T;T⁻¹] (Additive (Abelianization Γ) ⧸ (Im - Ip).range) :=
    Module.compHom _ (eval₂ (RingHom.id ℤ) (1 : ℤˣ))
  have hT : ∀ q : Additive (Abelianization Γ) ⧸ (Im - Ip).range,
      (T 1 : ℤ[T;T⁻¹]) • q = q := by
    intro q
    show eval₂ (RingHom.id ℤ) (1 : ℤˣ) (T 1) • q = q
    rw [eval₂_T]
    simp
  have hf : ∀ x, QuotientAddGroup.mk' (Im - Ip).range (Im x) =
      (T 1 : ℤ[T;T⁻¹]) • QuotientAddGroup.mk' (Im - Ip).range (Ip x) := by
    intro x
    rw [hT, eq_comm, QuotientAddGroup.mk'_eq_mk']
    exact ⟨Im x - Ip x, ⟨x, rfl⟩, by abel⟩
  obtain ⟨F, hF, -⟩ := huniv _ (QuotientAddGroup.mk' (Im - Ip).range) hf
  obtain ⟨μ, hμ⟩ := hn (Multiplicative.ofAdd 1)
  have hk : j γ ∈ (Module.trivialLift n hn hT F hμ).ker :=
    Abelianization.commutator_subset_ker _ ((Abelianization.ker_of G) ▸ (MonoidHom.mem_ker.2 hγ))
  have e : (⟨_, mul_zpow_inv_mem_ker n hμ (j γ)⟩ : n.ker) = ⟨j γ, hj γ⟩ := by
    apply Subtype.ext
    change j γ * (μ ^ (n (j γ)).toAdd)⁻¹ = j γ
    rw [MonoidHom.mem_ker.1 (hj γ), toAdd_one, zpow_zero, inv_one, mul_one]
  have h0 : F (Module.mk n hn ⟨_, mul_zpow_inv_mem_ker n hμ (j γ)⟩) = 0 :=
    congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 hk)
  rw [e, hF] at h0
  exact (QuotientAddGroup.eq_zero_iff _).1 h0

/-- **Exactness at the abelianisation of `G`.**  Let `n` be a surjection of a group `G` onto the
integers and `j` a homomorphism from a group `Γ` to the kernel of `n`; let `Ip`, `Im` be additive
maps from an abelian group `HF` to the abelianisation of `Γ` such that the Alexander module of
`n` is universal among the modules receiving the abelianisation of `Γ` by a map `f` with
`f (Im x) = T • f (Ip x)`.  Then every element of the kernel of `n` has, in the abelianisation
of `G`, the class of the image under `j` of an element of `Γ`. -/
theorem exists_abelianization_eq_of_mem_ker
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization Γ) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M,
          ∀ γ : Γ, F (Module.mk n hn ⟨j γ, hj γ⟩) =
            f (Additive.ofMul (Abelianization.of γ)))
    (k : n.ker) : ∃ γ : Γ, Abelianization.of (j γ) = Abelianization.of (k : G) := by
  let jab : Additive (Abelianization Γ) →+ Additive (Abelianization G) :=
    MonoidHom.toAdditive (Abelianization.map j)
  let : _root_.Module ℤ[T;T⁻¹] (Additive (Abelianization G) ⧸ jab.range) :=
    Module.compHom _ (eval₂ (RingHom.id ℤ) (1 : ℤˣ))
  have hT : ∀ (a : ℤ) (q : Additive (Abelianization G) ⧸ jab.range),
      (T a : ℤ[T;T⁻¹]) • q = q := by
    intro a q
    show eval₂ (RingHom.id ℤ) (1 : ℤˣ) (T a) • q = q
    rw [eval₂_T]
    simp
  let f₀ : n.ker →* Multiplicative (Additive (Abelianization G) ⧸ jab.range) :=
    (AddMonoidHom.toMultiplicativeRight (QuotientAddGroup.mk' jab.range)).comp
      (Abelianization.of.comp n.ker.subtype)
  have hf₀ : ∀ (g : G) (k : n.ker),
      (f₀ ⟨g * k * g⁻¹, (MonoidHom.normal_ker n).conj_mem k k.2 g⟩).toAdd =
        (T (n g).toAdd : ℤ[T;T⁻¹]) • (f₀ k).toAdd := by
    intro g k
    rw [hT]
    have e : Abelianization.of (g * (k : G) * g⁻¹) = Abelianization.of (k : G) := by
      rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
    show QuotientAddGroup.mk' jab.range
        (Additive.ofMul (Abelianization.of (g * (k : G) * g⁻¹))) =
      QuotientAddGroup.mk' jab.range (Additive.ofMul (Abelianization.of (k : G)))
    rw [e]
  obtain ⟨F, -, huniq⟩ := huniv (Additive (Abelianization G) ⧸ jab.range) 0 (fun x => by simp)
  have h1 : Module.liftLinear n hn f₀ hf₀ = F := by
    refine huniq _ fun γ => ?_
    rw [Module.liftLinear_mk]
    show QuotientAddGroup.mk' jab.range (Additive.ofMul (Abelianization.of (j γ))) = 0
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨Additive.ofMul (Abelianization.of γ), rfl⟩
  have h2 : (0 : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] _) = F := huniq 0 fun γ => rfl
  have h3 : Module.liftLinear n hn f₀ hf₀ (Module.mk n hn k) = 0 := by
    rw [h1, ← h2, LinearMap.zero_apply]
  rw [Module.liftLinear_mk] at h3
  have h4 : Additive.ofMul (Abelianization.of (k : G)) ∈ jab.range :=
    (QuotientAddGroup.eq_zero_iff _).1 h3
  obtain ⟨h, hh⟩ := h4
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul h)
  exact ⟨γ, hh⟩

/-- **The linking numbers form a bijection.**  Let `n` be a surjection of a group `G` onto the
integers and `j` a homomorphism from a group `Γ` to the kernel of `n`; let `Ip`, `Im` be additive
maps from an abelian group `HF` to the abelianisation of `Γ` such that the Alexander module of
`n` is universal among the modules receiving the abelianisation of `Γ` by a map `f` with
`f (Im x) = T • f (Ip x)`.  Suppose that

* the elements `x i` and `d k`, `k < q`, generate `HF`, and `Im (d k) = Ip (d k)`;
* `ℓx`, `ℓd` are additive maps from the abelianisation of `Γ` to `ℤ^ι` and to `ℤ^q` such that the
  values of `ℓx` on the elements `Im (x i) - Ip (x i)` form a matrix of determinant `±1`, while
  `ℓd` vanishes on these elements;
* `m k`, `k ≤ q`, are elements of `G` whose classes generate the abelianisation of `G`, with
  `n (m k) = ±1`;
* `lam k`, `k < q`, are homomorphisms from `G` to the integers that compute the coordinates of
  `ℓd` on the classes of the elements of `Γ`, with `lam k (m k) = ±1` and `lam k (m k') = 0` for
  the other `k'`.

Then `(ℓx, ℓd)` is a bijection from the abelianisation of `Γ` to `ℤ^ι × ℤ^q`. -/
theorem bijective_linking_of_boundary_meridians
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization Γ) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M,
          ∀ γ : Γ, F (Module.mk n hn ⟨j γ, hj γ⟩) =
            f (Additive.ofMul (Abelianization.of γ)))
    {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} (x : ι → HF) (d : Fin q → HF)
    (hgen : AddSubgroup.closure (Set.range x ∪ Set.range d) = ⊤)
    (hann : ∀ k, Im (d k) = Ip (d k))
    (ℓx : Additive (Abelianization Γ) →+ (ι → ℤ))
    (ℓd : Additive (Abelianization Γ) →+ (Fin q → ℤ))
    (J : Matrix ι ι ℤ) (hJ : IsUnit J.det)
    (hJx : ∀ i i', ℓx (Im (x i) - Ip (x i)) i' = J i' i)
    (hJd : ∀ i, ℓd (Im (x i) - Ip (x i)) = 0)
    (m : Fin (q + 1) → G)
    (hm : ∀ k, n (m k) = Multiplicative.ofAdd 1 ∨ n (m k) = Multiplicative.ofAdd (-1))
    (hmgen : Subgroup.closure (Set.range fun k => Abelianization.of (m k)) = ⊤)
    (lam : Fin q → G →* Multiplicative ℤ)
    (hlam : ∀ (k : Fin q) (γ : Γ),
      ℓd (Additive.ofMul (Abelianization.of γ)) k = (lam k (j γ)).toAdd)
    (hlamm : ∀ (k : Fin q) (k' : Fin (q + 1)), k' ≠ k.castSucc → lam k (m k') = 1)
    (hlamk : ∀ k : Fin q, lam k (m k.castSucc) = Multiplicative.ofAdd 1 ∨
      lam k (m k.castSucc) = Multiplicative.ofAdd (-1)) :
    Function.Bijective fun h : Additive (Abelianization Γ) => (ℓx h, ℓd h) := by
  classical
  -- notation
  set D : HF →+ Additive (Abelianization Γ) := Im - Ip with hD
  have hJx' : ∀ i i', ℓx (D (x i)) i' = J i' i := hJx
  have hJd' : ∀ i, ℓd (D (x i)) = 0 := hJd
  set ε : Fin (q + 1) → ℤ := fun k => (n (m k)).toAdd with hε
  have hε1 : ∀ k, ε k = 1 ∨ ε k = -1 := by
    intro k
    rcases hm k with h | h
    · left; simp [hε, h]
    · right; simp [hε, h]
  have hεsq : ∀ k, ε k * ε k = 1 := by
    intro k
    rcases hε1 k with h | h <;> rw [h] <;> norm_num
  set σ : Fin q → ℤ := fun k => (lam k (m k.castSucc)).toAdd with hσ
  have hσ1 : ∀ k, σ k = 1 ∨ σ k = -1 := by
    intro k
    rcases hlamk k with h | h
    · left; simp [hσ, h]
    · right; simp [hσ, h]
  have hσsq : ∀ k, σ k * σ k = 1 := by
    intro k
    rcases hσ1 k with h | h <;> rw [h] <;> norm_num
  -- the differences of meridians, in the kernel
  set z : Fin q → G :=
    fun k => m k.castSucc * m (Fin.last q) ^ (-(ε k.castSucc * ε (Fin.last q)))
    with hz
  have hzker : ∀ k, z k ∈ n.ker := by
    intro k
    rw [MonoidHom.mem_ker, hz, map_mul, map_zpow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, Int.toAdd_zpow, toAdd_one]
    show ε k.castSucc + ε (Fin.last q) * -(ε k.castSucc * ε (Fin.last q)) = 0
    have := hεsq (Fin.last q)
    linear_combination (-ε k.castSucc) * this
  choose γk hγk using fun k =>
    exists_abelianization_eq_of_mem_ker n hn j hj Ip Im huniv ⟨z k, hzker k⟩
  set y : Fin q → Additive (Abelianization Γ) :=
    fun k => Additive.ofMul (Abelianization.of (γk k))
    with hy
  -- the linking numbers of the lifted differences with the boundary curves
  have hlamab : ∀ (k : Fin q) (g g' : G), Abelianization.of g = Abelianization.of g' →
      lam k g = lam k g' := by
    intro k g g' h
    rw [← Abelianization.lift_apply_of (lam k) g, ← Abelianization.lift_apply_of (lam k) g', h]
  have hyd : ∀ k k', ℓd (y k) k' = if k' = k then σ k else 0 := by
    intro k k'
    rw [hy, hlam, hlamab k' _ _ (hγk k)]
    show (lam k' (m k.castSucc * m (Fin.last q) ^ (-(ε k.castSucc * ε (Fin.last q))))).toAdd = _
    rw [map_mul, map_zpow, hlamm k' (Fin.last q) (Fin.castSucc_lt_last k').ne', one_zpow, mul_one]
    split_ifs with h
    · rw [h]
    · rw [hlamm k' k.castSucc (fun h' => h (Fin.castSucc_injective _ h').symm), toAdd_one]
  -- every class is a combination of the generators
  have hspan : ∀ h : Additive (Abelianization Γ), ∃ (u : ι → ℤ) (v : Fin q → ℤ),
      h = ∑ i, u i • D (x i) + ∑ k, v k • y k := by
    intro h
    obtain ⟨γ, rfl⟩ : ∃ γ : Γ, Additive.ofMul (Abelianization.of γ) = h := by
      obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (Additive.toMul h)
      exact ⟨γ, hγ⟩
    let jab : Additive (Abelianization Γ) →+ Additive (Abelianization G) :=
      MonoidHom.toAdditive (Abelianization.map j)
    have hjab : ∀ γ' : Γ, jab (Additive.ofMul (Abelianization.of γ')) =
        Additive.ofMul (Abelianization.of (j γ')) := fun _ => rfl
    obtain ⟨c, hc⟩ := Knot.exists_sum_zsmul_eq_of_closure_eq_top m hmgen
      (Additive.ofMul (Abelianization.of (j γ)))
    -- the sum of the coefficients weighted by the signs vanishes
    let nab : Additive (Abelianization G) →+ ℤ :=
      MonoidHom.toAdditiveLeft (Abelianization.lift n)
    have hnab : ∀ g : G, nab (Additive.ofMul (Abelianization.of g)) = (n g).toAdd := fun _ => rfl
    have hsum : ∑ k, c k * ε k = 0 := by
      have h1 := congrArg nab hc
      rw [map_sum, hnab, MonoidHom.mem_ker.1 (hj γ), toAdd_one] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, hnab, smul_eq_mul]
    -- subtract the lifted differences
    obtain ⟨γ', hγ'⟩ : ∃ γ' : Γ, Additive.ofMul (Abelianization.of γ') =
        Additive.ofMul (Abelianization.of γ) - ∑ k : Fin q, c k.castSucc • y k := by
      obtain ⟨γ', hγ'⟩ := QuotientGroup.mk_surjective (Additive.toMul
        (Additive.ofMul (Abelianization.of γ) - ∑ k : Fin q, c k.castSucc • y k))
      exact ⟨γ', hγ'⟩
    have hzab : ∀ k : Fin q, jab (y k) = Additive.ofMul (Abelianization.of (m k.castSucc)) +
        (-(ε k.castSucc * ε (Fin.last q))) •
          Additive.ofMul (Abelianization.of (m (Fin.last q))) := by
      intro k
      rw [hy, hjab, hγk k]
      show Additive.ofMul (Abelianization.of
        (m k.castSucc * m (Fin.last q) ^ (-(ε k.castSucc * ε (Fin.last q))))) = _
      rw [map_mul, map_zpow]
      rfl
    have hone : Abelianization.of (j γ') = 1 := by
      have h1 : jab (Additive.ofMul (Abelianization.of γ')) = 0 := by
        rw [hγ', map_sub, hjab, ← hc, map_sum, Fin.sum_univ_castSucc]
        simp only [map_zsmul, hzab, smul_add, Finset.sum_add_distrib, smul_smul]
        rw [← Finset.sum_smul]
        have h2 : ∑ k : Fin q, c k.castSucc * -(ε k.castSucc * ε (Fin.last q)) =
            c (Fin.last q) := by
          rw [Fin.sum_univ_castSucc] at hsum
          have h3 : ∑ k : Fin q, c k.castSucc * -(ε k.castSucc * ε (Fin.last q)) =
              -(ε (Fin.last q)) * ∑ k : Fin q, c k.castSucc * ε k.castSucc := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
          rw [h3]
          have := hεsq (Fin.last q)
          linear_combination (-ε (Fin.last q)) * hsum + c (Fin.last q) * this
        rw [h2]
        abel
      rw [hjab] at h1
      exact h1
    obtain ⟨w, hw⟩ := mem_range_sub_of_abelianization_eq_one n hn j hj Ip Im huniv hone
    -- the image of `D` is spanned by the `D (x i)`
    have hDw : ∀ w : HF, ∃ u : ι → ℤ, D w = ∑ i, u i • D (x i) := by
      intro w
      have hw' : w ∈ AddSubgroup.closure (Set.range x ∪ Set.range d) := by
        rw [hgen]
        trivial
      induction hw' using AddSubgroup.closure_induction with
      | mem w hw =>
        rcases hw with ⟨i, rfl⟩ | ⟨k, rfl⟩
        · refine ⟨Pi.single i 1, ?_⟩
          rw [Finset.sum_eq_single i]
          · simp
          · intro i' _ hi'
            simp [Pi.single_eq_of_ne hi']
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        · refine ⟨0, ?_⟩
          rw [hD, AddMonoidHom.sub_apply, hann, sub_self]
          simp
      | zero => exact ⟨0, by simp⟩
      | add a b _ _ iha ihb =>
        obtain ⟨u, hu⟩ := iha
        obtain ⟨u', hu'⟩ := ihb
        refine ⟨u + u', ?_⟩
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, hu, hu']
      | neg a _ iha =>
        obtain ⟨u, hu⟩ := iha
        refine ⟨-u, ?_⟩
        simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, map_neg, hu]
    obtain ⟨u, hu⟩ := hDw w
    refine ⟨u, fun k => c k.castSucc, ?_⟩
    rw [← hu, hw, hγ']
    abel
  -- the values of the linking maps on the combinations
  have hdval : ∀ (u : ι → ℤ) (v : Fin q → ℤ) (k' : Fin q),
      ℓd (∑ i, u i • D (x i) + ∑ k, v k • y k) k' = v k' * σ k' := by
    intro u v k'
    rw [map_add, map_sum, map_sum]
    simp only [map_zsmul, hJd', smul_zero, Finset.sum_const_zero, zero_add, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, hyd, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_eq_single k']
    · simp
    · intro k _ hk
      rw [if_neg (Ne.symm hk), mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k') hk
  have hxval : ∀ (u : ι → ℤ), ℓx (∑ i, u i • D (x i)) = J.mulVec u := by
    intro u
    funext i'
    rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Pi.smul_apply, hJx', smul_eq_mul, mul_comm]
  have hJinj : ∀ u : ι → ℤ, J.mulVec u = 0 → u = 0 := fun u hu =>
    Matrix.eq_zero_of_mulVec_eq_zero hJ.ne_zero hu
  constructor
  · -- injective
    have hinj : Function.Injective (AddMonoidHom.prod ℓx ℓd) := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      obtain ⟨u, v, rfl⟩ := hspan h
      have hh1 : ℓx (∑ i, u i • D (x i) + ∑ k, v k • y k) = 0 := congrArg Prod.fst hh
      have hh2 : ℓd (∑ i, u i • D (x i) + ∑ k, v k • y k) = 0 := congrArg Prod.snd hh
      have hv : v = 0 := by
        funext k'
        have h1 := congrFun hh2 k'
        rw [hdval] at h1
        have h2 : v k' * σ k' * σ k' = 0 := by rw [h1]; simp
        rw [mul_assoc, hσsq, mul_one] at h2
        exact h2
      subst hv
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hh1 ⊢
      rw [hxval] at hh1
      rw [hJinj u hh1]
      simp
    exact hinj
  · -- surjective
    rintro ⟨a, b⟩
    obtain ⟨u, hu⟩ := (Matrix.mulVec_surjective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 hJ)) (a - ℓx (∑ k, (b k * σ k) • y k))
    refine ⟨∑ i, u i • D (x i) + ∑ k, (b k * σ k) • y k, ?_⟩
    refine Prod.ext ?_ ?_
    · show ℓx (∑ i, u i • D (x i) + ∑ k, (b k * σ k) • y k) = a
      rw [map_add, hxval, hu]
      abel
    · show ℓd (∑ i, u i • D (x i) + ∑ k, (b k * σ k) • y k) = b
      funext k'
      rw [hdval, mul_assoc, hσsq, mul_one]

/-- **A relation among the classes of a surface.**  Let `n` be a surjection of a group `G` onto
the integers and `j` a homomorphism from a group `Γ` to the kernel of `n`; let `Ip`, `Im` be
additive maps from an abelian group `HF` to the abelianisation of `Γ` such that the Alexander
module of `n` is universal among the modules receiving the abelianisation of `Γ` by a map `f`
with `f (Im x) = T • f (Ip x)`.  Let `x i` be elements of `HF` and `ℓx` an additive map from the
abelianisation of `Γ` to `ℤ^ι` whose values on the elements `Im (x i) - Ip (x i)` form a matrix
of determinant `±1`; let `d k` be elements of `HF` with `Im (d k) = Ip (d k)`, and `lam k`
homomorphisms from `G` to the integers such that, for every `γ` in `Γ`, the values
`lam k (j γ)` are the values on the `d k` of one additive map on `HF`.

If `∑ a i • x i + ∑ r k • d k = 0`, then all `a i` vanish and the combination `∑ r k * lam k` is
an integer multiple of `n`. -/
theorem exists_int_forall_sum_mul_toAdd_eq_of_relation
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization Γ) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M,
          ∀ γ : Γ, F (Module.mk n hn ⟨j γ, hj γ⟩) =
            f (Additive.ofMul (Abelianization.of γ)))
    {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] (x : ι → HF)
    (d : κ → HF) (hann : ∀ k, Im (d k) = Ip (d k))
    (ℓx : Additive (Abelianization Γ) →+ (ι → ℤ))
    (J : Matrix ι ι ℤ) (hJ : IsUnit J.det)
    (hJx : ∀ i i', ℓx (Im (x i) - Ip (x i)) i' = J i' i)
    (lam : κ → G →* Multiplicative ℤ)
    (hpair : ∀ γ : Γ, ∃ Ψ : HF →+ ℤ, ∀ k, Ψ (d k) = (lam k (j γ)).toAdd)
    (a : ι → ℤ) (r : κ → ℤ) (hrel : ∑ i, a i • x i + ∑ k, r k • d k = 0) :
    a = 0 ∧ ∃ c : ℤ, ∀ g : G, ∑ k, r k * (lam k g).toAdd = c * (n g).toAdd := by
  classical
  have ha : a = 0 := by
    have h1 := congrArg (Im - Ip) hrel
    rw [map_add, map_sum, map_sum, map_zero] at h1
    have h2 : ∑ k, (Im - Ip) (r k • d k) = 0 := Finset.sum_eq_zero fun k _ => by
      rw [map_zsmul, AddMonoidHom.sub_apply, hann, sub_self, smul_zero]
    rw [h2, add_zero] at h1
    have h3 := congrArg ℓx h1
    rw [map_sum, map_zero] at h3
    refine Matrix.eq_zero_of_mulVec_eq_zero hJ.ne_zero ?_
    funext i'
    have h4 := congrFun h3 i'
    rw [Finset.sum_apply] at h4
    have h5 : (0 : ι → ℤ) i' = 0 := rfl
    rw [h5] at h4
    show ∑ i, J i' i * a i = 0
    rw [← h4]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, Pi.smul_apply, AddMonoidHom.sub_apply, hJx, smul_eq_mul, mul_comm]
  subst ha
  have hd : ∑ k, r k • d k = 0 := by simpa using hrel
  let μ : G →* Multiplicative ℤ :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (∑ k, r k * (lam k g).toAdd)) (by
      intro g g'
      apply Multiplicative.toAdd.injective
      simp [toAdd_mul, mul_add, Finset.sum_add_distrib])
  have hμ : ∀ g, (μ g).toAdd = ∑ k, r k * (lam k g).toAdd := fun g => rfl
  have hμj : ∀ γ, μ (j γ) = 1 := by
    intro γ
    obtain ⟨Ψ, hΨ⟩ := hpair γ
    apply Multiplicative.toAdd.injective
    rw [hμ, toAdd_one]
    have h1 := congrArg Ψ hd
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, hΨ, smul_eq_mul]
  have hμab : ∀ g g' : G, Abelianization.of g = Abelianization.of g' → μ g = μ g' := by
    intro g g' h
    rw [← Abelianization.lift_apply_of μ g, ← Abelianization.lift_apply_of μ g', h]
  have hμker : ∀ g : G, g ∈ n.ker → μ g = 1 := by
    intro g hg
    obtain ⟨γ, hγ⟩ := exists_abelianization_eq_of_mem_ker n hn j hj Ip Im huniv ⟨g, hg⟩
    rw [← hμab _ _ hγ, hμj]
  obtain ⟨t, ht⟩ := hn (Multiplicative.ofAdd 1)
  refine ⟨rfl, (μ t).toAdd, fun g => ?_⟩
  have h1 := hμker _ (mul_zpow_inv_mem_ker n ht g)
  rw [map_mul, map_inv, map_zpow, mul_inv_eq_one] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  rw [hμ, Int.toAdd_zpow] at h2
  rw [h2]

/-- An element of the subgroup generated by two finite families is an integer combination of
them. -/
theorem exists_sum_zsmul_add_of_mem_closure {A ι κ : Type*} [AddCommGroup A] [Fintype ι]
    [Fintype κ] (x : ι → A) (d : κ → A) (s : Set κ) {y : A}
    (hy : y ∈ AddSubgroup.closure (Set.range x ∪ d '' s)) :
    ∃ (a : ι → ℤ) (b : κ → ℤ), (∀ k, k ∉ s → b k = 0) ∧
      y = ∑ i, a i • x i + ∑ k, b k • d k := by
  classical
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨k, hk, rfl⟩
    · refine ⟨Pi.single i 1, 0, fun _ _ => rfl, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        simp [Pi.single_eq_of_ne hi']
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · refine ⟨0, Pi.single k 1, fun k' hk' => ?_, ?_⟩
      · rw [Pi.single_eq_of_ne]
        rintro rfl
        exact hk' hk
      · rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'
          simp [Pi.single_eq_of_ne hk']
        · intro hk'
          exact absurd (Finset.mem_univ k) hk'
  | zero => exact ⟨0, 0, fun _ _ => rfl, by simp⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨a, b, hb, rfl⟩ := ihy
    obtain ⟨a', b', hb', rfl⟩ := ihz
    refine ⟨a + a', b + b', fun k hk => by rw [Pi.add_apply, hb k hk, hb' k hk, add_zero], ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  | neg y _ ihy =>
    obtain ⟨a, b, hb, rfl⟩ := ihy
    refine ⟨-a, -b, fun k hk => by rw [Pi.neg_apply, hb k hk, neg_zero], ?_⟩
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    abel

/-- **The degree of a meridian.**  Let `n` be a surjection of a group `G` onto the integers and
`j` a homomorphism from a group `Γ` to the kernel of `n`; let `Ip`, `Im` be additive maps from an
abelian group `HF` to the abelianisation of `Γ` such that the Alexander module of `n` is
universal among the modules receiving the abelianisation of `Γ` by a map `f` with
`f (Im x) = T • f (Ip x)`.  Let `x i`, `ℓx`, `d k`, `lam k` be as in
`Alexander.exists_int_forall_sum_mul_toAdd_eq_of_relation`, and suppose that the `x i` together
with the `d k`, `k ≠ j₀`, generate `HF`.  Then `n` takes the value `1` or `-1` on every element
`μ` of `G` with `lam j₀ μ = ±1` and `lam k μ = 0` for `k ≠ j₀`. -/
theorem apply_eq_ofAdd_one_or_neg_one_of_closure_eq_top
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization Γ) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M,
          ∀ γ : Γ, F (Module.mk n hn ⟨j γ, hj γ⟩) =
            f (Additive.ofMul (Abelianization.of γ)))
    {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
    (x : ι → HF) (d : κ → HF) (j₀ : κ)
    (hgen : AddSubgroup.closure (Set.range x ∪ d '' {j₀}ᶜ) = ⊤)
    (hann : ∀ k, Im (d k) = Ip (d k))
    (ℓx : Additive (Abelianization Γ) →+ (ι → ℤ))
    (J : Matrix ι ι ℤ) (hJ : IsUnit J.det)
    (hJx : ∀ i i', ℓx (Im (x i) - Ip (x i)) i' = J i' i)
    (lam : κ → G →* Multiplicative ℤ)
    (hpair : ∀ γ : Γ, ∃ Ψ : HF →+ ℤ, ∀ k, Ψ (d k) = (lam k (j γ)).toAdd)
    (μ : G)
    (hμ : lam j₀ μ = Multiplicative.ofAdd 1 ∨ lam j₀ μ = Multiplicative.ofAdd (-1))
    (hμ' : ∀ k, k ≠ j₀ → lam k μ = 1) :
    n μ = Multiplicative.ofAdd 1 ∨ n μ = Multiplicative.ofAdd (-1) := by
  classical
  have hmem : d j₀ ∈ AddSubgroup.closure (Set.range x ∪ d '' {j₀}ᶜ) := by
    rw [hgen]
    trivial
  obtain ⟨a, b, hb, hab⟩ := exists_sum_zsmul_add_of_mem_closure x d _ hmem
  have hb0 : b j₀ = 0 := hb j₀ (fun h => h rfl)
  have hrel :
      ∑ i, a i • x i + ∑ k, (b k - if k = j₀ then (1 : ℤ) else 0) • d k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ j₀, if_pos (Finset.mem_univ _), ← add_sub_assoc, ← hab,
      sub_self]
  obtain ⟨-, c, hc⟩ := exists_int_forall_sum_mul_toAdd_eq_of_relation n hn j hj Ip Im huniv x d
    hann ℓx J hJ hJx lam hpair a _ hrel
  have h1 := hc μ
  rw [Finset.sum_eq_single j₀ (fun k _ hk => by rw [hμ' k hk, toAdd_one, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), hb0, if_pos rfl, zero_sub] at h1
  have h2 : (n μ).toAdd = 1 ∨ (n μ).toAdd = -1 := by
    rcases hμ with h | h
    · rw [h, toAdd_ofAdd] at h1
      exact Int.eq_one_or_neg_one_of_mul_eq_one (show (n μ).toAdd * (-c) = 1 by linarith)
    · rw [h, toAdd_ofAdd] at h1
      exact Int.eq_one_or_neg_one_of_mul_eq_one (show (n μ).toAdd * c = 1 by linarith)
  rcases h2 with h | h
  · left
    rw [← h]
    rfl
  · right
    rw [← h]
    rfl

/-- **A basis of the first homology of the surface.**  Let `n` be a surjection of a group `G`
onto the integers and `j` a homomorphism from a group `Γ` to the kernel of `n`; let `Ip`, `Im` be
additive maps from an abelian group `HF` to the abelianisation of `Γ` such that the Alexander
module of `n` is universal among the modules receiving the abelianisation of `Γ` by a map `f`
with `f (Im x) = T • f (Ip x)`.  Let `x i`, `ℓx`, `d k` (`k ≤ q`), `lam k` be as in
`Alexander.exists_int_forall_sum_mul_toAdd_eq_of_relation`, let the `x i` and the `d k`, `k < q`,
generate `HF`, and let `m k` be elements of `G` with `lam k (m k) = ±1` and `lam k (m k') = 0`
for `k' ≠ k`.  Then the `x i` and the `d k`, `k < q`, form a basis of `HF`. -/
theorem exists_basis_of_boundary_meridians
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization Γ) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M,
          ∀ γ : Γ, F (Module.mk n hn ⟨j γ, hj γ⟩) =
            f (Additive.ofMul (Abelianization.of γ)))
    {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} (x : ι → HF) (d : Fin (q + 1) → HF)
    (hgen : AddSubgroup.closure (Set.range x ∪ d '' {Fin.last q}ᶜ) = ⊤)
    (hann : ∀ k, Im (d k) = Ip (d k))
    (ℓx : Additive (Abelianization Γ) →+ (ι → ℤ))
    (J : Matrix ι ι ℤ) (hJ : IsUnit J.det)
    (hJx : ∀ i i', ℓx (Im (x i) - Ip (x i)) i' = J i' i)
    (lam : Fin (q + 1) → G →* Multiplicative ℤ)
    (hpair : ∀ γ : Γ, ∃ Ψ : HF →+ ℤ, ∀ k, Ψ (d k) = (lam k (j γ)).toAdd)
    (m : Fin (q + 1) → G)
    (hm : ∀ k, lam k (m k) = Multiplicative.ofAdd 1 ∨ lam k (m k) = Multiplicative.ofAdd (-1))
    (hm' : ∀ k k', k ≠ k' → lam k (m k') = 1) :
    ∃ b : Module.Basis (ι ⊕ Fin q) ℤ HF, ∀ s, b s = Sum.elim x (d ∘ Fin.castSucc) s := by
  classical
  have hlast := apply_eq_ofAdd_one_or_neg_one_of_closure_eq_top n hn j hj Ip Im huniv x d
    (Fin.last q) hgen hann ℓx J hJ hJx lam hpair (m (Fin.last q)) (hm _)
    (fun k hk => hm' k _ hk)
  have hli : LinearIndependent ℤ (Sum.elim x (d ∘ Fin.castSucc)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hc
    set r : Fin (q + 1) → ℤ := Fin.lastCases 0 (fun k => c (Sum.inr k)) with hr
    have hrel : ∑ i, c (Sum.inl i) • x i + ∑ k, r k • d k = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [hr, Fin.lastCases_castSucc, Fin.lastCases_last, zero_smul, add_zero]
      exact hc
    obtain ⟨ha, c₀, hc₀⟩ := exists_int_forall_sum_mul_toAdd_eq_of_relation n hn j hj Ip Im
      huniv x d hann ℓx J hJ hJx lam hpair (fun i => c (Sum.inl i)) r hrel
    have hval : ∀ k₀, r k₀ * (lam k₀ (m k₀)).toAdd = c₀ * (n (m k₀)).toAdd := by
      intro k₀
      have h1 := hc₀ (m k₀)
      rwa [Finset.sum_eq_single k₀ (fun k _ hk => by rw [hm' k k₀ hk, toAdd_one, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)] at h1
    have hc0 : c₀ = 0 := by
      have h1 := hval (Fin.last q)
      simp only [hr, Fin.lastCases_last, zero_mul] at h1
      rcases hlast with h | h <;> rw [h, toAdd_ofAdd] at h1 <;> linarith
    rintro (i | k)
    · exact congrFun ha i
    · have h1 := hval k.castSucc
      simp only [hr, Fin.lastCases_castSucc, hc0, zero_mul] at h1
      rcases hm k.castSucc with h | h <;> rw [h, toAdd_ofAdd] at h1 <;> linarith
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range (Sum.elim x (d ∘ Fin.castSucc))) := by
    intro y _
    have hmem : y ∈ AddSubgroup.closure (Set.range x ∪ d '' {Fin.last q}ᶜ) := by
      rw [hgen]
      trivial
    obtain ⟨a, b, hb, rfl⟩ := exists_sum_zsmul_add_of_mem_closure x d _ hmem
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Sum.inl i, rfl⟩)) (Submodule.sum_mem _ fun k _ => ?_)
    by_cases hk : k = Fin.last q
    · rw [hb k (fun h => h hk), zero_smul]
      exact Submodule.zero_mem _
    · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.2 hk
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr k', rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun s => by rw [Module.Basis.mk_apply]⟩

/-- **Duality from a matrix of linking numbers.**  Let `n` be a surjection of a group `G` onto
the integers and `j` a homomorphism from a group `Γ` to the kernel of `n`; let `Ip`, `Im` be
additive maps from an abelian group `HF` to the abelianisation of `Γ` such that the Alexander
module of `n` is universal among the modules receiving the abelianisation of `Γ` by a map `f`
with `f (Im x) = T • f (Ip x)`.  Let `cls s` be a finite family of elements of `HF`, `ℓ` an
additive map from the abelianisation of `Γ` to `ℤ^ι` and `S` an integer matrix such that

* `ℓ (Ip (cls s')) s = S s s'` and `ℓ (Im (cls s')) s = S s' s`;
* for every `γ` in `Γ`, the coordinates of `ℓ` on the class of `γ` are the values on the
  `cls s` of one additive map on `HF`;
* for every `k ≤ q` the members `x k s` of the family, together with the members `d k'`,
  `k' ≠ k`, generate `HF`, and `S - Sᵀ` restricted to the `x k s` has determinant `±1`;
* `Im` and `Ip` agree on the `cls (d k)`, and `S (x q s) (d k) = S (d k) (x q s)`;
* the coordinate of `ℓ` at `d k` is computed, on the class of `γ`, by a homomorphism `lam k`
  from `G` to the integers, and `m k` are elements of `G` with `lam k (m k) = ±1` and
  `lam k (m k') = 0` for `k' ≠ k`.

Then `n (m k) = ±1` for every `k`; the `cls (x q s)` and the `cls (d k)`, `k < q`, form a basis
of `HF`; and if the classes of the `m k` generate the abelianisation of `G`, the coordinates of
`ℓ` at any members of the family that form a basis of `HF` are a bijection from the
abelianisation of `Γ`. -/
theorem duality_of_linking_matrix
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization Γ) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M,
          ∀ γ : Γ, F (Module.mk n hn ⟨j γ, hj γ⟩) =
            f (Additive.ofMul (Abelianization.of γ)))
    {ι : Type} [Fintype ι] (cls : ι → HF)
    (ℓ : Additive (Abelianization Γ) →+ (ι → ℤ)) (S : Matrix ι ι ℤ)
    (hp : ∀ s s', ℓ (Ip (cls s')) s = S s s') (hm : ∀ s s', ℓ (Im (cls s')) s = S s' s)
    (hΨ : ∀ γ : Γ, ∃ Ψ : HF →+ ℤ,
      ∀ s, Ψ (cls s) = ℓ (Additive.ofMul (Abelianization.of γ)) s)
    {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ}
    (x : Fin (q + 1) → κ → ι) (d : Fin (q + 1) → ι)
    (hgen : ∀ k, AddSubgroup.closure
      (Set.range (fun s => cls (x k s)) ∪ (fun k' => cls (d k')) '' {k}ᶜ) = ⊤)
    (hann : ∀ k, Im (cls (d k)) = Ip (cls (d k)))
    (J : Fin (q + 1) → Matrix κ κ ℤ) (hJ : ∀ k, IsUnit (J k).det)
    (hJx : ∀ k s s', S (x k s) (x k s') - S (x k s') (x k s) = J k s s')
    (hJd : ∀ s k, S (x (Fin.last q) s) (d k) = S (d k) (x (Fin.last q) s))
    (lam : Fin (q + 1) → G →* Multiplicative ℤ)
    (hlam : ∀ k (γ : Γ),
      ℓ (Additive.ofMul (Abelianization.of γ)) (d k) = (lam k (j γ)).toAdd)
    (m : Fin (q + 1) → G)
    (hm1 : ∀ k, lam k (m k) = Multiplicative.ofAdd 1 ∨ lam k (m k) = Multiplicative.ofAdd (-1))
    (hm2 : ∀ k k', k ≠ k' → lam k (m k') = 1) :
    (∀ k, n (m k) = Multiplicative.ofAdd 1 ∨ n (m k) = Multiplicative.ofAdd (-1)) ∧
    (∃ b : Module.Basis (κ ⊕ Fin q) ℤ HF, ∀ s, b s =
      Sum.elim (fun s => cls (x (Fin.last q) s)) (fun k => cls (d k.castSucc)) s) ∧
    (Subgroup.closure (Set.range fun k => Abelianization.of (m k)) = ⊤ →
      ∀ {r : ℕ} (xa : Fin r → ι) (b : Module.Basis (Fin r) ℤ HF),
        (∀ i, b i = cls (xa i)) →
        Function.Bijective fun (h : Additive (Abelianization Γ)) (i : Fin r) => ℓ h (xa i)) := by
  classical
  let xs : Fin (q + 1) → κ → HF := fun k s => cls (x k s)
  let ds : Fin (q + 1) → HF := fun k => cls (d k)
  let ℓx : Fin (q + 1) → Additive (Abelianization Γ) →+ (κ → ℤ) := fun k =>
    AddMonoidHom.pi fun s => (Pi.evalAddMonoidHom (fun _ : ι => ℤ) (x k s)).comp ℓ
  have hJ' : ∀ k, IsUnit (J k).transpose.det := fun k => by
    rw [Matrix.det_transpose]
    exact hJ k
  have hJx' : ∀ k s s', ℓx k (Im (xs k s) - Ip (xs k s)) s' = (J k).transpose s' s := by
    intro k s s'
    show ℓ (Im (cls (x k s)) - Ip (cls (x k s))) (x k s') = _
    rw [map_sub, Pi.sub_apply, hm, hp]
    exact hJx k s s'
  have hpair : ∀ γ : Γ, ∃ Ψ : HF →+ ℤ, ∀ k, Ψ (ds k) = (lam k (j γ)).toAdd := by
    intro γ
    obtain ⟨Ψ, hΨ⟩ := hΨ γ
    exact ⟨Ψ, fun k => (hΨ _).trans (hlam k γ)⟩
  have hT1 : ∀ k, n (m k) = Multiplicative.ofAdd 1 ∨ n (m k) = Multiplicative.ofAdd (-1) :=
    fun k => apply_eq_ofAdd_one_or_neg_one_of_closure_eq_top n hn j hj Ip Im huniv (xs k) ds k
      (hgen k) hann (ℓx k) (J k).transpose (hJ' k) (hJx' k) lam hpair (m k) (hm1 k)
      (fun k' hk' => hm2 k' k hk')
  refine ⟨hT1, ?_, fun hmgen r xa b hb => ?_⟩
  · exact exists_basis_of_boundary_meridians n hn j hj Ip Im huniv (xs (Fin.last q)) ds
      (hgen _) hann (ℓx (Fin.last q)) (J _).transpose (hJ' _) (hJx' _) lam hpair m hm1 hm2
  · let ℓd : Additive (Abelianization Γ) →+ (Fin q → ℤ) := AddMonoidHom.pi fun k =>
      (Pi.evalAddMonoidHom (fun _ : ι => ℤ) (d k.castSucc)).comp ℓ
    let ℓa : Additive (Abelianization Γ) →+ (Fin r → ℤ) := AddMonoidHom.pi fun i =>
      (Pi.evalAddMonoidHom (fun _ : ι => ℤ) (xa i)).comp ℓ
    have hgen' : AddSubgroup.closure
        (Set.range (xs (Fin.last q)) ∪ Set.range (ds ∘ Fin.castSucc)) = ⊤ := by
      rw [← hgen (Fin.last q)]
      congr 2
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k.castSucc, (Fin.castSucc_lt_last k).ne, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.2 hk
        exact ⟨k', rfl⟩
    have hJd' : ∀ s, ℓd (Im (xs (Fin.last q) s) - Ip (xs (Fin.last q) s)) = 0 := by
      intro s
      funext k
      show ℓ (Im (cls (x (Fin.last q) s)) - Ip (cls (x (Fin.last q) s))) (d k.castSucc) = 0
      rw [map_sub, Pi.sub_apply, hm, hp, hJd, sub_self]
    have hbij := bijective_linking_of_boundary_meridians n hn j hj Ip Im huniv
      (xs (Fin.last q)) (ds ∘ Fin.castSucc) hgen' (fun k => hann _) (ℓx (Fin.last q)) ℓd
      (J (Fin.last q)).transpose (hJ' _) (hJx' _) hJd' m hT1 hmgen
      (fun k => lam k.castSucc) (fun k γ => hlam k.castSucc γ)
      (fun k k' hk => hm2 k.castSucc k' hk.symm) (fun k => hm1 k.castSucc)
    have hcoord : ∀ (y : Additive (Abelianization Γ)) (s : ι),
        ℓ y s = ∑ i, b.repr (cls s) i * ℓ y (xa i) := by
      intro y s
      obtain ⟨γ, rfl⟩ : ∃ γ : Γ, y = Additive.ofMul (Abelianization.of γ) := by
        obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
        exact ⟨γ, rfl⟩
      obtain ⟨Ψ, hΨ⟩ := hΨ γ
      rw [← hΨ s]
      have h1 := congrArg Ψ (b.sum_repr (cls s))
      rw [map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, smul_eq_mul, hb i, hΨ]
    exact bijective_of_bijective_prod b ℓa (xs (Fin.last q)) (ds ∘ Fin.castSucc) hgen'
      (ℓx (Fin.last q)) ℓd (fun y s => hcoord y _) (fun y k => hcoord y _) hbij

end Alexander
