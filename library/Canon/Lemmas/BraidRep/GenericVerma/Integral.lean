import Canon.Lemmas.BraidRep.GenericVerma.Action
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The highest weight spaces over the Laurent polynomials

Over any commutative ring let `E` act on the `n`-th tensor power of the free module with basis
`v_0, v_1, …` by the coproduct sum of `1 ⊗ ⋯ ⊗ 1 ⊗ E ⊗ K ⊗ ⋯ ⊗ K`, where `E` lowers the index and
`K` multiplies every `v_j` by a unit.  A vector that `E` kills is then determined by its
coordinates at the `v_0 ⊗ v_β`, and these can be prescribed
(`QuantumGroup.GenericVerma.eq_of_lower_eq_zero`, `exists_lower_eq_zero`).

## Main results

* `QuantumGroup.GenericVerma.free_highest`, `finrank_highest`: the highest weight space `W_{n,l}` is
  a free module over `ℤ[q^{±1}, s^{±1}]`, of rank `binom(n + l - 2, l)`.
* `QuantumGroup.GenericVerma.highestBaseChange_eq`: its extension of scalars to a field, the span of
  its image, is the space of the vectors `l` steps below the top that `E` kills.
* `QuantumGroup.GenericVerma.exists_tensorEquiv_highestBaseChange`: that space is the tensor product
  of `W_{n,l}` with the field.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace GenericVerma

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

variable (R) in
/-- The basis of pure tensors of the tensor power of the free module with basis `v_0, v_1, …`. -/
def tensorBasis (n : ℕ) : Module.Basis (Fin n → ℕ) R (⨂[R]^n (ℕ →₀ R)) :=
  Basis.piTensorProduct fun _ => Finsupp.basisSingleOne

/-- The values of the basis of pure tensors. -/
theorem tensorBasis_apply (n : ℕ) (j : Fin n → ℕ) :
    tensorBasis R n j = PiTensorProduct.tprod R fun i => Finsupp.single (j i) (1 : R) := by
  simp [tensorBasis]

/-- The coproduct sum on a pure tensor of vectors `f i` that `K` multiplies by `c i` and `E` lowers
with the coefficients `e i`. -/
theorem sum_tprod_family {E K : Module.End R (ℕ →₀ R)} {f : ℕ → ℕ →₀ R} {e c : ℕ → R}
    (hE : ∀ i, E (f i) = e i • f (i - 1)) (hK : ∀ i, K (f i) = c i • f i) (n : ℕ)
    (j : Fin n → ℕ) :
    ∑ l : Fin n, PiTensorProduct.tprod R (fun m =>
        (if m < l then (1 : Module.End R (ℕ →₀ R)) else if m = l then E else K) (f (j m))) =
      ∑ l : Fin n, (e (j l) * ∏ m ∈ Finset.Ioi l, c (j m)) •
        PiTensorProduct.tprod R fun m => f (Function.update j l (j l - 1) m) := by
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : (fun m => (if m < l then (1 : Module.End R (ℕ →₀ R))
      else if m = l then E else K) (f (j m))) =
      fun m => (if m < l then (1 : R) else if m = l then e (j m) else c (j m)) •
        f (Function.update j l (j l - 1) m) := by
    funext m
    by_cases h1 : m < l
    · simp [h1, Function.update_of_ne h1.ne]
    · by_cases h2 : m = l
      · subst h2
        simp [hE]
      · simp [h1, h2, hK]
  rw [h, MultilinearMap.map_smul_univ]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), if_neg (lt_irrefl l), if_pos rfl]
  congr 1
  refine Finset.prod_congr_of_eq_on_inter (fun m hm hm' => ?_) (fun m hm hm' => ?_) ?_
  · rw [Finset.mem_erase] at hm
    rw [Finset.mem_Ioi] at hm'
    rw [if_pos (lt_of_le_of_ne (not_lt.1 hm') hm.1)]
  · exact absurd (Finset.mem_erase.2 ⟨(Finset.mem_Ioi.1 hm).ne', Finset.mem_univ m⟩) hm'
  · intro m hm hm'
    rw [Finset.mem_Ioi] at hm'
    rw [if_neg hm'.not_gt, if_neg hm'.ne']

variable {n : ℕ} {c : ℕ → R} {T : Module.End R (⨂[R]^n (ℕ →₀ R))}

/-- The coordinates of the image under the coproduct sum of `E`. -/
theorem repr_lower
    (hT : ∀ α, T (tensorBasis R n α) = ∑ l, ((if α l = 0 then 0 else 1) *
      ∏ m ∈ Finset.Ioi l, c (α m)) • tensorBasis R n (Function.update α l (α l - 1)))
    (x : ⨂[R]^n (ℕ →₀ R)) (γ : Fin n → ℕ) :
    (tensorBasis R n).repr (T x) γ = ∑ l, (∏ m ∈ Finset.Ioi l, c (γ m)) *
      (tensorBasis R n).repr x (Function.update γ l (γ l + 1)) := by
  have h : (Finsupp.lapply γ ∘ₗ (tensorBasis R n).repr.toLinearMap) ∘ₗ T =
      ∑ l, (∏ m ∈ Finset.Ioi l, c (γ m)) •
        (Finsupp.lapply (Function.update γ l (γ l + 1)) ∘ₗ
          (tensorBasis R n).repr.toLinearMap) := by
    refine (tensorBasis R n).ext fun α => ?_
    simp only [LinearMap.comp_apply, hT, map_sum, map_smul, LinearEquiv.coe_coe,
      Module.Basis.repr_self, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lapply_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : α = Function.update γ l (γ l + 1)
    · have hl : α l = γ l + 1 := by simp [h]
      have hm : ∀ m ∈ Finset.Ioi l, c (α m) = c (γ m) := fun m hm => by
        rw [h, Function.update_of_ne (Finset.mem_Ioi.1 hm).ne']
      rw [if_neg (by omega), one_mul, Finset.prod_congr rfl hm, hl, Nat.add_sub_cancel, ← h,
        Finsupp.single_eq_same, show Function.update α l (γ l) = γ by simp [h],
        Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), mul_zero]
      by_cases hl : α l = 0
      · simp [hl]
      · rw [Finsupp.single_eq_of_ne, mul_zero]
        rintro rfl
        refine h ?_
        simp only [Function.update_self, Function.update_idem]
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hl), Function.update_eq_self]
  simpa using LinearMap.congr_fun h x

/-- On `n + 1` factors, the coordinates of the image under the coproduct sum of `E`, with the first
factor apart. -/
theorem repr_lower_cons {T : Module.End R (⨂[R]^(n + 1) (ℕ →₀ R))}
    (hT : ∀ α, T (tensorBasis R (n + 1) α) = ∑ l, ((if α l = 0 then 0 else 1) *
      ∏ m ∈ Finset.Ioi l, c (α m)) • tensorBasis R (n + 1) (Function.update α l (α l - 1)))
    (x : ⨂[R]^(n + 1) (ℕ →₀ R)) (a : ℕ) (β : Fin n → ℕ) :
    (tensorBasis R (n + 1)).repr (T x) (Fin.cons a β) =
      (∏ m, c (β m)) * (tensorBasis R (n + 1)).repr x (Fin.cons (a + 1) β) +
        ∑ l, (∏ m ∈ Finset.Ioi l, c (β m)) *
          (tensorBasis R (n + 1)).repr x (Fin.cons a (Function.update β l (β l + 1))) := by
  rw [repr_lower hT, Fin.sum_univ_succ]
  simp only [Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.update_cons_zero, Fin.cons_update]

variable {c : ℕ → Rˣ} {T : Module.End R (⨂[R]^(n + 1) (ℕ →₀ R))}

/-- A vector that `E` kills is determined by its coordinates at the `v_0 ⊗ v_β`. -/
theorem eq_of_lower_eq_zero
    (hT : ∀ α, T (tensorBasis R (n + 1) α) = ∑ l, ((if α l = 0 then 0 else 1) *
      ∏ m ∈ Finset.Ioi l, (c (α m) : R)) • tensorBasis R (n + 1) (Function.update α l (α l - 1)))
    {x y : ⨂[R]^(n + 1) (ℕ →₀ R)} (hx : T x = 0) (hy : T y = 0)
    (h : ∀ β, (tensorBasis R (n + 1)).repr x (Fin.cons 0 β) =
      (tensorBasis R (n + 1)).repr y (Fin.cons 0 β)) : x = y := by
  refine (tensorBasis R (n + 1)).repr.injective (Finsupp.ext fun α => ?_)
  rw [← Fin.cons_self_tail α]
  generalize Fin.tail α = β
  induction α 0 generalizing β with
  | zero => exact h β
  | succ a ih =>
    have e := repr_lower_cons (c := fun i => (c i : R)) hT x a β
    rw [hx, ← hy, repr_lower_cons (c := fun i => (c i : R)) hT y a β] at e
    simp only [ih, add_left_inj] at e
    have hu : IsUnit (∏ m, (c (β m) : R)) := ⟨∏ m, c (β m), Units.coe_prod _ _⟩
    exact (hu.mul_left_cancel e).symm

/-- The coordinates at the `v_0 ⊗ v_β` of a vector that `E` kills can be prescribed, and such a
vector with one coordinate `1` there, at `v_0 ⊗ v_β`, lies `∑ β` steps below the top. -/
theorem exists_lower_eq_zero
    (hT : ∀ α, T (tensorBasis R (n + 1) α) = ∑ l, ((if α l = 0 then 0 else 1) *
      ∏ m ∈ Finset.Ioi l, (c (α m) : R)) • tensorBasis R (n + 1) (Function.update α l (α l - 1)))
    (β : Fin n → ℕ) :
    ∃ x, T x = 0 ∧ (∀ α, (tensorBasis R (n + 1)).repr x α ≠ 0 → ∑ i, α i = ∑ i, β i) ∧
      ∀ γ, (tensorBasis R (n + 1)).repr x (Fin.cons 0 γ) = if γ = β then 1 else 0 := by
  let f : ℕ → (Fin n → ℕ) → R := fun a => Nat.rec (fun γ => if γ = β then 1 else 0)
    (fun _ g γ => -(((∏ m, c (γ m))⁻¹ : Rˣ) : R) * ∑ l, (∏ m ∈ Finset.Ioi l, (c (γ m) : R)) *
      g (Function.update γ l (γ l + 1))) a
  have hf : ∀ a γ, f (a + 1) γ = -(((∏ m, c (γ m))⁻¹ : Rˣ) : R) *
      ∑ l, (∏ m ∈ Finset.Ioi l, (c (γ m) : R)) * f a (Function.update γ l (γ l + 1)) :=
    fun _ _ => rfl
  have hsum : ∀ a γ, f a γ ≠ 0 → a + ∑ i, γ i = ∑ i, β i := by
    intro a
    induction a with
    | zero =>
      intro γ h
      have : γ = β := by
        by_contra hne
        exact h (if_neg hne)
      rw [this, zero_add]
    | succ a ih =>
      intro γ h
      rw [hf] at h
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
      have := ih _ (right_ne_zero_of_mul hl)
      rw [Finset.sum_update_of_mem (Finset.mem_univ l), ← Finset.erase_eq] at this
      rw [← this, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
      omega
  have hfin : {α : Fin (n + 1) → ℕ | ∑ i, α i = ∑ i, β i}.Finite :=
    Set.finite_coe_iff.1 (Finite.of_equiv _ (Sym.equivNatSumOfFintype (Fin (n + 1)) (∑ i, β i)))
  have hsupp : ∀ α : Fin (n + 1) → ℕ, f (α 0) (Fin.tail α) ≠ 0 → α ∈ hfin.toFinset := by
    intro α h
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Fin.sum_univ_succ, ← hsum _ _ h]
    rfl
  let x := (tensorBasis R (n + 1)).repr.symm
    (Finsupp.onFinset hfin.toFinset (fun α => f (α 0) (Fin.tail α)) hsupp)
  have hx : ∀ α, (tensorBasis R (n + 1)).repr x α = f (α 0) (Fin.tail α) := fun α => by
    simp [x]
  refine ⟨x, (tensorBasis R (n + 1)).repr.injective (Finsupp.ext fun α => ?_), fun α h => ?_,
    fun γ => ?_⟩
  · rw [← Fin.cons_self_tail α, repr_lower_cons (c := fun i => (c i : R)) hT]
    simp only [hx, Fin.cons_zero, Fin.tail_cons, hf, map_zero, Finsupp.zero_apply]
    have hu : (∏ m, (c (Fin.tail α m) : R)) * (((∏ m, c (Fin.tail α m))⁻¹ : Rˣ) : R) = 1 := by
      rw [← Units.coe_prod]
      exact Units.mul_inv _
    rw [neg_mul, mul_neg, ← mul_assoc, hu, one_mul, neg_add_cancel]
  · rw [hx] at h
    simpa using hsupp α h
  · rw [hx, Fin.cons_zero, Fin.tail_cons]
    rfl

/-- **The highest weight vectors form a free module.**  The vectors `l` steps below the top that `E`
kills have a basis indexed by the multi-indices of sum `l` on one factor less. -/
theorem nonempty_basis_lower
    (hT : ∀ α, T (tensorBasis R (n + 1) α) = ∑ l, ((if α l = 0 then 0 else 1) *
      ∏ m ∈ Finset.Ioi l, (c (α m) : R)) • tensorBasis R (n + 1) (Function.update α l (α l - 1)))
    (l : ℕ) :
    Nonempty (Module.Basis {β : Fin n → ℕ // ∑ i, β i = l} R
      ↥(Submodule.span R (tensorBasis R (n + 1) '' {α | ∑ i, α i = l}) ⊓ LinearMap.ker T)) := by
  let _ : Fintype {β : Fin n → ℕ // ∑ i, β i = l} :=
    Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin n) l)
  set W := Submodule.span R (tensorBasis R (n + 1) '' {α | ∑ i, α i = l}) ⊓ LinearMap.ker T with hW
  have hmem : ∀ x, x ∈ W ↔
      (∀ α, (tensorBasis R (n + 1)).repr x α ≠ 0 → ∑ i, α i = l) ∧ T x = 0 := by
    intro x
    rw [hW, Submodule.mem_inf, Module.Basis.mem_span_image, LinearMap.mem_ker]
    simp [Set.subset_def]
  let lead : W →ₗ[R] ({β : Fin n → ℕ // ∑ i, β i = l} → R) := LinearMap.pi fun β =>
    Finsupp.lapply (Fin.cons 0 β.1 : Fin (n + 1) → ℕ) ∘ₗ
      (tensorBasis R (n + 1)).repr.toLinearMap ∘ₗ W.subtype
  have hlead : ∀ x β, lead x β = (tensorBasis R (n + 1)).repr x.1 (Fin.cons 0 β.1) :=
    fun _ _ => rfl
  refine ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective lead ⟨fun x y h => ?_, fun f => ?_⟩)⟩
  · obtain ⟨hx, hx0⟩ := (hmem x.1).1 x.2
    obtain ⟨hy, hy0⟩ := (hmem y.1).1 y.2
    refine Subtype.ext (eq_of_lower_eq_zero hT hx0 hy0 fun β => ?_)
    by_cases hβ : ∑ i, β i = l
    · exact congrFun h ⟨β, hβ⟩
    · have hne : ∑ i, (Fin.cons 0 β : Fin (n + 1) → ℕ) i ≠ l := by
        simpa [Fin.sum_univ_succ] using hβ
      rw [not_not.1 fun h0 => hne (hx _ h0), not_not.1 fun h0 => hne (hy _ h0)]
  · choose w hw0 hw hw1 using exists_lower_eq_zero hT
    refine ⟨∑ β, f β • ⟨w β.1, (hmem _).2 ⟨fun α h => (hw _ α h).trans β.2, hw0 _⟩⟩,
      funext fun γ => ?_⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single γ]
    · simp [hlead, hw1]
    · intro β _ hβ
      simp [hlead, hw1, Subtype.val_injective.ne hβ.symm]
    · simp

/-- The number of multi-indices of sum `l`, as a rank. -/
theorem finrank_eq_choose [StrongRankCondition R] {M : Type*} [AddCommMonoid M] [Module R M]
    {l : ℕ} (b : Module.Basis {β : Fin n → ℕ // ∑ i, β i = l} R M) :
    Module.finrank R M = (n + 1 + l - 2).choose l := by
  let _ : Fintype {β : Fin n → ℕ // ∑ i, β i = l} :=
    Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin n) l)
  rw [Module.finrank_eq_card_basis b, ← Fintype.card_congr (Sym.equivNatSumOfFintype (Fin n) l),
    Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

section BaseChange

variable {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ}
  {T : Module.End R (⨂[R]^n (ℕ →₀ R))} {T' : Module.End S (⨂[S]^n (ℕ →₀ S))}

/-- The coproduct sum of `E` is compatible with extension of scalars along a homomorphism of
rings. -/
theorem lower_map
    (hT : ∀ α, T (tensorBasis R n α) = ∑ l, ((if α l = 0 then 0 else 1) *
      ∏ m ∈ Finset.Ioi l, (c (α m) : R)) • tensorBasis R n (Function.update α l (α l - 1)))
    (hT' : ∀ α, T' (tensorBasis S n α) = ∑ l, ((if α l = 0 then 0 else 1) *
      ∏ m ∈ Finset.Ioi l, φ (c (α m))) • tensorBasis S n (Function.update α l (α l - 1)))
    (ι : (⨂[R]^n (ℕ →₀ R)) →ₛₗ[φ] (⨂[S]^n (ℕ →₀ S)))
    (hι : ∀ x α, (tensorBasis S n).repr (ι x) α = φ ((tensorBasis R n).repr x α))
    (x : ⨂[R]^n (ℕ →₀ R)) : T' (ι x) = ι (T x) :=
  (tensorBasis S n).repr.injective (Finsupp.ext fun γ => by
    rw [repr_lower (c := fun i => φ (c i)) hT', hι, repr_lower (c := fun i => (c i : R)) hT]
    simp [hι])

/-- **Extension of scalars.**  Along a homomorphism of rings the vectors `l` steps below the top
that `E` kills over the first ring span those over the second. -/
theorem span_image_lower
    (hT : ∀ α, T (tensorBasis R n α) = ∑ l, ((if α l = 0 then 0 else 1) *
      ∏ m ∈ Finset.Ioi l, (c (α m) : R)) • tensorBasis R n (Function.update α l (α l - 1)))
    (hT' : ∀ α, T' (tensorBasis S n α) = ∑ l, ((if α l = 0 then 0 else 1) *
      ∏ m ∈ Finset.Ioi l, φ (c (α m))) • tensorBasis S n (Function.update α l (α l - 1)))
    (ι : (⨂[R]^n (ℕ →₀ R)) →ₛₗ[φ] (⨂[S]^n (ℕ →₀ S)))
    (hι : ∀ x α, (tensorBasis S n).repr (ι x) α = φ ((tensorBasis R n).repr x α)) (l : ℕ) :
    Submodule.span S (ι '' (Submodule.span R (tensorBasis R n '' {α | ∑ i, α i = l}) ⊓
        LinearMap.ker T : Submodule R (⨂[R]^n (ℕ →₀ R)))) =
      Submodule.span S (tensorBasis S n '' {α | ∑ i, α i = l}) ⊓ LinearMap.ker T' := by
  have hR : ∀ x, x ∈ Submodule.span R (tensorBasis R n '' {α | ∑ i, α i = l}) ↔
      ∀ α, (tensorBasis R n).repr x α ≠ 0 → ∑ i, α i = l := fun x => by
    rw [Module.Basis.mem_span_image]
    simp [Set.subset_def]
  have hS : ∀ x, x ∈ Submodule.span S (tensorBasis S n '' {α | ∑ i, α i = l}) ↔
      ∀ α, (tensorBasis S n).repr x α ≠ 0 → ∑ i, α i = l := fun x => by
    rw [Module.Basis.mem_span_image]
    simp [Set.subset_def]
  have hcomm := lower_map φ hT hT' ι hι
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine ⟨(hS _).2 fun α h => (hR x).1 hx α fun h0 => h ?_, ?_⟩
    · rw [hι, h0, map_zero]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, hcomm, (LinearMap.mem_ker.1 hx0 : T x = 0), map_zero]
  · obtain ⟨hx, hx0⟩ := hx
    have hx0' : T' x = 0 := hx0
    have hιe : ∀ α, ι (tensorBasis R n α) = tensorBasis S n α := fun α =>
      (tensorBasis S n).repr.injective (Finsupp.ext fun γ => by
        rw [hι, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
          Finsupp.single_apply, apply_ite φ, map_one, map_zero])
    rcases n with _ | n
    · refine Submodule.span_mono ?_ hx
      rintro _ ⟨α, hα, rfl⟩
      exact ⟨_, ⟨Submodule.subset_span ⟨α, hα, rfl⟩, by simp [hT]⟩, hιe α⟩
    · let _ : Fintype {β : Fin n → ℕ // ∑ i, β i = l} :=
        Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin n) l)
      choose w hw0 hw hw1 using exists_lower_eq_zero hT
      have e : x = ∑ β : {β : Fin n → ℕ // ∑ i, β i = l},
          (tensorBasis S (n + 1)).repr x (Fin.cons 0 β.1) • ι (w β.1) := by
        refine eq_of_lower_eq_zero (c := fun i => Units.map φ.toMonoidHom (c i)) hT' hx0' ?_
          fun γ => ?_
        · simp [hcomm, hw0]
        · rw [map_sum, Finsupp.finsetSum_apply]
          simp only [map_smul, Finsupp.smul_apply, hι, hw1, smul_eq_mul]
          by_cases hγ : ∑ i, γ i = l
          · rw [Finset.sum_eq_single ⟨γ, hγ⟩]
            · simp
            · intro β _ hβ
              rw [if_neg fun h => hβ (Subtype.ext h.symm), map_zero, mul_zero]
            · simp
          · rw [Finset.sum_eq_zero fun β _ => ?_]
            · refine not_not.1 fun h => hγ ?_
              simpa [Fin.sum_univ_succ] using (hS x).1 hx _ h
            · have h : γ ≠ β.1 := fun h => hγ (h ▸ β.2)
              rw [if_neg h, map_zero, mul_zero]
      rw [e]
      exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, ⟨(hR _).2 fun α h => (hw _ α h).trans β.2, hw0 _⟩, rfl⟩)

end BaseChange

end Ring

/-- The unit `s q^(-2i)` of the ring of Laurent polynomials, by which `K` multiplies `v_i`. -/
def laurentWeight (i : ℕ) : Laurentˣ :=
  Units.map (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)))
    (toUnits (Multiplicative.ofAdd (-2 * (i : ℤ), 1)))

/-- Over the Laurent polynomials, `E` on a vector of the basis of pure tensors. -/
theorem laurentE_tensorBasis (n : ℕ) (α : Fin n → ℕ) :
    laurentE n (tensorBasis Laurent n α) = ∑ l, ((if α l = 0 then 0 else 1) *
      ∏ m ∈ Finset.Ioi l, (laurentWeight (α m) : Laurent)) •
        tensorBasis Laurent n (Function.update α l (α l - 1)) := by
  simp only [tensorBasis_apply, laurentE, LinearMap.sum_apply, PiTensorProduct.map_tprod]
  refine sum_tprod_family (f := fun i => Finsupp.single i (1 : Laurent))
    (e := fun i => if i = 0 then 0 else 1) (c := fun i => (laurentWeight i : Laurent))
    (fun i => ?_) (fun i => ?_) n α
  · rw [Finsupp.linearCombination_single, one_smul]
    split_ifs <;> simp
  · rw [Finsupp.linearCombination_single, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

/-- The highest weight space in terms of the basis of pure tensors. -/
theorem highest_eq (n l : ℕ) :
    highest n l = Submodule.span Laurent (tensorBasis Laurent n '' {α | ∑ i, α i = l}) ⊓
      LinearMap.ker (laurentE n) := by
  rw [highest]
  congr 3
  exact funext fun α => (tensorBasis_apply n α).symm

/-- The highest weight space has a basis indexed by the multi-indices of sum `l` on one factor
less. -/
theorem nonempty_basis_highest (n l : ℕ) :
    Nonempty (Module.Basis {β : Fin n → ℕ // ∑ i, β i = l} Laurent (highest (n + 1) l)) := by
  rw [highest_eq]
  exact nonempty_basis_lower (laurentE_tensorBasis (n + 1)) l

/-- **Integrality of the highest weight spaces** (Jackson–Kerler): `W_{n,l}` is a free module over
the Laurent polynomials. -/
theorem free_highest {n : ℕ} (hn : 1 ≤ n) (l : ℕ) : Module.Free Laurent (highest n l) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b⟩ := nonempty_basis_highest n l
  exact Module.Free.of_basis b

/-- The rank of the highest weight space `W_{n,l}` over the Laurent polynomials. -/
theorem finrank_highest {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    Module.finrank Laurent (highest n l) = (n + l - 2).choose l := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b⟩ := nonempty_basis_highest n l
  exact finrank_eq_choose b

section Field

variable {k : Type*} [Field k] {q s : kˣ}

/-- The vectors `l` steps below the top in terms of the basis of pure tensors. -/
theorem level_eq_span (n l : ℕ) :
    level k n l = Submodule.span k (tensorBasis k n '' {α | ∑ i, α i = l}) := by
  rw [level]
  congr 2
  exact funext fun α => (tensorBasis_apply n α).symm

/-- `E` on a pure tensor of eigenvectors `f i` of `K` that it lowers with the coefficients
`e i`. -/
theorem powRep_E_family {f : ℕ → ℕ →₀ k} {e : ℕ → k}
    (hE : ∀ i, rep q s (Uq.E k q _ 0) (f i) = e i • f (i - 1))
    (hK : ∀ i, rep q s (Uq.K k q _ (Finsupp.single 0 1)) (f i) =
      ((s : k) * ((q⁻¹ : kˣ) : k) ^ (2 * i)) • f i) (n : ℕ) (j : Fin n → ℕ) :
    powRep q s n (Uq.E k q _ 0) (PiTensorProduct.tprod k fun m => f (j m)) =
      ∑ l : Fin n, (e (j l) *
          ∏ m ∈ Finset.Ioi l, ((s : k) * ((q⁻¹ : kˣ) : k) ^ (2 * j m))) •
        PiTensorProduct.tprod k fun m => f (Function.update j l (j l - 1) m) := by
  rw [powRep_E_tprod]
  exact sum_tprod_family hE hK n j

/-- A term of `E` on a vector of the tensor basis. -/
theorem powRep_E_tensorBasis (n : ℕ) (j : Fin n → ℕ) :
    powRep q s n (Uq.E k q _ 0) (tensorBasis k n j) =
      ∑ l : Fin n, ((if j l = 0 then 0 else 1) *
          ∏ m ∈ Finset.Ioi l, ((s : k) * ((q⁻¹ : kˣ) : k) ^ (2 * j m))) •
        tensorBasis k n (Function.update j l (j l - 1)) := by
  simp only [tensorBasis_apply]
  refine powRep_E_family (f := fun i => Finsupp.single i (1 : k))
    (e := fun i => if i = 0 then 0 else 1) (fun i => ?_) (rep_K_single q s) n j
  rcases i with _ | i
  · simp [rep_E_single_zero]
  · simp [rep_E_single_succ]

/-- The value of the unit `s q^(-2i)`. -/
theorem laurentEval_laurentWeight (i : ℕ) :
    LawrenceKrammer.laurentEval q s (laurentWeight i) =
      (s : k) * ((q⁻¹ : kˣ) : k) ^ (2 * i) := by
  rw [show (laurentWeight i : Laurent) = MonoidAlgebra.single
    (Multiplicative.ofAdd (-2 * (i : ℤ), 1)) 1 from rfl, LawrenceKrammer.laurentEval_single,
    show (-2 * (i : ℤ)) = -((2 * i : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, ← inv_pow]
  simp [mul_comm]

/-- The coordinates of the image in the tensor power over a field. -/
theorem repr_evalPower (n : ℕ) (x : ⨂[Laurent]^n (ℕ →₀ Laurent)) (α : Fin n → ℕ) :
    (tensorBasis k n).repr (evalPower q s n x) α =
      LawrenceKrammer.laurentEval q s ((tensorBasis Laurent n).repr x α) := by
  simp [evalPower, tensorBasis]

variable (q s) in
/-- The map to the tensor power over a field carries `E` to `E`. -/
theorem powRep_E_evalPower (n : ℕ) (x : ⨂[Laurent]^n (ℕ →₀ Laurent)) :
    powRep q s n (Uq.E k q _ 0) (evalPower q s n x) = evalPower q s n (laurentE n x) := by
  refine lower_map (c := laurentWeight) (LawrenceKrammer.laurentEval q s) (laurentE_tensorBasis n)
    (fun α => ?_) (evalPower q s n) (repr_evalPower n) x
  simp only [laurentEval_laurentWeight]
  exact powRep_E_tensorBasis n α

variable (q s) in
/-- **The highest weight space over a field**: the extension of scalars of `W_{n,l}` consists of the
vectors `l` steps below the top that `E` kills, for all values of the parameters. -/
theorem highestBaseChange_eq (n l : ℕ) :
    highestBaseChange q s n l = level k n l ⊓ LinearMap.ker (powRep q s n (Uq.E k q _ 0)) := by
  rw [highestBaseChange, highest_eq, level_eq_span]
  refine span_image_lower (c := laurentWeight) (LawrenceKrammer.laurentEval q s)
    (laurentE_tensorBasis n) (fun α => ?_) (evalPower q s n) (repr_evalPower n) l
  simp only [laurentEval_laurentWeight]
  exact powRep_E_tensorBasis n α

variable (q s) in
/-- The highest weight space over a field has a basis indexed by the multi-indices of sum `l` on one
factor less. -/
theorem nonempty_basis_highestBaseChange (n l : ℕ) :
    Nonempty (Module.Basis {β : Fin n → ℕ // ∑ i, β i = l} k
      (highestBaseChange q s (n + 1) l)) := by
  rw [highestBaseChange_eq, level_eq_span]
  exact nonempty_basis_lower (c := fun i => s * q⁻¹ ^ (2 * i))
    (fun α => by simpa using powRep_E_tensorBasis (q := q) (s := s) (n + 1) α) l

/-- The dimension of the highest weight space over a field, whatever the parameters. -/
theorem finrank_highestBaseChange {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    Module.finrank k (highestBaseChange q s n l) = (n + l - 2).choose l := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b⟩ := nonempty_basis_highestBaseChange q s n l
  exact finrank_eq_choose b

variable (q s) in
/-- **Extension of scalars, as a tensor product**: if the Laurent polynomials act on the field by
their values at `q` and `s`, the map `c ⊗ w ↦ c w` is an isomorphism from the tensor product of
`W_{n,l}` with the field onto the highest weight space over the field. -/
theorem exists_tensorEquiv_highestBaseChange [A : Algebra Laurent k]
    (hA : algebraMap Laurent k = LawrenceKrammer.laurentEval q s) {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    ∃ f : k ⊗[Laurent] highest n l ≃ₗ[k] highestBaseChange q s n l,
      ∀ w : highest n l, (f (1 ⊗ₜ[Laurent] w) : ⨂[k]^n (ℕ →₀ k)) = evalPower q s n w := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain rfl : A = (LawrenceKrammer.laurentEval q s).toAlgebra :=
    Algebra.algebra_ext _ _ (RingHom.congr_fun hA)
  let _ : Algebra Laurent k := (LawrenceKrammer.laurentEval q s).toAlgebra
  let _ : Module Laurent (highestBaseChange q s (n + 1) l) :=
    Module.compHom _ (LawrenceKrammer.laurentEval q s)
  have : IsScalarTower Laurent k (highestBaseChange q s (n + 1) l) :=
    ⟨fun a b x => by
      rw [Algebra.smul_def, mul_smul]
      rfl⟩
  let g : highest (n + 1) l →ₗ[Laurent] highestBaseChange q s (n + 1) l :=
    { toFun := fun w => ⟨evalPower q s (n + 1) w, Submodule.subset_span ⟨w, w.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add (evalPower q s (n + 1)) x.1 y.1)
      map_smul' := fun a x => Subtype.ext (map_smulₛₗ (evalPower q s (n + 1)) a x.1) }
  have hg : ∀ w, (LinearMap.liftBaseChange k g (1 ⊗ₜ[Laurent] w) : ⨂[k]^(n + 1) (ℕ →₀ k)) =
      evalPower q s (n + 1) w := fun w => by
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  have hsurj : Function.Surjective (LinearMap.liftBaseChange k g) := by
    rintro ⟨x, hx⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact ⟨1 ⊗ₜ[Laurent] ⟨w, hw⟩, Subtype.ext (hg _)⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy hx' hy' =>
      obtain ⟨a, ha⟩ := hx'
      obtain ⟨b, hb⟩ := hy'
      exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
    | smul c x hx hx' =>
      obtain ⟨a, ha⟩ := hx'
      exact ⟨c • a, by rw [map_smul, ha]; rfl⟩
  obtain ⟨b⟩ := nonempty_basis_highest n l
  obtain ⟨b'⟩ := nonempty_basis_highestBaseChange q s n l
  have : Finite {β : Fin n → ℕ // ∑ i, β i = l} :=
    Finite.of_equiv _ (Sym.equivNatSumOfFintype (Fin n) l)
  let e := b'.equiv (b.baseChange k) (Equiv.refl _)
  have : Module.Finite k (k ⊗[Laurent] highest (n + 1) l) := Module.Finite.of_basis (b.baseChange k)
  have hinj : Function.Injective (e ∘ LinearMap.liftBaseChange k g) :=
    OrzechProperty.injective_of_surjective_endomorphism
      (e.toLinearMap ∘ₗ LinearMap.liftBaseChange k g) (e.surjective.comp hsurj)
  exact ⟨LinearEquiv.ofBijective _ ⟨hinj.of_comp, hsurj⟩, hg⟩

variable (q s) in
/-- The extension of scalars as a tensor product, with the algebra structure written out. -/
theorem exists_equiv_highestBaseChange {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    letI : Algebra Laurent k := (LawrenceKrammer.laurentEval q s).toAlgebra
    ∃ f : k ⊗[Laurent] highest n l ≃ₗ[k] highestBaseChange q s n l,
      ∀ w : highest n l, (f (1 ⊗ₜ[Laurent] w) : ⨂[k]^n (ℕ →₀ k)) = evalPower q s n w :=
  letI : Algebra Laurent k := (LawrenceKrammer.laurentEval q s).toAlgebra
  exists_tensorEquiv_highestBaseChange q s rfl hn l

end Field

end

end GenericVerma

end QuantumGroup
