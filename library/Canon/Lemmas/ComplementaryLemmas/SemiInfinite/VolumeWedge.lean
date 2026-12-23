import Canon.ClassicalLanglands.LieRinehartDeRham
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Forms on a subspace of finite codimension

Let `A` be a subspace of `B` with a quotient `Q` of finite dimension `d`, and `v` a volume form on
`Q`. A `p`-form on `A` times `v` is a `(d + p)`-form on `B`.

## Main definitions

* `ComplementaryLemmas.SemiInfinite.volumeWedge`: that product.

## Main results

* `ComplementaryLemmas.SemiInfinite.volumeWedge_append`: its values on tuples that end in `A`.
* `ComplementaryLemmas.SemiInfinite.ext_append`: a form on `B` is determined by these values.
-/

open scoped TensorProduct

namespace ComplementaryLemmas.SemiInfinite

section Tuples

variable {α : Type*} {d q : ℕ}

/-- Joining two tuples, the second of which begins with `x`, inserts `x` between them. -/
theorem append_vecCons (b : Fin d → α) (x : α) (a : Fin q → α) :
    Fin.append b (Matrix.vecCons x a) =
      Fin.insertNth (n := d + q) (α := fun _ => α) (Fin.natAdd d (0 : Fin (q + 1))) x
        (Fin.append b a) := by
  refine Fin.eq_insertNth_iff.2 ⟨Fin.append_right b (Matrix.vecCons x a) 0, ?_⟩
  funext k
  rw [Fin.removeNth_apply]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [Fin.append_left]
    refine (congrArg (Fin.append b (Matrix.vecCons x a)) ?_).trans (Fin.append_left _ _ i)
    refine Fin.succAbove_of_castSucc_lt _ _ ?_
    simp [Fin.lt_def]
  · rw [Fin.append_right]
    refine (congrArg (Fin.append b (Matrix.vecCons x a)) ?_).trans (Fin.append_right _ _ j.succ)
    refine Fin.succAbove_of_le_castSucc _ _ ?_
    simp [Fin.le_def]

end Tuples

variable {k A B Q M : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup Q] [Module k Q] [AddCommGroup M] [Module k M] {ι : A →ₗ[k] B} {π : B →ₗ[k] Q}
  {d : ℕ}

/-- Moving the first argument of a form past `d` others. -/
theorem map_vecCons_append {q : ℕ} (τ : B [⋀^Fin (d + (q + 1))]→ₗ[k] M) (b : Fin d → B) (x : B)
    (a : Fin q → B) : AlternatingMap.curryLeft (n := d + q) τ x (Fin.append b a) =
      (-1 : ℤ) ^ d • τ (Fin.append b (Matrix.vecCons x a)) := by
  rw [append_vecCons]
  exact (AlternatingMap.neg_one_pow_smul_map_insertNth (n := d + q) τ
    (Fin.natAdd d (0 : Fin (q + 1))) x (Fin.append b a)).symm

/-- A form of degree greater than the codimension of `A` vanishes if its contractions with `A`
do. -/
theorem eq_zero_of_contractions [FiniteDimensional k Q] (h : LinearMap.ker π ≤ LinearMap.range ι)
    {n : ℕ} (hn : Module.finrank k Q ≤ n) {τ : B [⋀^Fin (n + 1)]→ₗ[k] M}
    (hτ : ∀ x, τ.curryLeft (ι x) = 0) : τ = 0 := by
  ext v
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.1
    fun h : LinearIndependent k (π ∘ v) => absurd h.fintype_card_le_finrank (by simpa using hn)
  obtain ⟨x, hx⟩ := h (show ∑ i, c i • v i ∈ LinearMap.ker π by
    simpa [LinearMap.mem_ker] using hc)
  have h1 : τ (Function.update v j (∑ i, c i • v i)) = 0 := by
    rw [← hx]
    exact AlternatingMap.eq_zero_of_curryLeft_eq_zero (hτ x) (Function.update_self j _ v)
  rw [AlternatingMap.map_update_sum, Finset.sum_eq_single j (fun i _ hi => by
    rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hi.symm, smul_zero])
    fun h => (h (Finset.mem_univ j)).elim, AlternatingMap.map_update_smul,
    Function.update_eq_self] at h1
  exact (smul_eq_zero.1 h1).resolve_left hj

/-- **Uniqueness**: a form on `B` whose degree is at least the codimension of `A` is determined by
its values on the tuples in which all but `d` arguments lie in `A`. -/
theorem ext_append [FiniteDimensional k Q] (h : LinearMap.ker π ≤ LinearMap.range ι)
    (hd : Module.finrank k Q = d) : ∀ {q : ℕ} {τ τ' : B [⋀^Fin (d + q)]→ₗ[k] M},
      (∀ b a, τ (Fin.append b (ι ∘ a)) = τ' (Fin.append b (ι ∘ a))) → τ = τ'
  | 0, τ, τ', H => by
    ext v
    have h1 := H v Fin.elim0
    rwa [show ι ∘ Fin.elim0 = Fin.elim0 from funext fun i => i.elim0, Fin.append_elim0] at h1
  | q + 1, τ, τ', H => by
    refine sub_eq_zero.1 (eq_zero_of_contractions (n := d + q) h (hd.le.trans le_self_add)
      fun x => ?_)
    rw [AlternatingMap.curryLeft_sub, LinearMap.sub_apply, sub_eq_zero]
    refine ext_append h hd fun b a => ?_
    rw [map_vecCons_append, map_vecCons_append, show Matrix.vecCons (ι x) (ι ∘ a) =
      ι ∘ Matrix.vecCons x a from (Fin.comp_cons _ _ _).symm, H]

variable (π) in
/-- The product of a volume form `v` on the quotient and a form on `A`, for a retraction `r` of `B`
onto `A`. -/
noncomputable def wedgeAlong (v : Q [⋀^Fin d]→ₗ[k] k) (r : B →ₗ[k] A) (p : ℕ) :
    (A [⋀^Fin p]→ₗ[k] M) →ₗ[k] B [⋀^Fin (d + p)]→ₗ[k] M :=
  (AlternatingMap.domDomCongrₗ k finSumFinEquiv).toLinearMap ∘ₗ
    LinearMap.compAlternatingMapₗ k (TensorProduct.lid k M).toLinearMap ∘ₗ
      AlternatingMap.domCoprod' ∘ₗ TensorProduct.mk k _ _ (v.compLinearMap π) ∘ₗ
        { toFun := fun w => w.compLinearMap r
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }

/-- The values of the product on tuples that end in `A`. -/
theorem wedgeAlong_append (v : Q [⋀^Fin d]→ₗ[k] k) {r : B →ₗ[k] A} (hr : ∀ x, r (ι x) = x)
    (h : ∀ x, π (ι x) = 0) {p : ℕ} (w : A [⋀^Fin p]→ₗ[k] M) (b : Fin d → B) (a : Fin p → A) :
    wedgeAlong π v r p w (Fin.append b (ι ∘ a)) = v (π ∘ b) • w a := by
  show TensorProduct.lid k M ((v.compLinearMap π).domCoprod (w.compLinearMap r)
    (Fin.append b (ι ∘ a) ∘ finSumFinEquiv)) = _
  rw [AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  refine (Finset.sum_eq_single (Quotient.mk'' 1 : Equiv.Perm.ModSumCongr (Fin d) (Fin p))
    (fun σ _ hσ => ?_) fun h => (h (Finset.mem_univ _)).elim).trans ?_
  · induction σ using Quotient.inductionOn' with | _ σ
    rw [AlternatingMap.domCoprod.summand_mk'']
    obtain ⟨i, m, hm⟩ : ∃ i m, σ (.inl i) = .inr m := by
      by_contra! h1
      refine hσ (QuotientGroup.eq.2 ?_)
      rw [mul_one]
      refine inv_mem (Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ?_)
      rintro _ ⟨i, rfl⟩
      cases h2 : σ (.inl i) with
      | inl m => exact Set.mem_range_self m
      | inr m => exact (h1 i m h2).elim
    have h1 : v (fun i => π (Fin.append b (ι ∘ a) (finSumFinEquiv (σ (.inl i))))) = 0 :=
      v.map_coord_zero i (by
        rw [hm]
        exact (congrArg π (Fin.append_right b (ι ∘ a) m)).trans (h _))
    show TensorProduct.lid k M (Equiv.Perm.sign σ •
      (v (fun i => π (Fin.append b (ι ∘ a) (finSumFinEquiv (σ (.inl i))))) ⊗ₜ[k] _)) = 0
    rw [h1, TensorProduct.zero_tmul, smul_zero, map_zero]
  · rw [AlternatingMap.domCoprod.summand_mk'']
    show TensorProduct.lid k M (Equiv.Perm.sign (1 : Equiv.Perm (Fin d ⊕ Fin p)) •
      (v (fun i => π (Fin.append b (ι ∘ a) (Fin.castAdd p i))) ⊗ₜ[k]
        w (fun i => r (Fin.append b (ι ∘ a) (Fin.natAdd d i))))) = _
    rw [Equiv.Perm.sign_one, one_smul, TensorProduct.lid_tmul]
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply, hr]
    rfl

variable (hι : Function.Injective ι) (hπ : Function.Exact ι π) (v : Q [⋀^Fin d]→ₗ[k] k)

variable (π) in
/-- **The product of a volume form on the quotient and a form on `A`**, as a form on `B`. -/
noncomputable def volumeWedge (p : ℕ) : (A [⋀^Fin p]→ₗ[k] M) →ₗ[k] B [⋀^Fin (d + p)]→ₗ[k] M :=
  wedgeAlong π v (ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)).choose p

include hπ in
/-- **The values of the product** on tuples that end in `A`. -/
theorem volumeWedge_append {p : ℕ} (w : A [⋀^Fin p]→ₗ[k] M) (b : Fin d → B) (a : Fin p → A) :
    volumeWedge π hι v p w (Fin.append b (ι ∘ a)) = v (π ∘ b) • w a :=
  wedgeAlong_append v (fun x => LinearMap.congr_fun (ι.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hι)).choose_spec x) (fun x => (hπ (ι x)).2 ⟨x, rfl⟩) w b a

include hπ in
/-- **The product is the only form with these values**, if `d` is the codimension of `A`. -/
theorem eq_volumeWedge [FiniteDimensional k Q] (hd : Module.finrank k Q = d) {p : ℕ}
    {w : A [⋀^Fin p]→ₗ[k] M} {τ : B [⋀^Fin (d + p)]→ₗ[k] M}
    (h : ∀ b a, τ (Fin.append b (ι ∘ a)) = v (π ∘ b) • w a) : τ = volumeWedge π hι v p w :=
  ext_append (ι := ι) (fun x hx => (hπ x).1 hx) hd fun b a =>
    (h b a).trans (volumeWedge_append hι hπ v w b a).symm

end ComplementaryLemmas.SemiInfinite
