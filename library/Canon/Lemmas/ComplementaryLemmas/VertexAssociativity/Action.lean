/-
The action of a vertex operator algebra on a module as an intertwining operator.
-/
import Canon.Algebra.Vertex.OperatorAlgebra.Basic.HLTensor
import Canon.Lemmas.ComplementaryLemmas.VertexAssociativity.Module

/-!
# The action of a vertex operator algebra on a module

Let `U` be a copy of the vertex operator algebra `A` among its modules. The fields of `A` on a
module `M` form an intertwining operator from `U` and `M` to `M`. It makes `M` a fusion product of
`U` and `M`, and the identity of `M` carries the iterates of such operators to their products.

## Main results

* `ComplementaryLemmas.VertexAssociativity.action`: the intertwining operator.
* `ComplementaryLemmas.VertexAssociativity.isAssociativityMap_action`: the identity as associativity map.
* `ComplementaryLemmas.VertexAssociativity.isFusionProduct_action`: the fusion product.
-/

open VertexOperator VertexOperatorAlgebra

noncomputable section

namespace ComplementaryLemmas.VertexAssociativity

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : VertexOperatorAlgebra V} {U : A.ModuleCat}
  {e : V ≃ₗ[ℂ] U.carrier} (he : IsHom A.Y U.Y e.toLinearMap) (M : A.ModuleCat)

open scoped Classical in
/-- The modes of the action: those of the fields at integers, and zero elsewhere. -/
def actionMode (e : V ≃ₗ[ℂ] U.carrier) (h : ℂ) : U.carrier →ₗ[ℂ] M.carrier →ₗ[ℂ] M.carrier :=
  if hh : ∃ n : ℤ, (n : ℂ) = h then
    LinearMap.proj (R := ℂ) (φ := fun _ : ℤ => Module.End ℂ M.carrier) hh.choose ∘ₗ ncoeff ∘ₗ M.Y ∘ₗ
      e.symm.toLinearMap
  else 0

/-- The modes of the action at integers. -/
theorem actionMode_intCast (n : ℤ) (x : U.carrier) (y : M.carrier) :
    actionMode M e n x y = ncoeff (M.Y (e.symm x)) n y := by
  have h : ∃ m : ℤ, (m : ℂ) = n := ⟨n, rfl⟩
  rw [actionMode, dif_pos h]
  change ncoeff (M.Y (e.symm x)) h.choose y = _
  rw [Int.cast_inj.1 h.choose_spec]

/-- The action has no other modes. -/
theorem actionMode_eq_zero {h : ℂ} (hh : ∀ n : ℤ, (n : ℂ) ≠ h) : actionMode M e h = 0 :=
  dif_neg fun ⟨n, hn⟩ => hh n hn

include he in
/-- The modes of the algebra on its copy. -/
theorem ncoeff_equiv (a : V) (n : ℤ) (x : V) :
    ncoeff (U.Y a) n (e x) = e (ncoeff (A.Y a) n x) :=
  (he a n x).symm

include he in
/-- The modes of the algebra on its copy. -/
theorem symm_ncoeff (a : V) (n : ℤ) (x : U.carrier) :
    e.symm (ncoeff (U.Y a) n x) = ncoeff (A.Y a) n (e.symm x) := by
  rw [LinearEquiv.symm_apply_eq, ← ncoeff_equiv he, e.apply_symm_apply]

/-- **The action** as an intertwining operator. -/
def action : IntertwiningOperator U M M where
  mode := actionMode M e
  mode_eq_zero h x y := by
    by_cases hh : ∃ n : ℤ, (n : ℂ) = h
    · obtain ⟨n, rfl⟩ := hh
      obtain ⟨N, hN⟩ := Local.exists_ncoeff_eq_zero (M.Y (e.symm x)) y
      refine ⟨(N - n).toNat, fun k hk => ?_⟩
      rw [← Int.cast_natCast, ← Int.cast_add, actionMode_intCast, hN _ (by omega)]
    · refine ⟨0, fun k _ => ?_⟩
      rw [actionMode_eq_zero M fun n hn => hh ⟨n - k, by push_cast; linear_combination hn⟩]
      rfl
  jacobi a x y m r h := by
    by_cases hh : ∃ n : ℤ, (n : ℂ) = h
    · obtain ⟨n, rfl⟩ := hh
      have h1 := M.jacobi a (e.symm x) y m r n
      simp only [← symm_ncoeff he, ← actionMode_intCast M (e := e)] at h1
      push_cast at h1
      exact h1
    · have h1 (p q : ℤ) (x : U.carrier) (y : M.carrier) : actionMode M e (p + h - q) x y = 0 := by
        rw [actionMode_eq_zero M fun n hn => hh ⟨n - p + q, by push_cast; linear_combination hn⟩]
        rfl
      have h2 (q : ℕ) : actionMode M e (h + q) x y = 0 := by
        simpa using h1 0 (-q) x y
      have h3 (q : ℕ) (y : M.carrier) : actionMode M e (h + r - q) x y = 0 := by
        simpa [add_comm] using h1 r q x y
      have h4 (q : ℕ) (x : U.carrier) : actionMode M e (m + h - q) x y = 0 := by
        simpa using h1 m q x y
      dsimp only
      simp only [h2, h3, h4, map_zero, smul_zero, sub_zero]
  mode_translation h x := by
    ext y
    by_cases hh : ∃ n : ℤ, (n : ℂ) = h
    · obtain ⟨n, rfl⟩ := hh
      have h1 := ncoeff_stressCoeff_neg_one M (e.symm x) n y
      rw [stressCoeff] at h1 ⊢
      rw [LinearMap.smul_apply, show (n : ℂ) - 1 = (n - 1 : ℤ) by push_cast; rfl,
        actionMode_intCast, actionMode_intCast, symm_ncoeff he, h1]
    · rw [actionMode_eq_zero M fun n hn => hh ⟨n, hn⟩,
        actionMode_eq_zero M fun n hn => hh ⟨n + 1, by push_cast; linear_combination hn⟩]
      simp

/-- **Associativity of the action**: the identity carries the iterates to the products. -/
theorem isAssociativityMap_action :
    IsAssociativityMap (action he M) (action he M) (action he U) (action he M) LinearMap.id := by
  intro x y u w hw r s hrs hs
  have h0 : 0 < r - s := sub_pos.2 hrs
  have hs0 : 0 < s := h0.trans hs
  obtain ⟨c, h1, h2⟩ := hasSum_product_and_iterate (x := r) (y := s) hw (e.symm x) (e.symm y) u
    (by rwa [Complex.norm_of_nonneg hs0.le, Complex.norm_of_nonneg (hs0.trans hrs).le])
    (by rwa [← Complex.ofReal_sub, Complex.norm_of_nonneg hs0.le, Complex.norm_of_nonneg h0.le])
  have hi : Function.Injective fun k : ℤ × ℤ => ((k.1 : ℂ), (k.2 : ℂ)) := fun k l hkl =>
    Prod.ext (Int.cast_inj.1 (Prod.ext_iff.1 hkl).1) (Int.cast_inj.1 (Prod.ext_iff.1 hkl).2)
  have hn (k : ℂ × ℂ) (hk : k ∉ Set.range fun k : ℤ × ℤ => ((k.1 : ℂ), (k.2 : ℂ))) :
      actionMode U e k.1 = 0 ∧ actionMode M e k.1 = 0 ∨ actionMode M e k.2 = 0 := by
    by_cases hk1 : ∃ n : ℤ, (n : ℂ) = k.1
    · obtain ⟨n, hn⟩ := hk1
      exact .inr (actionMode_eq_zero M fun m hm => hk ⟨(n, m), Prod.ext hn hm⟩)
    · exact .inl ⟨actionMode_eq_zero U fun n hn => hk1 ⟨n, hn⟩,
        actionMode_eq_zero M fun n hn => hk1 ⟨n, hn⟩⟩
  have hz (z : ℂ) (n : ℤ) : z ^ (-(n : ℂ) - 1) = z ^ (-n - 1) := by
    rw [← Complex.cpow_intCast]
    push_cast
    rfl
  refine ⟨c, (hi.hasSum_iff fun k hk => ?_).1 (h1.congr_fun fun k => ?_),
    (hi.hasSum_iff fun k hk => ?_).1 (h2.congr_fun fun k => ?_)⟩
  · change w (actionMode M e k.1 x (actionMode M e k.2 y u)) * _ = 0
    rcases hn k hk with ⟨-, h⟩ | h <;> simp [h]
  · change w (actionMode M e k.1 x (actionMode M e k.2 y u)) * _ = _
    rw [actionMode_intCast, actionMode_intCast, hz, hz]
  · change w (actionMode M e k.2 (actionMode U e k.1 x y) u) * _ = 0
    rcases hn k hk with ⟨h, -⟩ | h <;> simp [h]
  · change w (actionMode M e k.2 (actionMode U e k.1 x y) u) * _ = _
    rw [actionMode_intCast, actionMode_intCast, symm_ncoeff he, hz, hz, Complex.ofReal_sub]

section Fusion

variable {M} {N : A.ModuleCat} (I : IntertwiningOperator U M N)

include he

/-- The vacuum has one mode only. -/
theorem mode_vacuum {h : ℂ} (hh : h ≠ -1) : I.mode h (e A.vacuum) = 0 := by
  have h1 := I.mode_translation (h + 1) (e A.vacuum)
  rw [stressCoeff, ncoeff_equiv he, A.ncoeff_vacuum_of_nonneg _ _ (by omega), map_zero, map_zero,
    add_sub_cancel_right] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left
    (neg_ne_zero.2 fun h => hh (by linear_combination h))

/-- The mode of the vacuum is a map of modules. -/
theorem isHom_mode_vacuum : IsHom M.Y N.Y (I.mode (-1) (e A.vacuum)) := by
  intro a n y
  have h0 (j : ℕ) : ncoeff (U.Y a) (0 + j) (e A.vacuum) = 0 := by
    rw [ncoeff_equiv he, A.ncoeff_vacuum_of_nonneg _ _ (by omega), map_zero]
  have h1 := I.jacobi a (e A.vacuum) y n 0 (-1)
  rw [finsum_eq_single (fun j : ℕ => ((-1) ^ j * Ring.choose ((0 : ℤ) : ℂ) j) • _) 0 fun j hj => by
    rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul] ] at h1
  simp only [h0, map_zero, LinearMap.zero_apply, smul_zero, finsum_zero] at h1
  refine (sub_eq_zero.1 ?_).symm
  simpa using h1.symm

/-- An intertwining operator from the algebra is determined by the mode of the vacuum. -/
theorem mode_eq (h : ℂ) (x : U.carrier) (y : M.carrier) :
    I.mode h x y = I.mode (-1) (e A.vacuum) (actionMode M e h x y) := by
  have h0 : ncoeff (U.Y (e.symm x)) (-1) (e A.vacuum) = x := by
    rw [ncoeff_equiv he, A.ncoeff_neg_one_vacuum, e.apply_symm_apply]
  have h1 := I.jacobi (e.symm x) (e A.vacuum) y 0 (-1) h
  rw [finsum_eq_single _ 0 fun j hj => by
    rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), zero_smul] ] at h1
  have h2 (j : ℕ) : (-1 : ℂ) ^ j * Ring.choose ((-1 : ℤ) : ℂ) j = 1 := by
    rw [Int.cast_neg, Int.cast_one, Ring.choose_neg']
    rw [Ring.multichoose_one, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul, mul_one]
    push_cast
    rw [← mul_pow]
    norm_num
  simp only [h2, Ring.choose_zero_right, one_smul, Int.cast_zero, zero_add, Nat.cast_zero, sub_zero,
    add_zero, h0, zpow_neg, zpow_one, inv_neg_one, neg_smul, sub_neg_eq_add] at h1
  rw [h1]
  have h3 {p : ℂ} (hp : p ≠ -1) (y : M.carrier) : I.mode p (e A.vacuum) y = 0 := by
    rw [mode_vacuum he I hp, LinearMap.zero_apply]
  by_cases hh : ∃ n : ℤ, (n : ℂ) = h
  · obtain ⟨n, rfl⟩ := hh
    rw [actionMode_intCast]
    have h4 (j : ℕ) (hj : n + j ≠ -1) : (n : ℂ) + j ≠ -1 := fun h => hj (by exact_mod_cast h)
    have h5 (j : ℕ) (hj : n ≠ j) : (n : ℂ) + (-1 : ℤ) - j ≠ -1 := fun h => hj (by
      have : (n : ℂ) = (j : ℤ) := by
        push_cast at h ⊢
        linear_combination h
      exact_mod_cast this)
    rcases lt_or_ge n 0 with hn | hn
    · rw [finsum_eq_single _ (-1 - n).toNat fun j hj => by
        rw [h3 (h4 j (by omega)), h3 (h5 j (by omega)), map_zero, add_zero],
        h3 (h5 _ (by omega)), add_zero, isHom_mode_vacuum he]
      have h6 : (n : ℂ) + (-1 - n).toNat = -1 := by
        have : n + (-1 - n).toNat = -1 := by omega
        exact_mod_cast this
      rw [h6, show -1 - ((-1 - n).toNat : ℤ) = n by omega]
    · rw [finsum_eq_single _ n.toNat fun j hj => by
        rw [h3 (h4 j (by omega)), h3 (h5 j (by omega)), map_zero, add_zero],
        h3 (h4 _ (by omega)), map_zero, zero_add]
      have h6 : (n : ℂ) + (-1 : ℤ) - n.toNat = -1 := by
        have : n + -1 - n.toNat = -1 := by omega
        exact_mod_cast this
      rw [h6, Int.toNat_of_nonneg hn]
  · rw [actionMode_eq_zero M fun n hn => hh ⟨n, hn⟩, LinearMap.zero_apply, LinearMap.zero_apply,
      map_zero]
    refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
    rw [h3 fun h => hh ⟨-1 - j, by push_cast; linear_combination -h⟩,
      h3 fun h => hh ⟨j, by push_cast at h ⊢; linear_combination -h⟩, map_zero, add_zero]

end Fusion

/-- **A module is the fusion product** of the algebra and itself. -/
theorem isFusionProduct_action : IsFusionProduct (action he M) := by
  refine fun N I => ⟨I.mode (-1) (e A.vacuum), ⟨isHom_mode_vacuum he I, mode_eq he I⟩, ?_⟩
  rintro f ⟨-, hf⟩
  ext y
  rw [hf]
  change f y = f (actionMode M e (-1) (e A.vacuum) y)
  have h1 := actionMode_intCast M (e := e) (-1) (e A.vacuum) y
  rw [Int.cast_neg, Int.cast_one] at h1
  rw [h1, e.symm_apply_apply, M.ncoeff_Y_vacuum, if_pos rfl]
  rfl

end ComplementaryLemmas.VertexAssociativity
