import Canon.Lemmas.ComplementaryLemmas.Sugawara.Vacuum

/-!
# Self-extensions of smooth modules given by a vector field with a pole

The vector field `t⁻¹ ∂ₜ` acts on the affine algebra by a derivation, which does not preserve
`𝔤[[t]]`.  For a module `V` this gives an extension of `V` by `V`.  It is smooth if `V` is.

## Main definitions

* `ComplementaryLemmas.Sugawara.PoleExtension`: this extension.

## Main results

* `ComplementaryLemmas.Sugawara.PoleExtension.isSmooth`: it is smooth.
-/

universe u v w

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody LieModule.Cohomology

noncomputable section

namespace ComplementaryLemmas.Sugawara

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}

variable (k) in
/-- The vector field `t⁻¹ ∂ₜ` on Laurent series. -/
def poleDerivation : Derivation k (LaurentSeries k) (LaurentSeries k) :=
  HahnSeries.single (-2 : ℤ) (1 : k) • LaurentSeries.eulerDerivation k

variable (k g) in
/-- The vector field `t⁻¹ ∂ₜ` on loops. -/
def poleField : formalLoopAlgebra k g →ₗ[k] formalLoopAlgebra k g :=
  (poleDerivation k).toLinearMap.rTensor g

omit [CharZero k] in
theorem poleField_tmul (f : LaurentSeries k) (x : g) :
    poleField k g (f ⊗ₜ[k] x) = poleDerivation k f ⊗ₜ[k] x :=
  rfl

omit [CharZero k] in
/-- The coefficients of the derivative. -/
theorem coeff_poleDerivation (f : LaurentSeries k) (m : ℤ) :
    (poleDerivation k f).coeff m = (m + 2 : ℤ) * f.coeff (m + 2) := by
  change (HahnSeries.single (-2 : ℤ) (1 : k) * LaurentSeries.eulerDerivation k f).coeff m = _
  rw [show m = m + 2 + (-2) by ring, HahnSeries.coeff_single_mul_add, one_mul,
    show m + 2 + -2 + 2 = m + 2 by ring]
  rfl

omit [CharZero k] in
/-- The vector field lowers the index of a mode by two. -/
theorem poleField_mode (x : g) (m : ℤ) : poleField k g (FormalLoopAlgebra.mode k x m) =
    (m : k) • FormalLoopAlgebra.mode k x (m - 2) := by
  rw [FormalLoopAlgebra.mode, poleField_tmul, FormalLoopAlgebra.mode, TensorProduct.smul_tmul']
  refine congrArg (· ⊗ₜ[k] x) (HahnSeries.ext (funext fun i ↦ ?_))
  rw [coeff_poleDerivation, HahnSeries.coeff_smul]
  rcases eq_or_ne i (m - 2) with rfl | hi
  · rw [HahnSeries.coeff_single_same, sub_add_cancel, HahnSeries.coeff_single_same, smul_eq_mul]
  · rw [HahnSeries.coeff_single_of_ne hi, HahnSeries.coeff_single_of_ne (by omega), mul_zero,
      smul_zero]

omit [CharZero k] in
/-- The vector field takes a congruence subspace to the one with index lower by two. -/
theorem poleField_mem_congruence {N : ℕ} {u : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g (N + 2)) :
    poleField k g u ∈ FormalLoopAlgebra.congruence k g N :=
  congruence_induction (p := fun u ↦ poleField k g u ∈ FormalLoopAlgebra.congruence k g N)
    (by rw [map_zero]; exact zero_mem _) (fun u v hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun f x hf ↦ tmul_mem_congruence _ _ fun m hm ↦ (coeff_poleDerivation f m).trans (by
      rw [hf _ (by push_cast; omega), mul_zero])) hu

omit [CharZero k] in
/-- The vector field is a derivation of the loop algebra. -/
theorem poleField_lie (u v : formalLoopAlgebra k g) :
    poleField k g ⁅u, v⁆ = ⁅u, poleField k g v⁆ + ⁅poleField k g u, v⁆ := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [loop_zero_lie, map_zero, add_zero]
  | add u u' hu hu' => simp only [loop_add_lie, map_add, hu, hu']; abel
  | tmul f a =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [loop_lie_zero, map_zero, add_zero]
    | add v v' hv hv' => simp only [loop_lie_add, map_add, hv, hv']; abel
    | tmul h b =>
      simp only [ExtendScalars.bracket_tmul, poleField_tmul, Derivation.leibniz, smul_eq_mul]
      rw [TensorProduct.add_tmul, mul_comm h]

variable (κ hκ hκs) in
/-- The cocycle is invariant under the vector field. -/
theorem cocycleMap_poleField (u v : formalLoopAlgebra k g) :
    cocycleMap k g κ hκ hκs u (poleField k g v) + cocycleMap k g κ hκ hκs (poleField k g u) v =
      0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, add_zero]
  | add u u' hu hu' =>
    simp only [map_add, LinearMap.add_apply]
    rw [add_add_add_comm, hu, hu', add_zero]
  | tmul f a =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero, add_zero]
    | add v v' hv hv' =>
      simp only [map_add]
      rw [add_add_add_comm, hv, hv', add_zero]
    | tmul h b =>
      refine (TrivialLieModule.equiv k (formalLoopAlgebra k g) k).injective ?_
      have hE : LaurentSeries.eulerDerivation k f * poleDerivation k h +
          LaurentSeries.eulerDerivation k (poleDerivation k f) * h =
            LaurentSeries.eulerDerivation k (poleDerivation k f * h) := by
        rw [Derivation.leibniz, poleDerivation, Derivation.smul_apply, Derivation.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [map_add, poleField_tmul, poleField_tmul, cocycleMap_tmul, cocycleMap_tmul, ← mul_add,
        ← HahnSeries.coeff_add, hE, map_zero]
      refine (congrArg _ ?_).trans (mul_zero _)
      change ((0 : ℤ) : k) * _ = 0
      rw [Int.cast_zero, zero_mul]

variable (κ hκ hκs) in
/-- The vector field on the affine algebra. -/
def affinePoleField :
    FormalAffineKacMoody k g κ hκ hκs →ₗ[k] FormalAffineKacMoody k g κ hκ hκs where
  toFun x := ofProd _ (poleField k g ((ofProd _).symm x).1, 0)
  map_add' x y := by
    rw [of_symm_add, Prod.fst_add, map_add, ← of_add, Prod.mk_add_mk, add_zero]
  map_smul' c x := by
    rw [of_symm_smul, Prod.smul_fst, map_smul, RingHom.id_apply, ← of_smul, Prod.smul_mk, smul_zero]

theorem affinePoleField_ofProd
    (p : formalLoopAlgebra k g × TrivialLieModule k (formalLoopAlgebra k g) k) :
    affinePoleField κ hκ hκs (ofProd _ p) = ofProd _ (poleField k g p.1, 0) :=
  rfl

/-- The vector field is a derivation of the affine algebra. -/
theorem affinePoleField_lie (x y : FormalAffineKacMoody k g κ hκ hκs) :
    affinePoleField κ hκ hκs ⁅x, y⁆ =
      ⁅x, affinePoleField κ hκ hκs y⁆ + ⁅affinePoleField κ hκ hκs x, y⁆ := by
  obtain ⟨p, rfl⟩ := (ofProd (kacMoodyCocycle k g κ hκ hκs)).surjective x
  obtain ⟨q, rfl⟩ := (ofProd (kacMoodyCocycle k g κ hκ hκs)).surjective y
  rw [affinePoleField_ofProd, affinePoleField_ofProd, lie_ofProd, lie_ofProd, lie_ofProd,
    affinePoleField_ofProd, ← of_add, Prod.mk_add_mk, cocycleMap_poleField, poleField_lie]

section Module

omit [CharZero k] in
/-- A derivation `D` of a Lie algebra gives an extension of a representation `V` by itself, in which
`x` acts by `(v, w) ↦ (x v, x w - D(x) v)`. -/
def extendByDerivation {L : Type*} {V : Type w} [LieRing L] [LieAlgebra k L] [AddCommGroup V]
    [Module k V] (a : L →ₗ⁅k⁆ Module.End k V) (D : L →ₗ[k] L)
    (hD : ∀ x y, D ⁅x, y⁆ = ⁅x, D y⁆ + ⁅D x, y⁆) : L →ₗ⁅k⁆ Module.End k (V × V) where
  toFun x := (a x ∘ₗ LinearMap.fst k V V).prod
    (a x ∘ₗ LinearMap.snd k V V - a (D x) ∘ₗ LinearMap.fst k V V)
  map_add' x y := LinearMap.ext fun p ↦ Prod.ext (by simp) (by simp; abel)
  map_smul' c x := LinearMap.ext fun p ↦ Prod.ext (by simp) (by simp [smul_sub])
  map_lie' {x y} := LinearMap.ext fun p ↦ Prod.ext (by simp [Ring.lie_def]) (by
    simp [Ring.lie_def, hD]
    abel)

variable (V : Type w) [AddCommGroup V] [Module k V] [Module (Enveloping k g κ hκ hκs) V]
  [IsScalarTower k (Enveloping k g κ hκ hκs) V]

/-- The affine algebra acting on pairs: `x (v, w) = (x v, x w - t⁻¹ ∂ₜ(x) v)`. -/
def poleAction : FormalAffineKacMoody k g κ hκ hκs →ₗ⁅k⁆ Module.End k (V × V) :=
  extendByDerivation ((Algebra.lsmul k k V).toLieHom.comp (ofLie k g κ hκ hκs))
    (affinePoleField κ hκ hκs) affinePoleField_lie

variable {V} in
theorem poleAction_apply (x : FormalAffineKacMoody k g κ hκ hκs) (p : V × V) :
    poleAction V x p = (ofLie k g κ hκ hκs x • p.1, ofLie k g κ hκ hκs x • p.2 -
      ofLie k g κ hκ hκs (affinePoleField κ hκ hκs x) • p.1) :=
  rfl

/-- The central element acts by the identity. -/
theorem poleAction_one :
    poleAction V (one k g κ hκ hκs : FormalAffineKacMoody k g κ hκ hκs) = 1 := by
  have h : affinePoleField κ hκ hκs (one k g κ hκ hκs) = 0 := by
    refine (affinePoleField_ofProd _).trans ?_
    rw [map_zero]
    rfl
  refine LinearMap.ext fun p ↦ ?_
  rw [poleAction_apply, h, ofLie_one, map_zero, one_smul, one_smul, zero_smul, sub_zero]
  rfl

/-- **The extension of a module by itself** given by the vector field `t⁻¹ ∂ₜ`. -/
def PoleExtension (V : Type w) : Type w :=
  V × V

namespace PoleExtension

instance : AddCommGroup (PoleExtension V) :=
  inferInstanceAs (AddCommGroup (V × V))

instance : Module k (PoleExtension V) :=
  inferInstanceAs (Module k (V × V))

instance : Module (Enveloping k g κ hκ hκs) (PoleExtension V) :=
  Module.compHom (V × V) (liftEnveloping (poleAction V) (poleAction_one V)).toRingHom

instance : IsScalarTower k (Enveloping k g κ hκ hκs) (PoleExtension V) where
  smul_assoc c a m := by
    change liftEnveloping (poleAction V) (poleAction_one V) (c • a) m = _
    rw [map_smul]
    rfl

variable {V}

/-- A pair of vectors, as a vector of the extension. -/
def pair (v w : V) : PoleExtension V :=
  (v, w)

/-- The action of the affine algebra. -/
theorem ofLie_smul (x : FormalAffineKacMoody k g κ hκ hκs) (v w : V) :
    ofLie k g κ hκ hκs x • pair v w = pair (ofLie k g κ hκ hκs x • v) (ofLie k g κ hκ hκs x • w -
      ofLie k g κ hκ hκs (affinePoleField κ hκ hκs x) • v) :=
  LinearMap.congr_fun (liftEnveloping_ofLie (poleAction V) (poleAction_one V) x) (v, w)

/-- The action of the loops. -/
theorem loop_smul (u : formalLoopAlgebra k g) (v w : V) :
    loop k g κ hκ hκs u • pair v w = pair (loop k g κ hκ hκs u • v) (loop k g κ hκ hκs u • w -
      loop k g κ hκ hκs (poleField k g u) • v) :=
  ofLie_smul _ v w

theorem pair_add_pair (v w v' w' : V) : pair v w + pair v' w' = pair (v + v') (w + w') :=
  rfl

omit [CharZero k] in
theorem smul_pair (c : k) (v w : V) : c • pair v w = pair (c • v) (c • w) :=
  rfl

variable (κ hκ hκs V) in
/-- The quotient of the extension. -/
def projection : PoleExtension V →ₗ[Enveloping k g κ hκ hκs] V where
  toFun := Prod.fst
  map_add' _ _ := rfl
  map_smul' a m := by
    let S : Subalgebra k (Enveloping k g κ hκ hκs) :=
      { carrier := {a | ∀ m : PoleExtension V, (a • m).1 = a • m.1}
        mul_mem' := fun {a b} ha hb m ↦ by rw [mul_smul, ha, hb, mul_smul]
        add_mem' := fun {a b} ha hb m ↦ by
          rw [add_smul, add_smul, ← ha, ← hb]
          rfl
        algebraMap_mem' := fun c m ↦ by
          rw [algebraMap_smul, algebraMap_smul]
          rfl }
    have h : a ∈ S := by
      rw [eq_top_of_loop_mem κ hκ hκs S fun u m ↦ congrArg Prod.fst (loop_smul u m.1 m.2)]
      exact Algebra.mem_top
    exact h m

variable (κ hκ hκs V) in
/-- The submodule of the extension. -/
def inclusion : V →ₗ[Enveloping k g κ hκ hκs] PoleExtension V where
  toFun := pair 0
  map_add' v w := by rw [pair_add_pair, add_zero]
  map_smul' a v := by
    let S : Subalgebra k (Enveloping k g κ hκ hκs) :=
      { carrier := {a | ∀ v : V, pair 0 (a • v) = a • pair 0 v}
        mul_mem' := fun {a b} ha hb v ↦ by rw [mul_smul, ha, hb, mul_smul]
        add_mem' := fun {a b} ha hb v ↦ by
          rw [add_smul, add_smul, ← ha, ← hb, pair_add_pair, add_zero]
        algebraMap_mem' := fun c v ↦ by
          rw [algebraMap_smul, algebraMap_smul, smul_pair, smul_zero] }
    have h : a ∈ S := by
      rw [eq_top_of_loop_mem κ hκ hκs S fun u v ↦ ?_]
      · exact Algebra.mem_top
      · rw [loop_smul, smul_zero, smul_zero, sub_zero]
    exact h v

theorem inclusion_apply (v : V) : inclusion κ hκ hκs V v = pair 0 v :=
  rfl

/-- **The extension of a smooth module is smooth.** -/
theorem isSmooth (hV : IsSmooth k g κ hκ hκs V) : IsSmooth k g κ hκ hκs (PoleExtension V) := by
  intro m
  obtain ⟨A, hA⟩ := hV m.1
  obtain ⟨B, hB⟩ := hV m.2
  refine ⟨max (A + 2) B, fun u hu ↦ (loop_smul u m.1 m.2).trans ?_⟩
  have h := poleField_mem_congruence (congruence_le (le_max_left _ _) hu)
  rw [hA _ h, hA _ (congruence_le (by omega) hu), hB _ (congruence_le (le_max_right _ _) hu),
    sub_zero]
  rfl

end PoleExtension

end Module

end ComplementaryLemmas.Sugawara
