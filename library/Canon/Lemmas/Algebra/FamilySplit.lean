import Canon.Lemmas.Algebra.SimpleFamily
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# Splitting a module along a family with a full action

Let an algebra `A` act on a family of spaces `V i` through all families of endomorphisms, and on a
space `M` through that product.  For a basis of each `V i` the matrix units cut out subspaces
`SimpleFamily.multSpace` of `M`, and `M` is the direct sum of their products with the `V i`
(`SimpleFamily.splitEquiv`).  An endomorphism of `M` commuting with `A` acts on these subspaces,
and every family of endomorphisms of them comes from one (`SimpleFamily.exists_commute_extend`).
-/

open scoped TensorProduct DirectSum

namespace SimpleFamily

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)] [∀ i, Module A (V i)] [∀ i, IsScalarTower k A (V i)]
  {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (b : ∀ i, Module.Basis (κ i) k (V i)) (h : Function.Surjective (action k A V))
  {M : Type*} [AddCommGroup M] [Module k M] (φ : A →ₐ[k] Module.End k M)

/-- An element of the algebra acting as the matrix unit from `t` to `s` in the block `i`. -/
noncomputable def unit (i : ι) (s t : κ i) : A :=
  Function.surjInv h (Pi.single i (((b i).coord t).smulRight (b i s)))

omit [Fintype ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- The action of a matrix unit. -/
theorem action_unit (i : ι) (s t : κ i) :
    action k A V (unit b h i s t) = Pi.single i (((b i).coord t).smulRight (b i s)) :=
  Function.surjInv_eq h _

variable (hker : ∀ r : A, action k A V r = 0 → φ r = 0)

omit [Fintype ι] [DecidableEq ι] in
include hker in
/-- The action on `M` depends on the action on the family only. -/
theorem map_congr_of_action_eq {r r' : A} (he : action k A V r = action k A V r') : φ r = φ r' := by
  rw [← sub_eq_zero, ← map_sub]
  exact hker _ (by rw [map_sub, he, sub_self])

omit [Fintype ι] [∀ i, Fintype (κ i)] in
include hker in
/-- Matrix units multiply as such on `M`. -/
theorem map_unit_mul_unit {i : ι} (s t u w : κ i) :
    φ (unit b h i s t) * φ (unit b h i u w) = if t = u then φ (unit b h i s w) else 0 := by
  rw [← map_mul]
  split_ifs with htu
  · subst htu
    refine map_congr_of_action_eq φ hker ?_
    rw [map_mul, action_unit, action_unit, action_unit, ← Pi.single_mul]
    congr 1
    refine LinearMap.ext fun x => ?_
    simp
  · refine hker _ ?_
    rw [map_mul, action_unit, action_unit, ← Pi.single_mul, Pi.single_eq_zero_iff]
    refine LinearMap.ext fun x => ?_
    simp [Ne.symm htu]

omit [Fintype ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
include hker in
/-- Matrix units of different blocks multiply to zero on `M`. -/
theorem map_unit_mul_unit_of_ne {i j : ι} (hij : i ≠ j) (s t : κ i) (u w : κ j) :
    φ (unit b h i s t) * φ (unit b h j u w) = 0 := by
  rw [← map_mul]
  refine hker _ ?_
  rw [map_mul, action_unit, action_unit]
  funext l
  rcases eq_or_ne l i with rfl | hl
  · simp [hij]
  · simp [hl]

omit [∀ i, DecidableEq (κ i)] in
include hker in
/-- The diagonal matrix units sum to the identity of `M`. -/
theorem sum_map_unit_self : ∑ i, ∑ s, φ (unit b h i s s) = 1 := by
  have e : φ (∑ i, ∑ s, unit b h i s s) = φ 1 := by
    refine map_congr_of_action_eq φ hker ?_
    funext l
    simp only [map_sum, map_one, Finset.sum_apply, Pi.one_apply, action_unit]
    rw [Finset.sum_eq_single l (fun i _ hi => by simp [hi.symm]) (by simp)]
    refine LinearMap.ext fun x => ?_
    simp [(b l).sum_repr x]
  simpa [map_sum] using e

omit [Fintype ι] [∀ i, DecidableEq (κ i)] in
include hker in
/-- An element of the algebra to the left of a matrix unit. -/
theorem map_mul_unit (r : A) (i : ι) (s t : κ i) :
    φ r * φ (unit b h i s t) = ∑ u, (b i).repr (r • b i s) u • φ (unit b h i u t) := by
  have e : φ (r * unit b h i s t) = φ (∑ u, (b i).repr (r • b i s) u • unit b h i u t) := by
    refine map_congr_of_action_eq φ hker ?_
    funext l
    simp only [map_sum, map_mul, map_smul, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
      action_unit]
    rcases eq_or_ne l i with rfl | hl
    · refine LinearMap.ext fun x => ?_
      simp only [Pi.single_eq_same, Module.End.mul_apply, LinearMap.smulRight_apply, action_apply,
        LinearMap.sum_apply, LinearMap.smul_apply]
      rw [← algebraMap_smul A ((b l).coord t x) (b l s), smul_smul, ← Algebra.commutes,
        ← smul_smul, algebraMap_smul]
      conv_lhs => rw [← (b l).sum_repr (r • b l s), Finset.smul_sum]
      exact Finset.sum_congr rfl fun u _ => smul_comm _ _ _
    · simp [hl]
  simpa [map_sum, map_mul, map_smul] using e

omit [Fintype ι] in
include hker in
/-- An element of the algebra to the right of a matrix unit. -/
theorem map_unit_mul (r : A) (i : ι) (t s : κ i) :
    φ (unit b h i t s) * φ r = ∑ u, (b i).repr (r • b i u) s • φ (unit b h i t u) := by
  have e : φ (unit b h i t s * r) = φ (∑ u, (b i).repr (r • b i u) s • unit b h i t u) := by
    refine map_congr_of_action_eq φ hker ?_
    funext l
    simp only [map_sum, map_mul, map_smul, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
      action_unit]
    rcases eq_or_ne l i with rfl | hl
    · refine (b l).ext fun w => ?_
      simp [Finsupp.single_apply, ite_smul, action_apply]
    · simp [hl]
  simpa [map_sum, map_mul, map_smul] using e

variable (t₀ : ∀ i, κ i)

/-- The multiplicity space of the block `i`. -/
noncomputable def multSpace (i : ι) : Submodule k M :=
  LinearMap.range (φ (unit b h i (t₀ i) (t₀ i)))

omit [Fintype ι] [∀ i, Fintype (κ i)] in
include hker in
/-- Elements of the multiplicity space are fixed by their idempotent. -/
theorem map_unit_apply_of_mem {i : ι} {x : M} (hx : x ∈ multSpace b h φ t₀ i) :
    φ (unit b h i (t₀ i) (t₀ i)) x = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [← Module.End.mul_apply, map_unit_mul_unit b h φ hker, if_pos rfl]

omit [Fintype ι] [∀ i, Fintype (κ i)] in
include hker in
/-- The matrix units ending at the base index map into the multiplicity space. -/
theorem map_unit_mem_multSpace (i : ι) (s : κ i) (x : M) :
    φ (unit b h i (t₀ i) s) x ∈ multSpace b h φ t₀ i :=
  ⟨φ (unit b h i (t₀ i) s) x, by
    rw [← Module.End.mul_apply, map_unit_mul_unit b h φ hker, if_pos rfl]⟩

omit [Fintype ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- A map commuting with the algebra preserves the multiplicity spaces. -/
theorem apply_mem_multSpace {x : Module.End k M} (hx : ∀ r, Commute x (φ r)) (i : ι) {y : M}
    (hy : y ∈ multSpace b h φ t₀ i) : x y ∈ multSpace b h φ t₀ i := by
  obtain ⟨z, rfl⟩ := hy
  exact ⟨x z, (LinearMap.congr_fun (hx _).eq z).symm⟩

/-- The components of an element of `M` in the blocks. -/
noncomputable def splitMap :
    M →ₗ[k] ⨁ i, multSpace b h φ t₀ i ⊗[k] V i :=
  ∑ i, DirectSum.lof k ι (fun i => multSpace b h φ t₀ i ⊗[k] V i) i ∘ₗ
    ∑ s, ((TensorProduct.mk k (multSpace b h φ t₀ i) (V i)).flip (b i s)) ∘ₗ
      LinearMap.codRestrict (multSpace b h φ t₀ i) (φ (unit b h i (t₀ i) s))
        (map_unit_mem_multSpace b h φ hker t₀ i s)

/-- The component in one block. -/
theorem splitMap_apply (v : M) (i : ι) :
    splitMap b h φ hker t₀ v i = ∑ s, (⟨φ (unit b h i (t₀ i) s) v,
      map_unit_mem_multSpace b h φ hker t₀ i s v⟩ : multSpace b h φ t₀ i) ⊗ₜ[k] b i s := by
  rw [splitMap, LinearMap.sum_apply, DFinsupp.finsetSum_apply,
    Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · rw [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same, LinearMap.sum_apply]
    rfl
  · rw [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj.symm]

/-- The sum of the components. -/
noncomputable def joinMap :
    (⨁ i, multSpace b h φ t₀ i ⊗[k] V i) →ₗ[k] M :=
  DirectSum.toModule k ι M fun i => TensorProduct.lift
    (∑ s, LinearMap.flip ((b i).coord s |>.smulRight
      (φ (unit b h i s (t₀ i)) ∘ₗ (multSpace b h φ t₀ i).subtype)))

omit [Fintype ι] [∀ i, DecidableEq (κ i)] in
/-- The sum of the components, on a basis vector. -/
theorem joinMap_lof_tmul (i : ι) (x : multSpace b h φ t₀ i) (s : κ i) :
    joinMap b h φ t₀ (DirectSum.lof k ι (fun i => multSpace b h φ t₀ i ⊗[k] V i) i
      (x ⊗ₜ[k] b i s)) = φ (unit b h i s (t₀ i)) x := by
  rw [joinMap, DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.sum_apply,
    LinearMap.sum_apply, Finset.sum_eq_single s (fun u _ hu => by simp [hu.symm]) (by simp)]
  simp

include hker in
/-- The components of a vector in a block. -/
theorem splitMap_map_unit (i : ι) (x : multSpace b h φ t₀ i) (s : κ i) :
    splitMap b h φ hker t₀ (φ (unit b h i s (t₀ i)) x) =
      DirectSum.lof k ι (fun i => multSpace b h φ t₀ i ⊗[k] V i) i (x ⊗ₜ[k] b i s) := by
  refine DirectSum.ext fun j => ?_
  rw [splitMap_apply, DirectSum.lof_eq_of]
  rcases eq_or_ne j i with rfl | hj
  · rw [DirectSum.of_eq_same, Finset.sum_eq_single s]
    · congr 1
      refine Subtype.ext ?_
      change φ (unit b h j (t₀ j) s) (φ (unit b h j s (t₀ j)) (x : M)) = x
      rw [← Module.End.mul_apply, map_unit_mul_unit b h φ hker, if_pos rfl,
        map_unit_apply_of_mem b h φ hker t₀ x.2]
    · intro u _ hu
      rw [← TensorProduct.zero_tmul (multSpace b h φ t₀ j) (b j u)]
      congr 1
      refine Subtype.ext ?_
      change φ (unit b h j (t₀ j) u) (φ (unit b h j s (t₀ j)) (x : M)) = 0
      rw [← Module.End.mul_apply, map_unit_mul_unit b h φ hker, if_neg hu, LinearMap.zero_apply]
    · simp
  · rw [DirectSum.of_eq_of_ne _ _ _ hj]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [← TensorProduct.zero_tmul (multSpace b h φ t₀ j) (b j u)]
    congr 1
    refine Subtype.ext ?_
    change φ (unit b h j (t₀ j) u) (φ (unit b h i s (t₀ i)) (x : M)) = 0
    rw [← Module.End.mul_apply, map_unit_mul_unit_of_ne b h φ hker hj, LinearMap.zero_apply]

/-- `M` is the direct sum of the products of the multiplicity spaces with the family. -/
noncomputable def splitEquiv : M ≃ₗ[k] ⨁ i, multSpace b h φ t₀ i ⊗[k] V i :=
  LinearEquiv.ofLinearMap (splitMap b h φ hker t₀) (joinMap b h φ t₀)
    (DirectSum.linearMap_ext k fun i => TensorProduct.ext (LinearMap.ext fun x => (b i).ext
      fun s => by
        simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
          LinearMap.id_apply]
        rw [joinMap_lof_tmul, splitMap_map_unit b h φ hker]))
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, splitMap, LinearMap.sum_apply, map_sum,
        LinearMap.flip_apply, TensorProduct.mk_apply, joinMap_lof_tmul]
      have e := LinearMap.congr_fun (sum_map_unit_self b h φ hker) v
      simp only [LinearMap.sum_apply, Module.End.one_apply] at e
      refine Eq.trans ?_ e
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
      rw [LinearMap.codRestrict_apply, ← Module.End.mul_apply, map_unit_mul_unit b h φ hker,
        if_pos rfl])

include hker in
/-- The splitting carries the algebra to the second factors and a map commuting with it to the
first ones. -/
theorem splitEquiv_apply_commute {x : Module.End k M} (hx : ∀ r, Commute x (φ r)) (r : A) (v : M)
    (i : ι) :
    splitEquiv b h φ hker t₀ (x (φ r v)) i = TensorProduct.map
      (x.restrict fun _ hy => apply_mem_multSpace b h φ t₀ hx i hy) (action k A V r i)
      (splitEquiv b h φ hker t₀ v i) := by
  change splitMap b h φ hker t₀ (x (φ r v)) i = TensorProduct.map _ _ (splitMap b h φ hker t₀ v i)
  rw [splitMap_apply, splitMap_apply, map_sum]
  simp only [TensorProduct.map_tmul, action_apply]
  conv_rhs => arg 2; ext u; rw [← (b i).sum_repr (r • b i u), TensorProduct.tmul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [TensorProduct.tmul_smul]
  simp only [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
  congr 1
  refine Subtype.ext ?_
  simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.coe_restrict_apply]
  have h1 := LinearMap.congr_fun (hx (unit b h i (t₀ i) s)).eq (φ r v)
  rw [Module.End.mul_apply, Module.End.mul_apply] at h1
  rw [← h1, ← Module.End.mul_apply (φ (unit b h i (t₀ i) s)), map_unit_mul b h φ hker,
    LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [LinearMap.smul_apply, map_smul]

include hker in
/-- Every family of endomorphisms of the multiplicity spaces comes from a map commuting with the
algebra. -/
theorem exists_commute_extend (ψ : ∀ i, Module.End k (multSpace b h φ t₀ i)) :
    ∃ x : Module.End k M, (∀ r, Commute x (φ r)) ∧
      ∀ i (y : multSpace b h φ t₀ i), x y = ψ i y := by
  let J : ∀ i, κ i → Module.End k M := fun i s =>
    φ (unit b h i s (t₀ i)) ∘ₗ (multSpace b h φ t₀ i).subtype ∘ₗ ψ i ∘ₗ
      LinearMap.codRestrict (multSpace b h φ t₀ i) (φ (unit b h i (t₀ i) s))
        (map_unit_mem_multSpace b h φ hker t₀ i s)
  refine ⟨∑ i, ∑ s, J i s, fun r => LinearMap.ext fun v => ?_, fun i y => ?_⟩
  · simp only [Module.End.mul_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    set G : κ i → M → multSpace b h φ t₀ i := fun s w =>
      ψ i ⟨φ (unit b h i (t₀ i) s) w, map_unit_mem_multSpace b h φ hker t₀ i s w⟩ with hG
    change ∑ s, φ (unit b h i s (t₀ i)) (G s (φ r v) : M) =
      ∑ s, φ r (φ (unit b h i s (t₀ i)) (G s v : M))
    have h1 : ∀ s, G s (φ r v) = ∑ u, (b i).repr (r • b i u) s • G u v := by
      intro s
      simp only [hG, ← map_smul, ← map_sum]
      congr 1
      refine Subtype.ext ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      rw [← Module.End.mul_apply, map_unit_mul b h φ hker, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply]
    have h2 : ∀ s, φ r (φ (unit b h i s (t₀ i)) (G s v : M)) =
        ∑ u, (b i).repr (r • b i s) u • φ (unit b h i u (t₀ i)) (G s v : M) := by
      intro s
      rw [← Module.End.mul_apply, map_mul_unit b h φ hker, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply]
    simp only [h1, h2, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
    rw [Finset.sum_comm]
  · simp only [LinearMap.sum_apply]
    have hz : ∀ (j : ι) (s : κ j), φ (unit b h j (t₀ j) s) (y : M) = 0 → J j s y = 0 := by
      intro j s h0
      have : LinearMap.codRestrict (multSpace b h φ t₀ j) (φ (unit b h j (t₀ j) s))
          (map_unit_mem_multSpace b h φ hker t₀ j s) (y : M) = 0 := Subtype.ext h0
      simp only [J, LinearMap.comp_apply, this, map_zero]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single (t₀ i)]
    · have : LinearMap.codRestrict (multSpace b h φ t₀ i) (φ (unit b h i (t₀ i) (t₀ i)))
          (map_unit_mem_multSpace b h φ hker t₀ i (t₀ i)) (y : M) = y :=
        Subtype.ext (map_unit_apply_of_mem b h φ hker t₀ y.2)
      simp only [J, LinearMap.comp_apply, this, Submodule.coe_subtype]
      exact map_unit_apply_of_mem b h φ hker t₀ (ψ i y).2
    · intro s _ hs
      refine hz i s ?_
      rw [← map_unit_apply_of_mem b h φ hker t₀ y.2, ← Module.End.mul_apply,
        map_unit_mul_unit b h φ hker, if_neg hs, LinearMap.zero_apply]
    · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun s _ => hz j s ?_
      rw [← map_unit_apply_of_mem b h φ hker t₀ y.2, ← Module.End.mul_apply,
        map_unit_mul_unit_of_ne b h φ hker hj, LinearMap.zero_apply]
    · simp

end SimpleFamily
