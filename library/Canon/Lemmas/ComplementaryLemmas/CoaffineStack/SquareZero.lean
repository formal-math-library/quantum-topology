import Canon.DerivedGeometry.DG.ConstantForms
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.Cells
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeCategory
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Trivial square-zero extensions of the ground ring by complexes

For a complex `M` over `k` the complex `k ⊕ M` is a commutative dg algebra in which two elements of
`M` have product zero.  An element of nonzero degree lies in `M`, so no sign of the Koszul rule ever
matters, and the products over finite sets are multilinear chain maps.

## Main definitions

* `ComplementaryLemmas.CoaffineStack.extension M`: the complex `k ⊕ M`.
* `ComplementaryLemmas.CoaffineStack.productMap g S`: the product of the inputs in `S`, followed by a map.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul
  DerivedGeometry.SemifreeModule

namespace ComplementaryLemmas.CoaffineStack

variable {k : Type u} [CommRing k]

section Complex

variable (M : SemifreeModule (groundAlgebra k).obj)

/-- The differential of the generators of `k ⊕ M`. -/
noncomputable abbrev extensionDifferential (i : Option M.basis) : Option M.basis →₀ k :=
  i.elim 0 fun i => Finsupp.mapDomain some (M.differential i)

/-- No differential has a component in `k`. -/
theorem extensionDifferential_none (i : Option M.basis) : extensionDifferential M i none = 0 := by
  rcases i with _ | i
  · rfl
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

/-- On the generators of `M` the differential is that of `M`. -/
theorem extensionDifferential_some (i j : M.basis) :
    extensionDifferential M (some i) (some j) = M.differential i j :=
  Finsupp.mapDomain_apply (Option.some_injective _) _ _

/-- The differential of `k ⊕ M` is that of `M`. -/
theorem extendD_extensionDifferential (x : Option M.basis →₀ k) :
    extendD (groundAlgebra k).obj (extensionDifferential M) x =
      Finsupp.optionElim 0 (extendD (groundAlgebra k).obj M.differential x.some) := by
  have hadd : ∀ y z : M.basis →₀ k, Finsupp.optionElim 0 (y + z) =
      Finsupp.optionElim 0 y + Finsupp.optionElim 0 z := fun y z =>
    Finsupp.ext fun i => by cases i <;> simp
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, Finsupp.some_add, map_add, hadd]
  | single i c =>
    have hd : (groundAlgebra k).obj.d c = 0 := rfl
    rcases i with _ | i
    · rw [extendD_single, hd, Finsupp.some_single_none, map_zero]
      simp
    · rw [extendD_single, hd, Finsupp.some_single_some, extendD_single, hd, Finsupp.single_zero,
        Finsupp.single_zero, zero_add, zero_add]
      ext j
      rcases j with _ | j
      · rw [Finsupp.smul_apply, extensionDifferential_none, smul_zero]
        simp
      · rw [Finsupp.smul_apply, extensionDifferential_some]
        simp

/-- The complex `k ⊕ M`, with a generator `none` of degree zero for `k`. -/
noncomputable def extension : SemifreeModule (groundAlgebra k).obj where
  basis := Option M.basis
  degree i := i.elim 0 M.degree
  rank i := i.elim 0 M.rank
  differential := extensionDifferential M
  differential_mem i j := by
    rcases i with _ | i
    · exact zero_mem _
    rcases j with _ | j
    · rw [extensionDifferential_none]
      exact zero_mem _
    · rw [extensionDifferential_some]
      exact M.differential_mem i j
  rank_lt i j h := by
    rcases i with _ | i
    · exact absurd rfl h
    rcases j with _ | j
    · exact absurd (extensionDifferential_none M _) h
    · rw [extensionDifferential_some] at h
      exact M.rank_lt i j h
  differential_sq i := by
    rcases i with _ | i
    · exact map_zero _
    · refine (extendD_mapDomain (A := (groundAlgebra k).obj) some M.differential _
        (fun _ => rfl) _).trans ?_
      rw [M.differential_sq]
      exact Finsupp.mapDomain_zero

/-- An element of `k ⊕ M`, in the ring. -/
noncomputable def toRing : (extension M).toDGModule.carrier →+ TrivSqZeroExt k (M.basis →₀ k) :=
  AddMonoidHom.mk' (fun x : Option M.basis →₀ k => (x none, x.some))
    fun _ _ => Prod.ext rfl (Finsupp.some_add _ _)

/-- An element of the ring, in `k ⊕ M`. -/
noncomputable def ofRing : TrivSqZeroExt k (M.basis →₀ k) →+ (extension M).toDGModule.carrier :=
  AddMonoidHom.mk' (fun t => (Finsupp.optionElim t.fst t.snd : Option M.basis →₀ k))
    fun s t => Finsupp.ext fun i => by
      change _ = Finsupp.optionElim s.fst s.snd i + Finsupp.optionElim t.fst t.snd i
      cases i <;> simp

variable {M}

/-- The complex and the ring have the same elements. -/
theorem toRing_ofRing (t : TrivSqZeroExt k (M.basis →₀ k)) : toRing M (ofRing M t) = t :=
  TrivSqZeroExt.ext (Finsupp.optionElim_apply_none _ _) (Finsupp.some_optionElim _ _)

/-- The ring and the complex have the same elements. -/
theorem ofRing_toRing (x : (extension M).toDGModule.carrier) : ofRing M (toRing M x) = x :=
  Finsupp.optionElim_some (show Option M.basis →₀ k from x)

/-- Scalars in the complex are scalars in the ring. -/
theorem toRing_smul (r : k) (x : Option M.basis →₀ k) :
    toRing M (r • x : Option M.basis →₀ k) = r • toRing M x :=
  TrivSqZeroExt.ext rfl (Finsupp.ext fun _ => rfl)

/-- Scalars in the ring are scalars in the complex. -/
theorem ofRing_smul (r : k) (t : TrivSqZeroExt k (M.basis →₀ k)) :
    (show Option M.basis →₀ k from ofRing M (r • t)) =
      r • (show Option M.basis →₀ k from ofRing M t) :=
  Finsupp.ext fun i => by
    change Finsupp.optionElim (r • t.fst) (r • t.snd) i = r • Finsupp.optionElim t.fst t.snd i
    cases i <;> simp

/-- The degrees of an element in terms of its two components. -/
theorem ofRing_mem_iff {n : ℤ} {t : TrivSqZeroExt k (M.basis →₀ k)} :
    ofRing M t ∈ (extension M).toDGModule.deg n ↔
      t.fst ∈ groundDeg k n ∧ t.snd ∈ M.toDGModule.deg n := by
  have key : ofRing M t ∈ (extension M).toDGModule.deg n ↔ ∀ i : Option M.basis,
      Finsupp.optionElim t.fst t.snd i ∈ groundDeg k (n - i.elim 0 M.degree) := Iff.rfl
  rw [key, Option.forall]
  simp only [Finsupp.optionElim_apply_eq_elim, Option.elim, sub_zero]
  rfl

/-- The components of an element of degree `n`. -/
theorem toRing_mem (z : (extension M).toDGModule.Homog) :
    (toRing M z.val).fst ∈ groundDeg k z.degree ∧
      (toRing M z.val).snd ∈ M.toDGModule.deg z.degree :=
  ofRing_mem_iff.1 ((ofRing_toRing z.val).symm ▸ z.mem)

/-- An element of nonzero degree lies in `M`. -/
theorem fst_toRing_eq_zero {z : (extension M).toDGModule.Homog} (h : z.degree ≠ 0) :
    (toRing M z.val).fst = 0 :=
  eq_zero_of_mem_groundDeg k h (toRing_mem z).1

variable (M) in
/-- The differential of a complex of `k`-modules is linear. -/
noncomputable def linearD : (M.basis →₀ k) →ₗ[k] (M.basis →₀ k) where
  toFun := extendD (groundAlgebra k).obj M.differential
  map_add' := map_add _
  map_smul' r m := by
    have hr : r ∈ groundDeg k 0 := by simp [groundDeg]
    refine (extendD_smul (A := (groundAlgebra k).obj) M.differential r m).trans ?_
    rw [Twist.twist_apply (A := (groundAlgebra k).obj) hr, Int.negOnePow_zero, Units.val_one,
      one_smul]
    exact (congrArg (· + _) (zero_smul k m)).trans (zero_add _)

variable (M) in
/-- The differential of the ring. -/
noncomputable def ringD : TrivSqZeroExt k (M.basis →₀ k) →ₗ[k] TrivSqZeroExt k (M.basis →₀ k) :=
  TrivSqZeroExt.inrHom k _ ∘ₗ linearD M ∘ₗ TrivSqZeroExt.sndHom k _

/-- The derivation is the differential of the linear part. -/
theorem ringD_apply (t : TrivSqZeroExt k (M.basis →₀ k)) :
    ringD M t = TrivSqZeroExt.inr (linearD M t.snd) := rfl

/-- The differential is that of `M`. -/
theorem toRing_d (x : (extension M).toDGModule.carrier) :
    toRing M ((extension M).toDGModule.d x) = ringD M (toRing M x) :=
  (congrArg (toRing M) (extendD_extensionDifferential M x)).trans
    (toRing_ofRing (TrivSqZeroExt.inr (linearD M (toRing M x).snd)))

/-- The differential of the ring is a derivation. -/
theorem ringD_mul (s t : TrivSqZeroExt k (M.basis →₀ k)) :
    ringD M (s * t) = ringD M s * t + s * ringD M t := by
  simp only [ringD_apply, TrivSqZeroExt.snd_mul, op_smul_eq_smul, map_add, map_smul]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp
  · simp [add_comm]

end Complex

section Product

variable {M N : SemifreeModule (groundAlgebra k).obj} {p : ℕ}

/-- The product of two homogeneous elements has the sum of their degrees. -/
theorem ofRing_mul_mem {m n : ℤ} {s t : TrivSqZeroExt k (M.basis →₀ k)}
    (hs : ofRing M s ∈ (extension M).toDGModule.deg m)
    (ht : ofRing M t ∈ (extension M).toDGModule.deg n) :
    ofRing M (s * t) ∈ (extension M).toDGModule.deg (m + n) := by
  rw [ofRing_mem_iff] at hs ht ⊢
  refine ⟨SetLike.GradedMul.mul_mem hs.1 ht.1, ?_⟩
  rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
  exact add_mem (M.toDGModule.smul_mem hs.1 ht.2) (add_comm n m ▸ M.toDGModule.smul_mem ht.1 hs.2)

/-- The product of the inputs at the positions of `S`. -/
noncomputable def ringProduct (S : Finset (Fin p))
    (x : Fin p → (extension M).toDGModule.Homog) : TrivSqZeroExt k (M.basis →₀ k) :=
  ∏ a ∈ S, toRing M (x a).val

/-- Products of inputs have the sum of the degrees. -/
theorem ofRing_ringProduct_mem (S : Finset (Fin p))
    (x : Fin p → (extension M).toDGModule.Homog) :
    ofRing M (ringProduct S x) ∈ (extension M).toDGModule.deg (∑ a ∈ S, (x a).degree) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ofRing_mem_iff.2 ⟨?_, zero_mem _⟩
    simp [ringProduct, groundDeg]
  | insert a S ha ih =>
    rw [ringProduct, Finset.prod_insert ha, Finset.sum_insert ha]
    exact ofRing_mul_mem ((ofRing_toRing (x a).val).symm ▸ (x a).mem) ih

/-- A product with two inputs of nonzero degrees vanishes. -/
theorem ringProduct_eq_zero {S : Finset (Fin p)} {x : Fin p → (extension M).toDGModule.Homog}
    {a b : Fin p} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (h : (x a).degree ≠ 0)
    (h' : (x b).degree ≠ 0) : ringProduct S x = 0 := by
  rw [ringProduct, ← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _
    (Finset.mem_erase.2 ⟨hab.symm, hb⟩), ← mul_assoc]
  rw [show toRing M (x a).val * toRing M (x b).val = 0 from ?_, zero_mul]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul, fst_toRing_eq_zero h, zero_mul]
    rfl
  · rw [TrivSqZeroExt.snd_mul, fst_toRing_eq_zero h, fst_toRing_eq_zero h']
    simp

/-- The product with one input replaced. -/
theorem ringProduct_slot {S : Finset (Fin p)} {a : Fin p} (ha : a ∈ S)
    (x : Fin p → (extension M).toDGModule.Homog) (z : (extension M).toDGModule.Homog) :
    ringProduct S (DGModule.slot x a z) = toRing M z.val * ringProduct (S.erase a) x := by
  rw [ringProduct, ringProduct, ← Finset.mul_prod_erase _ _ ha,
    show DGModule.slot x a z a = z from Function.update_self a z x]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [show DGModule.slot x a z b = x b from
    Function.update_of_ne (Finset.ne_of_mem_erase hb) z x]

/-- A map of complexes, as a map of rings. -/
noncomputable def ringMap (g : M.toDGModule ⟶ N.toDGModule) :
    TrivSqZeroExt k (M.basis →₀ k) →ₐ[k] TrivSqZeroExt k (N.basis →₀ k) :=
  TrivSqZeroExt.map (show (M.basis →₀ k) →ₗ[k] (N.basis →₀ k) from g.toLinearMap)

/-- The map of rings keeps the scalar part. -/
theorem fst_ringMap (g : M.toDGModule ⟶ N.toDGModule) (t : TrivSqZeroExt k (M.basis →₀ k)) :
    (ringMap g t).fst = t.fst :=
  TrivSqZeroExt.fst_map _ _

/-- The map of rings is the given map on the linear part. -/
theorem snd_ringMap (g : M.toDGModule ⟶ N.toDGModule) (t : TrivSqZeroExt k (M.basis →₀ k)) :
    (ringMap g t).snd = g.toLinearMap t.snd :=
  TrivSqZeroExt.snd_map _ _

/-- Maps of complexes commute with the differentials of the rings. -/
theorem d_ofRing_ringMap (g : M.toDGModule ⟶ N.toDGModule) (t : TrivSqZeroExt k (M.basis →₀ k)) :
    (extension N).toDGModule.d (ofRing N (ringMap g t)) = ofRing N (ringMap g (ringD M t)) := by
  rw [← ofRing_toRing ((extension N).toDGModule.d _), toRing_d, toRing_ofRing]
  refine congrArg (ofRing N) (TrivSqZeroExt.ext ?_ ?_)
  · rw [ringD_apply, ringD_apply, TrivSqZeroExt.fst_inr, fst_ringMap, TrivSqZeroExt.fst_inr]
  · rw [ringD_apply, ringD_apply, TrivSqZeroExt.snd_inr, snd_ringMap, snd_ringMap,
      TrivSqZeroExt.snd_inr]
    exact (g.map_d t.snd).symm

/-- The differential of a product is the sum of the products with one differential. -/
theorem ringD_ringProduct (S : Finset (Fin p)) (x : Fin p → (extension M).toDGModule.Homog) :
    ringD M (ringProduct S x) =
      ∑ a ∈ S, ringProduct S (DGModule.slot x a (x a).boundary) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ringProduct, ringD_apply]
  | insert a S ha ih =>
    have h : ∀ y : Fin p → (extension M).toDGModule.Homog, ringProduct (insert a S) y =
        toRing M (y a).val * ringProduct S y := fun y => Finset.prod_insert ha
    rw [Finset.sum_insert ha, h, ringD_mul, ih, ringProduct_slot (Finset.mem_insert_self a S),
      Finset.erase_insert ha, DGModule.Homog.boundary_val, toRing_d, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [h, show DGModule.slot x b (x b).boundary a = x a from
      Function.update_of_ne (ne_of_mem_of_not_mem hb ha).symm _ x]

/-- A product in which an input of nonzero degree meets a differential vanishes. -/
theorem ringProduct_slot_boundary_eq_zero {S : Finset (Fin p)}
    {x : Fin p → (extension M).toDGModule.Homog} {a b : Fin p} (ha : a ∈ S) (hb : b ∈ S)
    (hab : b ≠ a) (h : (x b).degree ≠ 0) :
    ringProduct S (DGModule.slot x a (x a).boundary) = 0 := by
  rw [ringProduct_slot ha, ringProduct, ← Finset.mul_prod_erase _ _
    (Finset.mem_erase.2 ⟨hab, hb⟩), ← mul_assoc]
  rw [show toRing M (x a).boundary.val * toRing M (x b).val = 0 from ?_, zero_mul]
  rw [DGModule.Homog.boundary_val, toRing_d, ringD_apply]
  refine TrivSqZeroExt.ext ?_ ?_
  · simp
  · simp [fst_toRing_eq_zero h]

/-- The multilinear map that multiplies the inputs and applies a map of complexes. -/
noncomputable def productMap (g : M.toDGModule ⟶ N.toDGModule) (S : Finset (Fin p)) :
    MultilinearMap (𝟙 (groundAlgebra k).obj) (fun _ : Fin p => (extension M).toDGModule) S
      (extension N).toDGModule where
  toFun x := ofRing N (ringMap g (ringProduct S x))
  mem' x := by
    have h := ofRing_mem_iff.1 (ofRing_ringProduct_mem S x)
    refine ofRing_mem_iff.2 ⟨?_, ?_⟩
    · rw [fst_ringMap]
      exact h.1
    · rw [snd_ringMap]
      exact g.map_mem h.2
  congr' h := congrArg (fun t => ofRing N (ringMap g t))
    (Finset.prod_congr rfl fun a ha => by rw [h a ha])
  map_add' {a} ha x n u v hu hv := by
    simp only [ringProduct_slot ha, map_add, add_mul]
  map_smul' {a} ha x e r hr := by
    have h : ofRing N (ringMap g (ringProduct S (DGModule.slot x a ((x a).smul r hr)))) =
        ofRing N ((show k from r) • ringMap g (ringProduct S x)) := by
      rw [ringProduct_slot ha, show toRing M ((x a).smul r hr).val =
        (show k from r) • toRing M (x a).val from toRing_smul r (x a).val, smul_mul_assoc,
        map_smul, ringProduct, ringProduct,
        Finset.mul_prod_erase _ (fun b => toRing M (x b).val) ha]
    rcases eq_or_ne e 0 with rfl | he
    · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, h]
      exact ofRing_smul _ _
    · obtain rfl : r = 0 := eq_zero_of_mem_groundDeg k he hr
      refine h.trans ((congrArg (ofRing N) (zero_smul k _)).trans ((map_zero _).trans ?_))
      refine ((smul_zero _).symm.trans (congrArg (_ • ·) ?_))
      exact (zero_smul k (show Option N.basis →₀ k from
        ofRing N (ringMap g (ringProduct S x)))).symm
  d_apply' x := by
    rw [d_ofRing_ringMap, ringD_ringProduct, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases h : ∃ b ∈ S, b ≠ a ∧ (x b).degree ≠ 0
    · obtain ⟨b, hb, hba, hx⟩ := h
      rw [ringProduct_slot_boundary_eq_zero ha hb hba hx, map_zero, map_zero, smul_zero]
    · push Not at h
      rw [show before S a (fun b => (x b).degree) = 0 from Finset.sum_eq_zero fun b hb => by
        rcases eq_or_ne b a with rfl | hba
        · simp
        · simp [h b hb hba], Int.negOnePow_zero, Units.val_one, one_smul]

/-- The map of rings of an identity. -/
theorem ringMap_id (t : TrivSqZeroExt k (M.basis →₀ k)) : ringMap (𝟙 M.toDGModule) t = t :=
  TrivSqZeroExt.ext (fst_ringMap _ _) (snd_ringMap _ _)

/-- The map of rings of a composite. -/
theorem ringMap_comp {P : SemifreeModule (groundAlgebra k).obj} (g : M.toDGModule ⟶ N.toDGModule)
    (g' : N.toDGModule ⟶ P.toDGModule) (t : TrivSqZeroExt k (M.basis →₀ k)) :
    ringMap (g ≫ g') t = ringMap g' (ringMap g t) :=
  TrivSqZeroExt.ext ((fst_ringMap _ _).trans ((fst_ringMap _ _).trans (fst_ringMap _ _)).symm)
    ((snd_ringMap _ _).trans ((snd_ringMap _ _).trans (congrArg _ (snd_ringMap _ _))).symm)

/-- The product over the preimage of a set is the product of those over the fibres. -/
theorem prod_prod_fibre {R : Type*} [CommMonoid R] {q : ℕ} {α : Fin p → Option (Fin q)}
    {T : Finset (Fin q)} {S : Finset (Fin p)} (hS : IsPreimage α T S) (g : Fin p → R) :
    ∏ j ∈ T, ∏ a ∈ fibre α j, g a = ∏ a ∈ S, g a := by
  rw [← Finset.prod_biUnion]
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext a
    simp [hS a]
  · intro j _ j' _ hjj
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha ha'
    rw [mem_fibre] at ha ha'
    exact hjj (Option.some_injective _ (ha.symm.trans ha'))

/-- Composing products of products gives the product of all inputs. -/
theorem productMap_comp {P : SemifreeModule (groundAlgebra k).obj} {q : ℕ}
    (g : M.toDGModule ⟶ N.toDGModule) (g' : N.toDGModule ⟶ P.toDGModule)
    {α : Fin p → Option (Fin q)} {T : Finset (Fin q)} {S : Finset (Fin p)}
    (hS : IsPreimage α T S) (x : Fin p → (extension M).toDGModule.Homog) :
    (MultilinearMap.comp (fun j => productMap g (fibre α j)) (productMap g' T) hS).toFun x =
      ofRing P (ringMap (g ≫ g') (ringProduct S x)) := by
  change ((crossing α S fun a => (x a).degree).negOnePow : ℤ) • ofRing P (ringMap g'
    (∏ j ∈ T, toRing N (ofRing N (ringMap g (ringProduct (fibre α j) x))))) = _
  have hprod : ∏ j ∈ T, toRing N (ofRing N (ringMap g (ringProduct (fibre α j) x))) =
      ringMap g (ringProduct S x) := by
    simp only [toRing_ofRing, ringProduct, map_prod]
    exact prod_prod_fibre hS _
  rw [hprod, ringMap_comp]
  by_cases h : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (x a).degree ≠ 0 ∧ (x b).degree ≠ 0
  · obtain ⟨a, ha, b, hb, hab, h, h'⟩ := h
    simp [ringProduct_eq_zero ha hb hab h h']
  · push Not at h
    rw [show crossing α S (fun a => (x a).degree) = 0 from Finset.sum_eq_zero fun a ha =>
      Finset.sum_eq_zero fun b hb => ?_]
    · simp
    · split_ifs with hc
      · change (x a).degree * (x b).degree = 0
        by_cases ha' : (x a).degree = 0
        · rw [ha', zero_mul]
        · rw [h a ha b hb hc.1.ne ha', mul_zero]
      · rfl

/-- The product of one input is that input. -/
theorem productMap_singleton (g : M.toDGModule ⟶ N.toDGModule) {S : Finset (Fin p)} {j : Fin p}
    (hS : S = {j}) (x : Fin p → (extension M).toDGModule.Homog) :
    (productMap g S).toFun x = ofRing N (ringMap g (toRing M (x j).val)) := by
  subst hS
  exact congrArg (fun t => ofRing N (ringMap g t)) (Finset.prod_singleton _ j)

end Product

/-- The tuple `(k ⊕ M, …, k ⊕ M)` at the positions of a pointed finite set. -/
noncomputable abbrev extensionTuple (M : SemifreeModule (groundAlgebra k).obj)
    (s : FinPtd.{u + 1}) : SemifreeOperators (groundAlgebra k) :=
  ⟨FinPtd.of s.card, fun _ => extension M⟩

variable (k) in
/-- The functor that takes a complex `M` and a pointed finite set to the tuple
`(k ⊕ M, …, k ⊕ M)`, and a map of complexes and a pointed map to the products over the fibres. -/
noncomputable def operators :
    SemifreeModuleCat (groundAlgebra k).obj × FinPtd.{u + 1} ⥤
      SemifreeOperators (groundAlgebra k) where
  obj P := extensionTuple P.1 P.2
  map {P Q} F :=
    ⟨{ algHom := 𝟙 _, indexHom := F.2, maps := fun j => productMap F.1.hom (fibre F.2 j) }, rfl⟩
  map_id P := Subtype.ext <| ModuleTuple.Hom.ext rfl rfl fun j x =>
    (productMap_singleton (M := P.1) _ (ModuleTuple.fibre_id (n := FinPtd.of.{u} P.2.card) j)
      x).trans ((congrArg _ (ringMap_id _)).trans (ofRing_toRing _))
  map_comp {P Q W} F G := Subtype.ext <| ModuleTuple.Hom.ext (Category.id_comp _).symm rfl
    fun l x => by
      let α : (FinPtd.of.{u} P.2.card) ⟶ FinPtd.of Q.2.card := F.2
      let β : (FinPtd.of.{u} Q.2.card) ⟶ FinPtd.of W.2.card := G.2
      exact (productMap_comp F.1.hom G.1.hom (isPreimage_fibre α β l) x).symm

end ComplementaryLemmas.CoaffineStack
