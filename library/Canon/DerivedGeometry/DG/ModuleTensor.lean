import Canon.DerivedGeometry.DG.HomComplex
import Canon.DerivedGeometry.DG.SemifreeModule

/-!
# The tensor product of a dg module with a semifree one

Over a commutative dg algebra `R`, the tensor product `N ⊗_R F` of a dg module `N` with a
semifree module `F` is free over `N` on the generators of `F`: its elements are the sums of
`x ⊗ e_i`, and `d (x ⊗ e_i) = d x ⊗ e_i + (-1)^|x| ∑_j (x · δ_ij) ⊗ e_j`, for `d e_i = ∑_j δ_ij e_j`
and `x · r = (-1)^(|x| |r|) r x`.

## Main definitions

* `DerivedGeometry.Twist.twistPow A m`: the sign operator `a ↦ (-1)^(m |a|) a`;
* `DerivedGeometry.DGModule.tensorSemifree N F`: the tensor product;
* `DerivedGeometry.DGModule.tensorHom F`: the map `f ↦ f ⊗ 1` on homology of maps.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

namespace Twist

variable {A : DGAlgCat.{u} k}

/-- The operator that multiplies the part of degree `e` by `(-1)^(m e)`. -/
noncomputable def twistPow (A : DGAlgCat.{u} k) (m : ℤ) : A.carrier →+ A.carrier :=
  if Even m then AddMonoidHom.id _ else twist A

lemma twistPow_apply (m : ℤ) {e : ℤ} {a : A.carrier} (ha : a ∈ A.deg e) :
    twistPow A m a = ((m * e).negOnePow : ℤ) • a := by
  unfold twistPow
  split_ifs with h
  · simp [Int.negOnePow_even _ (h.mul_right e)]
  · obtain ⟨l, rfl⟩ := Int.not_even_iff_odd.1 h
    rw [twist_apply ha, show (2 * l + 1) * e = 2 * (l * e) + e by ring, Int.negOnePow_add,
      Int.negOnePow_two_mul, one_mul]

lemma twistPow_mem (m : ℤ) {e : ℤ} {a : A.carrier} (ha : a ∈ A.deg e) :
    twistPow A m a ∈ A.deg e := by
  rw [twistPow_apply m ha]
  exact zsmul_mem ha _

lemma twistPow_mul (m : ℤ) (a b : A.carrier) :
    twistPow A m (a * b) = twistPow A m a * twistPow A m b := by
  unfold twistPow
  split_ifs
  · rfl
  · exact twist_mul a b

lemma twistPow_twistPow (m n : ℤ) (a : A.carrier) :
    twistPow A m (twistPow A n a) = twistPow A (m + n) a := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous e a =>
    rw [twistPow_apply n a.2, map_zsmul, twistPow_apply m a.2, twistPow_apply _ a.2, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add]
    congr 3
    ring

lemma twist_eq_twistPow (a : A.carrier) : twist A a = twistPow A 1 a := by
  simp [twistPow]

lemma d_twistPow (m : ℤ) (a : A.carrier) :
    A.d (twistPow A m a) = (m.negOnePow : ℤ) • twistPow A m (A.d a) := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy => simp [hx, hy, smul_add]
  | @homogeneous e a =>
    rw [twistPow_apply m a.2, twistPow_apply m (A.d_mem a.2), map_zsmul, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add]
    congr 3
    ring

/-- In a commutative dg algebra a homogeneous element moves past any element by a sign
operator. -/
lemma mul_eq_twistPow_mul {R : CommDGAlgCat.{u} k} {e : ℤ} {a : R.obj.carrier}
    (ha : a ∈ R.obj.deg e) (r : R.obj.carrier) : a * r = twistPow R.obj e r * a := by
  induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => simp
  | add x y hx hy => simp [mul_add, add_mul, hx, hy]
  | @homogeneous f r => rw [twistPow_apply e r.2, smul_mul_assoc, R.property ha r.2]

end Twist

open Twist

namespace DGModule

section Leibniz

variable {A : DGAlgCat.{u} k} (N : DGModule A)

/-- The Leibniz rule for any scalar. -/
lemma d_smul_twist (a : A.carrier) (x : N.carrier) :
    N.d (a • x) = A.d a • x + twist A a • N.d x := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add y z hy hz =>
    simp only [add_smul, map_add, hy, hz]
    abel
  | @homogeneous m a => rw [N.d_smul x a.2, twist_apply a.2, smul_assoc]

end Leibniz

variable {R : CommDGAlgCat.{u} k} (N N' : DGModule R.obj) {ι : Type u}

/-- For `c` of degree `m`, the map that takes a combination `∑ r_i e_i` to `∑ (c · r_i) e_i`,
where `c · r = (-1)^(m |r|) r c`. -/
noncomputable def rightMulVec (m : ℤ) (c : N.carrier) :
    (ι →₀ R.obj.carrier) →+ (ι →₀ N.carrier) :=
  Finsupp.mapRange.addMonoidHom
    (AddMonoidHom.mk' (fun r => twistPow R.obj m r • c) fun r s => by rw [map_add, add_smul])

@[simp]
lemma rightMulVec_apply (m : ℤ) (c : N.carrier) (y : ι →₀ R.obj.carrier) (i : ι) :
    N.rightMulVec m c y i = twistPow R.obj m (y i) • c :=
  rfl

lemma rightMulVec_single (m : ℤ) (c : N.carrier) (i : ι) (r : R.obj.carrier) :
    N.rightMulVec m c (Finsupp.single i r) = Finsupp.single i (twistPow R.obj m r • c) := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

lemma rightMulVec_add (m : ℤ) (c c' : N.carrier) (y : ι →₀ R.obj.carrier) :
    N.rightMulVec m (c + c') y = N.rightMulVec m c y + N.rightMulVec m c' y := by
  ext i
  simp

lemma rightMulVec_zsmul (m z : ℤ) (c : N.carrier) (y : ι →₀ R.obj.carrier) :
    N.rightMulVec m (z • c) y = z • N.rightMulVec m c y := by
  ext i
  simp [smul_comm z]

section Tensor

variable (F : SemifreeModule R.obj)

/-- The elements of degree `n` of the tensor product. -/
def tensorDegree (n : ℤ) : AddSubgroup (F.basis →₀ N.carrier) where
  carrier := {x | ∀ i, x i ∈ N.deg (n - F.degree i)}
  add_mem' hx hy i := add_mem (hx i) (hy i)
  zero_mem' _ := zero_mem _
  neg_mem' hx i := neg_mem (hx i)

variable {N F} in
lemma tensor_single_mem {n m : ℤ} {i : F.basis} {c : N.carrier} (hc : c ∈ N.deg m)
    (h : m + F.degree i = n) : Finsupp.single i c ∈ N.tensorDegree F n := by
  classical
  intro j
  rw [Finsupp.single_apply]
  split
  · subst_vars
    rwa [add_sub_cancel_right]
  · exact zero_mem _

/-- A map on the tensor product given on each `x ⊗ e_i` with `x` homogeneous. -/
noncomputable def tensorLift {V : Type u} [AddCommGroup V]
    (f : ∀ (_ : F.basis) (m : ℤ), N.deg m →+ V) : (F.basis →₀ N.carrier) →+ V :=
  letI := N.isInternal.chooseDecomposition
  Finsupp.liftAddHom fun i =>
    (DirectSum.toAddMonoid (f i)).comp (decomposeAddEquiv N.deg).toAddMonoidHom

variable {N F} in
lemma tensorLift_single {V : Type u} [AddCommGroup V]
    (f : ∀ (_ : F.basis) (m : ℤ), N.deg m →+ V) (i : F.basis) {m : ℤ} {c : N.carrier}
    (hc : c ∈ N.deg m) : N.tensorLift F f (Finsupp.single i c) = f i m ⟨c, hc⟩ := by
  let := N.isInternal.chooseDecomposition
  simp [tensorLift, decompose_of_mem N.deg hc]

variable {N F} in
/-- Induction on the tensor product: sums of `x ⊗ e_i` with `x` homogeneous. -/
theorem tensor_induction_on {p : (F.basis →₀ N.carrier) → Prop} (x : F.basis →₀ N.carrier)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (single : ∀ i m c, c ∈ N.deg m → p (Finsupp.single i c)) : p x := by
  let := N.isInternal.chooseDecomposition
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single i c =>
    induction c using DirectSum.Decomposition.inductionOn N.deg with
    | zero => simpa using zero
    | add c c' hc hc' => simpa using add _ _ hc hc'
    | @homogeneous m c => exact single i m c c.2

lemma tensor_isInternal : DirectSum.IsInternal (N.tensorDegree F) := by
  classical
  let split : (F.basis →₀ N.carrier) →+ ⨁ n, N.tensorDegree F n :=
    N.tensorLift F fun i m => (DirectSum.of _ (m + F.degree i)).comp
      (((Finsupp.singleAddHom i).comp (N.deg m).subtype).codRestrict (N.tensorDegree F _)
        fun c => tensor_single_mem c.2 rfl)
  have hsplit : ∀ {i : F.basis} {m n : ℤ} {c : N.carrier} (hc : c ∈ N.deg m)
      (h : m + F.degree i = n), split (Finsupp.single i c) =
        DirectSum.of (fun n => N.tensorDegree F n) n ⟨Finsupp.single i c, tensor_single_mem hc h⟩ := by
    intro i m n c hc h
    subst h
    exact tensorLift_single _ i hc
  refine Function.bijective_iff_has_inverse.2 ⟨split, fun z => ?_, fun x => ?_⟩
  · induction z using DirectSum.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | of n x =>
      rw [DirectSum.coeAddMonoidHom_of]
      obtain ⟨x, hx⟩ := x
      have key : split (∑ i ∈ x.support, Finsupp.single i (x i)) =
          DirectSum.of (fun n => N.tensorDegree F n) n ⟨∑ i ∈ x.support, Finsupp.single i (x i),
            sum_mem fun i _ => tensor_single_mem (hx i) (sub_add_cancel _ _)⟩ := by
        rw [map_sum, Finset.sum_congr rfl fun i _ => hsplit (hx i) (sub_add_cancel _ _), ← map_sum]
        exact congrArg _ (Subtype.ext (by simp))
      have e : (∑ i ∈ x.support, Finsupp.single i (x i)) = x := x.sum_single
      simp only [e] at key
      exact key
  · induction x using tensor_induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i m c hc => rw [hsplit hc rfl, DirectSum.coeAddMonoidHom_of]

/-- The differential of the tensor product. -/
noncomputable def tensorDiff : (F.basis →₀ N.carrier) →+ (F.basis →₀ N.carrier) :=
  N.tensorLift F fun i m => AddMonoidHom.mk'
    (fun c => Finsupp.single i (N.d c.1) +
      (m.negOnePow : ℤ) • N.rightMulVec m c.1 (F.differential i))
    fun a b => by
      simp only [AddSubgroup.coe_add, map_add, Finsupp.single_add, rightMulVec_add, smul_add]
      abel

variable {N F} in
lemma tensorDiff_single (i : F.basis) {m : ℤ} {c : N.carrier} (hc : c ∈ N.deg m) :
    N.tensorDiff F (Finsupp.single i c) =
      Finsupp.single i (N.d c) + (m.negOnePow : ℤ) • N.rightMulVec m c (F.differential i) :=
  tensorLift_single _ i hc

lemma tensorDiff_rightMulVec {m : ℤ} {c : N.carrier} (hc : c ∈ N.deg m)
    (y : F.basis →₀ R.obj.carrier) :
    N.tensorDiff F (N.rightMulVec m c y) = N.rightMulVec (m - 1) (N.d c) y +
      (m.negOnePow : ℤ) • N.rightMulVec m c (SemifreeModule.extendD R.obj F.differential y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz =>
    simp only [map_add, hy, hz, smul_add]
    abel
  | single i r =>
    induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add r s hr hs =>
      simp only [Finsupp.single_add, map_add, hr, hs, smul_add]
      abel
    | @homogeneous e r =>
      rw [rightMulVec_single, tensorDiff_single i (N.smul_mem (twistPow_mem m r.2) hc),
        SemifreeModule.extendD_single, map_add, rightMulVec_single, rightMulVec_single,
        d_smul_twist, d_twistPow, Finsupp.single_add, smul_add, twist_eq_twistPow,
        twistPow_twistPow]
      have h1 : twistPow R.obj (m - 1) (r : R.obj.carrier) =
          twistPow R.obj (1 + m) (r : R.obj.carrier) := by
        rw [twistPow_apply _ r.2, twistPow_apply _ r.2]
        congr 2
        rw [Int.negOnePow_eq_iff]
        exact ⟨-e, by ring⟩
      have h2 : N.rightMulVec (e + m) (twistPow R.obj m (r : R.obj.carrier) • c)
            (F.differential i) =
          (e.negOnePow : ℤ) • N.rightMulVec m c (twist R.obj r • F.differential i) := by
        ext j
        rw [Finsupp.smul_apply, rightMulVec_apply, rightMulVec_apply, Finsupp.smul_apply,
          smul_eq_mul, twistPow_mul, smul_smul, twist_eq_twistPow, twistPow_twistPow,
          twistPow_apply (m + 1) r.2, smul_mul_assoc, smul_assoc, smul_smul, ← twistPow_twistPow,
          ← mul_eq_twistPow_mul (twistPow_mem m r.2), twistPow_apply m r.2, smul_mul_assoc,
          smul_assoc, ← Units.val_mul, ← Int.negOnePow_add]
        congr 2
        rw [Int.negOnePow_eq_iff]
        exact ⟨-e, by ring⟩
      rw [h1, h2, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, smul_assoc,
        Finsupp.smul_single, show (e + m + e).negOnePow = m.negOnePow by
          rw [Int.negOnePow_eq_iff]; exact ⟨e, by ring⟩]
      abel

/-- The *tensor product* `N ⊗_R F` of a dg module with a semifree dg module over a commutative dg
algebra, written on the generators of `F`.

See more: loday-vallette-algebraic-operads p.37
Convention: over a commutative dg algebra in place of the ground field; right multiplication on `N` is left multiplication with the Koszul sign. -/
noncomputable def tensorSemifree : DGModule R.obj where
  carrier := F.basis →₀ N.carrier
  deg := N.tensorDegree F
  isInternal := N.tensor_isInternal F
  smul_mem {m n a x} ha hx i := by
    rw [Finsupp.smul_apply, show m + n - F.degree i = m + (n - F.degree i) by ring]
    exact N.smul_mem ha (hx i)
  d := N.tensorDiff F
  d_mem {n x} hx := by
    rw [← x.sum_single, Finsupp.sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [tensorDiff_single i (hx i)]
    refine add_mem (tensor_single_mem (N.d_mem (hx i)) (by ring))
      (zsmul_mem ?_ _)
    intro j
    rw [rightMulVec_apply]
    convert N.smul_mem (twistPow_mem _ (F.differential_mem i j)) (hx i) using 2
    ring
  d_d x := by
    induction x using tensor_induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single i m c hc =>
      rw [tensorDiff_single i hc, map_add, map_zsmul, tensorDiff_single i (N.d_mem hc),
        N.tensorDiff_rightMulVec F hc, N.d_d, F.differential_sq i]
      simp [Int.negOnePow_sub]
  d_smul {e a} x ha := by
    induction x using tensor_induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]
      abel
    | single i m c hc =>
      have h : N.rightMulVec (e + m) (a • c) (F.differential i) =
          a • N.rightMulVec m c (F.differential i) := by
        ext j
        rw [Finsupp.smul_apply, rightMulVec_apply, rightMulVec_apply, smul_smul, smul_smul,
          mul_eq_twistPow_mul ha, twistPow_twistPow]
      rw [Finsupp.smul_single, tensorDiff_single i (N.smul_mem ha hc), tensorDiff_single i hc,
        N.d_smul _ ha, h, Finsupp.single_add, smul_add, smul_add, Finsupp.smul_single,
        smul_comm a ((m.negOnePow : ℤ)), smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        Finsupp.smul_single, Finsupp.smul_single]
      abel

end Tensor

section Map

variable {N N'} (F : SemifreeModule R.obj)

/-- The map `f ⊗ 1` on tensor products, `x ⊗ e_i ↦ f x ⊗ e_i`. -/
noncomputable def tensorMap (f : N.carrier →+ N'.carrier) :
    (N.tensorSemifree F).carrier →+ (N'.tensorSemifree F).carrier :=
  Finsupp.mapRange.addMonoidHom f

lemma tensorMap_add (f g : N.carrier →+ N'.carrier) :
    tensorMap F (f + g) = tensorMap F f + tensorMap F g :=
  AddMonoidHom.ext fun _ => Finsupp.ext fun _ => rfl

lemma tensorMap_mem_gradedHom {n : ℤ} {f : N.carrier →+ N'.carrier} (hf : f ∈ gradedHom N N' n) :
    tensorMap F f ∈ gradedHom (N.tensorSemifree F) (N'.tensorSemifree F) n := by
  refine ⟨fun {m} (x : F.basis →₀ N.carrier) hx i => ?_,
    fun {e a} ha (x : F.basis →₀ N.carrier) => Finsupp.ext fun i => hf.2 ha (x i)⟩
  change f (x i) ∈ N'.deg _
  rw [show m + n - F.degree i = m - F.degree i + n by ring]
  exact hf.1 (hx i)

lemma homD_tensorMap {n : ℤ} {f : N.carrier →+ N'.carrier} (hf : f ∈ gradedHom N N' n) :
    homD (N.tensorSemifree F) (N'.tensorSemifree F) n (tensorMap F f) =
      tensorMap F (homD N N' n f) := by
  let L : (F.basis →₀ N.carrier) →+ (F.basis →₀ N'.carrier) :=
    homD (N.tensorSemifree F) (N'.tensorSemifree F) n (tensorMap F f)
  let L' : (F.basis →₀ N.carrier) →+ (F.basis →₀ N'.carrier) :=
    tensorMap F (homD N N' n f)
  suffices H : ∀ x, L x = L' x from AddMonoidHom.ext H
  intro x
  induction x using tensor_induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i m c hc =>
    have h : Finsupp.mapRange f (map_zero f) (N.rightMulVec m c (F.differential i)) =
        N'.rightMulVec (m + n) (f c) (F.differential i) := by
      ext j
      rw [Finsupp.mapRange_apply, rightMulVec_apply, rightMulVec_apply]
      induction (F.differential i j) using DirectSum.Decomposition.inductionOn R.obj.deg with
      | zero => simp
      | add r s hr hs => simp [add_smul, hr, hs]
      | @homogeneous e r =>
        rw [twistPow_apply m r.2, twistPow_apply _ r.2, smul_assoc, map_zsmul, hf.2 r.2,
          smul_assoc, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        congr 3
        ring
    change N'.tensorDiff F (Finsupp.mapRange f (map_zero f) (Finsupp.single i c)) -
        (n.negOnePow : ℤ) • Finsupp.mapRange f (map_zero f) (N.tensorDiff F (Finsupp.single i c)) =
      Finsupp.mapRange (homD N N' n f) (map_zero _) (Finsupp.single i c)
    rw [Finsupp.mapRange_single, Finsupp.mapRange_single, tensorDiff_single i (hf.1 hc),
      tensorDiff_single i hc, homD_apply, Finsupp.mapRange_add (map_add f), Finsupp.mapRange_single,
      show ∀ (z : ℤ) (y : F.basis →₀ N.carrier), Finsupp.mapRange f (map_zero f) (z • y) =
        z • Finsupp.mapRange f (map_zero f) y from fun z y => map_zsmul (Finsupp.mapRange.addMonoidHom f) z y, h, Finsupp.single_sub,
      ← Finsupp.smul_single, smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      add_comm n m]
    abel

/-- The map `f ↦ f ⊗ 1` on homology classes of maps. -/
noncomputable def tensorHom (n : ℤ) :
    homHomology N N' n →+ homHomology (N.tensorSemifree F) (N'.tensorSemifree F) n :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' (fun f => homClass ⟨tensorMap F f.1, tensorMap_mem_gradedHom F f.2.1, by
      change homD _ _ n (tensorMap F f.1) = 0
      rw [homD_tensorMap F f.2.1, show homD N N' n f.1 = 0 from f.2.2]
      exact AddMonoidHom.ext fun x => Finsupp.ext fun i => rfl⟩)
      fun f g => congrArg homClass (Subtype.ext (tensorMap_add F f.1 g.1)))
    fun f hf => by
      obtain ⟨g, hg, hgf⟩ := AddSubgroup.mem_map.1 hf
      refine (homClass_eq_zero_iff _).2 ⟨tensorMap F g, tensorMap_mem_gradedHom F hg, ?_⟩
      rw [homD_tensorMap F hg, hgf]
      rfl

end Map

end DGModule

end DerivedGeometry
