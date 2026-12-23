import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.DerivedGeometry.DG.TensorProduct
import Canon.DerivedGeometry.DG.ModuleTensor
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearTarget

/-!
# Partial derivatives on a semifree algebra

For a semifree algebra `A` the assignment `g ↦ g ⊗ 1 + 1 ⊗ e_g` on generators extends to an
algebra map into `A ⊗ (k ⊕ k⟨generators⟩)`, the second factor being a square-zero extension.  Its
first component is the identity and its second one is the vector of partial derivatives, with
the Koszul sign.

* `DerivedGeometry.FreeGenerators.jet`: the algebra map;
* `DerivedGeometry.FreeGenerators.partialD`: the partial derivatives;
* `DerivedGeometry.FreeGenerators.partialD_gen_mul`: the Leibniz rule at a generator.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry.FreeGenerators

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- The square-zero extension of `k` by the generators. -/
noncomputable abbrev unitTarget : CommDGAlgCat.{u} k :=
  linearTarget k k G.degree

/-- The target of the jets. -/
noncomputable abbrev jetTarget : CommDGAlgCat.{u} k :=
  tensor A G.unitTarget

/-- A generator, as an element of the square-zero extension. -/
noncomputable def unitGen (i : G.Index) : G.unitTarget.obj.carrier :=
  (TrivSqZeroExt.inr (Finsupp.single i 1) : LinearCarrier k G.Index)

/-- The scalar component in the square-zero extension. -/
noncomputable def unitFst : G.unitTarget.obj.carrier →ₗ[k] k :=
  ((TrivSqZeroExt.fstHom k k (G.Index →₀ k)).toLinearMap : LinearCarrier k G.Index →ₗ[k] k)

/-- The coordinates in the square-zero extension. -/
noncomputable def unitSnd : G.unitTarget.obj.carrier →ₗ[k] (G.Index →₀ k) :=
  (TrivSqZeroExt.sndHom k (G.Index →₀ k) : LinearCarrier k G.Index →ₗ[k] (G.Index →₀ k))

theorem unit_ext {x y : G.unitTarget.obj.carrier} (h₁ : G.unitFst x = G.unitFst y)
    (h₂ : G.unitSnd x = G.unitSnd y) : x = y :=
  TrivSqZeroExt.ext h₁ h₂

theorem unitFst_one : G.unitFst 1 = 1 :=
  TrivSqZeroExt.fst_one (R := k) (M := G.Index →₀ k)

theorem unitSnd_one : G.unitSnd 1 = 0 :=
  TrivSqZeroExt.snd_one (R := k) (M := G.Index →₀ k)

theorem unitFst_unitGen (i : G.Index) : G.unitFst (G.unitGen i) = 0 :=
  TrivSqZeroExt.fst_inr k (Finsupp.single i 1)

theorem unitSnd_unitGen (i : G.Index) : G.unitSnd (G.unitGen i) = Finsupp.single i 1 :=
  TrivSqZeroExt.snd_inr (R := k) (M := G.Index →₀ k) _

theorem unitFst_mul (x y : G.unitTarget.obj.carrier) :
    G.unitFst (x * y) = G.unitFst x * G.unitFst y :=
  TrivSqZeroExt.fst_mul (R := k) (M := G.Index →₀ k) x y

theorem unitSnd_mul (x y : G.unitTarget.obj.carrier) :
    G.unitSnd (x * y) = G.unitFst x • G.unitSnd y + G.unitFst y • G.unitSnd x :=
  (TrivSqZeroExt.snd_mul (R := k) (M := G.Index →₀ k) x y).trans
    (congrArg (G.unitFst x • G.unitSnd y + ·) (op_smul_eq_smul _ _))

theorem unitGen_mul_unitGen (i j : G.Index) : G.unitGen i * G.unitGen j = 0 :=
  TrivSqZeroExt.inr_mul_inr _ _ _

/-- The first component of a jet. -/
noncomputable def jetFst : TensorCarrier A G.unitTarget →ₗ[k] A.obj.carrier :=
  TensorProduct.lift (LinearMap.mk₂ k
      (fun (a : A.obj.carrier) (x : G.unitTarget.obj.carrier) => G.unitFst x • a)
      (fun a b x => smul_add _ a b) (fun c a x => smul_comm _ c a)
      (fun a x y => by rw [map_add, add_smul])
      (fun c a x => by rw [map_smul, smul_assoc])) ∘ₗ
    (GradedTensorProduct.of k A.obj.deg G.unitTarget.obj.deg).symm.toLinearMap

/-- The second component of a jet. -/
noncomputable def jetSnd : TensorCarrier A G.unitTarget →ₗ[k] (G.Index →₀ A.obj.carrier) :=
  TensorProduct.lift (LinearMap.mk₂ k
      (fun (a : A.obj.carrier) (x : G.unitTarget.obj.carrier) =>
        (G.unitSnd x).mapRange (fun c : k => c • a) (zero_smul k a))
      (fun a b x => by ext j; simp [smul_add])
      (fun c a x => by ext j; simp [smul_comm c])
      (fun a x y => by ext j; simp [add_smul])
      (fun c a x => by ext j; simp [mul_smul])) ∘ₗ
    (GradedTensorProduct.of k A.obj.deg G.unitTarget.obj.deg).symm.toLinearMap

theorem jetFst_tm (a : A.obj.carrier) (x : G.unitTarget.obj.carrier) :
    G.jetFst (tm a x) = G.unitFst x • a :=
  rfl

theorem jetSnd_tm_apply (a : A.obj.carrier) (x : G.unitTarget.obj.carrier) (j : G.Index) :
    G.jetSnd (tm a x) j = G.unitSnd x j • a :=
  rfl

theorem unitGen_mem (i : G.Index) : G.unitGen i ∈ G.unitTarget.obj.deg (G.degree i : ℤ) :=
  ⟨fun _ => G.unitFst_unitGen i, fun j hj => (DFunLike.congr_fun (G.unitSnd_unitGen i) j).trans
    (Finsupp.single_eq_of_ne (fun e => hj (by rw [e])))⟩

/-- The value of the jet at a generator. -/
noncomputable def jetValue (i : G.Index) : G.jetTarget.obj.carrier :=
  tm (B := G.unitTarget) (G.gen i) 1 + tm (B := G.unitTarget) 1 (G.unitGen i)

theorem jetValue_mem (i : G.Index) : G.jetValue i ∈ G.jetTarget.obj.deg (G.degree i : ℤ) := by
  refine add_mem ?_ ?_
  · have h := tm_mem (G.gen_mem i) (SetLike.one_mem_graded G.unitTarget.obj.deg)
    rwa [add_zero] at h
  · have h := tm_mem (SetLike.one_mem_graded A.obj.deg) (G.unitGen_mem i)
    rwa [zero_add] at h

theorem jetFst_tm_one_mul (a : A.obj.carrier) (X : TensorCarrier A G.unitTarget) :
    G.jetFst (tm a 1 * X) = a * G.jetFst X := by
  induction X using tensor_induction with
  | h0 => simp
  | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | h p q b x hb hx =>
    rw [tm_mul a x (SetLike.one_mem_graded G.unitTarget.obj.deg) hb, zero_mul,
      Int.negOnePow_zero, Units.val_one, one_smul, one_mul, jetFst_tm, jetFst_tm, mul_smul_comm]

theorem jetSnd_tm_one_mul (a : A.obj.carrier) (X : TensorCarrier A G.unitTarget) :
    G.jetSnd (tm a 1 * X) = a • G.jetSnd X := by
  induction X using tensor_induction with
  | h0 => simp
  | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, smul_add]
  | h p q b x hb hx =>
    rw [tm_mul a x (SetLike.one_mem_graded G.unitTarget.obj.deg) hb, zero_mul,
      Int.negOnePow_zero, Units.val_one, one_smul, one_mul]
    ext j
    rw [Finsupp.smul_apply, smul_eq_mul, jetSnd_tm_apply, jetSnd_tm_apply, mul_smul_comm]

theorem jetFst_unitGen_mul (i : G.Index) (X : TensorCarrier A G.unitTarget) :
    G.jetFst (tm 1 (G.unitGen i) * X) = 0 := by
  induction X using tensor_induction with
  | h0 => simp
  | hadd x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | h p q b x hb hx =>
    rw [tm_mul 1 x (G.unitGen_mem i) hb, map_zsmul, jetFst_tm, unitFst_mul, unitFst_unitGen,
      zero_mul, zero_smul, smul_zero]

theorem jetSnd_unitGen_mul (i : G.Index) (X : TensorCarrier A G.unitTarget) :
    G.jetSnd (tm 1 (G.unitGen i) * X) =
      Finsupp.single i (Twist.twistPow A.obj (G.degree i : ℤ) (G.jetFst X)) := by
  induction X using tensor_induction with
  | h0 => simp
  | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, map_add, Finsupp.single_add]
  | h p q b x hb hx =>
    rw [tm_mul 1 x (G.unitGen_mem i) hb, one_mul, map_zsmul, jetFst_tm,
      Twist.twistPow_apply _ (Submodule.smul_mem _ _ hb), ← Finsupp.smul_single]
    congr 1
    ext j
    rw [jetSnd_tm_apply, unitSnd_mul, unitFst_unitGen, unitSnd_unitGen, zero_smul, zero_add]
    by_cases h : j = i
    · subst h
      simp
    · simp [Finsupp.single_eq_of_ne h]

variable [Algebra ℚ k]

/-- The jet of an element. -/
noncomputable def jet : A.obj.carrier →ₐ[k] TensorCarrier A G.unitTarget :=
  AlgHom.ofLinearMap (G.extend (S := G.jetTarget) G.jetValue)
    (G.extend_one (S := G.jetTarget) G.jetValue)
    (G.extend_mul (S := G.jetTarget) G.jetValue_mem)

theorem jet_mem {m : ℤ} {r : A.obj.carrier} (hr : r ∈ A.obj.deg m) :
    G.jet r ∈ tensorDeg A G.unitTarget m :=
  G.extend_mem_deg (S := G.jetTarget) G.jetValue_mem hr

theorem jet_gen (i : G.Index) :
    G.jet (G.gen i) = tm (G.gen i) 1 + tm 1 (G.unitGen i) :=
  G.extend_gen (S := G.jetTarget) G.jetValue_mem i

theorem jetFst_jet (r : A.obj.carrier) : G.jetFst (G.jet r) = r := by
  induction r using G.induction_on with
  | hone => rw [map_one, tm_one, jetFst_tm, unitFst_one, one_smul]
  | hzero => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha => simp [ha]
  | hgen i a ha =>
    rw [map_mul, jet_gen, add_mul, map_add, jetFst_tm_one_mul, jetFst_unitGen_mul, ha, add_zero]

/-- The *partial derivatives* of an element. -/
noncomputable def partialD : A.obj.carrier →ₗ[k] (G.Index →₀ A.obj.carrier) :=
  G.jetSnd ∘ₗ G.jet.toLinearMap

theorem partialD_apply (r : A.obj.carrier) : G.partialD r = G.jetSnd (G.jet r) := rfl

theorem partialD_one : G.partialD 1 = 0 := by
  ext j
  rw [partialD_apply, map_one, tm_one, jetSnd_tm_apply, unitSnd_one, Finsupp.zero_apply,
    zero_smul, Finsupp.zero_apply]

/-- The Leibniz rule at a generator. -/
theorem partialD_gen_mul (i : G.Index) (r : A.obj.carrier) :
    G.partialD (G.gen i * r) =
      G.gen i • G.partialD r + Finsupp.single i (Twist.twistPow A.obj (G.degree i : ℤ) r) := by
  rw [partialD_apply, map_mul, jet_gen, add_mul, map_add, jetSnd_tm_one_mul, jetSnd_unitGen_mul,
    jetFst_jet, partialD_apply]

theorem partialD_gen (i : G.Index) : G.partialD (G.gen i) = Finsupp.single i 1 := by
  have h := G.partialD_gen_mul i 1
  rwa [mul_one, partialD_one, smul_zero, zero_add,
    Twist.twistPow_apply _ (SetLike.one_mem_graded A.obj.deg), mul_zero, Int.negOnePow_zero,
    Units.val_one, one_smul] at h

/-- The partial derivative at a generator of degree `e` lowers degrees by `e`. -/
theorem partialD_mem {m : ℤ} {r : A.obj.carrier} (hr : r ∈ A.obj.deg m) (j : G.Index) :
    G.partialD r j ∈ A.obj.deg (m - G.degree j) := by
  rw [partialD_apply]
  have h := G.jet_mem hr
  generalize G.jet r = X at h
  induction h using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Finsupp.add_apply]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, Finsupp.smul_apply]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨p, q, a, b, rfl, ha, hb, rfl⟩ := hx
    rw [jetSnd_tm_apply]
    by_cases hj : (G.degree j : ℤ) = q
    · rw [hj, add_sub_cancel_right]
      exact Submodule.smul_mem _ _ ha
    · rw [show G.unitSnd b j = 0 from hb.2 j hj, zero_smul]
      exact zero_mem _

omit [Algebra ℚ k] in
/-- An element of the target is its first component and the combination of its second one. -/
theorem eq_add_sum_jetSnd (X : TensorCarrier A G.unitTarget) :
    X = tm (G.jetFst X) 1 + (G.jetSnd X).sum fun j a => tm a (G.unitGen j) := by
  induction X using tensor_induction with
  | h0 => simp [zero_tm]
  | hadd x y hx hy =>
    conv_lhs => rw [hx, hy]
    rw [map_add, map_add, add_tm, Finsupp.sum_add_index'
      (h := fun j a => tm (B := G.unitTarget) a (G.unitGen j)) (fun j => zero_tm _)
      (fun j a b => add_tm a b _)]
    abel
  | h p q b x hb _ =>
    suffices ∀ w : G.Index →₀ k,
        tm (B := G.unitTarget) b (w.sum fun j c => c • G.unitGen j) =
          (w.mapRange (fun c : k => c • b) (zero_smul k b)).sum fun j a => tm a (G.unitGen j) by
      have hs : G.jetSnd (tm b x) =
          (G.unitSnd x).mapRange (fun c : k => c • b) (zero_smul k b) :=
        Finsupp.ext fun j => by rw [jetSnd_tm_apply, Finsupp.mapRange_apply]
      rw [jetFst_tm, hs, ← this, smul_tm, ← tm_smul, ← tm_add]
      congr 1
      refine G.unit_ext ?_ ?_
      · simp [map_finsuppSum, unitFst_one, unitFst_unitGen]
      · simp [map_finsuppSum, unitSnd_one, unitSnd_unitGen]
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp [tm_zero]
    | add v w hv hw =>
      rw [Finsupp.mapRange_add (fun a c => add_smul a c b),
        Finsupp.sum_add_index' (h := fun j c => c • G.unitGen j) (fun j => zero_smul _ _)
          (fun j a c => add_smul a c _), tm_add,
        Finsupp.sum_add_index' (h := fun j a => tm (B := G.unitTarget) a (G.unitGen j))
          (fun j => zero_tm _) (fun j a c => add_tm a c _), hv, hw]
    | single j c =>
      rw [Finsupp.mapRange_single,
        Finsupp.sum_single_index (h := fun j c => c • G.unitGen j) (zero_smul _ _),
        Finsupp.sum_single_index (h := fun j a => tm (B := G.unitTarget) a (G.unitGen j))
          (zero_tm _), smul_tm, ← tm_smul]

omit [Algebra ℚ k] in
/-- Two elements with vanishing first component have product zero. -/
theorem mul_eq_zero_of_jetFst {X Y : TensorCarrier A G.unitTarget} (hX : G.jetFst X = 0)
    (hY : G.jetFst Y = 0) : X * Y = 0 := by
  have key : ∀ (a b : A.obj.carrier) (i j : G.Index),
      tm (B := G.unitTarget) a (G.unitGen i) * tm b (G.unitGen j) = 0 := by
    intro a b i j
    induction b using DirectSum.Decomposition.inductionOn A.obj.deg with
    | zero => rw [zero_tm, mul_zero]
    | add b b' h h' => rw [add_tm, mul_add, h, h', add_zero]
    | @homogeneous p b =>
      rw [tm_mul a _ (G.unitGen_mem i) b.2]
      rw [unitGen_mul_unitGen, tm_zero, smul_zero]
  rw [G.eq_add_sum_jetSnd X, G.eq_add_sum_jetSnd Y, hX, hY, zero_tm, zero_add, zero_add,
    Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ => key _ _ i j

end DerivedGeometry.FreeGenerators
