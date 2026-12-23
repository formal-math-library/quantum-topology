/-
A-infinity modules over a differential algebra that is read as an A-infinity algebra.
-/
import Canon.BorderedFloer.AInfinityModule.Witnesses.AInfinityAlgebra
import Canon.BorderedFloer.AInfinityModule.Witnesses.DGModule
import Canon.BorderedFloer.AInfinityModule.Witnesses.Words
import Canon.BorderedFloer.GroundedAlgebra.Sanity
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Finsupp.Pointwise

/-!
# The source's modules over a differential algebra

A differential algebra is an A∞ algebra whose operations with more than two inputs vanish.  The
source's strictly unital A∞ modules over it are those of the definition, once a basis is chosen.

## Main definitions

* `BorderedFloer.AInfinityModuleTest.IsGround`: the algebra as a bimodule over the ground ring.

## Main results

* `BorderedFloer.AInfinityModuleTest.IsGround.isSourceAlgebra`: a differential algebra is an A∞
  algebra.
* `BorderedFloer.AInfinityModuleTest.IsSourceModule.exists_module`: a basis can be chosen.
* `BorderedFloer.AInfinityModuleTest.IsSourceModule.exists_dga`: the A∞ algebras without higher
  operations are differential algebras, with the same modules.
* `BorderedFloer.AInfinityModuleTest.exists_isSourceModule`: the modules of the definition are
  modules in the sense of the source.
-/

open Module MulOpposite FurtherNotions

namespace BorderedFloer.AInfinityModuleTest

open GroundedAlgebraTest

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]

/-- The terms of the algebra in the relations are those of the source, with the operations of a
differential algebra: the differential, the product, and zero. -/
theorem algebraTerms_eq_insertSum (D : GroundedDGA A I) {G G' : Type*}
    {f : List A → G → G' →₀ ZMod 2} (hf : ∀ pre post, f (pre ++ 0 :: post) = 0) (as : List A) :
    algebraTerms D f as = insertSum (lowProducts D.d) f as := by
  induction as generalizing f with
  | nil => simp [algebraTerms_nil, insertSum]
  | cons a l ih =>
    rw [insertSum_cons, ← ih fun pre post => hf (a :: pre) post]
    cases l with
    | nil => simp [algebraTerms_nil, algebraTerms_singleton, lowProducts]
    | cons b r =>
      rw [algebraTerms_cons, List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_eq_zero fun t ht => ?_, zero_add, add_comm (f _)]
      · simp [lowProducts]
      · obtain ⟨c, r, rfl⟩ := List.exists_cons_of_length_pos
          (Nat.zero_lt_of_lt (Finset.mem_range.1 ht))
        exact hf [] _

/-- The ground ring `F₂^I` acts on the algebra on both sides by the idempotents of `D`. -/
structure IsGround (D : GroundedDGA A I) [Module (I → ZMod 2) A] [Module (I → ZMod 2)ᵐᵒᵖ A] :
    Prop where
  /-- The action from the left. -/
  left : ∀ i a, (Pi.single i 1 : I → ZMod 2) • a = D.ι i * a
  /-- The action from the right. -/
  right : ∀ i a, op (Pi.single i 1 : I → ZMod 2) • a = a * D.ι i

/-- The idempotents span the ground ring. -/
theorem ground_induction {P : (I → ZMod 2) → Prop} (h₀ : P 0) (h₁ : ∀ i, P (Pi.single i 1))
    (h₂ : ∀ c d, P c → P d → P (c + d)) (c : I → ZMod 2) : P c := by
  rw [← Finset.univ_sum_single c]
  refine Finset.sum_induction _ P h₂ h₀ fun i _ => ?_
  obtain e | e := zmodTwo (c i)
  · rw [e, Pi.single_zero]
    exact h₀
  · rw [e]
    exact h₁ i

namespace IsGround

variable {D : GroundedDGA A I} [Module (I → ZMod 2) A] [Module (I → ZMod 2)ᵐᵒᵖ A]

/-- The ground ring acts by the multiplication with its elements. -/
theorem smul_eq (h : IsGround D) (c : I → ZMod 2) (a : A) :
    c • a = (∑ i, c i • D.ι i) * a ∧ op c • a = a * ∑ i, c i • D.ι i := by
  induction c using ground_induction with
  | h₀ => simp
  | h₁ i => simp [h.left, h.right, Pi.single_apply]
  | h₂ c d hc hd => simp [add_smul, add_mul, mul_add, Finset.sum_add_distrib, hc, hd]

/-- A differential algebra is an A∞ algebra with a strict unit. -/
theorem isSourceAlgebra (h : IsGround D) :
    IsSourceAlgebra (I → ZMod 2) (lowProducts D.d) ∧ IsStrictUnit (lowProducts D.d) 1 := by
  have hd (c : I → ZMod 2) : D.d (∑ i, c i • D.ι i) = 0 := by simp [D.d_ι]
  refine ⟨⟨rfl, fun pre a b post => ?_, fun pre a c b post => ?_, fun c a post => ?_,
    fun pre a c => ?_, ((iff_ainfty D.d D.ι D.ι_mul_ι D.sum_ι D.ι_ne_zero).1 ⟨D, rfl, rfl⟩).2.2⟩,
    one_mul, mul_one, fun as h₂ h₁ => ?_⟩
  · rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, _ | ⟨q', post⟩⟩ <;>
      simp [lowProducts, add_mul, mul_add]
  · rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, post⟩ <;>
      simp [lowProducts, (h.smul_eq c _).1, (h.smul_eq c _).2, mul_assoc]
  · rcases post with _ | ⟨q, _ | ⟨q', post⟩⟩ <;>
      simp [lowProducts, (h.smul_eq c _).1, D.d_mul, hd, mul_assoc]
  · rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;>
      simp [lowProducts, (h.smul_eq c _).2, D.d_mul, hd, mul_assoc]
  · rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · rfl
    · rw [← List.mem_singleton.1 h₁]
      exact d_one D
    · exact absurd rfl h₂
    · rfl

end IsGround

/-- The ground ring acts on the algebra. -/
theorem exists_isGround (D : GroundedDGA A I) :
    ∃ (_ : Module (I → ZMod 2) A) (_ : Module (I → ZMod 2)ᵐᵒᵖ A), IsGround D := by
  obtain ⟨φ, -, -, hφ⟩ := ((iff_groundRing D.d D.ι).1 ⟨D, rfl, rfl⟩).2.2
  let _ : Module (I → ZMod 2) A := Module.compHom A φ.toRingHom
  let _ : Module (I → ZMod 2)ᵐᵒᵖ A := Module.compHom A φ.toRingHom.op
  exact ⟨inferInstance, inferInstance, fun i a => congrArg (· * a) (hφ i),
    fun i a => congrArg (a * ·) (hφ i)⟩

section Rows

variable {V G : Type*} [AddCommGroup V] [Module (ZMod 2) V] (b : V ≃ₗ[ZMod 2] G →₀ ZMod 2)

/-- An additive map in terms of a basis. -/
noncomputable def rowsIn (φ : V →+ V) (x : G) : G →₀ ZMod 2 :=
  b (φ (b.symm (Finsupp.single x 1)))

/-- The rows of a map determine it. -/
theorem linearCombination_rowsIn (φ : V →+ V) (w : G →₀ ZMod 2) :
    Finsupp.linearCombination (ZMod 2) (rowsIn b φ) w = b (φ (b.symm w)) := by
  have e : Finsupp.linearCombination (ZMod 2) (rowsIn b φ) =
      ((b.toAddMonoidHom.comp φ).comp b.symm.toAddMonoidHom).toZModLinearMap 2 := by
    ext x : 2
    simp [rowsIn]
  exact LinearMap.congr_fun e w

/-- The rows of a composite. -/
theorem rowMul_rowsIn (φ ψ : V →+ V) :
    rowMul (rowsIn b φ) (rowsIn b ψ) = rowsIn b (ψ.comp φ) :=
  funext fun x => by simp [rowMul, linearCombination_rowsIn, rowsIn]

/-- The rows of the projection to an idempotent. -/
theorem rowsIn_eq_rowIdem {I : Type*} [DecidableEq I] {φ : V →+ V} {p : G → I} {i : I}
    (h : ∀ v x, b (φ v) x = if p x = i then b v x else 0) : rowsIn b φ = rowIdem p i := by
  ext x y
  rw [rowsIn, h, LinearEquiv.apply_symm_apply, rowIdem]
  by_cases hxy : x = y
  · subst hxy
    split_ifs <;> simp
  · split_ifs <;> simp [hxy]

end Rows

/-- The source's modules are those of the definition: a basis can be chosen. -/
theorem IsSourceModule.exists_module {A I V : Type} [Ring A] [Algebra (ZMod 2) A] [Fintype I]
    [DecidableEq I] {D : GroundedDGA A I} [Module (I → ZMod 2) A] [Module (I → ZMod 2)ᵐᵒᵖ A]
    [AddCommGroup V] [Module (I → ZMod 2)ᵐᵒᵖ V] {m : List A → V →+ V}
    (h : IsSourceModule (I → ZMod 2) (lowProducts D.d) m) (hD : IsGround D) (h₁ : IsUnital 1 m) :
    ∃ (M : AInfinityModule D) (e : V ≃+ (M.Gen →₀ ZMod 2)),
      (∀ i v x, e (op (Pi.single i 1 : I → ZMod 2) • v) x = if M.idem x = i then e v x else 0) ∧
        ∀ as v, e (m as v) = Finsupp.linearCombination (ZMod 2) (M.op as) (e v) := by
  let _ : Module (ZMod 2) V := Module.compHom V (algebraMap (ZMod 2) (I → ZMod 2)ᵐᵒᵖ)
  let e (i : I) : V →ₗ[ZMod 2] V :=
    (DistribSMul.toAddMonoidHom V (op (Pi.single i 1 : I → ZMod 2))).toZModLinearMap 2
  have he (i v) : e i v = op (Pi.single i 1 : I → ZMod 2) • v := rfl
  have hmul (i j : I) : (Pi.single j 1 * Pi.single i 1 : I → ZMod 2) =
      if i = j then Pi.single j 1 else 0 := by
    ext k
    split_ifs with hij <;> simp [Pi.single_apply] <;> grind
  have hsum : ∑ i, (Pi.single i 1 : I → ZMod 2) = 1 := Finset.univ_sum_single 1
  obtain ⟨G, p, b, hb⟩ := exists_adaptedBasis e (fun i j v => by
    rw [he, he, smul_smul, ← op_mul, hmul]
    split_ifs <;> simp) fun v => by
      simp only [he, ← Finset.sum_smul, ← Finset.op_sum, hsum, op_one, one_smul]
  let op' (as : List A) : G → G →₀ ZMod 2 := rowsIn b (m as)
  have hop (as w) : Finsupp.linearCombination (ZMod 2) (op' as) w = b (m as (b.symm w)) :=
    linearCombination_rowsIn b (m as) w
  have hb' (i w x) : b (op (Pi.single i 1 : I → ZMod 2) • w) x = if p x = i then b w x else 0 :=
    hb i w x
  have hi (i) : rowsIn b (DistribSMul.toAddMonoidHom V (op (Pi.single i 1 : I → ZMod 2))) =
      rowIdem p i := rowsIn_eq_rowIdem b (hb' i)
  refine ⟨⟨G, p, op', ⟨fun pre a c post => funext fun x => ?_, fun pre a i c post => ?_,
    fun i a post x y => ?_, fun pre a i x y => ?_, idem_eq_of_comm fun i => ?_⟩, fun x => ?_,
    fun as h₂ h₃ => funext fun x => ?_, fun as => funext fun x => ?_⟩, b.toAddEquiv, hb',
    fun as v => ?_⟩
  · simp [op', rowsIn, h.add]
  · simp only [op', ← hD.left, ← hD.right, h.middle]
  · rw [← rowIdem_rowMul_apply, ← hi, rowMul_rowsIn, ← hD.left]
    simp [rowsIn, op', h.head]
  · simp only [op', rowsIn, ← hD.right, h.tail, hb']
  · rw [← hi, rowMul_rowsIn, rowMul_rowsIn]
    exact congrArg _ (AddMonoidHom.ext fun v => h.nil _ v)
  · simp [op', rowsIn, h₁.one]
  · simp [op', rowsIn, h₁.other as h₂ h₃]
  · have h0 (pre post) : op' (pre ++ 0 :: post) = 0 := by
      have e := h.add pre 0 0 post
      rw [add_zero, left_eq_add] at e
      exact funext fun x => by simp [op', rowsIn, e]
    have e := congrArg b (h.relation as (b.symm (Finsupp.single x 1)))
    rw [algebraTerms_eq_insertSum D h0]
    simp only [Pi.add_apply, splitSum, hop, insertSum, Finset.sum_apply]
    rw [insertSum, map_zero, map_add, map_sum, map_sum] at e
    simp only [map_sum] at e
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun t _ => ?_)).trans e
    · simp [op', rowsIn]
    · simp [op', rowsIn]
  · exact ((hop as _).trans (congrArg (fun w => b (m as w)) (b.symm_apply_apply v))).symm

/-- An A∞ algebra with a strict unit whose operations with more than two inputs vanish is a
differential algebra, and its modules are those of the definition. -/
theorem IsSourceModule.exists_dga {I B V : Type} [Fintype I] [DecidableEq I] [AddCommGroup B]
    [Module (I → ZMod 2) B] [Module (I → ZMod 2)ᵐᵒᵖ B] [AddCommGroup V]
    [Module (I → ZMod 2)ᵐᵒᵖ V] {μ : List B → B} {e : B} {m : List B → V →+ V}
    (h : IsSourceModule (I → ZMod 2) μ m) (h₁ : IsUnital e m)
    (hμ : IsSourceAlgebra (I → ZMod 2) μ) (he : IsStrictUnit μ e)
    (hlow : ∀ as : List B, 2 < as.length → μ as = 0)
    (hι : ∀ i, (Pi.single i 1 : I → ZMod 2) • e ≠ 0) :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A) (D : GroundedDGA A I) (φ : B ≃+ A)
      (M : AInfinityModule D) (ψ : V ≃+ (M.Gen →₀ ZMod 2)),
      (∀ a b, φ (μ [a]) = D.d (φ a) ∧ φ (μ [a, b]) = φ a * φ b) ∧
        (∀ i, φ ((Pi.single i 1 : I → ZMod 2) • e) = D.ι i) ∧
        (∀ i v x, ψ (op (Pi.single i 1 : I → ZMod 2) • v) x = if M.idem x = i then ψ v x else 0) ∧
          ∀ as v, ψ (m as v) = Finsupp.linearCombination (ZMod 2) (M.op (as.map φ)) (ψ v) := by
  have two (a : B) : a + a = 0 := by
    have e : ((1 : I → ZMod 2) + 1) • a = 0 := by
      rw [show (1 : I → ZMod 2) + 1 = 0 from funext fun _ => rfl, zero_smul]
    rwa [add_smul, one_smul] at e
  have eq_of {a b : B} (h : a + b = 0) : a = b := by
    rw [← add_zero a, ← two b, ← add_assoc, h, zero_add]
  have z₁ : μ [0] = 0 := by simpa using hμ.add [] 0 0 []
  have r₁ (a) : μ [μ [a]] = 0 := by simpa [insertSum_cons, insertSum_nil] using hμ.relation [a]
  have r₂ (a b) : μ [μ [a], b] + μ [μ [a, b]] + μ [a, μ [b]] = 0 := by
    simpa [insertSum_cons, insertSum_nil, Finset.sum_range_succ] using hμ.relation [a, b]
  have r₃ (a b c) : μ [μ [a, b], c] + μ [a, μ [b, c]] = 0 := by
    simpa [insertSum_cons, insertSum_nil, Finset.sum_range_succ, hlow, z₁] using
      hμ.relation [a, b, c]
  have z₂ (a) : μ [0, a] = 0 := by simpa using hμ.add [] 0 0 [a]
  have z₃ (a) : μ [a, 0] = 0 := by simpa using hμ.add [a] 0 0 []
  let _ : Ring B :=
    { (inferInstance : AddCommGroup B) with
      mul a b := μ [a, b]
      one := e
      one_mul := he.left
      mul_one := he.right
      mul_assoc a b c := eq_of (r₃ a b c)
      left_distrib a b c := hμ.add [a] b c []
      right_distrib a b c := hμ.add [] a b [c]
      zero_mul a := z₂ a
      mul_zero a := z₃ a }
  have mul_eq (a b : B) : a * b = μ [a, b] := rfl
  have one_eq : (1 : B) = e := rfl
  let _ : Module (ZMod 2) B := Module.compHom B (algebraMap (ZMod 2) (I → ZMod 2))
  let _ : Algebra (ZMod 2) B := Algebra.ofModule
    (fun c a b => by obtain rfl | rfl := zmodTwo c <;> simp)
    fun c a b => by obtain rfl | rfl := zmodTwo c <;> simp
  have hs (c : I → ZMod 2) (a : B) : (c • e) * a = c • a ∧ a * (c • e) = op c • a := by
    refine ⟨(hμ.head c e [a]).trans (congrArg (c • ·) (he.left a)), ?_⟩
    exact (hμ.middle [] a c e []).symm.trans (he.right _)
  let D : GroundedDGA B I :=
    { d := (AddMonoidHom.mk' (fun a => μ [a]) fun a b => hμ.add [] a b []).toZModLinearMap 2
      d_d := r₁
      d_mul a b := by
        have h := r₂ a b
        rw [add_right_comm] at h
        exact (eq_of h).symm
      ι i := (Pi.single i 1 : I → ZMod 2) • e
      ι_mul_ι i j := by
        have e₁ : (Pi.single i 1 * Pi.single j 1 : I → ZMod 2) =
            if i = j then Pi.single i 1 else 0 := by
          ext k
          split_ifs with hij <;> simp [Pi.single_apply] <;> grind
        rw [(hs _ _).1, smul_smul, e₁]
        split_ifs <;> simp
      sum_ι := by
        rw [← Finset.sum_smul, Finset.univ_sum_single]
        exact one_smul (I → ZMod 2) e
      d_ι i := (hμ.head _ e []).trans ((congrArg _ (he.other [e] (by simp) (by simp))).trans
        (smul_zero _))
      ι_ne_zero := hι }
  have hD : IsGround D := ⟨fun i a => (hs _ a).1.symm, fun i a => (hs _ a).2.symm⟩
  have hlow' : lowProducts D.d = μ := funext fun as => by
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · exact hμ.nil.symm
    · rfl
    · rfl
    · exact (hlow _ (by simp)).symm
  rw [← hlow'] at h
  obtain ⟨M, ψ, h₂, h₃⟩ := h.exists_module hD h₁
  exact ⟨B, inferInstance, inferInstance, D, AddEquiv.refl B, M, ψ, fun _ _ => ⟨rfl, rfl⟩,
    fun _ => rfl, h₂, fun as v => by simpa using h₃ as v⟩

/-- The modules of the definition satisfy the source's conditions. -/
theorem exists_isSourceModule {D : GroundedDGA A I} [Module (I → ZMod 2) A]
    [Module (I → ZMod 2)ᵐᵒᵖ A] (hD : IsGround D) (M : AInfinityModule D) :
    ∃ (_ : Module (I → ZMod 2)ᵐᵒᵖ (M.Gen →₀ ZMod 2)) (m : List A → (M.Gen →₀ ZMod 2) →+ _),
      (∀ (c : I → ZMod 2) (v : M.Gen →₀ ZMod 2) x, (op c • v) x = c (M.idem x) * v x) ∧
        (∀ as v, m as v = Finsupp.linearCombination (ZMod 2) (M.op as) v) ∧
          IsSourceModule (I → ZMod 2) (lowProducts D.d) m ∧ IsUnital 1 m := by
  let _ : Module (I → ZMod 2)ᵐᵒᵖ (M.Gen →₀ ZMod 2) := Module.compHom _
    ((RingHom.pi fun x => Pi.evalRingHom (fun _ => ZMod 2) (M.idem x) :
      (I → ZMod 2) →+* (M.Gen → ZMod 2)).comp (RingEquiv.toOpposite (I → ZMod 2)).symm.toRingHom)
  have hs (c : I → ZMod 2) (v : M.Gen →₀ ZMod 2) (x) : (op c • v) x = c (M.idem x) * v x := rfl
  have hr (i) (v : M.Gen →₀ ZMod 2) : op (Pi.single i 1 : I → ZMod 2) • v =
      Finsupp.linearCombination (ZMod 2) (rowIdem M.idem i) v := by
    ext x
    rw [hs, Pi.single_apply]
    refine Eq.trans ?_ (rowMul_rowIdem_apply M.idem i (fun _ : Unit => v) () x).symm
    split_ifs <;> simp
  have hc {f g : M.Gen → M.Gen →₀ ZMod 2} (v) : Finsupp.linearCombination (ZMod 2) (rowMul f g) v =
      Finsupp.linearCombination (ZMod 2) g (Finsupp.linearCombination (ZMod 2) f v) :=
    congrFun (rowMul_assoc (fun _ : Unit => v) f g).symm ()
  have h0 (pre post) : M.op (pre ++ 0 :: post) = 0 := map_zero_input M.balanced.add pre post
  let m (as : List A) : (M.Gen →₀ ZMod 2) →+ (M.Gen →₀ ZMod 2) :=
    (Finsupp.linearCombination (ZMod 2) (M.op as)).toAddMonoidHom
  have hm (as v) : m as v = Finsupp.linearCombination (ZMod 2) (M.op as) v := rfl
  have hadd (pre a b post) : m (pre ++ (a + b) :: post) =
      m (pre ++ a :: post) + m (pre ++ b :: post) := AddMonoidHom.ext fun v => by
    rw [hm, M.balanced.add]
    exact congrFun (rowMul_add (fun _ : Unit => v) _ _) ()
  have hzero (pre post) : m (pre ++ 0 :: post) = 0 := AddMonoidHom.ext fun v => by
    simp [hm, h0]
  refine ⟨inferInstance, m, hs, fun _ _ => rfl, ⟨hadd, fun pre a c b post => ?_,
    fun c a post v => ?_, fun pre a c v => ?_, fun c v => ?_, fun as v => ?_⟩, fun v => ?_,
    fun as h₁ h₂ => ?_⟩
  · have e := hadd (pre ++ [a])
    have e₀ := hzero (pre ++ [a]) post
    simp only [List.append_assoc, List.singleton_append] at e e₀
    induction c using ground_induction with
    | h₀ => rw [op_zero, zero_smul, zero_smul, hzero, e₀]
    | h₁ i => exact AddMonoidHom.ext fun v => by rw [hm, hm, hD.left, hD.right, M.balanced.middle]
    | h₂ c d hc hd => rw [op_add, add_smul, add_smul, hadd, e, hc, hd]
  · induction c using ground_induction with
    | h₀ =>
      have e₀ := hzero [] post
      rw [List.nil_append] at e₀
      rw [op_zero, zero_smul, zero_smul, e₀, map_zero, AddMonoidHom.zero_apply]
    | h₁ i =>
      rw [hD.left, hm, hm, M.balanced.head_eq, hr]
      exact hc v
    | h₂ c d hc hd =>
      have e := hadd [] (c • a) (d • a) post
      simp only [List.nil_append] at e
      rw [op_add, add_smul, add_smul, e, map_add, AddMonoidHom.add_apply, hc, hd]
  · induction c using ground_induction with
    | h₀ => rw [op_zero, zero_smul, zero_smul, hzero, AddMonoidHom.zero_apply]
    | h₁ i =>
      rw [hD.right, hm, hm, M.balanced.tail_eq, hr]
      exact hc v
    | h₂ c d hc hd => rw [op_add, add_smul, add_smul, hadd, AddMonoidHom.add_apply, hc, hd]
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [smul_add, map_add, hv, hw]
    | single x r =>
      have e : op c • Finsupp.single x r = Finsupp.single x (c (M.idem x) * r) := by
        ext y
        rw [hs]
        by_cases hxy : x = y
        · subst hxy
          simp
        · simp [hxy]
      ext y
      rw [e, hs, hm, hm, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
        smul_eq_mul, mul_assoc]
      by_cases h : M.op [] x y = 0
      · rw [h, mul_zero, mul_zero, mul_zero]
      · rw [M.balanced.nil x y h]
  · have e := congrFun (congrArg (rowMul fun _ : Unit => v) (M.relation as)) ()
    rw [splitSum_eq_sum, algebraTerms_eq_insertSum D h0, insertSum, rowMul_add, rowMul_sum,
      rowMul_sum, rowMul_zero] at e
    simp only [rowMul_sum, Pi.add_apply, Finset.sum_apply, ← rowMul_assoc] at e
    exact e
  · rw [hm, AInfinityModule.op_one_eq]
    exact congrFun (rowMul_rowOne fun _ : Unit => v) ()
  · ext v
    simp [hm, M.op_one_mem as h₁ h₂]

/-- A differential right module is an A∞ module without higher operations. -/
theorem exists_module_of_dgModule {A I V : Type} [Ring A] [Algebra (ZMod 2) A] [Fintype I]
    [DecidableEq I] (D : GroundedDGA A I) [AddCommGroup V] [Module Aᵐᵒᵖ V] (δ : V →+ V)
    (hδ : ∀ v, δ (δ v) = 0)
    (hd : ∀ a v, δ (MulOpposite.op a • v) = MulOpposite.op a • δ v + MulOpposite.op (D.d a) • v) :
    ∃ (M : AInfinityModule D) (e : V ≃+ (M.Gen →₀ ZMod 2)),
      (∀ v, e (δ v) = Finsupp.linearCombination (ZMod 2) (M.op []) (e v)) ∧
        (∀ a v, e (MulOpposite.op a • v) = Finsupp.linearCombination (ZMod 2) (M.op [a]) (e v)) ∧
          ∀ as : List A, 2 ≤ as.length → M.op as = 0 := by
  let _ : Module (ZMod 2) V := Module.compHom V (algebraMap (ZMod 2) Aᵐᵒᵖ)
  let r (a : A) : V →+ V := DistribSMul.toAddMonoidHom V (MulOpposite.op a)
  have hr (a b : A) : (r b).comp (r a) = r (a * b) := by
    ext v
    simp [r, smul_smul]
  have hadd (a b : A) : r (a + b) = r a + r b := by
    ext v
    simp [r, add_smul]
  have hsum (v) : ∑ i, r (D.ι i) v = v := by
    change ∑ i, MulOpposite.op (D.ι i) • v = v
    rw [← Finset.sum_smul, ← Finset.op_sum, D.sum_ι, MulOpposite.op_one, one_smul]
  obtain ⟨G, p, b, hb⟩ := exists_adaptedBasis (fun i => (r (D.ι i)).toZModLinearMap 2)
    (fun i j v => by
      change ((r (D.ι i)).comp (r (D.ι j))) v = if i = j then r (D.ι j) v else 0
      rw [hr, D.ι_mul_ι]
      by_cases h : i = j
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
        simp [r]) hsum
  refine ⟨ofDGModule p (rowsIn b δ) (fun a => rowsIn b (r a)) (fun a c => ?_) ?_ (fun a c => ?_)
    (fun i => rowsIn_eq_rowIdem b (hb i)) ?_ fun a => ?_, b.toAddEquiv, fun v => ?_, fun a v => ?_,
    fun as h => ?_⟩
  · rw [hadd]
    ext x : 1
    simp [rowsIn]
  · ext x : 1
    simp [rowsIn, r, rowOne]
  · rw [rowMul_rowsIn, hr]
  · rw [rowMul_rowsIn]
    ext x : 1
    simp [rowsIn, hδ]
  · rw [rowMul_rowsIn, rowMul_rowsIn]
    ext x : 1
    have e := hd a (b.symm (Finsupp.single x 1))
    rw [add_comm, ← sub_eq_iff_eq_add, ZModModule.sub_eq_add, add_comm] at e
    simp [rowsIn, r, ← e]
  · exact ((linearCombination_rowsIn b δ _).trans
      (congrArg (fun w => b (δ w)) (b.symm_apply_apply v))).symm
  · exact ((linearCombination_rowsIn b (r a) _).trans
      (congrArg (fun w => b (r a w)) (b.symm_apply_apply v))).symm
  · rcases as with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> first | rfl | simp at h

end BorderedFloer.AInfinityModuleTest
