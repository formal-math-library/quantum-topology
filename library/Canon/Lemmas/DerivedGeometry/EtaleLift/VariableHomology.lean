import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The homology of `A[x]` and its quotients by polynomial relations

Let the cycles of degree zero of `A` map onto a ring `C` and the cycles of degree `q` onto a
`C`-module `M` with the boundaries as kernel, compatibly.  The cycles of degree `q` of `A[x]` then
map onto `C[x] ⊗ M`, with the boundaries as kernel, and a cycle vanishes modulo an ideal of
polynomials over the cycles exactly when its image lies in the reduced ideal times `C[x] ⊗ M`.
For `C = H₀(A)` and `M = H_q(A)` this is the homology of `A[x]`.

## Main definitions

* `CommDGAlgCat.CycleClasses`: the data above.
* `CommDGAlgCat.homologyClasses`: the data of homology.
* `CommDGAlgCat.CycleClasses.variableClass`: the map from the cycles of `A[x]`.

## Main results

* `CommDGAlgCat.CycleClasses.mem_relationCycles_iff`: the criterion.
-/

universe u v w w'

open CategoryTheory TensorProduct AddMonoidAlgebra

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{v} k} {σ : Type}

/-- A monomial with a cycle as coefficient is a cycle of `A[x]`. -/
theorem single_mem_cycles {q : ℤ} {a : A.obj.carrier} (ha : a ∈ homogeneousCycles A q)
    (e : σ →₀ ℕ) :
    (single e a : VariableExtension A σ) ∈ homogeneousCycles (adjoinVariables A σ) q := by
  refine ⟨VariableExtension.single_mem_deg ha.1 e, ?_⟩
  show VariableExtension.d A σ _ = 0
  rw [VariableExtension.d_single, (mem_homogeneousCycles.1 ha).2, single_zero]

/-- The coefficient of a cycle of `A[x]` is a cycle. -/
theorem coeff_mem_cycles {q : ℤ} {z : VariableExtension A σ}
    (hz : z ∈ homogeneousCycles (adjoinVariables A σ) q) (e : σ →₀ ℕ) :
    z.coeff e ∈ homogeneousCycles A q := by
  refine ⟨hz.1 e, ?_⟩
  show A.obj.d (z.coeff e) = 0
  rw [← VariableExtension.coeff_d, show VariableExtension.d A σ z = 0 from hz.2]
  simp

/-- A condition closed under addition that holds on monomials with cycles as coefficients holds
on all cycles of `A[x]`. -/
theorem cycles_induction {q : ℤ} {P : VariableExtension A σ → Prop} {z : VariableExtension A σ}
    (hz : z ∈ homogeneousCycles (adjoinVariables A σ) q) (zero : P 0)
    (add : ∀ p p', P p → P p' → P (p + p'))
    (single : ∀ e a, a ∈ homogeneousCycles A q → P (single e a)) : P z := by
  rw [← sum_coeff_single z]
  exact Finset.sum_induction _ P add zero fun e _ => single e _ (coeff_mem_cycles hz e)

variable (A) in
/-- A surjection of the cycles of degree zero onto a ring and of the cycles of degree `q` onto a
module over it, with the boundaries as kernel, compatible with multiplication. -/
structure CycleClasses (q : ℤ) (C : Type w) [CommRing C] (M : Type w') [AddCommGroup M]
    [Module C M] where
  /-- The classes of cycles of degree zero. -/
  scalar : zeroCycles A →+* C
  scalar_surjective : Function.Surjective scalar
  /-- The classes of cycles of degree `q`. -/
  cls : homogeneousCycles A q →+ M
  cls_surjective : Function.Surjective cls
  cls_eq_zero_iff : ∀ z, cls z = 0 ↔ z.1 ∈ homogeneousBoundaries A q
  cls_mul : ∀ (z : homogeneousCycles A q) (c : zeroCycles A),
    cls ⟨z.1 * c.1, mul_zeroCycle_mem_cycles z.2 c⟩ = scalar c • cls z

variable (A) in
/-- The classes in homology. -/
noncomputable def homologyClasses (q : ℤ) :
    CycleClasses A q A.homologyZero (A.homologyModule q) where
  scalar := zeroCycleClass A
  scalar_surjective := zeroCycleClass_surjective
  cls := toHomologyModule A q
  cls_surjective := toHomologyModule_surjective q
  cls_eq_zero_iff := toHomologyModule_eq_zero_iff
  cls_mul := toHomologyModule_mul q

namespace CycleClasses

variable {q : ℤ} {C : Type w} [CommRing C] {M : Type w'} [AddCommGroup M] [Module C M]
  (Q : CycleClasses A q C M)

variable (C M σ) in
/-- The coordinates of `C[x] ⊗ M` in the monomials. -/
noncomputable def classCoord : (MvPolynomial σ C ⊗[C] M) ≃ₗ[C] ((σ →₀ ℕ) →₀ M) :=
  haveI := Classical.decEq (σ →₀ ℕ)
  TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials σ C)

theorem classCoord_monomial_tmul (e : σ →₀ ℕ) (c : C) (m : M) :
    classCoord σ C M (MvPolynomial.monomial e c ⊗ₜ m) = Finsupp.single e (c • m) := by
  classical
  ext1 e'
  simp only [classCoord, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
  rw [show (MvPolynomial.basisMonomials σ C).repr (MvPolynomial.monomial e c) e' =
    MvPolynomial.coeff e' (MvPolynomial.monomial e c) from rfl, MvPolynomial.coeff_monomial,
    Finsupp.single_apply]
  split_ifs with h <;> simp

/-- The classes of the coefficients of a cycle. -/
noncomputable def coefficients :
    homogeneousCycles (adjoinVariables A σ) q →+ ((σ →₀ ℕ) →₀ M) where
  toFun z := Finsupp.onFinset (z.1 : VariableExtension A σ).coeff.support
    (fun e => Q.cls ⟨_, coeff_mem_cycles z.2 e⟩) fun e he => by
      rw [Finsupp.mem_support_iff]
      intro h0
      exact he ((Q.cls_eq_zero_iff _).2 (by simp [h0]))
  map_zero' := by
    ext1 e
    rw [Finsupp.onFinset_apply, Finsupp.zero_apply, Q.cls_eq_zero_iff]
    exact zero_mem _
  map_add' z z' := by
    ext1 e
    rw [Finsupp.onFinset_apply, Finsupp.add_apply, Finsupp.onFinset_apply, Finsupp.onFinset_apply,
      ← map_add]
    exact congrArg _ (Subtype.ext (DFunLike.congr_fun
      (AddMonoidAlgebra.coeff_add (R := A.obj.carrier) (M := σ →₀ ℕ) z.1 z'.1) e))

/-- The class of a cycle of `A[x]`. -/
noncomputable def variableClass :
    homogeneousCycles (adjoinVariables A σ) q →+ (MvPolynomial σ C ⊗[C] M) :=
  (classCoord σ C M).symm.toLinearMap.toAddMonoidHom.comp Q.coefficients

theorem classCoord_variableClass (z : homogeneousCycles (adjoinVariables A σ) q) (e : σ →₀ ℕ) :
    classCoord σ C M (Q.variableClass z) e = Q.cls ⟨_, coeff_mem_cycles z.2 e⟩ := by
  show classCoord σ C M ((classCoord σ C M).symm _) e = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The class of a monomial. -/
theorem variableClass_single {a : A.obj.carrier} (ha : a ∈ homogeneousCycles A q)
    (e : σ →₀ ℕ) :
    Q.variableClass ⟨_, single_mem_cycles ha e⟩ = MvPolynomial.monomial e 1 ⊗ₜ Q.cls ⟨a, ha⟩ := by
  classical
  refine (classCoord σ C M).injective (Finsupp.ext fun e' => ?_)
  rw [classCoord_variableClass, classCoord_monomial_tmul, one_smul, Finsupp.single_apply]
  split_ifs with h
  · subst h
    exact congrArg _ (Subtype.ext (by simp))
  · rw [Q.cls_eq_zero_iff]
    simp [h]

/-- A class vanishes exactly when the cycle bounds. -/
theorem variableClass_eq_zero_iff (z : homogeneousCycles (adjoinVariables A σ) q) :
    Q.variableClass z = 0 ↔ z.1 ∈ homogeneousBoundaries (adjoinVariables A σ) q := by
  rw [← (classCoord σ C M).map_eq_zero_iff]
  refine ⟨fun h => ?_, ?_⟩
  · have hb : ∀ e, (z.1 : VariableExtension A σ).coeff e ∈ homogeneousBoundaries A q := fun e => by
      rw [← Q.cls_eq_zero_iff ⟨_, coeff_mem_cycles z.2 e⟩, ← classCoord_variableClass, h,
        Finsupp.zero_apply]
    rw [← sum_coeff_single (z.1 : VariableExtension A σ)]
    refine Submodule.sum_mem (homogeneousBoundaries (adjoinVariables A σ) q) fun e _ => ?_
    obtain ⟨w, hw, hd⟩ := hb e
    refine ⟨(single e w : VariableExtension A σ), VariableExtension.single_mem_deg hw e, ?_⟩
    show VariableExtension.d A σ (single e w) = _
    rw [VariableExtension.d_single, hd]
  · rintro ⟨w, hw, hd⟩
    refine Finsupp.ext fun e => ?_
    rw [classCoord_variableClass, Finsupp.zero_apply, Q.cls_eq_zero_iff]
    refine ⟨(w : VariableExtension A σ).coeff e, hw e, ?_⟩
    have hd' : VariableExtension.d A σ (w : VariableExtension A σ) = z.1 := hd
    exact (VariableExtension.coeff_d w e).symm.trans (by rw [hd'])

/-- Every element is the class of a cycle. -/
theorem variableClass_surjective : Function.Surjective (Q.variableClass (σ := σ)) := by
  intro u
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add u v hu hv =>
    obtain ⟨z, rfl⟩ := hu
    obtain ⟨z', rfl⟩ := hv
    exact ⟨z + z', map_add _ _ _⟩
  | tmul p m =>
    induction p using MvPolynomial.induction_on' with
    | monomial e c =>
      obtain ⟨⟨a, ha⟩, haz⟩ := Q.cls_surjective (c • m)
      refine ⟨⟨_, single_mem_cycles ha e⟩, ?_⟩
      rw [Q.variableClass_single ha, haz, ← TensorProduct.smul_tmul, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_one]
    | add p p' hp hp' =>
      obtain ⟨z, hz⟩ := hp
      obtain ⟨z', hz'⟩ := hp'
      exact ⟨z + z', by rw [map_add, hz, hz', TensorProduct.add_tmul]⟩

/-- Multiplication by a polynomial over the cycles acts on classes by its reduction. -/
theorem variableClass_mul {z : (adjoinVariables A σ).obj.carrier}
    (hz : z ∈ homogeneousCycles (adjoinVariables A σ) q) (p : MvPolynomial σ (zeroCycles A)) :
    Q.variableClass ⟨_, mul_zeroCycle_mem_cycles hz (polynomialCycle A σ p)⟩ =
      MvPolynomial.map Q.scalar p • Q.variableClass ⟨z, hz⟩ := by
  suffices ∀ (w : homogeneousCycles (adjoinVariables A σ) q),
      Q.variableClass ⟨_, mul_zeroCycle_mem_cycles w.2 (polynomialCycle A σ p)⟩ =
        MvPolynomial.map Q.scalar p • Q.variableClass w from this ⟨z, hz⟩
  clear hz z
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' =>
    intro w
    calc _ = Q.variableClass (⟨_, mul_zeroCycle_mem_cycles w.2 (polynomialCycle A σ p)⟩ +
          ⟨_, mul_zeroCycle_mem_cycles w.2 (polynomialCycle A σ p')⟩) :=
          congrArg _ (Subtype.ext (by rw [map_add]; exact mul_add _ _ _))
      _ = _ := by rw [map_add, hp, hp', ← add_smul, map_add]
  | monomial e' c =>
    rintro ⟨z, hz⟩
    suffices h : ∃ h' : z ∈ homogeneousCycles (adjoinVariables A σ) q,
        Q.variableClass ⟨_, mul_zeroCycle_mem_cycles h'
            (polynomialCycle A σ (MvPolynomial.monomial e' c))⟩ =
          MvPolynomial.map Q.scalar (MvPolynomial.monomial e' c) • Q.variableClass ⟨z, h'⟩
      from h.2
    refine cycles_induction (P := fun z : VariableExtension A σ =>
      ∃ h' : z ∈ homogeneousCycles (adjoinVariables A σ) q,
        Q.variableClass ⟨_, mul_zeroCycle_mem_cycles h'
            (polynomialCycle A σ (MvPolynomial.monomial e' c))⟩ =
          MvPolynomial.map Q.scalar (MvPolynomial.monomial e' c) • Q.variableClass ⟨z, h'⟩)
      hz ?_ ?_ ?_
    · refine ⟨zero_mem (homogeneousCycles (adjoinVariables A σ) q), ?_⟩
      rw [(Q.variableClass_eq_zero_iff _).2 (by
          show (0 : (adjoinVariables A σ).obj.carrier) * _ ∈ _
          rw [zero_mul]
          exact zero_mem _),
        (Q.variableClass_eq_zero_iff _).2
          (zero_mem (homogeneousBoundaries (adjoinVariables A σ) q)), smul_zero]
    · rintro w w' ⟨h, e₁⟩ ⟨h', e₁'⟩
      refine ⟨add_mem (S := Submodule k (adjoinVariables A σ).obj.carrier) h h', ?_⟩
      calc _ = Q.variableClass
            (⟨_, mul_zeroCycle_mem_cycles h (polynomialCycle A σ (MvPolynomial.monomial e' c))⟩ +
              ⟨_, mul_zeroCycle_mem_cycles h' (polynomialCycle A σ (MvPolynomial.monomial e' c))⟩) :=
            congrArg _ (Subtype.ext (add_mul (R := (adjoinVariables A σ).obj.carrier) _ _ _))
        _ = _ := by
          rw [map_add, e₁, e₁', ← smul_add, ← map_add]
          rfl
    · intro e a ha
      refine ⟨single_mem_cycles ha e, ?_⟩
      have heq : @HMul.hMul (VariableExtension A σ) (VariableExtension A σ) (VariableExtension A σ) _
          (single e a) (polynomialCycle A σ (MvPolynomial.monomial e' c)).1 =
            single (e + e') (a * c.1) :=
        (congrArg (fun t : VariableExtension A σ => single e a * t)
          (polynomialCycle_monomial A σ e' c)).trans (AddMonoidAlgebra.single_mul_single ..)
      calc _ = Q.variableClass
            ⟨_, single_mem_cycles (mul_zeroCycle_mem_cycles ha c) (e + e')⟩ :=
            congrArg _ (Subtype.ext heq)
        _ = _ := by
          rw [Q.variableClass_single (mul_zeroCycle_mem_cycles ha c), Q.cls_mul ⟨a, ha⟩ c,
            Q.variableClass_single ha, ← TensorProduct.smul_tmul, MvPolynomial.smul_monomial,
            smul_eq_mul, mul_one, MvPolynomial.map_monomial, TensorProduct.smul_tmul',
            smul_eq_mul, MvPolynomial.monomial_mul, mul_one, add_comm e e']

/-- **The relations of `A[x]` in homology.** A cycle vanishes modulo the ideal of some
polynomials exactly when its class lies in their reductions times the module. -/
theorem mem_relationCycles_iff {J : Ideal (MvPolynomial σ (zeroCycles A))}
    (z : homogeneousCycles (adjoinVariables A σ) q) :
    z.1 ∈ relationCycles (adjoinVariables A σ) (J.map (polynomialCycle A σ)) q ↔
      Q.variableClass z ∈ J.map (MvPolynomial.map Q.scalar) •
        (⊤ : Submodule (MvPolynomial σ C) (MvPolynomial σ C ⊗[C] M)) := by
  set N := J.map (MvPolynomial.map Q.scalar) •
    (⊤ : Submodule (MvPolynomial σ C) (MvPolynomial σ C ⊗[C] M)) with hN
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- The condition is a linear one, on cycles.
    let K : AddSubgroup (adjoinVariables A σ).obj.carrier :=
      (N.toAddSubgroup.comap Q.variableClass).map
        (homogeneousCycles (adjoinVariables A σ) q).toAddSubgroup.subtype
    suffices hK : z.1 ∈ K by
      obtain ⟨z', hz', he⟩ := hK
      obtain rfl : z' = z := Subtype.ext he
      exact hz'
    have hb : ∀ w ∈ homogeneousBoundaries (adjoinVariables A σ) q, w ∈ K := fun w hw =>
      ⟨⟨w, homogeneousBoundaries_le_cycles q hw⟩, by
        show Q.variableClass _ ∈ N
        rw [(Q.variableClass_eq_zero_iff _).2 hw]
        exact zero_mem _, rfl⟩
    have hm : ∀ w ∈ homogeneousCycles (adjoinVariables A σ) q,
        ∀ c ∈ J.map (polynomialCycle A σ), w * (c : zeroCycles (adjoinVariables A σ)).1 ∈ K := by
      intro w hw c hc
      rw [Ideal.map] at hc
      induction hc using Submodule.span_induction generalizing w with
      | mem c hc =>
        obtain ⟨p, hp, rfl⟩ := hc
        refine ⟨⟨_, mul_zeroCycle_mem_cycles hw (polynomialCycle A σ p)⟩, ?_, rfl⟩
        show Q.variableClass _ ∈ N
        rw [Q.variableClass_mul hw]
        exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hp) Submodule.mem_top
      | zero => simp
      | add c c' _ _ h h' =>
        rw [Subalgebra.coe_add, mul_add]
        exact add_mem (h w hw) (h' w hw)
      | smul r c _ h =>
        rw [smul_eq_mul, Subalgebra.coe_mul, ← mul_assoc]
        exact h _ (mul_zeroCycle_mem_cycles hw r)
    rcases Submodule.mem_sup.1 h with ⟨b, hb', m, hm', he⟩
    rw [← he]
    refine add_mem (hb b hb') ?_
    refine Submodule.mul_induction_on hm' (fun w hw c hc => ?_) fun x y hx hy => add_mem hx hy
    obtain ⟨c, hc, rfl⟩ := hc
    exact hm w hw c hc
  · obtain ⟨w, hw, hwz⟩ : ∃ w : homogeneousCycles (adjoinVariables A σ) q,
        w.1 ∈ relationCycles (adjoinVariables A σ) (J.map (polynomialCycle A σ)) q ∧
          Q.variableClass w = Q.variableClass z := by
      refine Submodule.smul_induction_on
        (p := fun u => ∃ w : homogeneousCycles (adjoinVariables A σ) q,
          w.1 ∈ relationCycles (adjoinVariables A σ) (J.map (polynomialCycle A σ)) q ∧
            Q.variableClass w = u) h (fun r hr u _ => ?_) ?_
      · obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
          (MvPolynomial.map_surjective _ Q.scalar_surjective)).1 hr
        obtain ⟨⟨w, hw⟩, rfl⟩ := Q.variableClass_surjective u
        exact ⟨⟨_, mul_zeroCycle_mem_cycles hw _⟩,
          mul_mem_relationCycles hw (Ideal.mem_map_of_mem _ hp), Q.variableClass_mul hw p⟩
      · rintro u u' ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
        exact ⟨w + w', add_mem hw hw', map_add _ _ _⟩
    have hdiff : (z - w).1 ∈ homogeneousBoundaries (adjoinVariables A σ) q :=
      (Q.variableClass_eq_zero_iff (z - w)).1 (by rw [map_sub, hwz, sub_self])
    have := add_mem (boundaries_le_relationCycles (J.map (polynomialCycle A σ)) q hdiff) hw
    simpa using this

end CycleClasses

end CommDGAlgCat
