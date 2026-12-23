/-
Tests for the weights, the form and the simple roots of a power of a reductive group.
-/
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Canon.FurtherTheory.HadicRepAlgebra.Sanity
import Canon.FurtherTheory.PowerDatum
import Canon.Lemmas.DefectTQFT.FockRosly.PartialBraiding
import Canon.Lemmas.FurtherTheory.FockRosly.PowerAction

/-!
# Tests for the data of a power of a group

A linear form on the Cartan subalgebra of the power is a family of linear forms, one for each
factor, which gives the weights, the form and the simple roots (`exists_weight`). The weights of the
power of the multiplicative group are those of a torus (`mem_powerLattice_torus`), the form is that
of Mathlib's sum of quadratic forms (`toQuadraticMap_powerForm`), and the Cartan matrix has one
block for each factor (`cartan_power`).

An algebra over the quantum group of the power is one over that of each factor, and the generators
at different factors commute (`factorAlgebra`, `commute_op`). The algebras over the quantum group of
the first power are those over the quantum group itself (`exists_iff_unique`), and the tensor
product of two is one over that of the second power (`exists_tensorProduct`).
-/

noncomputable section

namespace FurtherTheory.PowerDatumSanity

open PowerSeries TensorProduct QuantumGroup HadicRepAlgebraSanity DefectTQFT.FockRosly

universe u₁ u₂ u₃ u₄ u₅

variable {V : Type u₅} {𝔥 : Type u₁} [AddCommGroup 𝔥] [Module ℂ 𝔥]
  {ι : Type u₂} {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥}

/-- A linear form on `V → 𝔥` is the sum of its restrictions to the factors. -/
theorem eq_sum_factorWeight [Fintype V] (l : Module.Dual ℂ (V → 𝔥)) (x : V → 𝔥) :
    l x = ∑ v, factorWeight v l (x v) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  exact Finset.sum_congr rfl fun v _ => (factorWeight_apply v l (x v)).symm

/-- **Families of weights**: the linear forms on `V → 𝔥` are the families of linear forms on `𝔥`. In
these terms the weights of the power are the families of weights, the form is the sum over the
factors, and the simple roots are the families with one simple root and zeros. -/
theorem exists_weight [Fintype V] [DecidableEq V] :
    ∃ e : Module.Dual ℂ (V → 𝔥) ≃ₗ[ℂ] V → Module.Dual ℂ 𝔥, (∀ l x, l x = ∑ v, e l v (x v)) ∧
      (∀ l, l ∈ powerLattice V Λ ↔ ∀ v, e l v ∈ Λ) ∧
      (∀ l m, powerForm V B l m = ∑ v, B (e l v) (e m v)) ∧
      ∀ p, e (powerRoot V α p) = Pi.single p.1 (α p.2) := by
  refine ⟨⟨LinearMap.pi factorWeight, fun l => ∑ v, l v ∘ₗ LinearMap.proj v, fun l => ?_,
    fun l => funext fun v => ?_⟩, eq_sum_factorWeight, fun l => mem_powerLattice, powerForm_apply,
      fun p => funext fun v => ?_⟩
  · refine LinearMap.ext fun x => ?_
    rw [eq_sum_factorWeight l, LinearMap.sum_apply]
    rfl
  · refine (map_sum (factorWeight v) _ _).trans ?_
    simp only [factorWeight_comp_proj, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · exact (factorWeight_comp_proj v p.1 (α p.2)).trans (Pi.single_apply _ _ _).symm

/-- **Tori**: the weights of `ℂˣ` are the multiples of the identity of `ℂ` by integers, and those of
its power are the linear forms with integers as coefficients. -/
theorem mem_powerLattice_torus [Fintype V] (l : Module.Dual ℂ (V → ℂ)) :
    l ∈ powerLattice V (AddSubgroup.zmultiples LinearMap.id) ↔
      ∃ n : V → ℤ, ∀ x, l x = ∑ v, n v * x v := by
  classical
  simp only [mem_powerLattice, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun h => ?_, fun ⟨n, hn⟩ v => ⟨n v, LinearMap.ext fun x => ?_⟩⟩
  · choose n hn using h
    refine ⟨n, fun x => (eq_sum_factorWeight l x).trans (Finset.sum_congr rfl fun v _ => ?_)⟩
    rw [← hn v]
    simp
  · rw [factorWeight_apply, hn]
    simp [Pi.single_apply]

/-- **Mathlib's sum of forms**: the quadratic form of the power is the sum of those of the factors.
-/
theorem toQuadraticMap_powerForm [Fintype V] :
    (powerForm V B).toQuadraticMap =
      (QuadraticMap.pi fun _ : V => B.toQuadraticMap).comp (LinearMap.pi factorWeight) :=
  QuadraticMap.ext fun l => by
    simp [powerForm_apply]

/-- **Cartan matrix**: its entries at roots of one factor are those of the group, and those at roots
of different factors vanish. -/
theorem cartan_power [Finite V] [DecidableEq V] (p q : V × ι) :
    2 * powerForm V B (powerRoot V α p) (powerRoot V α q) /
        powerForm V B (powerRoot V α p) (powerRoot V α p) =
      if p.1 = q.1 then 2 * B (α p.2) (α q.2) / B (α p.2) (α p.2) else 0 := by
  simp only [powerRoot, powerForm_comp_proj, factorWeight_comp_proj, if_true]
  split_ifs <;> simp

variable [DecidableEq V] [Finite V] [IsCartanForm B α] [DecidableEq ι] [Fact (∀ i, α i ∈ Λ)]

/-- The generators at two factors commute on every weight representation. -/
theorem commute_generatorOp
    (T : HadicWeightRep (powerLattice V Λ) (powerForm V B) (powerRoot V α)) {u v : V} (huv : u ≠ v)
    (g g' : 𝔥 ⊕ ι ⊕ ι) :
    Commute (generatorOp T (atFactor u g)) (generatorOp T (atFactor v g')) := by
  have hB {u v : V} (huv : u ≠ v) (i j) :
      powerForm V B (powerRoot V α (u, i)) (powerRoot V α (v, j)) = 0 := by
    change powerForm V B (α i ∘ₗ LinearMap.proj u) (α j ∘ₗ LinearMap.proj v) = 0
    rw [powerForm_comp_proj, factorWeight_comp_proj, if_neg huv, map_zero]
  have hα {u v : V} (huv : u ≠ v) (x i) : powerRoot V α (v, i) (Pi.single u x) = 0 := by
    rw [powerRoot_apply, Pi.single_eq_of_ne' huv, map_zero]
  have hE {u v : V} (huv : u ≠ v) (x i) : Commute (T.H (Pi.single u x)) (T.E (v, i)) :=
    sub_eq_zero.1 ((T.lie_H_E _ _).trans (by rw [hα huv, map_zero, zero_smul]))
  have hF {u v : V} (huv : u ≠ v) (x i) : Commute (T.H (Pi.single u x)) (T.F (v, i)) :=
    sub_eq_zero.1 ((T.lie_H_F _ _).trans (by rw [hα huv, map_zero, zero_smul, neg_zero]))
  obtain x | i | i := g <;> obtain y | j | j := g'
  exacts [T.H_mul_comm _ _, hE huv x j, hF huv x j, (hE huv.symm y i).symm,
    commute_E_E T (hB huv i j), commute_E_F T (hB huv i j),
    (hF huv.symm y i).symm, (commute_E_F T (hB huv.symm j i)).symm,
    commute_F_F T (hB huv i j)]

/-- The generators of the factor at `u` on a representation of the factor at `v`. -/
theorem generatorOp_restrict_inflate (u v : V) (W : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι)
    (w : W.M) :
    generatorOp (restrict u (inflate v W)) g w = if v = u then generatorOp W g w else 0 := by
  have h := LinearMap.congr_fun (intertwines_restrictInflate u v W g 0 1) w
  rw [generatorMatrix_zero_one, apply_ite (fun P : Matrix (Fin 2) (Fin 2) _ => P 0 1),
    generatorMatrix_zero_one] at h
  refine h.trans ?_
  split_ifs <;> rfl

section Locally

variable {A : Type u₃} [AddCommGroup A] [Module ℂ⟦X⟧ A]
  {op : (V → 𝔥) ⊕ V × ι ⊕ V × ι → Module.End ℂ⟦X⟧ A}

/-- A locally finite representation of the power is one of each factor. -/
theorem isHadicRep_atFactor
    (h : IsHadicRep (powerLattice V Λ) (powerForm V B) (powerRoot V α) op) (v : V) :
    IsHadicRep Λ B α fun g => op (atFactor v g) := by
  refine eq_top_iff.2 ((show _ = _ from h).ge.trans ?_)
  refine iSup_le fun T => iSup_le fun f => iSup_le fun hf => ?_
  refine le_iSup_of_le (restrict v T) (le_iSup₂_of_le f (fun g => ?_) le_rfl)
  obtain x | i | i := g
  · exact hf (.inl (Pi.single v x))
  · exact hf (.inr (.inl (v, i)))
  · exact hf (.inr (.inr (v, i)))

/-- **Different factors**: the generators at two factors commute. -/
theorem commute_op (h : IsHadicRep (powerLattice V Λ) (powerForm V B) (powerRoot V α) op)
    {u v : V} (huv : u ≠ v) (g g' : 𝔥 ⊕ ι ⊕ ι) :
    Commute (op (atFactor u g)) (op (atFactor v g')) :=
  h.hom_ext fun T f hf w => by
    rw [Module.End.mul_apply, Module.End.mul_apply, ← hf.apply, ← hf.apply, ← hf.apply,
      ← hf.apply]
    exact congrArg (fun P : Module.End ℂ⟦X⟧ T.M => f (P w)) (commute_generatorOp T huv g g')

end Locally

/-! ### Algebras over the quantum group of a power -/

section Algebras

/-- An algebra over the quantum group of a power is a module algebra for each factor. -/
theorem isModuleAlgebra_atFactor
    (X : HadicRepAlgebra (powerLattice V Λ) (powerForm V B) (powerRoot V α)) (v : V) :
    IsModuleAlgebra B α fun g => X.op (atFactor v g) := by
  have hX := isModuleAlgebra X
  have hB (l : Module.Dual ℂ (V → 𝔥)) (i : ι) : powerForm V B l (powerRoot V α (v, i)) =
      B (l ∘ₗ LinearMap.single ℂ (fun _ => 𝔥) v) (α i) := by
    rw [(IsCartanForm.isSymm (B := powerForm V B) (α := powerRoot V α)).eq,
      (IsCartanForm.isSymm (B := B) (α := α)).eq, comp_single]
    exact powerForm_comp_proj v (α i) l
  have hw (l : Module.Dual ℂ 𝔥) := weightSpace_comp (iSup_weightSpace X.iSup_range)
    (LinearMap.single ℂ (fun _ => 𝔥) v) l
  refine ⟨fun g => X.op_one _, fun x => hX.H_mul _, fun i l a b hb => ?_, fun i l a ha b => ?_⟩
  · suffices h : ⨆ (l' : Module.Dual ℂ (V → 𝔥)) (_ : l' ∘ₗ LinearMap.single ℂ (fun _ => 𝔥) v = l),
        HadicWeightRep.weightSpace (fun x => X.op (.inl x)) l' ≤ LinearMap.eqLocus
          (X.op (.inr (.inl (v, i))) ∘ₗ LinearMap.mulLeft ℂ⟦X⟧ a)
          ((hadicPow (B l (α i)) : ℂ⟦X⟧) •
              LinearMap.mulLeft ℂ⟦X⟧ (X.op (.inr (.inl (v, i))) a) +
            LinearMap.mulLeft ℂ⟦X⟧ a ∘ₗ X.op (.inr (.inl (v, i)))) from h ((hw l).le hb)
    refine iSup₂_le fun l' hl b hb => ?_
    exact (hX.E_mul (v, i) l' a b hb).trans (by rw [hB, hl]; rfl)
  · suffices h : ⨆ (l' : Module.Dual ℂ (V → 𝔥)) (_ : l' ∘ₗ LinearMap.single ℂ (fun _ => 𝔥) v = l),
        HadicWeightRep.weightSpace (fun x => X.op (.inl x)) l' ≤ LinearMap.eqLocus
          (X.op (.inr (.inr (v, i))) ∘ₗ LinearMap.mulRight ℂ⟦X⟧ b)
          (LinearMap.mulRight ℂ⟦X⟧ b ∘ₗ X.op (.inr (.inr (v, i))) +
            (hadicPow (-B l (α i)) : ℂ⟦X⟧) •
              LinearMap.mulRight ℂ⟦X⟧ (X.op (.inr (.inr (v, i))) b)) from h ((hw l).le ha)
    refine iSup₂_le fun l' hl a ha => ?_
    exact (hX.F_mul (v, i) l' a ha b).trans (by rw [hB, hl]; rfl)

/-- **Each factor**: an algebra over the quantum group of a power is one over that of the factor at
`v`. -/
def factorAlgebra (X : HadicRepAlgebra (powerLattice V Λ) (powerForm V B) (powerRoot V α)) (v : V) :
    HadicRepAlgebra Λ B α where
  A := X
  op g := X.op (atFactor v g)
  iSup_range := isHadicRep_atFactor X.iSup_range v
  op_one _ := X.op_one _
  isEquivariant_mul := ((isModuleAlgebra_iff (isHadicRep_atFactor X.iSup_range v)).1
    (isModuleAlgebra_atFactor X v)).2

variable {A : Type u₃} [Ring A] [Algebra ℂ⟦X⟧ A] {op : V → 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A}

omit [DecidableEq ι] in
/-- An algebra that is a module algebra for each factor is one for the power. -/
theorem isModuleAlgebra_powerOp (h₀ : ∀ v, op v (.inl 0) = 0)
    (h : ∀ v, IsModuleAlgebra B α (op v)) :
    IsModuleAlgebra (powerForm V B) (powerRoot V α) (powerOp op) := by
  have := Fintype.ofFinite V
  have hH (x : V → 𝔥) : powerOp op (.inl x) = ∑ v, op v (.inl (x v)) :=
    finsum_eq_sum_of_fintype _
  have hw {l : Module.Dual ℂ (V → 𝔥)} {a : A}
      (ha : a ∈ HadicWeightRep.weightSpace (fun x => powerOp op (.inl x)) l) (v : V) :
      a ∈ HadicWeightRep.weightSpace (fun x => op v (.inl x)) (factorWeight v l) :=
    HadicWeightRep.mem_weightSpace.2 fun x => by
      have h := LinearMap.congr_fun (powerOp_atFactor h₀ v (.inl x)) a
      exact h.symm.trans ((HadicWeightRep.mem_weightSpace.1 ha _).trans
        (by rw [factorWeight_apply]))
  have hB (l : Module.Dual ℂ (V → 𝔥)) (p : V × ι) : powerForm V B l (powerRoot V α p) =
      B (factorWeight p.1 l) (α p.2) := by
    rw [(IsCartanForm.isSymm (B := powerForm V B) (α := powerRoot V α)).eq,
      (IsCartanForm.isSymm (B := B) (α := α)).eq]
    exact powerForm_comp_proj p.1 (α p.2) l
  refine ⟨?_, fun x a b => ?_, fun p l a b hb => ?_, fun p l a ha b => ?_⟩
  · rintro (x | p | p)
    · rw [hH, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun v _ => (h v).map_one _
    · exact (h p.1).map_one _
    · exact (h p.1).map_one _
  · simp only [hH, LinearMap.sum_apply, (h _).H_mul, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum]
  · rw [hB]
    exact (h p.1).E_mul p.2 _ a b (hw hb p.1)
  · rw [hB]
    exact (h p.1).F_mul p.2 _ a (hw ha p.1) b

/-- An algebra over the quantum group of each factor is one over that of the power if it is spanned
by images of weight representations of the power. -/
def powerAlgebra (h₀ : ∀ v, op v (.inl 0) = 0) (h : ∀ v, IsModuleAlgebra B α (op v))
    (hlf : IsHadicRep (powerLattice V Λ) (powerForm V B) (powerRoot V α) (powerOp op)) :
    HadicRepAlgebra (powerLattice V Λ) (powerForm V B) (powerRoot V α) where
  A := A
  op := powerOp op
  iSup_range := hlf
  op_one := (isModuleAlgebra_powerOp h₀ h).map_one
  isEquivariant_mul := ((isModuleAlgebra_iff hlf).1 (isModuleAlgebra_powerOp h₀ h)).2

/-- **One factor**: the algebras over the quantum group of the first power are those over the
quantum group. -/
theorem exists_iff_unique [Unique V] {A : Type u₄} [Ring A] [Algebra ℂ⟦X⟧ A]
    (op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A) :
    (∃ (X : HadicRepAlgebra.{max u₁ u₅, max u₂ u₅, u₄} (powerLattice V Λ) (powerForm V B)
        (powerRoot V α)) (e : A ≃ₐ[ℂ⟦X⟧] X), ∀ g a, e (op g a) = X.op (atFactor default g) (e a)) ↔
      ∃ (X : HadicRepAlgebra.{u₁, u₂, u₄} Λ B α) (e : A ≃ₐ[ℂ⟦X⟧] X),
        ∀ g a, e (op g a) = X.op g (e a) := by
  constructor
  · rintro ⟨X, e, he⟩
    exact ⟨factorAlgebra X default, e, he⟩
  · rintro ⟨X, e, he⟩
    have h₀ : X.op (.inl 0) = 0 := by
      have h := op_H_add X.iSup_range 0 0
      rwa [add_zero, left_eq_add] at h
    have hlf : IsHadicRep (powerLattice V Λ) (powerForm V B) (powerRoot V α)
        (powerOp fun _ : V => X.op) := by
      refine eq_top_iff.2 (X.iSup_range.ge.trans ?_)
      refine iSup_le fun W => iSup_le fun f => iSup_le fun hf => ?_
      refine le_iSup_of_le (inflate default W) (le_iSup₂_of_le f (isEquivariant_powerOp
        fun u g => ?_) le_rfl)
      obtain rfl : default = u := Subsingleton.elim _ _
      refine LinearMap.ext fun w => (congrArg f ?_).trans (LinearMap.congr_fun (hf g) w)
      exact (generatorOp_restrict_inflate default default W g w).trans (if_pos rfl)
    refine ⟨powerAlgebra (fun _ => h₀) (fun _ => isModuleAlgebra X) hlf, e, fun g a => ?_⟩
    refine (he g a).trans ?_
    exact (LinearMap.congr_fun (powerOp_atFactor (V := V) (op := fun _ => X.op) (fun _ => h₀)
      default g) (e a)).symm

end Algebras

/-! ### Tensor products -/

section Pair

variable {A : Type u₃} [Ring A] [Algebra ℂ⟦X⟧ A] {op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ A}
  {D : Type u₄} [Ring D] [Algebra ℂ⟦X⟧ D]

/-- The action on the first factor of a tensor product is locally finite. -/
theorem isHadicRep_rTensor (h : IsHadicRep Λ B α op) :
    IsHadicRep Λ B α fun g => (op g).rTensor D := by
  refine eq_top_iff.2 fun z _ => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
  | tmul a d =>
    have hle : ⨆ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] A) (_ : IsEquivariant op W f),
        LinearMap.range f ≤ (⨆ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] A ⊗[ℂ⟦X⟧] D)
          (_ : IsEquivariant (fun g => (op g).rTensor D) W f), LinearMap.range f).comap
            ((TensorProduct.mk ℂ⟦X⟧ A D).flip d) := by
      refine iSup_le fun W => iSup_le fun f => iSup_le fun hf => ?_
      rintro _ ⟨w, rfl⟩
      exact Submodule.mem_iSup_of_mem W (Submodule.mem_iSup_of_mem
        ((TensorProduct.mk ℂ⟦X⟧ A D).flip d ∘ₗ f) (Submodule.mem_iSup_of_mem
          (fun g => LinearMap.ext fun w => congrArg (· ⊗ₜ d) (LinearMap.congr_fun (hf g) w))
          ⟨w, rfl⟩))
    exact hle ((show _ = _ from h) ▸ Submodule.mem_top)

/-- The weight vectors of the action on the first factor. -/
theorem mem_span_of_mem_weightSpace_rTensor (h : IsHadicRep Λ B α op) {l : Module.Dual ℂ 𝔥}
    {z : A ⊗[ℂ⟦X⟧] D}
    (hz : z ∈ HadicWeightRep.weightSpace (fun x => (op (.inl x)).rTensor D) l) :
    z ∈ Submodule.span ℂ⟦X⟧ {y : A ⊗[ℂ⟦X⟧] D |
      ∃ a ∈ HadicWeightRep.weightSpace (fun x => op (.inl x)) l, ∃ d : D, a ⊗ₜ d = y} := by
  let S (l : Module.Dual ℂ 𝔥) : Submodule ℂ⟦X⟧ (A ⊗[ℂ⟦X⟧] D) := Submodule.span ℂ⟦X⟧ {y |
      ∃ a ∈ HadicWeightRep.weightSpace (fun x => op (.inl x)) l, ∃ d : D, a ⊗ₜ d = y}
  have hS : ⨆ l, S l = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
    | tmul a d =>
      have hle : ⨆ l, HadicWeightRep.weightSpace (fun x => op (.inl x)) l ≤
          (⨆ l, S l).comap ((TensorProduct.mk ℂ⟦X⟧ A D).flip d) := iSup_le fun l a ha =>
        Submodule.mem_iSup_of_mem l (Submodule.subset_span ⟨a, ha, d, rfl⟩)
      exact hle ((iSup_weightSpace h) ▸ Submodule.mem_top)
  refine (congrFun (((HadicWeightRep.iSupIndep_weightSpace
    fun x => (op (.inl x)).rTensor D).le_iff_eq_of_iSup_eq_top hS).1 fun l => ?_) l).ge hz
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, ha, d, rfl⟩
  exact HadicWeightRep.mem_weightSpace.2 fun x =>
    congrArg (· ⊗ₜ d) (HadicWeightRep.mem_weightSpace.1 ha x)

/-- A module algebra acted on in the first factor of a tensor product. -/
theorem isModuleAlgebra_rTensor (h : IsHadicRep Λ B α op) (hA : IsModuleAlgebra B α op) :
    IsModuleAlgebra B α fun g => (op g).rTensor D where
  map_one g := by
    rw [Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, hA.map_one, zero_tmul]
  H_mul x a b := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']; abel
    | tmul a d =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']; abel
      | tmul b d' => simp [hA.H_mul, add_tmul]
  E_mul i l a b hb := by
    replace hb := mem_span_of_mem_weightSpace_rTensor h hb
    induction hb using Submodule.span_induction with
    | zero => simp
    | add b b' _ _ hb hb' => simp only [mul_add, map_add, hb, hb', smul_add]; abel
    | smul r b _ hb =>
      rw [mul_smul_comm, map_smul, hb, map_smul, mul_smul_comm, mul_smul_comm, smul_add,
        smul_comm r]
    | mem b hb =>
      obtain ⟨b, hb, d', rfl⟩ := hb
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', smul_add]; abel
      | tmul a d => simp [hA.E_mul i l a b hb, add_tmul, smul_tmul']
  F_mul i l a ha b := by
    replace ha := mem_span_of_mem_weightSpace_rTensor h ha
    induction ha using Submodule.span_induction with
    | zero => simp
    | add a a' _ _ ha ha' => simp only [add_mul, map_add, ha, ha', smul_add]; abel
    | smul r a _ ha =>
      rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc, smul_mul_assoc, smul_add,
        smul_comm r]
    | mem a ha =>
      obtain ⟨a, ha, d, rfl⟩ := ha
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', smul_add]; abel
      | tmul b d' => simp [hA.F_mul i l a ha b, add_tmul, smul_tmul']

/-- A module algebra acted on in the second factor of a tensor product. -/
theorem isModuleAlgebra_lTensor (h : IsHadicRep Λ B α op) (hA : IsModuleAlgebra B α op) :
    IsHadicRep Λ B α (fun g => (op g).lTensor D) ∧
      IsModuleAlgebra B α fun g => (op g).lTensor D := by
  obtain ⟨Z, e, he⟩ := (exists_iff_isModuleAlgebra _).2
    ⟨isHadicRep_rTensor h, isModuleAlgebra_rTensor (D := D) h hA⟩
  let c : D ⊗[ℂ⟦X⟧] A ≃ₐ[ℂ⟦X⟧] A ⊗[ℂ⟦X⟧] D := Algebra.TensorProduct.comm ℂ⟦X⟧ D A
  have hc (g) : c.toLinearMap ∘ₗ (op g).lTensor D = (op g).rTensor D ∘ₗ c.toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  exact (exists_iff_isModuleAlgebra _).1
    ⟨Z, c.trans e, fun g z => (congrArg e (LinearMap.congr_fun (hc g) z)).trans (he g _)⟩

end Pair

/-- On the tensor product of representations of two factors the generators of the first factor act
on the first representation and those of the second on the second. -/
theorem generatorOp_restrict_tensorObj (W W' : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (w : W.M)
    (w' : W'.M) :
    generatorOp (restrict false ((inflate false W).tensorObj (inflate true W'))) g (w ⊗ₜ w') =
        (generatorOp W g w ⊗ₜ w' : W.M ⊗[ℂ⟦X⟧] W'.M) ∧
      generatorOp (restrict true ((inflate false W).tensorObj (inflate true W'))) g (w ⊗ₜ w') =
        (w ⊗ₜ generatorOp W' g w' : W.M ⊗[ℂ⟦X⟧] W'.M) := by
  have hid (z : W.M ⊗[ℂ⟦X⟧] W'.M) (u : Bool) :
      TensorProduct.map (restrictInflate u false W) (restrictInflate u true W') z = z :=
    LinearMap.congr_fun (TensorProduct.map_id (R := ℂ⟦X⟧) (M := W.M) (N := W'.M)) z
  constructor
  · have h := LinearMap.congr_fun (intertwines_restrict_tensorObj false false true W W' g 0 1)
      (w ⊗ₜ w')
    rw [generatorMatrix_zero_one, if_pos rfl, if_neg (by decide), mul_one] at h
    rw [(factorHom false).generatorOp_pullback_tensorObj]
    refine (hid _ false).symm.trans (h.trans ?_)
    exact congrArg (fun P : Module.End ℂ⟦X⟧ W.M => (P w ⊗ₜ w' : W.M ⊗[ℂ⟦X⟧] W'.M))
      (generatorMatrix_zero_one W g)
  · have h := LinearMap.congr_fun (intertwines_restrict_tensorObj true false true W W' g 0 1)
      (w ⊗ₜ w')
    rw [generatorMatrix_zero_one, if_pos rfl, if_neg (by decide), one_mul] at h
    rw [(factorHom true).generatorOp_pullback_tensorObj]
    refine (hid _ true).symm.trans (h.trans ?_)
    exact congrArg (fun P : Module.End ℂ⟦X⟧ W'.M => (w ⊗ₜ P w' : W.M ⊗[ℂ⟦X⟧] W'.M))
      (generatorMatrix_zero_one W' g)

/-- **Two factors**: the tensor product of two algebras in `Rep_ħ G`, on which the first factor acts
through `P` and the second through `Q`. -/
theorem exists_tensorProduct (P Q : HadicRepAlgebra.{u₁, u₂, u₃} Λ B α) :
    ∃ (Z : HadicRepAlgebra.{u₁, u₂, u₃} (powerLattice Bool Λ) (powerForm Bool B)
        (powerRoot Bool α)) (e : P ⊗[ℂ⟦X⟧] Q ≃ₐ[ℂ⟦X⟧] Z), ∀ g a b,
      e (P.op g a ⊗ₜ b) = Z.op (atFactor false g) (e (a ⊗ₜ b)) ∧
        e (a ⊗ₜ Q.op g b) = Z.op (atFactor true g) (e (a ⊗ₜ b)) := by
  let op : Bool → 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ (P ⊗[ℂ⟦X⟧] Q) := fun u g =>
    cond u ((Q.op g).lTensor P) ((P.op g).rTensor Q)
  have hz (X : HadicRepAlgebra.{u₁, u₂, u₃} Λ B α) : X.op (.inl 0) = 0 := by
    have h := op_H_add X.iSup_range 0 0
    rwa [add_zero, left_eq_add] at h
  have h₀ : ∀ v, op v (.inl 0) = 0 := by
    rintro (_ | _)
    · exact (congrArg (LinearMap.rTensor Q) (hz P)).trans (LinearMap.rTensor_zero _)
    · exact (congrArg (LinearMap.lTensor P) (hz Q)).trans (LinearMap.lTensor_zero _)
  have h : ∀ v, IsModuleAlgebra B α (op v) := by
    rintro (_ | _)
    · exact isModuleAlgebra_rTensor P.iSup_range (isModuleAlgebra P)
    · exact (isModuleAlgebra_lTensor Q.iSup_range (isModuleAlgebra Q)).2
  have hlf : IsHadicRep (powerLattice Bool Λ) (powerForm Bool B) (powerRoot Bool α)
      (powerOp op) := by
    refine eq_top_iff.2 fun z _ => ?_
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
    | tmul a b =>
      let S : Submodule ℂ⟦X⟧ (P ⊗[ℂ⟦X⟧] Q) :=
        ⨆ (T : HadicWeightRep (powerLattice Bool Λ) (powerForm Bool B) (powerRoot Bool α))
          (F : T.M →ₗ[ℂ⟦X⟧] P ⊗[ℂ⟦X⟧] Q) (_ : IsEquivariant (powerOp op) T F), LinearMap.range F
      have hle : (⊤ : Submodule ℂ⟦X⟧ P) ≤ S.comap ((TensorProduct.mk ℂ⟦X⟧ P Q).flip b) := by
        rw [← P.iSup_range]
        refine iSup_le fun W => iSup_le fun f => iSup_le fun hf => ?_
        rintro _ ⟨w, rfl⟩
        have hle : (⊤ : Submodule ℂ⟦X⟧ Q) ≤ S.comap (TensorProduct.mk ℂ⟦X⟧ P Q (f w)) := by
          rw [← Q.iSup_range]
          refine iSup_le fun W' => iSup_le fun f' => iSup_le fun hf' => ?_
          rintro _ ⟨w', rfl⟩
          refine Submodule.mem_iSup_of_mem ((inflate false W).tensorObj (inflate true W'))
            (Submodule.mem_iSup_of_mem (TensorProduct.map f f') (Submodule.mem_iSup_of_mem
              (isEquivariant_powerOp fun u g => ?_) ⟨w ⊗ₜ w', rfl⟩))
          refine TensorProduct.ext' fun w w' => ?_
          obtain _ | _ := u
          · refine (congrArg (TensorProduct.map f f')
              (generatorOp_restrict_tensorObj W W' g w w').1).trans ?_
            exact congrArg (· ⊗ₜ f' w') (LinearMap.congr_fun (hf g) w)
          · refine (congrArg (TensorProduct.map f f')
              (generatorOp_restrict_tensorObj W W' g w w').2).trans ?_
            exact congrArg (f w ⊗ₜ ·) (LinearMap.congr_fun (hf' g) w')
        exact hle (Submodule.mem_top (x := b))
      exact hle (Submodule.mem_top (x := a))
  refine ⟨powerAlgebra h₀ h hlf, AlgEquiv.refl, fun g a b => ⟨?_, ?_⟩⟩
  · exact (LinearMap.congr_fun (powerOp_atFactor h₀ false g) (a ⊗ₜ b)).symm
  · exact (LinearMap.congr_fun (powerOp_atFactor h₀ true g) (a ⊗ₜ b)).symm

end FurtherTheory.PowerDatumSanity

end
