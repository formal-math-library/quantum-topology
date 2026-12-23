import Canon.Bridge.Proofs.FockRosly.Limits
import Canon.Bridge.Proofs.FockRosly.StandardRMatrix
import Canon.Lemmas.QuantumGroup.HadicBraidingSeries
import Canon.Lemmas.QuantumGroup.HadicHighestGeneration

/-!
# The braiding to first order

A morphism `c` that is `q ^ (l, m)` times the exchange on `v ⊗ w`, for `v` killed by the `E i`, is
the exchange modulo `ħ`, and modulo `ħ²` it is the exchange after `1 + ħ r` for any tensor `r`
that has the value `(l, m)` there and whose bracket with `f i` is `f i ⊗ h i - h i ⊗ f i`: both
sides then obey the same recursion along the products of the `F i`. The standard r-matrix of `κ`
is such a tensor when the form of the quantum group is half the form of `κ`.

## Main results

* `Bridge.FockRosly.rValue_highest`: the value of the standard r-matrix on highest vectors.
* `Bridge.FockRosly.exists_braiding_first_order`: the braiding to first order.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory LinearAlgebraicGroup
open scoped TensorProduct Matrix.Norms.L2Operator Topology

namespace Bridge.FockRosly

open QuantumGroup (HadicWeightRep hadicPow IsCartanForm)
open QuantumGroup.HadicWeightRep (pairing weightSpace mem_weightSpace)
open Canon.SerreAlgebra (genE genF)
open Lie.SplitReductive

attribute [local instance 100] LieRing.ofAssociativeRing

section Value

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {V V' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V']
  (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ' : L →ₗ⁅ℂ⁆ Module.End ℂ V')

/-- The value of a tensor between two vectors and two forms. -/
def rValue (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ V') (x : V) (y : V') :
    L ⊗[ℂ] L →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    (φ ∘ₗ (σ : L →ₗ[ℂ] Module.End ℂ V).flip x) (ψ ∘ₗ (σ' : L →ₗ[ℂ] Module.End ℂ V').flip y))

/-- The value of an elementary tensor. -/
theorem rValue_tmul (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ V') (x : V) (y : V') (a b : L) :
    rValue σ σ' φ ψ x y (a ⊗ₜ b) = φ (σ a x) * ψ (σ' b y) := rfl

variable (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ V') (r : L ⊗[ℂ] L)

/-- The value is additive in the first vector. -/
theorem rValue_add_left (x x' : V) (y : V') :
    rValue σ σ' φ ψ (x + x') y r = rValue σ σ' φ ψ x y r + rValue σ σ' φ ψ x' y r := by
  induction r with
  | add s t hs ht => simp only [map_add, hs, ht]; ring
  | tmul a b => simp only [rValue_tmul, map_add, add_mul]
  | zero => simp

/-- The value is additive in the second vector. -/
theorem rValue_add_right (x : V) (y y' : V') :
    rValue σ σ' φ ψ x (y + y') r = rValue σ σ' φ ψ x y r + rValue σ σ' φ ψ x y' r := by
  induction r with
  | add s t hs ht => simp only [map_add, hs, ht]; ring
  | tmul a b => simp only [rValue_tmul, map_add, mul_add]
  | zero => simp

/-- The value is homogeneous in the first vector. -/
theorem rValue_smul_left (c : ℂ) (x : V) (y : V') :
    rValue σ σ' φ ψ (c • x) y r = c * rValue σ σ' φ ψ x y r := by
  induction r with
  | add s t hs ht => simp only [map_add, hs, ht]; ring
  | tmul a b => simp only [rValue_tmul, map_smul, smul_eq_mul]; ring
  | zero => simp

/-- The value is homogeneous in the second vector. -/
theorem rValue_smul_right (c : ℂ) (x : V) (y : V') :
    rValue σ σ' φ ψ x (c • y) r = c * rValue σ σ' φ ψ x y r := by
  induction r with
  | add s t hs ht => simp only [map_add, hs, ht]; ring
  | tmul a b => simp only [rValue_tmul, map_smul, smul_eq_mul]; ring
  | zero => simp

/-- The recursion of the values along the action of a vector. -/
theorem rValue_apply (u : L) (x : V) (y : V') :
    rValue σ σ' φ ψ (σ u x) y r =
      rValue σ σ' (φ ∘ₗ σ u) ψ x y r + rValue σ σ' φ (ψ ∘ₗ σ' u) x y r -
        rValue σ σ' φ ψ x (σ' u y) r -
      rValue σ σ' φ ψ x y (TensorProduct.map (LieAlgebra.ad ℂ L u) LinearMap.id r +
        TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ L u) r) := by
  induction r with
  | add s t hs ht => simp only [map_add, hs, ht]; ring
  | tmul a b =>
    simp only [map_add, TensorProduct.map_tmul, rValue_tmul, LinearMap.comp_apply,
      LieAlgebra.ad_apply, LinearMap.id_apply, LieHom.map_lie,
      LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
    ring
  | zero => simp

end Value

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {ι : Type} [DecidableEq ι]
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} [IsCartanForm B α]
  [Fact (∀ i, α i ∈ characterLattice G T)]
  {D : Canon.CartanDatum ι} {R : Canon.RootDatum D (characterLattice G T)}
  {B₀ : characterLattice G T →ₗ[ℤ] characterLattice G T →ₗ[ℤ] ℂ}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  (h : Bridge.FormalRep.IsGroupMatch G T κ R B₀ (characterLattice G T).subtype Ψ)
  {e f : ι → lieAlgebra G}
  (hgen : ∀ i, Ψ (genE ℂ (Matrix.of D.a) i) = e i ∧ Ψ (genF ℂ (Matrix.of D.a) i) = f i)
  {W W' : HadicWeightRep (characterLattice G T) B α} {V V' : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V']
  {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V} {π' : W'.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V'}
  {σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V} {σ' : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V'}

include h hgen in
/-- The classical highest vector of a highest vector is killed by the positive root vectors. -/
theorem apply_positiveRootSpan_eq_zero [Fintype ι]
    (hH : ∀ (x : lieSubalgebra G T) (w : W.M), π (W.H x w) = σ (x : lieAlgebra G) (π w))
    (hE : ∀ i (w : W.M), π (W.E i w) = σ (e i) (π w))
    (hF : ∀ i (w : W.M), π (W.F i w) = σ (f i) (π w))
    {l : Module.Dual ℂ (lieSubalgebra G T)} {v : W.M} (hv : v ∈ weightSpace W.H l)
    (hv0 : ∀ i, W.E i v = 0) {A : lieAlgebra G}
    (hA : A ∈ (lieSubalgebra G T).positiveRootSpan α) : σ A (π v) = 0 := by
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : lieSubalgebra G T, ∀ i, α i H₀ = 1 := by
    have hsurj : Function.Surjective (LinearMap.pi α) := by
      rw [← LinearMap.range_eq_top]
      by_contra hne
      obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
        inferInstance
      refine hφ (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
      have hsum : ∑ j, φ (Pi.single j 1) • α j = 0 := LinearMap.ext fun x => by
        rw [LinearMap.sum_apply, LinearMap.zero_apply, ← (Submodule.mem_bot ℂ).1
          (hφ0 ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self (LinearMap.pi α) x))]
        conv_rhs => rw [← Finset.univ_sum_single (LinearMap.pi α x), map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul,
          ← Pi.single_smul, smul_eq_mul, mul_one]
        rfl
      exact Fintype.linearIndependent_iff.1
        (IsCartanForm.linearIndependent (B := B) (α := α)) _ hsum i
    obtain ⟨x, hx⟩ := hsurj fun _ => 1
    exact ⟨x, congrFun hx⟩
  set S : Submodule ℂ V :=
    Submodule.span ℂ (Set.range fun js : List ι => π ((js.map W.F).prod v))
  have hspan : ∀ w ∈ Submodule.span ℂ⟦X⟧ (Set.range fun js : List ι => (js.map W.F).prod v),
      π w ∈ S := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨js, rfl⟩ := hy
      exact Submodule.subset_span ⟨js, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smulₛₗ]; exact S.smul_mem _ ha
  have hwt : ∀ js : List ι, (js.map W.F).prod v ∈ weightSpace W.H (l - (js.map α).sum) := fun js =>
    QuantumGroup.HadicWeightRep.prod_F_mem_weightSpace W js hv
  have hst : ∀ A, ∀ z ∈ S, σ A z ∈ S := by
    intro A
    have hclose : ∀ a : lieAlgebra G, (∀ js : List ι, σ a (π ((js.map W.F).prod v)) ∈ S) →
        ∀ z ∈ S, σ a z ∈ S := fun a ha z hz =>
      Submodule.span_le (p := S.comap (σ a)).2 (by rintro _ ⟨js, rfl⟩; exact ha js) hz
    refine mem_of_generators_mem h hgen
      { carrier := {A | ∀ z ∈ S, σ A z ∈ S}
        add_mem' := fun {a b} ha hb z hz => by
          rw [map_add]
          exact add_mem (ha z hz) (hb z hz)
        zero_mem' := fun z _ => by simp
        smul_mem' := fun c a ha z hz => by
          rw [map_smul]
          exact S.smul_mem c (ha z hz)
        lie_mem' := fun {a b} ha hb z hz => by
          rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
          exact sub_mem (ha _ (hb z hz)) (hb _ (ha z hz)) }
      (fun y => hclose _ fun js => ?_) (fun i => hclose _ fun js => ?_)
      (fun i => hclose _ fun js => ?_) A
    · rw [← hH, mem_weightSpace.1 (hwt js) y, map_smulₛₗ]
      exact S.smul_mem _ (Submodule.subset_span ⟨js, rfl⟩)
    · rw [← hE]
      refine hspan _ ?_
      have := QuantumGroup.HadicWeightRep.E_prod_F_mem W hv ⊥ (fun j => by simp [hv0 j])
        (fun j y hy => by rw [Submodule.mem_bot] at hy ⊢; rw [hy, map_zero]) i js
      rwa [bot_sup_eq] at this
    · rw [← hF]
      exact hspan _ (Submodule.subset_span ⟨i :: js, by simp⟩)
  refine eq_zero_of_mem_positiveRootSpan ((σ : lieAlgebra G →ₗ[ℂ] Module.End ℂ V).flip (π v))
    (fun c hc z hz => ?_) hA
  change σ z (π v) = 0
  have hlow : S ≤ ⨆ μ ≠ l H₀ + ∑ i, (c i : ℂ), (σ (H₀ : lieAlgebra G)).eigenspace μ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨js, rfl⟩
    refine Submodule.mem_iSup_of_mem (l H₀ - (js.length : ℂ)) (Submodule.mem_iSup_of_mem ?_ ?_)
    · intro he
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
      have hpos : 0 < ∑ i, c i :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero hj) (Finset.single_le_sum (fun i _ => Nat.zero_le _)
          (Finset.mem_univ j))
      have h0 : ((js.length + ∑ i, c i : ℕ) : ℂ) = 0 := by
        push_cast
        linear_combination -he
      rw [Nat.cast_eq_zero] at h0
      omega
    · rw [Module.End.mem_eigenspace_iff, ← hH, mem_weightSpace.1 (hwt js), map_smulₛₗ,
        constantCoeff_C, LinearMap.sub_apply]
      congr 2
      clear hv hwt hspan
      induction js with
      | nil => simp
      | cons j js ih => simp [hH₀, ih, add_comm]
  have hhigh : σ z (π v) ∈
      (σ (H₀ : lieAlgebra G)).eigenspace (l H₀ + ∑ i, (c i : ℂ)) := by
    rw [Module.End.mem_eigenspace_iff]
    have e := LinearMap.congr_fun (σ.map_lie (H₀ : lieAlgebra G) z) (π v)
    rw [mem_rootVectors.1 hz, map_smul, LieRing.of_associative_ring_bracket, LinearMap.smul_apply,
      LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, ← hH,
      mem_weightSpace.1 hv, map_smulₛₗ π, constantCoeff_C, map_smul, eq_sub_iff_add_eq] at e
    rw [← e, add_smul, add_comm, LinearMap.sum_apply]
    simp [hH₀]
  exact Submodule.disjoint_def.1
    ((Module.End.eigenspaces_iSupIndep (σ (H₀ : lieAlgebra G))) _) _ hhigh
    (hlow (hst z _ (Submodule.subset_span ⟨[], by simp⟩)))

include h hgen in
/-- **The standard r-matrix on highest vectors** has the value of the form of the quantum
group, when that is half the form of `κ`. -/
theorem rValue_highest [Fintype ι] {ρ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ (n → ℂ)}
    (S : IsDatum (lieSubalgebra G T) κ ρ)
    (hBκ : ∀ l m, B l m = (lieSubalgebra G T).dualForm κ l m / 2)
    {r : lieAlgebra G ⊗[ℂ] lieAlgebra G} (hr : (lieSubalgebra G T).IsStandardRMatrix κ α r)
    (hH : ∀ (x : lieSubalgebra G T) (w : W.M), π (W.H x w) = σ (x : lieAlgebra G) (π w))
    (hE : ∀ i (w : W.M), π (W.E i w) = σ (e i) (π w))
    (hF : ∀ i (w : W.M), π (W.F i w) = σ (f i) (π w))
    (hH' : ∀ (x : lieSubalgebra G T) (w : W'.M), π' (W'.H x w) = σ' (x : lieAlgebra G) (π' w))
    {l m : Module.Dual ℂ (lieSubalgebra G T)} {v : W.M} {w : W'.M} (hv : v ∈ weightSpace W.H l)
    (hv0 : ∀ i, W.E i v = 0) (hw : w ∈ weightSpace W'.H m) (φ : Module.Dual ℂ V)
    (ψ : Module.Dual ℂ V') :
    rValue σ σ' φ ψ (π v) (π' w) r = pairing B l m * (φ (π v) * ψ (π' w)) := by
  obtain ⟨t, ht⟩ := hr.2
  have hn : ∀ t : (lieSubalgebra G T).positiveRootSpan α ⊗[ℂ]
      (lieSubalgebra G T).positiveRootSpan (-α),
      rValue σ σ' φ ψ (π v) (π' w) (TensorProduct.map
        ((lieSubalgebra G T).positiveRootSpan α).subtype
        ((lieSubalgebra G T).positiveRootSpan (-α)).subtype t) = 0 := fun t => by
    induction t with
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
    | tmul a b =>
      rw [TensorProduct.map_tmul, rValue_tmul, Submodule.subtype_apply,
        apply_positiveRootSpan_eq_zero h hgen hH hE hF hv hv0 a.2, map_zero, zero_mul]
    | zero => rw [map_zero, map_zero]
  have ht₀ : ∀ t : lieSubalgebra G T ⊗[ℂ] lieSubalgebra G T,
      rValue σ σ' φ ψ (π v) (π' w) (TensorProduct.map
          ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
          ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G) t) =
        m (contract (κ.compl₁₂ ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
            ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)) t
          (S.dualVec l)) * (φ (π v) * ψ (π' w)) := fun t => by
    induction t with
    | add s t hs ht =>
      simp only [map_add, LinearMap.add_apply, hs, ht, add_mul]
    | tmul a b =>
      rw [TensorProduct.map_tmul, rValue_tmul, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
        ← hH, ← hH', mem_weightSpace.1 hv, mem_weightSpace.1 hw,
        map_smulₛₗ π, map_smulₛₗ π', constantCoeff_C, constantCoeff_C, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, contract_tmul, map_smul, smul_eq_mul]
      change l a * φ (π v) * (m b * ψ (π' w)) =
        κ (S.dualVec l : lieAlgebra G) (a : lieAlgebra G) * m b * (φ (π v) * ψ (π' w))
      rw [S.apply_dualVec]
      ring
    | zero => simp
  rw [← sub_add_cancel r ((2 : ℂ)⁻¹ • TensorProduct.map
      ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
      ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
      (LieAlgebra.casimirTensor (κ.compl₁₂
        ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
        ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)))),
    ← ht, map_add, map_smul, hn, ht₀, zero_add,
    contract_casimirTensor (κ.compl₁₂
      ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
      ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G))
      (fun a b => S.symm _ _) S.bijective_restrict, LinearMap.id_apply,
    ← S.dualForm_eq, pairing, hBκ, hBκ, S.dualForm_comm l m, smul_eq_mul]
  ring

variable {r : lieAlgebra G ⊗[ℂ] lieAlgebra G}
  {hvec : ι → lieSubalgebra G T}

/-- The series `q ^ a` is `1 + a X` modulo `X²`. -/
theorem exists_hadicPow_eq (a : ℂ) :
    ∃ s : ℂ⟦X⟧, (hadicPow a : ℂ⟦X⟧) = 1 + PowerSeries.X * s ∧ constantCoeff s = a := by
  refine ⟨PowerSeries.mk fun k => coeff (k + 1) (hadicPow a : ℂ⟦X⟧), ?_, ?_⟩
  · ext k
    cases k with
    | zero => simp [QuantumGroup.constantCoeff_coe_hadicPow]
    | succ k => simp [coeff_succ_X_mul]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    change coeff 1 (rescale a (exp ℂ)) = a
    simp

variable (σ σ' π π') in
/-- To first order in `ħ`, the map `cl` is the exchange after `1 + ħ r` at `v ⊗ w`. -/
def IsFirstOrderAt (r : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    (cl : W.M ⊗[ℂ⟦X⟧] W'.M →ₗ[ℂ⟦X⟧] W'.M ⊗[ℂ⟦X⟧] W.M) (v : W.M) (w : W'.M) : Prop :=
  ∃ z : W'.M ⊗[ℂ⟦X⟧] W.M,
    cl (v ⊗ₜ[ℂ⟦X⟧] w) = w ⊗ₜ[ℂ⟦X⟧] v + (PowerSeries.X : ℂ⟦X⟧) • z ∧
      ∀ (φ : Module.Dual ℂ⟦X⟧ W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) (φ₀ : Module.Dual ℂ V)
        (ψ₀ : Module.Dual ℂ V'), (∀ u, φ₀ (π u) = constantCoeff (φ u)) →
        (∀ u, ψ₀ (π' u) = constantCoeff (ψ u)) →
          constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ ⊗ₜ[ℂ⟦X⟧] φ) z) =
            rValue σ σ' φ₀ ψ₀ (π v) (π' w) r

variable {cl : W.M ⊗[ℂ⟦X⟧] W'.M →ₗ[ℂ⟦X⟧] W'.M ⊗[ℂ⟦X⟧] W.M}

/-- The reduced value is additive. -/
theorem IsFirstOrderAt.add_left {v v' : W.M} {w : W'.M}
    (hv : IsFirstOrderAt π π' σ σ' r cl v w) (hv' : IsFirstOrderAt π π' σ σ' r cl v' w) :
    IsFirstOrderAt π π' σ σ' r cl (v + v') w := by
  obtain ⟨z, hz, hzv⟩ := hv
  obtain ⟨z', hz', hzv'⟩ := hv'
  refine ⟨z + z', ?_, fun φ ψ φ₀ ψ₀ hφ hψ => ?_⟩
  · rw [TensorProduct.add_tmul, map_add, hz, hz', TensorProduct.tmul_add, smul_add]
    abel
  · rw [map_add, map_add, map_add, rValue_add_left, hzv φ ψ φ₀ ψ₀ hφ hψ, hzv' φ ψ φ₀ ψ₀ hφ hψ]

/-- The reduced value is additive in the second vector. -/
theorem IsFirstOrderAt.add_right {v : W.M} {w w' : W'.M}
    (hw : IsFirstOrderAt π π' σ σ' r cl v w) (hw' : IsFirstOrderAt π π' σ σ' r cl v w') :
    IsFirstOrderAt π π' σ σ' r cl v (w + w') := by
  obtain ⟨z, hz, hzv⟩ := hw
  obtain ⟨z', hz', hzv'⟩ := hw'
  refine ⟨z + z', ?_, fun φ ψ φ₀ ψ₀ hφ hψ => ?_⟩
  · rw [TensorProduct.tmul_add, map_add, hz, hz', TensorProduct.add_tmul, smul_add]
    abel
  · rw [map_add, map_add, map_add, rValue_add_right, hzv φ ψ φ₀ ψ₀ hφ hψ,
      hzv' φ ψ φ₀ ψ₀ hφ hψ]

/-- The reduced value is linear over the series. -/
theorem IsFirstOrderAt.smul_left (s : ℂ⟦X⟧) {v : W.M} {w : W'.M}
    (hv : IsFirstOrderAt π π' σ σ' r cl v w) :
    IsFirstOrderAt π π' σ σ' r cl (s • v) w := by
  obtain ⟨z, hz, hzv⟩ := hv
  refine ⟨s • z, ?_, fun φ ψ φ₀ ψ₀ hφ hψ => ?_⟩
  · rw [← TensorProduct.smul_tmul', map_smul, hz, TensorProduct.tmul_smul, smul_add, smul_comm]
  · rw [map_smul, smul_eq_mul, map_mul, map_smulₛₗ π, rValue_smul_left, hzv φ ψ φ₀ ψ₀ hφ hψ]

/-- It is enough to know the weight vectors in the second factor. -/
theorem IsFirstOrderAt.of_weight {v : W.M}
    (hv : ∀ m, ∀ w ∈ weightSpace W'.H m, IsFirstOrderAt π π' σ σ' r cl v w) (w : W'.M) :
    IsFirstOrderAt π π' σ σ' r cl v w := by
  have hw : w ∈ ⨆ m, weightSpace W'.H m := W'.iSup_weightSpace ▸ Submodule.mem_top
  induction hw using Submodule.iSup_induction' with
  | mem m y hy => exact hv m y hy
  | zero =>
    refine ⟨0, by simp, fun φ ψ φ₀ ψ₀ _ _ => ?_⟩
    rw [map_zero, map_zero, map_zero, ← zero_smul ℂ (0 : V'), rValue_smul_right, zero_mul]
  | add a b _ _ ha hb => exact ha.add_right hb

/-- The recursion step along `F i`. -/
theorem IsFirstOrderAt.F_step (i : ι)
    (hF : ∀ (w : W.M), π (W.F i w) = σ (f i) (π w))
    (hH : ∀ (x : lieSubalgebra G T) (w : W.M), π (W.H x w) = σ (x : lieAlgebra G) (π w))
    (hF' : ∀ (w : W'.M), π' (W'.F i w) = σ' (f i) (π' w))
    (hH' : ∀ (x : lieSubalgebra G T) (w : W'.M), π' (W'.H x w) = σ' (x : lieAlgebra G) (π' w))
    (hpair : ∀ l, pairing B l (α i) = l (hvec i))
    (had : TensorProduct.map (LieAlgebra.ad ℂ (lieAlgebra G) (f i)) LinearMap.id r +
        TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ (lieAlgebra G) (f i)) r =
      f i ⊗ₜ[ℂ] (hvec i : lieAlgebra G) - (hvec i : lieAlgebra G) ⊗ₜ[ℂ] f i)
    (hcomm : ∀ u w, cl (W.F i u ⊗ₜ[ℂ⟦X⟧] w + W.K (-α i) u ⊗ₜ[ℂ⟦X⟧] W'.F i w) =
      (TensorProduct.map (W'.F i) 1 + TensorProduct.map (W'.K (-α i)) (W.F i) :
        W'.M ⊗[ℂ⟦X⟧] W.M →ₗ[ℂ⟦X⟧] W'.M ⊗[ℂ⟦X⟧] W.M) (cl (u ⊗ₜ[ℂ⟦X⟧] w)))
    {l : Module.Dual ℂ (lieSubalgebra G T)} {u : W.M} (hu : u ∈ weightSpace W.H l)
    (hPu : ∀ w, IsFirstOrderAt π π' σ σ' r cl u w) (w : W'.M) :
    IsFirstOrderAt π π' σ σ' r cl (W.F i u) w := by
  refine IsFirstOrderAt.of_weight (fun m w hw => ?_) w
  obtain ⟨z, hz, hzv⟩ := hPu w
  obtain ⟨z₂, hz₂, hz₂v⟩ := hPu (W'.F i w)
  obtain ⟨s, hs, hs0⟩ := exists_hadicPow_eq (pairing B l (-α i))
  obtain ⟨s', hs', hs'0⟩ := exists_hadicPow_eq (pairing B m (-α i))
  have hKu : W.K (-α i) u = u + (PowerSeries.X : ℂ⟦X⟧) • (s • u) := by
    rw [W.K_apply _ l u hu, hs, add_smul, one_smul, mul_smul]
  have hKw : W'.K (-α i) w = w + (PowerSeries.X : ℂ⟦X⟧) • (s' • w) := by
    rw [W'.K_apply _ m w hw, hs', add_smul, one_smul, mul_smul]
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : W'.M ⊗[ℂ⟦X⟧] W.M →ₗ[ℂ⟦X⟧] W'.M ⊗[ℂ⟦X⟧] W.M,
      Δ = TensorProduct.map (W'.F i) 1 + TensorProduct.map (W'.K (-α i)) (W.F i) := ⟨_, rfl⟩
  have hΔ₁ : ∀ a b, Δ (a ⊗ₜ[ℂ⟦X⟧] b) =
      W'.F i a ⊗ₜ[ℂ⟦X⟧] b + W'.K (-α i) a ⊗ₜ[ℂ⟦X⟧] W.F i b := fun a b => by
    rw [hΔdef, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      Module.End.one_apply]
  replace hcomm : cl (W.F i u ⊗ₜ[ℂ⟦X⟧] w + W.K (-α i) u ⊗ₜ[ℂ⟦X⟧] W'.F i w) =
      Δ (cl (u ⊗ₜ[ℂ⟦X⟧] w)) := by rw [hΔdef]; exact hcomm u w
  refine ⟨Δ z + s' • (w ⊗ₜ[ℂ⟦X⟧] W.F i u) - z₂ - s • (W'.F i w ⊗ₜ[ℂ⟦X⟧] u) -
    (PowerSeries.X : ℂ⟦X⟧) • (s • z₂), ?_, fun φ ψ φ₀ ψ₀ hφ hψ => ?_⟩
  · have h₁ : cl (W.K (-α i) u ⊗ₜ[ℂ⟦X⟧] W'.F i w) =
        (W'.F i w ⊗ₜ[ℂ⟦X⟧] u + (PowerSeries.X : ℂ⟦X⟧) • z₂) + (PowerSeries.X : ℂ⟦X⟧) •
          (s • (W'.F i w ⊗ₜ[ℂ⟦X⟧] u + (PowerSeries.X : ℂ⟦X⟧) • z₂)) := by
      simp only [hKu, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_smul, hz₂]
    have h₂ : Δ (w ⊗ₜ[ℂ⟦X⟧] u + (PowerSeries.X : ℂ⟦X⟧) • z) =
        W'.F i w ⊗ₜ[ℂ⟦X⟧] u + (w ⊗ₜ[ℂ⟦X⟧] W.F i u +
          (PowerSeries.X : ℂ⟦X⟧) • (s' • (w ⊗ₜ[ℂ⟦X⟧] W.F i u))) +
            (PowerSeries.X : ℂ⟦X⟧) • Δ z := by
      simp only [map_add, map_smul, hΔ₁, hKw, TensorProduct.add_tmul, ← TensorProduct.smul_tmul']
    rw [map_add, hz, h₁, h₂, ← eq_sub_iff_add_eq] at hcomm
    rw [hcomm]
    simp only [smul_add, smul_sub, smul_comm s (PowerSeries.X : ℂ⟦X⟧) z₂]
    abel
  · obtain ⟨hl, hm⟩ : pairing B l (-α i) = -l (hvec i) ∧ pairing B m (-α i) = -m (hvec i) :=
      ⟨by rw [QuantumGroup.HadicWeightRep.pairing_neg_right, hpair],
        by rw [QuantumGroup.HadicWeightRep.pairing_neg_right, hpair]⟩
    have hσu : σ (hvec i : lieAlgebra G) (π u) = l (hvec i) • π u := by
      rw [← hH, mem_weightSpace.1 hu, map_smulₛₗ, constantCoeff_C]
    have hσw : σ' (hvec i : lieAlgebra G) (π' w) = m (hvec i) • π' w := by
      rw [← hH', mem_weightSpace.1 hw, map_smulₛₗ, constantCoeff_C]
    have hΔ : constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ ⊗ₜ[ℂ⟦X⟧] φ) (Δ z)) =
        rValue σ σ' φ₀ (ψ₀ ∘ₗ σ' (f i)) (π u) (π' w) r +
          rValue σ σ' (φ₀ ∘ₗ σ (f i)) ψ₀ (π u) (π' w) r := by
      have hsplit : TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ ⊗ₜ[ℂ⟦X⟧] φ) ∘ₗ Δ =
          TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M ((ψ ∘ₗ W'.F i) ⊗ₜ[ℂ⟦X⟧] φ) +
            TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M
              ((ψ ∘ₗ W'.K (-α i)) ⊗ₜ[ℂ⟦X⟧] (φ ∘ₗ W.F i)) :=
        TensorProduct.ext' fun a b => by simp [hΔ₁]
      rw [← LinearMap.comp_apply, hsplit, LinearMap.add_apply, map_add,
        hzv φ (ψ ∘ₗ W'.F i) φ₀ (ψ₀ ∘ₗ σ' (f i)) hφ (fun y => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hF', hψ]),
        hzv (φ ∘ₗ W.F i) (ψ ∘ₗ W'.K (-α i)) (φ₀ ∘ₗ σ (f i)) ψ₀ (fun y => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hF, hφ]) (fun y => by
          rw [LinearMap.comp_apply, ← hψ, map_K])]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, map_mul, constantCoeff_X, zero_mul,
      sub_zero, TensorProduct.dualDistrib_apply, hΔ, hz₂v φ ψ φ₀ ψ₀ hφ hψ, hs0, hs'0, hl, hm,
      ← hφ, ← hψ, hF, hF', rValue_apply, had, rValue_tmul, hσu, hσw]
    ring

/-- **The braiding to first order.** -/
theorem exists_braiding_first_order
    (hF : ∀ i (w : W.M), π (W.F i w) = σ (f i) (π w))
    (hH : ∀ (x : lieSubalgebra G T) (w : W.M), π (W.H x w) = σ (x : lieAlgebra G) (π w))
    (hF' : ∀ i (w : W'.M), π' (W'.F i w) = σ' (f i) (π' w))
    (hH' : ∀ (x : lieSubalgebra G T) (w : W'.M), π' (W'.H x w) = σ' (x : lieAlgebra G) (π' w))
    (hpair : ∀ i l, pairing B l (α i) = l (hvec i))
    (had : ∀ i, TensorProduct.map (LieAlgebra.ad ℂ (lieAlgebra G) (f i)) LinearMap.id r +
        TensorProduct.map LinearMap.id (LieAlgebra.ad ℂ (lieAlgebra G) (f i)) r =
      f i ⊗ₜ[ℂ] (hvec i : lieAlgebra G) - (hvec i : lieAlgebra G) ⊗ₜ[ℂ] f i)
    (hhigh : ∀ l m, ∀ v ∈ weightSpace W.H l, (∀ i, W.E i v = 0) → ∀ w ∈ weightSpace W'.H m,
      ∀ φ ψ, rValue σ σ' φ ψ (π v) (π' w) r = pairing B l m * (φ (π v) * ψ (π' w)))
    (c : W ⊗ W' ⟶ W' ⊗ W)
    (hc : ∀ l m, ∀ v ∈ weightSpace W.H l, (∀ i, W.E i v = 0) → ∀ w ∈ weightSpace W'.H m,
      c.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v))
    (v : W.M) (w : W'.M) :
    ∃ z : W'.M ⊗[ℂ⟦X⟧] W.M,
      c.hom (v ⊗ₜ[ℂ⟦X⟧] w) =
          (w ⊗ₜ[ℂ⟦X⟧] v + (PowerSeries.X : ℂ⟦X⟧) • z : W'.M ⊗[ℂ⟦X⟧] W.M) ∧
        ∀ (φ : Module.Dual ℂ⟦X⟧ W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) (φ₀ : Module.Dual ℂ V)
          (ψ₀ : Module.Dual ℂ V'), (∀ u, φ₀ (π u) = constantCoeff (φ u)) →
          (∀ u, ψ₀ (π' u) = constantCoeff (ψ u)) →
            constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ ⊗ₜ[ℂ⟦X⟧] φ) z) =
              rValue σ σ' φ₀ ψ₀ (π v) (π' w) r := by
  let cl : W.M ⊗[ℂ⟦X⟧] W'.M →ₗ[ℂ⟦X⟧] W'.M ⊗[ℂ⟦X⟧] W.M := c.hom
  suffices hP : ∀ v w, IsFirstOrderAt π π' σ σ' r cl v w from hP v w
  clear v w
  intro v
  have hv : v ∈ QuantumGroup.HadicWeightRep.highestSpan W :=
    QuantumGroup.HadicWeightRep.highestSpan_eq_top W ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, v₀, js, hv₀, hE₀, rfl⟩ := hy
    induction js with
    | nil =>
      refine IsFirstOrderAt.of_weight fun m w hw => ?_
      simp only [List.map_nil, List.prod_nil, Module.End.one_apply]
      obtain ⟨s, hs, hs0⟩ := exists_hadicPow_eq (pairing B l m)
      refine ⟨s • (w ⊗ₜ[ℂ⟦X⟧] v₀), ?_, fun φ ψ φ₀ ψ₀ hφ hψ => ?_⟩
      · refine (hc l m v₀ hv₀ hE₀ w hw).trans ?_
        rw [hs, add_smul, one_smul, mul_smul]
      · rw [map_smul, TensorProduct.dualDistrib_apply, smul_eq_mul, map_mul, hs0, map_mul,
          hhigh l m v₀ hv₀ hE₀ w hw, hφ, hψ]
        ring
    | cons j js ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      exact IsFirstOrderAt.F_step j (hF j) hH (hF' j) hH' (hpair j) (had j)
        (fun u w => LinearMap.congr_fun (c.comm_F j) (u ⊗ₜ[ℂ⟦X⟧] w))
        (QuantumGroup.HadicWeightRep.prod_F_mem_weightSpace W js hv₀) ih
  | zero =>
    refine fun w => ⟨0, by simp, fun φ ψ φ₀ ψ₀ _ _ => ?_⟩
    rw [map_zero, map_zero, map_zero, ← zero_smul ℂ (0 : V), rValue_smul_left, zero_mul]
  | add a b _ _ ha hb => exact fun w => (ha w).add_left (hb w)
  | smul s a _ ha => exact fun w => (ha w).smul_left s

end Bridge.FockRosly

end
