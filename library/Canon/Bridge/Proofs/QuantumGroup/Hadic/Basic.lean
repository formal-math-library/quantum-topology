import Canon.Bridge.Proofs.QuantumGroup.Hadic.Parameter
import Canon.Lemmas.QuantumGroup.HadicWeightRep
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Weight representations of the h-adic quantum group and of a root datum

If a root datum is placed in the dual of `𝔥` compatibly with the form and the simple roots,
indexed through a bijection `e`, the
weight representations of the h-adic quantum group are the weight representations of the root
datum at the parameter `exp (c ħ)`: the module, the weight spaces and the operators `E i`, `F i`
are the same.
-/

noncomputable section

open PowerSeries

namespace Bridge.HadicWeight

open QuantumGroup (HadicWeightRep hadicPow)
open QuantumGroup.HadicWeightRep (pairing weightSpace)

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
  {I : Type*} {Y : Type*} [AddCommGroup Y] {D : Canon.CartanDatum I}

/-- The root datum `R` is the lattice `Λ` with the simple roots `α` under `φ`, and the form `B`
gives `(μ, α_i) = c d_i ⟨h_i, μ⟩`. -/
structure IsRootMatch (Λ : AddSubgroup (Module.Dual ℂ 𝔥))
    (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥)
    (R : Canon.RootDatum D Y) (φ : Y →+ Module.Dual ℂ 𝔥) (c : ℂ) (e : I ≃ ι) : Prop where
  /-- The lattice is embedded. -/
  injective : Function.Injective φ
  /-- Its image is the group of allowed weights. -/
  range_eq : φ.range = Λ
  /-- The simple roots correspond. -/
  map_root : ∀ i, φ (R.root i) = α (e i)
  /-- The pairing with a simple root is the coroot times `c d_i`. -/
  pairing_root : ∀ i μ, pairing B (φ μ) (α (e i)) = c * D.d i * R.coroot i μ
  /-- The scale of the form is not zero. -/
  ne_zero : c ≠ 0

variable {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} {R : Canon.RootDatum D Y} {φ : Y →+ Module.Dual ℂ 𝔥} {c : ℂ}
  {e : I ≃ ι}

namespace IsRootMatch

variable (h : IsRootMatch Λ B α R φ c e)
include h

/-- The images of the weights of the root datum are allowed weights. -/
theorem map_mem (μ : Y) : φ μ ∈ Λ := h.range_eq ▸ ⟨μ, rfl⟩

/-- The simple roots are allowed weights: they come from the roots of the root datum. -/
theorem fact_root_mem : Fact (∀ i, α i ∈ Λ) := ⟨fun i => by
  obtain ⟨i, rfl⟩ := e.surjective i
  exact h.map_root i ▸ h.map_mem _⟩

/-- The pairing of two simple roots is `c d_i a_ij`. -/
theorem pairing_roots (i j : I) : pairing B (α (e i)) (α (e j)) = c * D.d i * D.a i j := by
  rw [QuantumGroup.HadicWeightRep.pairing_comm, ← h.map_root j, h.pairing_root, R.coroot_root]

/-- The square length of a simple root is `2 c d_i`. -/
theorem form_self (i : I) : B (α (e i)) (α (e i)) = 2 * (c * D.d i) := by
  rw [← QuantumGroup.HadicWeightRep.pairing_self, h.pairing_roots, D.a_self]
  push_cast
  ring

/-- The simple roots have nonzero square length. -/
theorem form_self_ne_zero (i : I) : B (α (e i)) (α (e i)) ≠ 0 := by
  rw [h.form_self]
  exact mul_ne_zero two_ne_zero (mul_ne_zero h.ne_zero (Nat.cast_ne_zero.2 (D.d_pos i).ne'))

/-- A symmetric form and linearly independent simple roots that match a root datum give the data
of a symmetrizable Cartan matrix. -/
theorem isCartanForm [FiniteDimensional ℂ 𝔥] (hs : B.IsSymm) (hli : LinearIndependent ℂ α) :
    QuantumGroup.IsCartanForm B α where
  isSymm := hs
  linearIndependent := hli
  root_self_ne_zero i := by
    obtain ⟨i, rfl⟩ := e.surjective i
    exact h.form_self_ne_zero i
  exists_coroot i := QuantumGroup.exists_coroot_of_finiteDimensional B (by
    obtain ⟨i, rfl⟩ := e.surjective i
    exact h.form_self_ne_zero i)
  cartan_nonpos i j hij := by
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    have hB : B (α (e i)) (α (e j)) = c * D.d i * D.a i j := by
      rw [← h.pairing_roots, pairing, hs.eq (α (e j)) (α (e i)),
        add_self_div_two]
    refine ⟨(-D.a i j).toNat, ?_⟩
    have ha : ((-D.a i j).toNat : ℂ) = -(D.a i j : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg
        (neg_nonneg.2 (D.a_nonpos fun h' => hij (congrArg e h'))),
        Int.cast_neg]
    have hd : (D.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (D.d_pos i).ne'
    have hc := h.ne_zero
    rw [hB, h.form_self, ha, neg_neg]
    field_simp

/-- The parameter `q_i` of the root datum. -/
theorem hadicPow_half (i : I) :
    hadicPow (B (α (e i)) (α (e i)) / 2) = Canon.QuantumGroup.formalExp c ^ D.d i := by
  rw [h.form_self, formalExp_pow]
  congr 1
  ring

/-- The inverse of the parameter `q_i` of the root datum. -/
theorem hadicPow_neg_half (i : I) :
    hadicPow (-(B (α (e i)) (α (e i)) / 2)) = (Canon.QuantumGroup.formalExp c ^ D.d i)⁻¹ := by
  rw [QuantumGroup.hadicPow_neg, h.hadicPow_half]

/-- The difference `q_i - q_i⁻¹` is not zero. -/
theorem half_sub_ne_zero (i : I) :
    (hadicPow (B (α (e i)) (α (e i)) / 2) : ℂ⟦X⟧) -
      (hadicPow (-(B (α (e i)) (α (e i)) / 2)) : ℂ⟦X⟧) ≠ 0 :=
  hadicPow_sub_neg_ne_zero (div_ne_zero (h.form_self_ne_zero i) two_ne_zero)

/-- The commutator scalar on a weight is `(q_i - q_i⁻¹) [⟨h_i, μ⟩]`. -/
theorem hadicPow_pairing_sub (i : I) (μ : Y) :
    (hadicPow (pairing B (φ μ) (α (e i))) : ℂ⟦X⟧) -
        (hadicPow (pairing B (φ μ) (-α (e i))) : ℂ⟦X⟧) =
      ((hadicPow (B (α (e i)) (α (e i)) / 2) : ℂ⟦X⟧) -
          (hadicPow (-(B (α (e i)) (α (e i)) / 2)) : ℂ⟦X⟧)) *
        Canon.qInt (Canon.QuantumGroup.formalExp c ^ D.d i) (R.coroot i μ) := by
  rw [h.hadicPow_neg_half, h.hadicPow_half, sub_inv_mul_qInt, formalExp_pow_zpow,
    formalExp_pow_zpow, QuantumGroup.HadicWeightRep.pairing_neg_right, h.pairing_root,
    Int.cast_neg, mul_neg]

/-- The exponent of the Serre relation is `1 - a_ij`. -/
theorem serreExp_iff {i j : I} (hij : i ≠ j) (n : ℕ) :
    (n : ℂ) = 1 - 2 * pairing B (α (e i)) (α (e j)) / B (α (e i)) (α (e i)) ↔
      n = (1 - D.a i j).toNat := by
  have ha : 2 * pairing B (α (e i)) (α (e j)) / B (α (e i)) (α (e i)) = (D.a i j : ℂ) := by
    rw [h.pairing_roots, h.form_self]
    field_simp [h.ne_zero, (Nat.cast_ne_zero.2 (D.d_pos i).ne' : (D.d i : ℂ) ≠ 0)]
  rw [ha]
  have hn : ((1 - D.a i j).toNat : ℤ) = 1 - D.a i j :=
    Int.toNat_of_nonneg (by have := D.a_nonpos hij; omega)
  constructor
  · intro e
    have e' : (n : ℤ) = 1 - D.a i j := Int.cast_injective (α := ℂ) (by push_cast; exact e)
    omega
  · rintro rfl
    exact_mod_cast hn

/-- The Serre element of the root datum is that of the h-adic quantum group. -/
theorem quantumSerre_eq {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A] (x : ι → A) (i j : I) :
    D.quantumSerre (Canon.QuantumGroup.formalExp c) (fun l => x (e l)) i j =
      QuantumGroup.qSerre ℂ⟦X⟧ (hadicPow (B (α (e i)) (α (e i)) / 2)) (1 - D.a i j).toNat
        (x (e i)) (x (e j)) := by
  rw [HadicWeight.quantumSerre_eq, h.hadicPow_half]

end IsRootMatch

/-- If submodules of the weight spaces of the weights in the image of an injective map span, they
are these weight spaces and there are no others. -/
theorem weightSpace_eq_of_le {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    (H : 𝔥 → Module.End ℂ⟦X⟧ M) (hφ : Function.Injective φ) (V : Y → Submodule ℂ⟦X⟧ M)
    (hle : ∀ μ, V μ ≤ weightSpace H (φ μ)) (htop : ⨆ μ, V μ = ⊤) :
    (∀ μ, weightSpace H (φ μ) = V μ) ∧
      ∀ l, weightSpace H l ≠ ⊥ → l ∈ Set.range φ := by
  have hind := QuantumGroup.HadicWeightRep.iSupIndep_weightSpace H
  constructor
  · intro μ
    refine le_antisymm ?_ (hle μ)
    have hsup : (⊤ : Submodule ℂ⟦X⟧ M) ≤
        V μ ⊔ ⨆ (l) (_ : l ≠ φ μ), weightSpace H l := by
      rw [← htop]
      refine iSup_le fun ν => ?_
      by_cases e : ν = μ
      · rw [e]
        exact le_sup_left
      · exact le_sup_of_le_right (le_iSup_of_le (φ ν) (le_iSup_of_le (hφ.ne e) (hle ν)))
    calc weightSpace H (φ μ)
        ≤ (V μ ⊔ ⨆ (l) (_ : l ≠ φ μ), weightSpace H l) ⊓ weightSpace H (φ μ) :=
          le_inf (le_top.trans hsup) le_rfl
      _ ≤ V μ := by
          rw [sup_inf_assoc_of_le _ (hle μ), inf_comm, (hind (φ μ)).eq_bot, sup_bot_eq]
  · intro l hl
    by_contra hr
    refine hl ((hind l).eq_bot_of_le (le_top.trans (htop.ge.trans (iSup_le fun ν => ?_))))
    exact le_iSup_of_le (φ ν) (le_iSup_of_le (fun e => hr ⟨ν, e⟩) (hle ν))

variable (φ) in
/-- The action of an element of `𝔥` on a weight representation of a root datum placed in the dual
of `𝔥`. -/
def cartanAction {q : ℂ⟦X⟧ˣ} (V : Canon.WeightRepresentation R q) :
    𝔥 →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ V.space where
  toFun x := V.weightScalar fun μ => C (φ μ x)
  map_add' x y := V.ext_weight fun μ v hv => by
    simp only [LinearMap.add_apply, V.weightScalar_apply _ hv, map_add, add_smul]
  map_smul' a x := V.ext_weight fun μ v hv => by
    simp only [LinearMap.smul_apply, V.weightScalar_apply _ hv, map_smul, smul_eq_mul, map_mul,
      mul_smul]

variable (φ) in
/-- The value of `cartanAction` at an element of `𝔥`. -/
theorem cartanAction_apply {q : ℂ⟦X⟧ˣ} (V : Canon.WeightRepresentation R q) (x : 𝔥) :
    cartanAction φ V x = V.weightScalar fun μ => C (φ μ x) :=
  rfl

/-- A vector of weight `μ` has weight `φ μ` for the action of `𝔥`. -/
theorem weightSpace_le_cartanAction {q : ℂ⟦X⟧ˣ} (V : Canon.WeightRepresentation R q) (μ : Y) :
    V.weightSpace μ ≤ weightSpace (cartanAction φ V) (φ μ) := fun _ hv =>
  QuantumGroup.HadicWeightRep.mem_weightSpace.2 fun _ => V.weightScalar_apply _ hv

namespace IsRootMatch

variable (h : IsRootMatch Λ B α R φ c e)
include h

/-- The weight spaces for the action of `𝔥` are those of the root datum. -/
theorem weightSpace_cartanAction {q : ℂ⟦X⟧ˣ} (V : Canon.WeightRepresentation R q) (μ : Y) :
    weightSpace (cartanAction φ V) (φ μ) = V.weightSpace μ :=
  (weightSpace_eq_of_le _ h.injective _ (weightSpace_le_cartanAction V) V.iSup_weightSpace).1 μ

/-- A weight with nonzero weight space comes from the root datum. -/
theorem exists_of_weightSpace_ne_bot {q : ℂ⟦X⟧ˣ} (V : Canon.WeightRepresentation R q)
    {l : Module.Dual ℂ 𝔥} (hl : weightSpace (cartanAction φ V) l ≠ ⊥) : ∃ μ, φ μ = l :=
  (weightSpace_eq_of_le _ h.injective _ (weightSpace_le_cartanAction V) V.iSup_weightSpace).2 l hl

variable [DecidableEq ι] [QuantumGroup.IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- On a vector of weight `φ μ` the commutator of `E i` and `F i` is `[⟨h_i, μ⟩]` at `q_i`. -/
theorem commutator_apply (M : HadicWeightRep Λ B α) (i : I) {μ : Y} {v : M.M}
    (hv : v ∈ weightSpace M.H (φ μ)) :
    M.E (e i) (M.F (e i) v) - M.F (e i) (M.E (e i) v) =
      Canon.qInt (Canon.QuantumGroup.formalExp c ^ D.d i) (R.coroot i μ) • v := by
  refine smul_right_injective M.M (h.half_sub_ne_zero i) ?_
  have he := congrArg (fun f => f v) (M.lie_E_F (e i) (e i))
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, if_true] at he
  beta_reduce
  rw [he, M.K_apply _ _ v hv, M.K_apply _ _ v hv, ← sub_smul, h.hadicPow_pairing_sub, smul_smul]

/-- Operators `E i` and `F j` of different indices commute. -/
theorem commute_of_ne (M : HadicWeightRep Λ B α) {i j : I} (hij : i ≠ j) :
    M.E (e i) * M.F (e j) = M.F (e j) * M.E (e i) := by
  have he := M.lie_E_F (e i) (e j)
  rw [if_neg (e.injective.ne hij)] at he
  exact sub_eq_zero.1 ((smul_eq_zero.1 he).resolve_left (h.half_sub_ne_zero i))

/-- The weight representation of the root datum of a weight representation of the h-adic quantum
group. -/
@[reducible]
def toOther (M : HadicWeightRep Λ B α) :
    Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c) where
  space := M.M
  weightSpace μ := weightSpace M.H (φ μ)
  weightSpace_indep := (QuantumGroup.HadicWeightRep.iSupIndep_weightSpace M.H).comp h.injective
  iSup_weightSpace := by
    refine eq_top_iff.2 (M.iSup_weightSpace.ge.trans (iSup_le fun l => ?_))
    by_cases hl : weightSpace M.H l = ⊥
    · rw [hl]
      exact bot_le
    · obtain ⟨μ, rfl⟩ := h.range_eq.ge (M.mem_of_weightSpace_ne_bot l hl)
      exact le_iSup (fun ν => weightSpace M.H (φ ν)) μ
  E i := M.E (e i)
  F i := M.F (e i)
  E_mem i μ v hv := by
    rw [map_add, h.map_root]
    exact QuantumGroup.HadicWeightRep.E_mem_weightSpace M (e i) hv
  F_mem i μ v hv := by
    rw [map_sub, h.map_root]
    exact QuantumGroup.HadicWeightRep.F_mem_weightSpace M (e i) hv
  E_F_self i _ _ hv := h.commutator_apply M i hv
  E_F_ne _ _ hij := h.commute_of_ne M hij
  serre_E i j hij := by
    rw [h.quantumSerre_eq M.E]
    exact M.serre_E _ _ (e.injective.ne hij) _
      ((h.serreExp_iff hij _).2 rfl)
  serre_F i j hij := by
    rw [h.quantumSerre_eq M.F]
    exact M.serre_F _ _ (e.injective.ne hij) _
      ((h.serreExp_iff hij _).2 rfl)

/-- The action of `K i` on the representation of the root datum is `K (α (e i))`. -/
theorem K_toOther (M : HadicWeightRep Λ B α) (i : I) : (h.toOther M).K i = M.K (α (e i)) :=
  (h.toOther M).ext_weight fun μ v hv => by
    rw [(h.toOther M).K_apply i hv, M.K_apply _ _ v hv, Canon.WeightRepresentation.KValue,
      formalExp_pow_zpow, h.pairing_root]

/-- The action of `K i⁻¹` on the representation of the root datum is `K (-α (e i))`. -/
theorem Kinv_toOther (M : HadicWeightRep Λ B α) (i : I) : (h.toOther M).Kinv i = M.K (-α (e i)) :=
  (h.toOther M).ext_weight fun μ v hv => by
    rw [(h.toOther M).Kinv_apply i hv, M.K_apply _ _ v hv, Canon.WeightRepresentation.KValue,
      formalExp_pow_zpow, ← QuantumGroup.hadicPow_neg,
      QuantumGroup.HadicWeightRep.pairing_neg_right, h.pairing_root]

/-- The weight representation of the h-adic quantum group of a weight representation of the root
datum. -/
@[reducible]
def fromOther (V : Canon.WeightRepresentation R (Canon.QuantumGroup.formalExp c)) :
    HadicWeightRep Λ B α where
  M := V.space
  H := cartanAction φ V
  E j := V.E (e.symm j)
  F j := V.F (e.symm j)
  K ν := V.weightScalar fun μ => (hadicPow (pairing B (φ μ) ν) : ℂ⟦X⟧)
  iSup_weightSpace := eq_top_iff.2 (V.iSup_weightSpace.ge.trans (iSup_le fun μ =>
    le_iSup_of_le (φ μ) (weightSpace_le_cartanAction V μ)))
  mem_of_weightSpace_ne_bot l hl := by
    obtain ⟨μ, rfl⟩ := h.exists_of_weightSpace_ne_bot V hl
    exact h.map_mem μ
  K_apply ν l v hv := by
    by_cases hl : weightSpace (cartanAction φ V) l = ⊥
    · rw [hl, Submodule.mem_bot] at hv
      subst hv
      rw [map_zero, smul_zero]
    · obtain ⟨μ, rfl⟩ := h.exists_of_weightSpace_ne_bot V hl
      rw [h.weightSpace_cartanAction] at hv
      exact V.weightScalar_apply _ hv
  lie_H_E x j := V.ext_weight fun μ v hv => by
    obtain ⟨i, rfl⟩ := e.surjective j
    simp only [e.symm_apply_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      cartanAction_apply, V.weightScalar_apply _ hv, V.weightScalar_apply _ (V.E_mem i μ v hv), map_smul,
      ← sub_smul]
    rw [map_add, h.map_root, LinearMap.add_apply, map_add, add_sub_cancel_left]
  lie_H_F x j := V.ext_weight fun μ v hv => by
    obtain ⟨i, rfl⟩ := e.surjective j
    simp only [e.symm_apply_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      cartanAction_apply, V.weightScalar_apply _ hv, V.weightScalar_apply _ (V.F_mem i μ v hv), map_smul,
      ← sub_smul, ← neg_smul]
    rw [map_sub, h.map_root, LinearMap.sub_apply, map_sub, sub_sub_cancel_left]
  lie_E_F j j' := V.ext_weight fun μ v hv => by
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨i', rfl⟩ := e.surjective j'
    rcases eq_or_ne i i' with rfl | hij
    · simp only [e.symm_apply_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        Module.End.mul_apply, if_true, V.E_F_self i μ v hv, V.weightScalar_apply _ hv, smul_smul,
        ← sub_smul]
      rw [h.hadicPow_pairing_sub]
    · simp only [e.symm_apply_apply, if_neg (e.injective.ne hij), LinearMap.zero_apply,
        V.E_F_ne i i' hij, sub_self, smul_zero]
  serre_E j j' hne n hn := by
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨i', rfl⟩ := e.surjective j'
    have hij : i ≠ i' := fun hh => hne (congrArg e hh)
    rw [(h.serreExp_iff hij n).1 hn, ← h.quantumSerre_eq (fun l => V.E (e.symm l))]
    simp only [e.symm_apply_apply]
    exact V.serre_E i i' hij
  serre_F j j' hne n hn := by
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨i', rfl⟩ := e.surjective j'
    have hij : i ≠ i' := fun hh => hne (congrArg e hh)
    rw [(h.serreExp_iff hij n).1 hn, ← h.quantumSerre_eq (fun l => V.F (e.symm l))]
    simp only [e.symm_apply_apply]
    exact V.serre_F i i' hij

end IsRootMatch

end Bridge.HadicWeight
