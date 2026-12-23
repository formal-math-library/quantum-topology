import Canon.Lemmas.DerivedGeometry.SupportConditions.ExteriorKernel
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The Koszul dual of a graded module with commuting operators

Let a module `E` act on a graded module by commuting operators of degree `-2`.  On the tensor
product of the exterior algebra on `E` with the graded module, an element of `E` having degree
`-1`, the differential takes a generator of the exterior algebra out, with the sign of its place,
and lets it act.  A module `W` paired with `E` acts by contractions, so this is a dg module over
the exterior algebra on `W`.  No basis of `E` is chosen.

## Main definitions and results

* `DerivedGeometry.SupportConditions.GradedAction`: graded modules with such operators.
* `DerivedGeometry.SupportConditions.GradedAction.exteriorAction`: the operators of the dual.
* `DerivedGeometry.SupportConditions.GradedAction.koszulDual`: the dg module.
* `DerivedGeometry.SupportConditions.GradedAction.d_wedge`: the commutator with a wedge.
-/

universe u

open CategoryTheory DirectSum TensorProduct

namespace DerivedGeometry.SupportConditions

variable (C E : Type u) [CommRing C] [AddCommGroup E] [Module C E]

/-- Modules in each degree with commuting maps of degree `-2` indexed linearly by `E`. -/
structure GradedAction where
  /-- The pieces. -/
  obj : ℤ → ModuleCat.{u} C
  /-- The maps. -/
  act : ∀ m, E →ₗ[C] obj m →ₗ[C] obj (m - 2)
  act_comm : ∀ m (e e' : E) (v : obj m), act (m - 2) e (act m e' v) = act (m - 2) e' (act m e v)

namespace GradedAction

variable {C E} (F : GradedAction C E)

/-- The sum of the pieces. -/
abbrev Total : Type u :=
  ⨁ m : ℤ, F.obj m

/-- The exterior algebra tensor the sum of the pieces. -/
abbrev Carrier : Type u :=
  ExteriorAlgebra C E ⊗[C] F.Total

/-- The inclusion of a piece. -/
noncomputable abbrev of (m : ℤ) : F.obj m →ₗ[C] F.Total :=
  DirectSum.lof C ℤ (fun m => F.obj m) m

/-- The action on the sum. -/
noncomputable def actTotal : E →ₗ[C] Module.End C F.Total :=
  (DirectSum.toModule C ℤ (E →ₗ[C] F.Total) fun m =>
    ((F.act m).compr₂ (F.of (m - 2))).flip).flip

theorem actTotal_of (e : E) (m : ℤ) (v : F.obj m) :
    F.actTotal e (F.of m v) = F.of (m - 2) (F.act m e v) := by
  rw [actTotal, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

theorem actTotal_comm (e e' : E) (v : F.Total) :
    F.actTotal e (F.actTotal e' v) = F.actTotal e' (F.actTotal e v) := by
  induction v using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of m v =>
    change F.actTotal e (F.actTotal e' (F.of m v)) = F.actTotal e' (F.actTotal e (F.of m v))
    simp only [actTotal_of, F.act_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- An element of `E` wedged on the left. -/
noncomputable def wedge : E →ₗ[C] Module.End C F.Carrier :=
  LinearMap.rTensorHom F.Total ∘ₗ
    (Algebra.lmul C (ExteriorAlgebra C E)).toLinearMap ∘ₗ ExteriorAlgebra.ι C

theorem wedge_tmul (e : E) (a : ExteriorAlgebra C E) (v : F.Total) :
    F.wedge e (a ⊗ₜ v) = (ExteriorAlgebra.ι C e * a) ⊗ₜ v :=
  rfl

/-- An element of `E` acting on the module. -/
noncomputable def multiply : E →ₗ[C] Module.End C F.Carrier :=
  LinearMap.lTensorHom (ExteriorAlgebra C E) ∘ₗ F.actTotal

theorem multiply_tmul (e : E) (a : ExteriorAlgebra C E) (v : F.Total) :
    F.multiply e (a ⊗ₜ v) = a ⊗ₜ F.actTotal e v :=
  rfl

/-- The contraction by a linear form. -/
noncomputable def contract : Module.Dual C E →ₗ[C] Module.End C F.Carrier :=
  LinearMap.rTensorHom F.Total ∘ₗ CliffordAlgebra.contractLeft

theorem contract_tmul (φ : Module.Dual C E) (a : ExteriorAlgebra C E) (v : F.Total) :
    F.contract φ (a ⊗ₜ v) = CliffordAlgebra.contractLeft φ a ⊗ₜ v :=
  rfl

/-- To prove a property of all elements it suffices to prove it without wedges and to show that
sums and wedges keep it. -/
theorem wedge_induction {P : F.Carrier → Prop} (x : F.Carrier)
    (one : ∀ v, P ((1 : ExteriorAlgebra C E) ⊗ₜ v)) (add : ∀ x y, P x → P y → P (x + y))
    (wedge : ∀ e x, P x → P (F.wedge e x)) : P x := by
  induction x using TensorProduct.induction_on with
  | zero => simpa using one 0
  | add x y hx hy => exact add x y hx hy
  | tmul a v =>
    induction a using CliffordAlgebra.left_induction generalizing v with
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]; exact one _
    | add a b ha hb => rw [TensorProduct.add_tmul]; exact add _ _ (ha v) (hb v)
    | ι_mul a e ha => exact F.wedge_tmul e a v ▸ wedge e _ (ha v)

/-- The step of the differential. -/
noncomputable def dStep :
    E →ₗ[C] ExteriorAlgebra C E × (F.Total →ₗ[C] F.Carrier) →ₗ[C] F.Total →ₗ[C] F.Carrier :=
  LinearMap.mk₂ C
    (fun e x => TensorProduct.mk C (ExteriorAlgebra C E) F.Total x.1 ∘ₗ F.actTotal e -
      F.wedge e ∘ₗ x.2)
    (fun e e' x => by
      simp only [map_add, LinearMap.comp_add, LinearMap.add_comp]
      abel)
    (fun c e x => by
      refine LinearMap.ext fun v => ?_
      simp only [map_smul, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_sub])
    (fun e x y => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.comp_add, LinearMap.add_comp]
      abel)
    (fun c e x => by
      refine LinearMap.ext fun v => ?_
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_sub])

theorem dStep_apply (e : E) (a : ExteriorAlgebra C E) (g : F.Total →ₗ[C] F.Carrier) (v : F.Total) :
    F.dStep e (a, g) v = a ⊗ₜ F.actTotal e v - F.wedge e (g v) :=
  rfl

theorem dStep_dStep (e : E) (a : ExteriorAlgebra C E) (g : F.Total →ₗ[C] F.Carrier) :
    F.dStep e (ExteriorAlgebra.ι C e * a, F.dStep e (a, g)) =
      (0 : QuadraticForm C E) e • g := by
  refine LinearMap.ext fun v => ?_
  rw [dStep_apply, dStep_apply, map_sub, wedge_tmul, _root_.zero_apply, zero_smul,
    LinearMap.zero_apply]
  have h : F.wedge e (F.wedge e (g v)) = 0 := by
    induction g v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | tmul b w => rw [wedge_tmul, wedge_tmul, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul,
        TensorProduct.zero_tmul]
  rw [h, sub_zero, sub_self]

/-- The differential. -/
noncomputable def d : Module.End C F.Carrier :=
  TensorProduct.lift (CliffordAlgebra.foldr' (0 : QuadraticForm C E) F.dStep F.dStep_dStep
    (0 : F.Total →ₗ[C] F.Carrier))

/-- The differential vanishes without wedges. -/
theorem d_one_tmul (v : F.Total) : F.d ((1 : ExteriorAlgebra C E) ⊗ₜ v) = 0 := by
  rw [d, TensorProduct.lift.tmul, ← map_one (algebraMap C (ExteriorAlgebra C E))]
  exact (LinearMap.congr_fun (CliffordAlgebra.foldr'_algebraMap _ _ F.dStep_dStep _ _) v).trans
    (by simp)

/-- **The commutator of the differential with a wedge** is the action of the element. -/
theorem d_wedge (e : E) (x : F.Carrier) :
    F.d (F.wedge e x) = F.multiply e x - F.wedge e (F.d x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a v =>
    rw [wedge_tmul, multiply_tmul, d, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact LinearMap.congr_fun (CliffordAlgebra.foldr'_ι_mul _ _ F.dStep_dStep _ e a) v

theorem multiply_wedge (e e' : E) (x : F.Carrier) :
    F.multiply e (F.wedge e' x) = F.wedge e' (F.multiply e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v => rfl

theorem multiply_comm (e e' : E) (x : F.Carrier) :
    F.multiply e (F.multiply e' x) = F.multiply e' (F.multiply e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v => rw [multiply_tmul, multiply_tmul, multiply_tmul, multiply_tmul, F.actTotal_comm]

/-- The differential is linear for the action. -/
theorem d_multiply (e : E) (x : F.Carrier) : F.d (F.multiply e x) = F.multiply e (F.d x) := by
  induction x using F.wedge_induction with
  | one v => rw [d_one_tmul, map_zero, multiply_tmul, d_one_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]
  | wedge e' x hx =>
    rw [multiply_wedge, d_wedge, d_wedge, hx, map_sub, multiply_wedge, F.multiply_comm e e']

/-- The differential has square zero. -/
theorem d_d (x : F.Carrier) : F.d (F.d x) = 0 := by
  induction x using F.wedge_induction with
  | one v => rw [d_one_tmul, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | wedge e x hx => rw [d_wedge, map_sub, d_wedge, d_multiply, hx, map_zero, sub_zero, sub_self]

/-- A contraction and a wedge anticommute up to the value of the form. -/
theorem contract_wedge (φ : Module.Dual C E) (e : E) (x : F.Carrier) :
    F.contract φ (F.wedge e x) = φ e • x - F.wedge e (F.contract φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; abel
  | tmul a v =>
    simp only [wedge_tmul, contract_tmul, CliffordAlgebra.contractLeft_ι_mul,
      TensorProduct.sub_tmul, TensorProduct.smul_tmul']

theorem contract_multiply (φ : Module.Dual C E) (e : E) (x : F.Carrier) :
    F.contract φ (F.multiply e x) = F.multiply e (F.contract φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v => rfl

theorem contract_one_tmul (φ : Module.Dual C E) (v : F.Total) :
    F.contract φ ((1 : ExteriorAlgebra C E) ⊗ₜ v) = 0 := by
  rw [contract_tmul, CliffordAlgebra.contractLeft_one, TensorProduct.zero_tmul]

/-- A contraction anticommutes with the differential. -/
theorem d_contract (φ : Module.Dual C E) (x : F.Carrier) :
    F.d (F.contract φ x) + F.contract φ (F.d x) = 0 := by
  induction x using F.wedge_induction with
  | one v => rw [contract_one_tmul, d_one_tmul, map_zero, map_zero, add_zero]
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy, add_zero]
  | wedge e x hx =>
    rw [contract_wedge, d_wedge, map_sub, map_smul, d_wedge, map_sub, contract_multiply,
      contract_wedge, eq_neg_of_add_eq_zero_left hx, map_neg]
    abel

theorem contract_contract (φ : Module.Dual C E) (x : F.Carrier) :
    F.contract φ (F.contract φ x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul a v => rw [contract_tmul, contract_tmul, CliffordAlgebra.contractLeft_contractLeft,
      TensorProduct.zero_tmul]

section Degrees

/-- A wedge of `p` elements tensor an element of degree `n + p` has degree `n`. -/
noncomputable def piece (n : ℤ) : Submodule C F.Carrier :=
  ⨆ p : ℕ, Submodule.map₂ (TensorProduct.mk C (ExteriorAlgebra C E) F.Total) (⋀[C]^p E)
    (LinearMap.range (F.of (n + p)))

theorem tmul_mem_piece {p : ℕ} {a : ExteriorAlgebra C E} (ha : a ∈ ⋀[C]^p E) {m n : ℤ}
    (h : n + p = m) (v : F.obj m) : a ⊗ₜ F.of m v ∈ F.piece n := by
  subst h
  exact Submodule.mem_iSup_of_mem p
    (Submodule.apply_mem_map₂ _ ha (LinearMap.mem_range_self _ v))

/-- A property closed under linear combinations holds in degree `n` if it holds for homogeneous
tensors. -/
theorem piece_le {n : ℤ} {S : Submodule C F.Carrier}
    (h : ∀ (p : ℕ) (a : ExteriorAlgebra C E), a ∈ ⋀[C]^p E → ∀ v : F.obj (n + p),
      a ⊗ₜ F.of (n + p) v ∈ S) : F.piece n ≤ S := by
  refine iSup_le fun p => Submodule.map₂_le.2 fun a ha w hw => ?_
  obtain ⟨v, rfl⟩ := hw
  exact h p a ha v

/-- The splitting into degrees. -/
noncomputable def split : F.Carrier →ₗ[C] ⨁ _n : ℤ, F.Carrier :=
  TensorProduct.lift ((DirectSum.toModule C ℕ (F.Total →ₗ[C] ⨁ _n : ℤ, F.Carrier) fun p =>
    (DirectSum.toModule C ℤ (⋀[C]^p E →ₗ[C] ⨁ _n : ℤ, F.Carrier) fun m =>
      ((((TensorProduct.mk C (ExteriorAlgebra C E) F.Total).comp
        (⋀[C]^p E).subtype).compl₂ (F.of m)).compr₂
          (DirectSum.lof C ℤ (fun _ => F.Carrier) (m - p))).flip).flip) ∘ₗ
    (DirectSum.decomposeLinearEquiv fun p : ℕ => ⋀[C]^p E).toLinearMap)

theorem split_tmul {p : ℕ} (a : ⋀[C]^p E) (m : ℤ) (v : F.obj m) :
    F.split ((a : ExteriorAlgebra C E) ⊗ₜ F.of m v) =
      DirectSum.lof C ℤ (fun _ => F.Carrier) (m - p) ((a : ExteriorAlgebra C E) ⊗ₜ F.of m v) := by
  rw [split, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe, ← DirectSum.lof_eq_of C,
    DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

theorem split_eq_of_mem {n : ℤ} {x : F.Carrier} (hx : x ∈ F.piece n) :
    F.split x = DirectSum.lof C ℤ (fun _ => F.Carrier) n x := by
  refine F.piece_le (S := LinearMap.eqLocus F.split (DirectSum.lof C ℤ (fun _ => F.Carrier) n))
    (fun p a ha v => ?_) hx
  rw [LinearMap.mem_eqLocus]
  have h := F.split_tmul ⟨a, ha⟩ (n + p) v
  rwa [add_sub_cancel_right] at h

/-- The degrees split the module. -/
theorem isInternal_piece : DirectSum.IsInternal F.piece := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun x hn hne => ?_) ?_
  · let π : F.Carrier →ₗ[C] F.Carrier := DirectSum.component C ℤ (fun _ => F.Carrier) n ∘ₗ F.split
    have hπ : ∀ e (y : F.Carrier), y ∈ F.piece e → π y = if e = n then y else 0 := fun e y hy => by
      change DirectSum.component C ℤ (fun _ => F.Carrier) n (F.split y) = _
      rw [F.split_eq_of_mem hy, DirectSum.component.of]
      split_ifs with h
      · subst h; rfl
      · rfl
    have h : ⨆ e ≠ n, F.piece e ≤ LinearMap.ker π :=
      iSup₂_le fun e he y hy => (hπ e y hy).trans (if_neg he)
    exact ((hπ n x hn).trans (if_pos rfl)).symm.trans (h hne)
  · refine eq_top_iff.2 fun x hx => ?_
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul a w =>
      induction a using DirectSum.Decomposition.inductionOn (fun p : ℕ => ⋀[C]^p E) with
      | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
      | add a b ha hb => rw [TensorProduct.add_tmul]; exact add_mem ha hb
      | @homogeneous p a =>
        induction w using DirectSum.induction_on with
        | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
        | add v v' hv hv' => rw [TensorProduct.tmul_add]; exact add_mem hv hv'
        | of m v =>
          exact Submodule.mem_iSup_of_mem (m - p) (F.tmul_mem_piece a.2 (sub_add_cancel m _) v)

/-- A contraction raises the degree by one. -/
theorem contract_mem (φ : Module.Dual C E) {n : ℤ} {x : F.Carrier} (hx : x ∈ F.piece n) :
    F.contract φ x ∈ F.piece (n + 1) := by
  refine F.piece_le (S := (F.piece (n + 1)).comap (F.contract φ)) (fun p a ha v => ?_) hx
  rw [Submodule.mem_comap, contract_tmul]
  have hc := contractLeft_mem (k := C) ha φ
  obtain rfl | ⟨q, rfl⟩ : p = 0 ∨ ∃ q, p = q + 1 :=
    p.eq_zero_or_pos.imp id fun hp => ⟨p - 1, by omega⟩
  · rw [Nat.cast_zero, zero_sub] at hc
    rw [eq_zero_of_mem_exteriorDeg C C E (by omega) hc, TensorProduct.zero_tmul]
    exact zero_mem _
  · rw [Nat.cast_succ, add_sub_cancel_right] at hc
    exact F.tmul_mem_piece (mem_exteriorDeg.1 hc) (by push_cast; ring) v

/-- A wedge lowers the degree by one. -/
theorem wedge_mem (e : E) {n : ℤ} {x : F.Carrier} (hx : x ∈ F.piece n) :
    F.wedge e x ∈ F.piece (n - 1) := by
  refine F.piece_le (S := (F.piece (n - 1)).comap (F.wedge e)) (fun p a ha v => ?_) hx
  rw [Submodule.mem_comap, wedge_tmul]
  exact F.tmul_mem_piece ((pow_succ' (LinearMap.range (ExteriorAlgebra.ι C (M := E))) p).ge
    (Submodule.mul_mem_mul (LinearMap.mem_range_self _ e) ha)) (by push_cast; ring) v

/-- The differential lowers the degree by one. -/
theorem d_mem {n : ℤ} {x : F.Carrier} (hx : x ∈ F.piece n) : F.d x ∈ F.piece (n - 1) := by
  refine F.piece_le (S := (F.piece (n - 1)).comap F.d) (fun p a ha v => ?_) hx
  rw [Submodule.mem_comap]
  suffices h : ∀ m (v : F.obj m), F.d (a ⊗ₜ F.of m v) ∈ F.piece (m - p - 1) by
    have h' := h _ v
    rwa [add_sub_cancel_right] at h'
  clear v hx
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    intro m v
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, d_one_tmul]
    exact zero_mem _
  | add a b l _ _ ha hb =>
    intro m v
    rw [TensorProduct.add_tmul, map_add]
    exact add_mem (ha m v) (hb m v)
  | mem_mul e he l a hl ha =>
    obtain ⟨e, rfl⟩ := he
    intro m v
    rw [← F.wedge_tmul e a (F.of m v), d_wedge, multiply_tmul, actTotal_of]
    refine sub_mem (F.tmul_mem_piece hl (by push_cast; ring) _) ?_
    have h := F.wedge_mem e (ha m v)
    rwa [show m - (l : ℤ) - 1 - 1 = m - ((l.succ : ℕ) : ℤ) - 1 by push_cast; ring] at h

end Degrees

variable {W : Type u} [AddCommGroup W] [Module C W] (pair : W →ₗ[C] Module.Dual C E)

/-- The operators of the dual: the differential and the contractions by `W`. -/
noncomputable def exteriorAction : ExteriorAction C W F.Carrier where
  deg n := (F.piece n).toAddSubgroup
  isInternal := F.isInternal_piece
  smul_mem c _ hx := Submodule.smul_mem _ c hx
  γ := F.contract ∘ₗ pair
  γ_sq v := LinearMap.ext fun x => F.contract_contract (pair v) x
  γ_mem v _ hx := F.contract_mem (pair v) hx
  d := F.d
  d_mem hx := F.d_mem hx
  d_d := F.d_d
  d_γ v x := F.d_contract (pair v) x

/-- **The Koszul dual**: a dg module over the exterior algebra on `W`. -/
noncomputable abbrev koszulDual (k : Type u) [CommRing k] [Algebra k C] [Module k W]
    [IsScalarTower k C W] : DGModule (exteriorDG k C W).obj :=
  (F.exteriorAction pair).toDGModule k

/-- A wedge lies over the contraction by the form of its element. -/
theorem wedge_exteriorAction (e : E) (v : W) (x : F.Carrier) :
    F.wedge e ((F.exteriorAction pair).γ v x) + (F.exteriorAction pair).γ v (F.wedge e x) =
      pair v e • x := by
  change F.wedge e (F.contract (pair v) x) + F.contract (pair v) (F.wedge e x) = _
  rw [contract_wedge, add_sub_cancel]

end GradedAction

end DerivedGeometry.SupportConditions
