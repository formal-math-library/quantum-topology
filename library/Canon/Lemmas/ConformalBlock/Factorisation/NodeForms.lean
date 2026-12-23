/-
Node blocks as highest vectors of the contragredient of the action at a node.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Reciprocity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Node blocks as vectors of a representation of `g × g`

For points labelled by `Option (Option ι)` let `N` be the families vanishing at the two points
`none` and `some none`, and `Q₀` the quotient of the tensor product at the other points by the
relations of `N`.  The two copies of `g` act on the dual of `Q₀` contragrediently.  There the node
blocks of weights `lamA`, `lamB` are the highest vectors of these weights, and the blocks of the
nodal curve are the vectors killed by the diagonal.

## Main definitions

* `LieHom.contragredient`: the contragredient representation.
* `CFT.Propagation.highestForms`: the vectors of given highest weights for two copies.

## Main results

* `CFT.Propagation.exists_nodeAction`.
-/

open scoped TensorProduct Manifold ContDiff
open Function LieAlgebra

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance] LieRing.ofAssociativeRing

/-- The contragredient representation. -/
def LieHom.contragredient {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V] [Module R V] (A : L →ₗ⁅R⁆ Module.End R V) :
    L →ₗ⁅R⁆ Module.End R (Module.Dual R V) where
  toFun x := -(A x).dualMap
  map_add' x y := LinearMap.ext fun ψ => LinearMap.ext fun v => by simp [add_comm]
  map_smul' r x := LinearMap.ext fun ψ => LinearMap.ext fun v => by simp
  map_lie' {x y} := LinearMap.ext fun ψ => LinearMap.ext fun v => by
    simp [LieRing.of_associative_ring_bracket, Module.End.mul_apply]

/-- The contragredient representation, evaluated. -/
theorem LieHom.contragredient_apply {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V] [Module R V] (A : L →ₗ⁅R⁆ Module.End R V) (x : L) (ψ : Module.Dual R V)
    (v : V) : A.contragredient x ψ v = -ψ (A x v) := rfl

/-- The powers of the contragredient representation, evaluated. -/
theorem LieHom.contragredient_pow_apply {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V] [Module R V] (A : L →ₗ⁅R⁆ Module.End R V) (x : L) (ψ : Module.Dual R V)
    (n : ℕ) (v : V) : (A.contragredient x ^ n) ψ v = (-1) ^ n * ψ ((A x ^ n) v) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (A.contragredient x), Module.End.mul_apply, LieHom.contragredient_apply, ih,
      pow_succ (A x), Module.End.mul_apply, pow_succ]
    ring

namespace CFT.Propagation

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The vectors of highest weights `lamA`, `lamB` for two copies of `g`. -/
def highestForms {W : Type*} [AddCommGroup W] [Module ℂ W] (A : g × g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (b : LieSubalgebra ℂ g) (lamA lamB : g →ₗ[ℂ] ℂ) : Submodule ℂ W :=
  ⨅ x : b, LinearMap.ker (A ((x : g), 0) - lamA x • 1) ⊓ LinearMap.ker (A (0, (x : g)) - lamB x • 1)

/-- The vectors of highest weights, spelled out. -/
theorem mem_highestForms {W : Type*} [AddCommGroup W] [Module ℂ W]
    {A : g × g →ₗ⁅ℂ⁆ Module.End ℂ W} {b : LieSubalgebra ℂ g} {lamA lamB : g →ₗ[ℂ] ℂ} {w : W} :
    w ∈ highestForms A b lamA lamB ↔
      ∀ x ∈ b, A (x, 0) w = lamA x • w ∧ A (0, x) w = lamB x • w := by
  simp [highestForms, Submodule.mem_iInf, sub_eq_zero]

variable {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] (Q : InsertionData X (Option (Option ι)))

/-- The families vanishing at the two points. -/
abbrev nodeTuples : Submodule ℂ (ι → LaurentSeries ℂ) :=
  vanishingPart (vanishingPart Q.expansions 1) 1

omit [DecidableEq ι] in
/-- The families vanishing at the two points are the expansions of the functions vanishing
there. -/
theorem nodeTuples_eq : nodeTuples Q =
    Q.forgetNone.forgetNone.nodeExpansions (Q.point (some none)) (Q.point none) :=
  Submodule.ext fun _ => Q.mem_nodeExpansions_iff.symm

omit [DecidableEq ι] in
/-- A family with the values `1` at `none` and `0` at `some none` splits the families vanishing at
both, together with its complement to the constant `1`. -/
theorem exists_splitPair :
    ∃ e ∈ Q.expansions, VanishesBelow 1 (e none - HahnSeries.single 0 1) ∧
      VanishesBelow 1 (e (some none)) ∧
      IsSplitPair (nodeTuples Q) (1 - fun i => e (some (some i)))
        (fun i => e (some (some i))) := by
  obtain ⟨e, he, he0, he1, hea⟩ := Q.exists_unit_none
  have hev : VanishesBelow 1 (e none - HahnSeries.single 0 1) := fun n hn => by
    rw [HahnSeries.coeff_sub]
    rcases (show n < 0 ∨ n = 0 by omega) with hn' | rfl
    · rw [he0 n hn', HahnSeries.coeff_single_of_ne hn'.ne, sub_zero]
    · rw [he1, HahnSeries.coeff_single_same, sub_self]
  have hea1 := hea.mono (show (1 : ℤ) ≤ 2 by omega)
  refine ⟨e, he, hev, hea1, ?_⟩
  set c := fun i => e (some (some i)) with hc
  set P := Q.forgetNone.forgetNone
  have hcP : c ∈ P.expansions :=
    Q.forgetNone.restrict_mem_expansions (d := fun j => e (some j))
      (Q.restrict_mem_expansions he he0) (hea.mono (by omega))
  have h1P : (1 : ι → LaurentSeries ℂ) - c ∈ P.expansions := sub_mem P.one_mem_expansions hcP
  have hmem : c * c - c ∈ nodeTuples Q := by
    refine ⟨fun j => (e * e - e) (some j), ⟨e * e - e, sub_mem (Q.mul_mem_expansions he he) he,
      ?_, fun _ => rfl⟩, ?_, fun i => rfl⟩
    · intro n hn
      have h := he0.coeff_mul he0
      rw [Pi.sub_apply, Pi.mul_apply, HahnSeries.coeff_sub]
      rcases (show n < 0 ∨ n = 0 by omega) with hn' | rfl
      · rw [(he0.mul he0) n (by omega), he0 n hn', sub_zero]
      · rw [add_zero, he1, mul_one] at h
        rw [h, he1, sub_self]
    · exact ((hea1.mul hea1).mono (by omega)).sub hea1
  have hmul : ∀ {u}, u ∈ P.expansions → ∀ d ∈ nodeTuples Q, u * d ∈ nodeTuples Q := fun hu d hd => by
    rw [nodeTuples_eq] at hd ⊢
    exact P.mul_mem_nodeExpansions hu hd
  have hres : ∀ {u d}, u ∈ P.expansions → d ∈ P.expansions → tuplePairing u d = 0 :=
    fun hu hd => P.sum_residuePairing_eq_zero hu hd
  have hle : ∀ d ∈ nodeTuples Q, d ∈ P.expansions := fun d hd => by
    rw [nodeTuples_eq] at hd
    exact P.nodeExpansions_le_expansions _ _ hd
  exact ⟨hmul h1P, hmul hcP, fun d hd => hres h1P (hle d hd), fun d hd => hres hcP (hle d hd),
    by rw [show (1 - c) * (1 - c) - (1 - c) = c * c - c by ring]; exact hmem, hmem,
    by rw [show (1 - c) * c = -(c * c - c) by ring]; exact neg_mem hmem,
    hres h1P h1P, hres hcP hcP, hres h1P hcP, hres hcP h1P⟩

variable {H : Option (Option ι) → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  (ρ : ∀ j, AffineLaurent.LevelModule hκ hκs ℓ (H j))

omit [Nonempty ι] [CompactSpace X] [ConnectedSpace X] in
/-- A node block is killed by the families vanishing at the two points. -/
theorem nodeBlocks_le_dualAnnihilator (b : LieSubalgebra ℂ g) (lamA lamB : g →ₗ[ℂ] ℂ) :
    nodeBlocks Q ρ b lamA lamB ≤
      (tupleRelations (fun i => ρ (some (some i))) (nodeTuples Q)).dualAnnihilator := by
  intro ψ hψ
  rw [mem_dualAnnihilator_tupleRelations]
  rintro c ⟨d, hd, hd1, hdc⟩ x
  rw [show c = oldPart _ ⟨d, hd⟩ from funext fun i => (hdc i).symm]
  exact hψ.1.kill ⟨d, hd⟩ hd1 x

variable {Q} {e : Option (Option ι) → LaurentSeries ℂ}

omit [Nonempty ι] [CompactSpace X] [ConnectedSpace X] in
/-- The value of a form at an image, seen on the quotient by the relations. -/
theorem contragredient_splitAction_mk {c₁ c₂ : ι → LaurentSeries ℂ}
    (hsp : IsSplitPair (nodeTuples Q) c₁ c₂)
    (ψ : Module.Dual ℂ ((⨂[ℂ] i, H (some (some i))) ⧸
      tupleRelations (fun i => ρ (some (some i))) (nodeTuples Q)))
    (x y : g) (t : ⨂[ℂ] i, H (some (some i))) :
    (splitAction (fun i => ρ (some (some i))) hsp).contragredient (x, y) ψ
        (Submodule.Quotient.mk t) =
      -(ψ (Submodule.Quotient.mk (tupleAction (fun i => ρ (some (some i))) c₁ x t)) +
        ψ (Submodule.Quotient.mk (tupleAction (fun i => ρ (some (some i))) c₂ y t))) := by
  rw [LieHom.contragredient_apply, splitAction_mk, Submodule.Quotient.mk_add, map_add]

omit [Nonempty ι] in
/-- The powers of one copy on a class. -/
theorem splitAction_fst_pow_mk {c₁ c₂ : ι → LaurentSeries ℂ}
    {E : Submodule ℂ (ι → LaurentSeries ℂ)} (hsp : IsSplitPair E c₁ c₂) (x : g) (n : ℕ)
    (t : ⨂[ℂ] i, H (some (some i))) :
    (splitAction (fun i => ρ (some (some i))) hsp (x, 0) ^ n) (Submodule.Quotient.mk t) =
        Submodule.Quotient.mk ((tupleAction (fun i => ρ (some (some i))) c₁ x ^ n) t) ∧
      (splitAction (fun i => ρ (some (some i))) hsp (0, x) ^ n) (Submodule.Quotient.mk t) =
        Submodule.Quotient.mk ((tupleAction (fun i => ρ (some (some i))) c₂ x ^ n) t) := by
  induction n generalizing t with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    constructor <;>
      simp only [pow_succ, Module.End.mul_apply, splitAction_mk, map_zero, LinearMap.zero_apply,
        add_zero, zero_add, (ih _).1, (ih _).2]

omit [Nonempty ι] [CompactSpace X] [ConnectedSpace X] in
/-- A node block gives a highest form, and conversely. -/
theorem comp_mkQ_mem_nodeBlocks_iff (he : e ∈ Q.expansions)
    (he1 : VanishesBelow 1 (e none - HahnSeries.single 0 1))
    (hea : VanishesBelow 1 (e (some none)))
    (hsp : IsSplitPair (nodeTuples Q) (1 - fun i => e (some (some i)))
      (fun i => e (some (some i))))
    (h1 : (1 : Option (Option ι) → LaurentSeries ℂ) ∈ Q.expansions)
    {b : LieSubalgebra ℂ g} {lamA lamB : g →ₗ[ℂ] ℂ}
    (ψ : Module.Dual ℂ ((⨂[ℂ] i, H (some (some i))) ⧸
      tupleRelations (fun i => ρ (some (some i))) (nodeTuples Q))) :
    ψ ∘ₗ (tupleRelations (fun i => ρ (some (some i))) (nodeTuples Q)).mkQ ∈
        nodeBlocks Q ρ b lamA lamB ↔
      ψ ∈ highestForms (splitAction (fun i => ρ (some (some i))) hsp).contragredient b lamA lamB := by
  have hkill : ∀ c ∈ nodeTuples Q, ∀ x : g,
      (ψ ∘ₗ (tupleRelations (fun i => ρ (some (some i))) (nodeTuples Q)).mkQ) ∘ₗ tupleAction (fun i => ρ (some (some i))) c x = 0 := fun c hc x =>
    LinearMap.ext fun t => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).2 (tupleAction_apply_mem_tupleRelations _ hc x t),
        map_zero, LinearMap.zero_apply]
  have hone : (fun j => (1 - e) (some j)) ∈ vanishingPart Q.expansions 1 :=
    ⟨1 - e, sub_mem h1 he, fun n hn => by
      have h := he1 n hn
      rw [HahnSeries.coeff_sub, sub_eq_zero] at h
      rw [Pi.sub_apply, Pi.one_apply, HahnSeries.coeff_sub, h, ← HahnSeries.single_zero_one,
        sub_self], fun _ => rfl⟩
  have hone1 : VanishesBelow 1
      (newPart (vanishingPart Q.expansions 1) ⟨_, hone⟩ - HahnSeries.single 0 1) := fun n hn => by
    show ((1 - e (some none)) - HahnSeries.single (0 : ℤ) (1 : ℂ)).coeff n = 0
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, hea n hn, ← HahnSeries.single_zero_one,
      sub_zero, sub_self]
  rw [mem_highestForms]
  constructor
  · intro hψ x hx
    refine ⟨Submodule.linearMap_qext _ (LinearMap.ext fun t => ?_),
      Submodule.linearMap_qext _ (LinearMap.ext fun t => ?_)⟩
    · have h := LinearMap.congr_fun (hψ.1.eigen ⟨_, hone⟩ hone1 x hx) t
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, contragredient_splitAction_mk,
        map_zero, LinearMap.zero_apply, Submodule.Quotient.mk_zero, add_zero,
        LinearMap.smul_apply, LinearMap.neg_apply] at h ⊢
      exact neg_eq_iff_eq_neg.2 h
    · have h := LinearMap.congr_fun (hψ.2 e he he1 hea x hx) t
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, contragredient_splitAction_mk,
        map_zero, LinearMap.zero_apply, Submodule.Quotient.mk_zero, zero_add,
        LinearMap.smul_apply, LinearMap.neg_apply] at h ⊢
      exact neg_eq_iff_eq_neg.2 h
  · intro hψ
    refine ⟨⟨fun c hc x => hkill _ ⟨c.1, c.2, hc, fun _ => rfl⟩ x, fun c hc x hx => ?_⟩,
      fun d hd hd1 hd2 x hx => ?_⟩
    · have hdiff : oldPart _ c - (1 - fun i => e (some (some i))) ∈ nodeTuples Q :=
        ⟨c.1 - fun j => (1 - e) (some j), sub_mem c.2 hone, by
          rw [Pi.sub_apply,
            ← sub_sub_sub_cancel_right (c.1 none) _ (HahnSeries.single (0 : ℤ) (1 : ℂ))]
          exact hc.sub hone1, fun _ => rfl⟩
      have h2 := hkill _ hdiff x
      rw [map_sub, LinearMap.sub_apply, LinearMap.comp_sub, sub_eq_zero] at h2
      rw [h2]
      refine LinearMap.ext fun t => ?_
      have h := LinearMap.congr_fun (hψ x hx).1 (Submodule.Quotient.mk t)
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, contragredient_splitAction_mk,
        map_zero, LinearMap.zero_apply, Submodule.Quotient.mk_zero, add_zero,
        LinearMap.smul_apply, LinearMap.neg_apply] at h ⊢
      exact neg_eq_iff_eq_neg.1 h
    · have hdiff : (fun i => d (some (some i))) - (fun i => e (some (some i))) ∈ nodeTuples Q :=
        ⟨fun j => (d - e) (some j), ⟨d - e, sub_mem hd he, by
          rw [Pi.sub_apply,
            ← sub_sub_sub_cancel_right (d none) _ (HahnSeries.single (0 : ℤ) (1 : ℂ))]
          exact hd1.sub he1, fun _ => rfl⟩, hd2.sub hea, fun _ => rfl⟩
      have h2 := hkill _ hdiff x
      rw [map_sub, LinearMap.sub_apply, LinearMap.comp_sub, sub_eq_zero] at h2
      rw [h2]
      refine LinearMap.ext fun t => ?_
      have h := LinearMap.congr_fun (hψ x hx).2 (Submodule.Quotient.mk t)
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, contragredient_splitAction_mk,
        map_zero, LinearMap.zero_apply, Submodule.Quotient.mk_zero, zero_add,
        LinearMap.smul_apply, LinearMap.neg_apply] at h ⊢
      exact neg_eq_iff_eq_neg.1 h

variable (Q)

/-- **The action at a node.** There is an action of `g × g` on the forms killed by the families
vanishing at the two points whose highest vectors are the node blocks and whose vectors killed by
the diagonal are the blocks of the nodal curve.  The two copies act through the families `c₁` and
`c₂`. -/
theorem exists_nodeAction :
    ∃ (c₁ c₂ : ι → LaurentSeries ℂ) (hsp : IsSplitPair (nodeTuples Q) c₁ c₂),
      (∃ c : vanishingPart Q.expansions 1,
        VanishesBelow 1 (newPart _ c - HahnSeries.single 0 1) ∧ c₁ = oldPart _ c) ∧
      (∃ d ∈ Q.expansions, VanishesBelow 1 (d none - HahnSeries.single 0 1) ∧
        VanishesBelow 1 (d (some none)) ∧ c₂ = fun i => d (some (some i))) ∧
      (∀ (b : LieSubalgebra ℂ g) (lamA lamB : g →ₗ[ℂ] ℂ),
        ∃ f : highestForms (splitAction (fun i => ρ (some (some i))) hsp).contragredient b lamA
            lamB ≃ₗ[ℂ] nodeBlocks Q ρ b lamA lamB,
          ∀ ψ t, (f ψ).1 t = ψ.1 (Submodule.Quotient.mk t)) ∧
      ∀ φ : Module.Dual ℂ ((⨂[ℂ] i, H (some (some i))) ⧸
          tupleRelations (fun i => ρ (some (some i))) (nodeTuples Q)),
        φ ∘ₗ (tupleRelations (fun i => ρ (some (some i))) (nodeTuples Q)).mkQ ∈
            (tupleRelations (fun i => ρ (some (some i)))
              (nodeTuples Q ⊔ ℂ ∙ 1)).dualAnnihilator ↔
          ∀ x, (splitAction (fun i => ρ (some (some i))) hsp).contragredient (x, x) φ = 0 := by
  obtain ⟨e, he, he1, hea, hsp⟩ := exists_splitPair Q
  have h1 := Q.one_mem_expansions
  refine ⟨_, _, hsp, ⟨⟨fun j => (1 - e) (some j), 1 - e, sub_mem h1 he, fun n hn => ?_,
      fun _ => rfl⟩, fun n hn => ?_, rfl⟩, ⟨e, he, he1, hea, rfl⟩, fun b lamA lamB => ?_,
    fun φ => ?_⟩
  · have h := he1 n hn
    rw [HahnSeries.coeff_sub, sub_eq_zero] at h
    rw [Pi.sub_apply, Pi.one_apply, HahnSeries.coeff_sub, h, ← HahnSeries.single_zero_one,
      sub_self]
  · show ((1 - e (some none)) - HahnSeries.single (0 : ℤ) (1 : ℂ)).coeff n = 0
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, hea n hn, ← HahnSeries.single_zero_one,
      sub_zero, sub_self]
  · have hiff := fun ψ => comp_mkQ_mem_nodeBlocks_iff (b := b) (lamA := lamA) (lamB := lamB) ρ he
      he1 hea hsp h1 ψ
    set R := tupleRelations (fun i => ρ (some (some i))) (nodeTuples Q)
    let F : highestForms (splitAction (fun i => ρ (some (some i))) hsp).contragredient b lamA lamB
        →ₗ[ℂ] nodeBlocks Q ρ b lamA lamB :=
      (R.mkQ.dualMap ∘ₗ Submodule.subtype _).codRestrict _ fun ψ => (hiff ψ.1).2 ψ.2
    refine ⟨LinearEquiv.ofBijective F ⟨fun ψ ψ' h => Subtype.ext (Submodule.linearMap_qext R
      (congrArg Subtype.val h)), fun φ => ?_⟩, fun ψ t => rfl⟩
    have hle : R ≤ LinearMap.ker φ.1 := fun w hw =>
      (Submodule.mem_dualAnnihilator _).1 (nodeBlocks_le_dualAnnihilator Q ρ b lamA lamB φ.2) w hw
    exact ⟨⟨R.liftQ φ.1 hle, (hiff _).1 (by rw [R.liftQ_mkQ]; exact φ.2)⟩,
      Subtype.ext (R.liftQ_mkQ φ.1 hle)⟩
  · set c := fun i => e (some (some i))
    constructor
    · intro hφ x
      refine Submodule.linearMap_qext _ (LinearMap.ext fun t => ?_)
      have h := LinearMap.congr_fun ((mem_dualAnnihilator_tupleRelations _).1 hφ 1
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) x) t
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, contragredient_splitAction_mk,
        LinearMap.zero_apply, ← map_add, ← Submodule.Quotient.mk_add, ← LinearMap.add_apply,
        sub_add_cancel] at h ⊢
      rw [h, neg_zero]
    · intro hφ
      rw [mem_dualAnnihilator_tupleRelations]
      intro d hd x
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hd
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
      refine LinearMap.ext fun t => ?_
      have h := LinearMap.congr_fun (hφ x) (Submodule.Quotient.mk t)
      simp only [contragredient_splitAction_mk, LinearMap.zero_apply, ← map_add,
        ← Submodule.Quotient.mk_add, ← LinearMap.add_apply, sub_add_cancel, neg_eq_zero] at h
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply, h, smul_zero,
        (Submodule.Quotient.mk_eq_zero _).2 (tupleAction_apply_mem_tupleRelations _ hu x t),
        map_zero, add_zero]

end CFT.Propagation
