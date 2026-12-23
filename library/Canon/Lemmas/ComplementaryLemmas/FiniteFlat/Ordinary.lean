import Canon.AlgebraicGeometry.Spectral.FiniteFlat
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Discrete
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.FlatCoalgebra
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.SemilinearTransport

/-!
# Finite flat modules over an ordinary ring

The Eilenberg–MacLane module of a module over a commutative ring `k` is finite flat exactly when the
module is finitely generated and projective. The same holds if the module is given over an algebra
over `k` and is regarded as a module over `k`.

## Main results

* `ComplementaryLemmas.FiniteFlat.isFiniteFlat_eilenbergMacLane_iff`
* `ComplementaryLemmas.FiniteFlat.isFiniteFlatOfRank_eilenbergMacLane_iff`
-/

universe u

open EInfinityRingSpace ComplementaryLemmas.EilenbergMacLane TensorProduct
open scoped Topology Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas.FiniteFlat

section Modules

variable (P : Operad.EInfinityPair.{u}) (k l M : Type u) [CommRing k] [CommRing l] [Algebra k l]
  [AddCommGroup M] [Module k M] [Module l M] [IsScalarTower k l M]

/-- The Eilenberg–MacLane module of a module over an algebra over `k`, as a module over `k`. -/
def scalarModule : (ofCommRing P k).RingSpaceHomotopyModule :=
  restrictScalars (ofCommRingMap P (algebraMap k l)) (eilenbergMacLane P l M)

/-- The homotopy of an Eilenberg–MacLane module. -/
def homotopy : ℤ → ModuleCat.{u} k
  | .ofNat 0 => .of k M
  | .ofNat (_ + 1) => .of k PUnit
  | .negSucc _ => .of k PUnit

theorem subsingleton_homotopy {i : ℤ} (h : i ≠ 0) : Subsingleton (homotopy k M i) :=
  match i with
  | .ofNat 0 => (h rfl).elim
  | .ofNat (_ + 1) => inferInstanceAs (Subsingleton PUnit)
  | .negSucc _ => inferInstanceAs (Subsingleton PUnit)

omit [Module k M] [IsScalarTower k l M] in
theorem subsingleton_homotopyGroup_scalarModule {i : ℤ} (h : i ≠ 0) :
    Subsingleton ((scalarModule P k l M).homotopyGroup i) :=
  subsingleton_eilenbergMacLane (P := P) (k := l) (M := M) (by omega)

/-- The trivial homotopy groups of an Eilenberg–MacLane module. -/
def trivialEquiv {i : ℤ} (h : i ≠ 0) : homotopy k M i ≃ (scalarModule P k l M).homotopyGroup i :=
  haveI := subsingleton_homotopy k M h
  haveI := subsingleton_homotopyGroup_scalarModule P k l M h
  equivOfSubsingletonOfSubsingleton (fun _ ↦ 1) fun _ ↦ 0

/-- The homotopy groups of an Eilenberg–MacLane module. -/
def homotopyEquiv : ∀ i : ℤ, homotopy k M i ≃ (scalarModule P k l M).homotopyGroup i
  | .ofNat 0 => pi2Equiv l M
  | .ofNat (n + 1) => trivialEquiv P k l M (Int.natCast_ne_zero.2 n.succ_ne_zero)
  | .negSucc _ => trivialEquiv P k l M (Int.negSucc_ne_zero _)

/-- A finitely generated projective module over `k` is finite flat. -/
def finiteFlatStructure [Module.Finite k M] [Module.Projective k M] :
    (scalarModule P k l M).FiniteFlatStructure where
  R := pi0Ring P k
  mod := homotopy k M
  equiv := homotopyEquiv P k l M
  map_add i x y := by
    rcases eq_or_ne i 0 with rfl | h
    · exact pi2Equiv_add (k := l) (M := M) x y
    · exact (subsingleton_homotopyGroup_scalarModule P k l M h).elim _ _
  map_smul i a γ γ' h := by
    rcases eq_or_ne i 0 with rfl | hi
    · refine (congrArg (pi2Equiv l M)
        (algebraMap_smul l (show k from a) (show M from _)).symm).trans ?_
      exact pi2Equiv_smul (k := l) (M := M) (algebraMap k l a) γ γ' h
    · exact (subsingleton_homotopyGroup_scalarModule P k l M hi).elim _ _
  homotopy := higherHomotopy P k
  comparison n := 0
  comparison_tmul n _ _ _ _ :=
    (subsingleton_homotopyGroup_scalarModule P k l M (i := n + 1) (by omega)).elim _ _
  isFiniteFlatGraded := by
    have h (i : ℤ) (hi : i ≠ 0) := subsingleton_homotopy k M hi
    have hM : Subsingleton (M ⊗[k] PUnit.{u + 1}) := inferInstance
    exact ⟨inferInstanceAs (Module.Projective k M), inferInstanceAs (Module.Finite k M),
      fun n ↦ h _ (by omega), fun n ↦
        ⟨fun _ _ _ ↦ hM.elim _ _, fun y ↦ ⟨0, (h _ (by omega)).elim _ _⟩⟩⟩

/-- The rank of a finitely generated projective module over `k`. -/
theorem isFiniteFlatOfRank_scalarModule [Module.Finite k M] [Module.Projective k M] {d : ℕ}
    (h : ∀ p, Module.rankAtStalk (R := k) M p = d) : (scalarModule P k l M).IsFiniteFlatOfRank d :=
  ⟨finiteFlatStructure P k l M, h⟩

end Modules

/-- Two rings of path components are isomorphic. -/
def pi0RingEquiv {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P} (R R' : A.Pi0Ring) :
    R.ring ≃+* R'.ring where
  __ := R.equiv.trans R'.equiv.symm
  map_mul' x y := R'.equiv.symm_apply_eq.2 ((R.map_mul x y).trans ((congrArg₂ A.pi0Mul
    (R'.equiv.apply_symm_apply _) (R'.equiv.apply_symm_apply _)).symm.trans (R'.map_mul _ _).symm))
  map_add' x y := R'.equiv.symm_apply_eq.2 ((R.map_add x y).trans ((congrArg₂ A.pi0Add
    (R'.equiv.apply_symm_apply _) (R'.equiv.apply_symm_apply _)).symm.trans (R'.map_add _ _).symm))

variable {P : Operad.EInfinityPair.{u}} {k M : Type u} [CommRing k] [AddCommGroup M] [Module k M]

/-- The module `π₀` of a finite flat Eilenberg–MacLane module. -/
theorem finite_projective_rank_of_structure (s : (eilenbergMacLane P k M).FiniteFlatStructure) :
    Module.Finite k M ∧ Module.Projective k M ∧ ∀ q, ∃ p, Module.rankAtStalk (R := k) M q =
      Module.rankAtStalk (R := s.R.ring) (s.mod 0) p := by
  have := s.isFiniteFlatGraded.1
  have := s.isFiniteFlatGraded.2.1
  let e : s.R.ring ≃+* k := pi0RingEquiv s.R (pi0Ring P k)
  let ψ : s.mod 0 ≃+ M := { (s.equiv 0).trans (pi2Equiv k M).symm with
    map_add' x y := (pi2Equiv k M).symm_apply_eq.2 ((s.map_add 0 x y).trans ((congrArg₂ (· * ·)
      ((pi2Equiv k M).apply_symm_apply _) ((pi2Equiv k M).apply_symm_apply _)).symm.trans
        (pi2Equiv_add (k := k) (M := M) _ _).symm)) }
  refine finite_projective_rank_of_semilinear e ψ fun r m ↦ (pi2Equiv k M).symm_apply_eq.2 ?_
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (s.equiv 0 m)
  let γ' : Ω^ (Fin 2) ((eilenbergMacLane P k M).seq.space 2)
    ((eilenbergMacLane P k M).seq.base 2) :=
    ⟨⟨fun t ↦ (eilenbergMacLane P k M).act 2 (e r, γ t), by fun_prop⟩, fun t ht ↦
      (congrArg (fun y ↦ (eilenbergMacLane P k M).act 2 (e r, y)) (γ.2 t ht)).trans
        ((eilenbergMacLane P k M).act_base 2 _)⟩
  have h₁ := s.map_smul 0 (e r) γ γ' fun _ ↦ rfl
  have h₂ := pi2Equiv_smul (k := k) (M := M) (e r) γ γ' fun _ ↦ rfl
  have hm : (pi2Equiv k M).symm ⟦γ⟧ = ψ m := congrArg (pi2Equiv k M).symm hγ
  refine (congrArg (s.equiv 0) (congrArg₂ (· • ·) (s.R.equiv.eq_symm_apply.2 ?_)
    ((s.equiv 0).eq_symm_apply.2 hγ.symm))).trans (h₁.trans (h₂.symm.trans
      (congrArg (fun y : M ↦ pi2Equiv k M (e r • y)) hm)))
  exact ((pi0Ring P k).equiv.apply_symm_apply _).symm

/-- **The finite flat Eilenberg–MacLane modules** are those of finitely generated projective
modules. -/
theorem isFiniteFlat_eilenbergMacLane_iff :
    (eilenbergMacLane P k M).IsFiniteFlat ↔ Module.Finite k M ∧ Module.Projective k M :=
  ⟨fun ⟨s⟩ ↦ ⟨(finite_projective_rank_of_structure s).1,
    (finite_projective_rank_of_structure s).2.1⟩,
    fun ⟨_, _⟩ ↦ ⟨finiteFlatStructure P k k M⟩⟩

/-- **The rank of a finite flat Eilenberg–MacLane module** is the rank of the module. -/
theorem isFiniteFlatOfRank_eilenbergMacLane_iff {d : ℕ} :
    (eilenbergMacLane P k M).IsFiniteFlatOfRank d ↔ Module.Finite k M ∧ Module.Projective k M ∧
      ∀ p, Module.rankAtStalk (R := k) M p = d := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨_, _, h⟩ ↦ isFiniteFlatOfRank_scalarModule P k k M h⟩
  have h := finite_projective_rank_of_structure s
  refine ⟨h.1, h.2.1, fun q ↦ ?_⟩
  obtain ⟨p, hp⟩ := h.2.2 q
  exact hp.trans (hs p)

end ComplementaryLemmas.FiniteFlat

end
