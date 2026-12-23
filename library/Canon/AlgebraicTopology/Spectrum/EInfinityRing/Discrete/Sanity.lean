import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Discrete
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic.Sanity
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.FlatCoalgebra
import Canon.Lemmas.ComplementaryLemmas.HomotopyProduct.Basic
import Canon.Lemmas.AdditionalLemmas.StrictLoops.EilenbergModule
import Canon.Lemmas.AdditionalLemmas.StrictLoops.TwoStageModule
import Canon.Lemmas.HomotopyGroup.BasepointChange
import Canon.Lemmas.HomotopyGroup.Basic

/-!
# Tests of the flat modules over an `E∞` ring space

* `isFiniteFlat_iff`: the finite flat modules are the flat modules `M` with `π₀M` finitely generated
  and projective over `π₀A`.
* `isFlat_zeroModule`: the zero module over a discrete ring is flat.
* `isDiscrete_of_isFlat`: over a discrete ring a flat module has no homotopy outside degree `0`.
* `tensorMap_unique`: the comparison map of a flatness structure is determined by the action.
* `isFlat_eilenbergModule_iff`: the Eilenberg–MacLane module of an abelian group `B` over the
  discrete ring `ℤ` is flat exactly when `B` is flat.
* `not_isFlat_twoStageModule`: a module with `π₁A ⊗ π₀M ≅ π₁M` on which `π₁A` acts by zero is not
  flat.
-/

noncomputable section

namespace AdditionalLemmas.FlatModule

universe u

open CategoryTheory TensorProduct EInfinityRingSpace EInfinityRingSpace.RingSpaceHomotopyModule
  ComplementaryLemmas.EilenbergMacLane AdicSanity AdditionalLemmas.StrictLoops
open scoped Topology Topology.Homotopy unitInterval

variable {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P} {M : A.RingSpaceHomotopyModule}

/-- A finite flat structure is a flatness structure. -/
def ofFiniteFlat (s : M.FiniteFlatStructure) : M.FlatStructure where
  R := s.R
  N k := s.mod k
  equiv k := s.equiv k
  map_add k := s.map_add k
  map_smul k := s.map_smul k
  connective n hn := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have := s.isFiniteFlatGraded.2.2.1 m
    exact (s.equiv _).symm.subsingleton
  flat :=
    have : Module.Projective s.R.ring (s.mod 0) := s.isFiniteFlatGraded.1
    inferInstanceAs (Module.Flat s.R.ring (s.mod 0))
  AM := s.homotopy
  tensorMap n := (s.comparison n).comp (TensorProduct.comm s.R.ring _ _).toLinearMap
  tensorMap_tmul n γ ξ ζ h := s.comparison_tmul n ξ γ ζ h
  bijective n := (s.isFiniteFlatGraded.2.2.2 n).comp (TensorProduct.comm s.R.ring _ _).bijective

/-- The `π₀A`-modules `πₖM`, `k ∈ ℤ`, of a flat module, zero for `k < 0`. -/
def intMod (s : M.FlatStructure) : ℤ → ModuleCat.{u} s.R.ring
  | .ofNat k => s.N k
  | .negSucc _ => ModuleCat.of _ PUnit

/-- The identification of `intMod` with the homotopy groups. -/
def intEquiv (s : M.FlatStructure) : ∀ k : ℤ, intMod s k ≃ M.homotopyGroup k
  | .ofNat k => s.equiv k
  | .negSucc k =>
    have := s.connective _ (Int.negSucc_lt_zero k)
    have : Subsingleton (intMod s (.negSucc k)) := inferInstanceAs (Subsingleton PUnit)
    equivOfSubsingletonOfSubsingleton (fun _ => ⟦GenLoop.const⟧) fun _ => PUnit.unit

/-- A flatness structure with `π₀M` finitely generated and projective is a finite flat
structure. -/
def toFiniteFlat (s : M.FlatStructure) (hp : Module.Projective s.R.ring (s.N 0))
    (hf : Module.Finite s.R.ring (s.N 0)) : M.FiniteFlatStructure where
  R := s.R
  mod := intMod s
  equiv := intEquiv s
  map_add
    | .ofNat k => s.map_add k
    | .negSucc k => fun _ _ => (s.connective _ (Int.negSucc_lt_zero k)).elim _ _
  map_smul
    | .ofNat k => s.map_smul k
    | .negSucc k => fun _ _ _ _ => (s.connective _ (Int.negSucc_lt_zero k)).elim _ _
  homotopy := s.AM
  comparison n := (s.tensorMap n).comp (TensorProduct.comm s.R.ring _ _).toLinearMap
  comparison_tmul n ξ γ ζ h := s.tensorMap_tmul n γ ξ ζ h
  isFiniteFlatGraded := ⟨hp, hf, fun n => by
      rw [← Int.negSucc_eq]
      exact inferInstanceAs (Subsingleton PUnit),
    fun n => (s.bijective n).comp (TensorProduct.comm s.R.ring _ _).bijective⟩

/-- The finite flat modules are the flat modules `M` with `π₀M` finitely generated and projective
over `π₀A`. -/
theorem isFiniteFlat_iff : M.IsFiniteFlat ↔ ∃ s : M.FlatStructure,
    Module.Projective s.R.ring (s.N 0) ∧ Module.Finite s.R.ring (s.N 0) :=
  ⟨fun ⟨s⟩ => ⟨ofFiniteFlat s, s.isFiniteFlatGraded.1, s.isFiniteFlatGraded.2.1⟩,
    fun ⟨s, hp, hf⟩ => ⟨toFiniteFlat s hp hf⟩⟩

/-- A finite flat module is flat. -/
theorem isFlat_of_isFiniteFlat (h : M.IsFiniteFlat) : M.IsFlat :=
  h.map ofFiniteFlat

/-- The zero module over a discrete ring is flat. -/
theorem isFlat_zeroModule (R : Type u) [CommRing R] : (zeroModule (ofCommRing P R)).IsFlat :=
  have (k : ℤ) : Subsingleton ((zeroModule (ofCommRing P R)).homotopyGroup k) :=
    ⟨fun x y => by
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => rfl))⟩
  ⟨{
    R := pi0Ring P R
    N := fun _ => ModuleCat.of R PUnit
    equiv := fun _ =>
      equivOfSubsingletonOfSubsingleton (fun _ => ⟦GenLoop.const⟧) fun _ => PUnit.unit
    map_add := fun _ _ _ => Subsingleton.elim _ _
    map_smul := fun _ _ _ _ _ => Subsingleton.elim _ _
    connective := fun _ _ => inferInstance
    flat := inferInstanceAs (Module.Flat R PUnit.{u + 1})
    AM := higherHomotopy P R
    tensorMap := fun _ => 0
    tensorMap_tmul := fun _ _ _ _ _ => Subsingleton.elim _ _
    bijective := fun _ =>
      have : Subsingleton (PUnit.{u + 1} ⊗[R] PUnit.{u + 1}) := inferInstance
      ⟨fun _ _ _ => this.elim _ _, fun _ => ⟨0, rfl⟩⟩ }⟩

/-- The tensor product with a zero module is zero. -/
theorem subsingleton_tensorProduct {K X Y : Type*} [CommRing K] [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] [Subsingleton X] : Subsingleton (X ⊗[K] Y) :=
  subsingleton_of_forall_eq 0 fun z => by
    induction z with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]

/-- Over a discrete ring a flat module has no homotopy outside degree `0`. -/
theorem isDiscrete_of_isFlat {R : Type u} [CommRing R]
    {M : (ofCommRing P R).RingSpaceHomotopyModule} (h : M.IsFlat) : M.IsDiscrete := by
  obtain ⟨s⟩ := h
  rintro ((_ | n) | n) hk
  · exact absurd rfl hk
  · have : Subsingleton (s.AM n).mod := (s.AM n).equiv.subsingleton
    have : Subsingleton ((s.AM n).mod ⊗[s.R.ring] s.N 0) := subsingleton_tensorProduct
    have : Subsingleton (s.N (n + 1)) := (s.bijective n).2.subsingleton
    exact (s.equiv (n + 1)).symm.subsingleton
  · exact s.connective _ (Int.negSucc_lt_zero n)

/-- The comparison map of a flatness structure is the one that the action induces: a linear map
with the same values on the products of loops is equal to it. -/
theorem tensorMap_unique (s : M.FlatStructure) (n : ℕ)
    (μ : (s.AM n).mod ⊗[s.R.ring] s.N 0 →ₗ[s.R.ring] s.N (n + 1))
    (hμ : ∀ γ ξ ζ, ComplementaryLemmas.IsHomotopyProduct M γ ξ ζ → s.equiv (n + 1)
      (μ ((s.AM n).equiv.symm ⟦γ⟧ ⊗ₜ (s.equiv 0).symm ⟦ξ⟧)) = ⟦ζ⟧) : μ = s.tensorMap n := by
  refine TensorProduct.ext' fun x y => (s.equiv (n + 1)).injective ?_
  obtain ⟨x, rfl⟩ := (s.AM n).equiv.symm.surjective x
  obtain ⟨y, rfl⟩ := (s.equiv 0).symm.surjective y
  induction x using Quotient.inductionOn with | _ γ
  induction y using Quotient.inductionOn with | _ ξ
  obtain ⟨ζ, h⟩ := ComplementaryLemmas.exists_isHomotopyProduct M γ ξ
  exact (hμ γ ξ ζ h).trans (s.tensorMap_tmul n γ ξ ζ h).symm

section Integers

/-- Two rings `π₀A` have the same additive group. -/
def ringAddEquiv (R S : A.Pi0Ring) : R.ring ≃+ S.ring where
  __ := R.equiv.trans S.equiv.symm
  map_add' x y := S.equiv.injective <| by
    simp only [Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.apply_symm_apply, R.map_add, S.map_add]

variable (P : Operad.EInfinityPair.{0}) (B : Type) [AddCommGroup B]

/-- The homotopy groups of the Eilenberg–MacLane module, as modules over the integers. -/
def eilenbergPi (k : ℕ) : ModuleCat.{0} (pi0Ring P ℤ).ring :=
  ModuleCat.of ℤ (Additive ((eilenbergModule P B).homotopyGroup k))

/-- The Eilenberg–MacLane module of an abelian group `B` over the discrete ring `ℤ` is flat exactly
when `B` is flat. -/
theorem isFlat_eilenbergModule_iff : (eilenbergModule P B).IsFlat ↔ Module.Flat ℤ B := by
  obtain ⟨e⟩ := nonempty_pi_zero_eilenbergModule P B
  constructor
  · rintro ⟨s⟩
    let f : s.N 0 ≃+ B :=
      { __ := (s.equiv 0).trans (e.toEquiv.trans Multiplicative.toAdd)
        map_add' x y := congrArg Multiplicative.toAdd
          ((congrArg e (s.map_add 0 x y)).trans (map_mul e _ _)) }
    have : Module.Flat ℤ s.R.ring :=
      .of_linearEquiv (M := ℤ) (ringAddEquiv s.R (pi0Ring P ℤ)).toIntLinearEquiv
    have := s.flat
    have : Module.Flat ℤ (s.N 0) := .trans ℤ s.R.ring (s.N 0)
    exact .of_linearEquiv f.symm.toIntLinearEquiv
  · intro hB
    have hN (n : ℕ) : Subsingleton (eilenbergPi P B (n + 1)) :=
      subsingleton_pi_eilenbergModule P B (by omega)
    have hT (n : ℕ) : Subsingleton
        ((higherHomotopy P ℤ n).mod ⊗[(pi0Ring P ℤ).ring] eilenbergPi P B 0) :=
      have : Subsingleton (higherHomotopy P ℤ n).mod := inferInstanceAs (Subsingleton PUnit)
      subsingleton_tensorProduct
    have h0 : Module.Flat ℤ (Additive ((eilenbergModule P B).homotopyGroup 0)) :=
      .of_linearEquiv (MulEquiv.toAdditiveLeft e).toIntLinearEquiv
    exact ⟨{
      R := pi0Ring P ℤ
      N := eilenbergPi P B
      equiv := fun _ => Additive.toMul
      map_add := fun _ _ _ => rfl
      map_smul := fun _ a _ _ h =>
        (homotopyClass_eq_zpow_of_act (intValue P) (eilenbergSequence B) a h).symm
      connective := fun n hn => subsingleton_pi_eilenbergModule P B hn.ne
      flat := h0
      AM := higherHomotopy P ℤ
      tensorMap := fun _ => 0
      tensorMap_tmul := fun n _ _ _ _ => (hN n).elim _ _
      bijective := fun n => ⟨fun _ _ _ => (hT n).elim _ _, fun _ => ⟨0, (hN n).elim _ _⟩⟩ }⟩

/-- Elements of positive degree in `π_*A` act on the module `M` with two homotopy groups by zero. -/
theorem isHomotopyProduct_const {n : ℕ}
    (γ : Ω^ (Fin (n + 1)) (circleRing P).carrier (circleRing P).zero)
    (ξ : Ω^ (Fin 2) ((twoStageModule P).seq.space 2) ((twoStageModule P).seq.base 2)) :
    ComplementaryLemmas.IsHomotopyProduct (twoStageModule P) γ ξ GenLoop.const := by
  refine ⟨⟨⟨.const _ ((twoStageModule P).seq.base 2), fun v => ?_, fun v => rfl⟩,
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩⟩
  exact (wind_zero (ξ _)).symm.trans
    (congrArg (wind · (ξ _)) (fst_eq_zero_of_loop (circleRing_zero P) γ _).symm)

/-- The square-zero extension `A` of `ℤ` by the circle has a module `M` with
`π₁A ⊗ π₀M ≅ ℤ ≅ π₁M` that is not flat, because the map that the action induces is zero. -/
theorem not_isFlat_twoStageModule : ¬(twoStageModule P).IsFlat := by
  rintro ⟨s⟩
  have h (x : (s.AM 0).mod) (y : s.N 0) :
      s.tensorMap 0 (x ⊗ₜ y) = (s.equiv 1).symm ⟦GenLoop.const⟧ := by
    obtain ⟨x, rfl⟩ := (s.AM 0).equiv.symm.surjective x
    obtain ⟨y, rfl⟩ := (s.equiv 0).symm.surjective y
    induction x using Quotient.inductionOn with | _ γ
    induction y using Quotient.inductionOn with | _ ξ
    exact (Equiv.eq_symm_apply _).2 (s.tensorMap_tmul 0 γ ξ _ (isHomotopyProduct_const P γ ξ))
  have h0 : s.tensorMap 0 = 0 := TensorProduct.ext' fun x y => by
    rw [h, ← h 0 0, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
  have hN : Subsingleton (s.N 1) := subsingleton_of_forall_eq 0 fun z => by
    obtain ⟨t, rfl⟩ := (s.bijective 0).2 z
    rw [h0, LinearMap.zero_apply]
  obtain ⟨e⟩ := nonempty_pi_one_twoStageModule P
  exact not_subsingleton (Multiplicative ℤ) (((s.equiv 1).trans e.toEquiv).symm.subsingleton)

end Integers

end AdditionalLemmas.FlatModule

end
