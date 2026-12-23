import Canon.AlgebraicGeometry.Spectral.Cospectrum
import Canon.Lemmas.ComplementaryLemmas.Spectral.HomotopyMap

/-!
# Flat maps and equivalences of ring spaces

An equivalence `g : B ⟶ C` of `E∞` ring spaces induces isomorphisms of the rings `π₀` and of the
homotopy groups. So a map `f : A ⟶ B` is flat if and only if `f ≫ g` is flat.

## Main definition

* `ComplementaryLemmas.Spectral.PiIso B C`: compatible isomorphisms of the rings `π₀` and of the homotopy
  groups.

## Main results

* `ComplementaryLemmas.Spectral.PiIso.exists_of_isEquivalence`: the isomorphisms induced by an equivalence.
* `ComplementaryLemmas.Spectral.isFlat_comp_iff`: flatness does not change under equivalences.
-/

universe u

open CategoryTheory TensorProduct GenLoop DeltaGeneratedQuillen
open scoped Topology Topology.Homotopy

namespace ComplementaryLemmas.Spectral

variable {P : Operad.EInfinityPair.{u}} {A B C : EInfinityRingSpace P}

/-- Compatible isomorphisms of the rings `π₀` and of the homotopy groups of two ring spaces. -/
structure PiIso (B C : EInfinityRingSpace P) where
  /-- The bijection of path components. -/
  zeroth : ZerothHomotopy B.carrier ≃ ZerothHomotopy C.carrier
  zeroth_add (x y : ZerothHomotopy B.carrier) :
    zeroth (B.pi0Add x y) = C.pi0Add (zeroth x) (zeroth y)
  zeroth_mul (x y : ZerothHomotopy B.carrier) :
    zeroth (B.pi0Mul x y) = C.pi0Mul (zeroth x) (zeroth y)
  /-- The isomorphisms of homotopy groups. -/
  higher (n : ℕ) : π_ (n + 1) B.carrier B.zero ≃* π_ (n + 1) C.carrier C.zero
  higher_smul (n : ℕ) (x : ZerothHomotopy B.carrier) (y : π_ (n + 1) B.carrier B.zero) :
    higher n (piSMul B x y) = piSMul C (zeroth x) (higher n y)

namespace PiIso

/-- The inverse isomorphisms. -/
noncomputable def symm (e : PiIso B C) : PiIso C B where
  zeroth := e.zeroth.symm
  zeroth_add x y := by
    rw [Equiv.symm_apply_eq, e.zeroth_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  zeroth_mul x y := by
    rw [Equiv.symm_apply_eq, e.zeroth_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  higher n := (e.higher n).symm
  higher_smul n x y := by
    rw [MulEquiv.symm_apply_eq, e.higher_smul, Equiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- The ring `π₀`, carried along the isomorphism. -/
def pi0Ring (e : PiIso B C) (R : B.Pi0Ring) : C.Pi0Ring where
  ring := R.ring
  equiv := R.equiv.trans e.zeroth
  map_add x y := (congrArg e.zeroth (R.map_add x y)).trans (e.zeroth_add _ _)
  map_mul x y := (congrArg e.zeroth (R.map_mul x y)).trans (e.zeroth_mul _ _)

/-- The homotopy groups, carried along the isomorphisms. -/
def homotopyModule (e : PiIso B C) {R : B.Pi0Ring} {n : ℕ} (M : B.HomotopyModule R n) :
    C.HomotopyModule (e.pi0Ring R) n where
  mod := M.mod
  equiv := M.equiv.trans (e.higher n).toEquiv
  map_add x y := (congrArg (e.higher n) (M.map_add x y)).trans (map_mul (e.higher n) _ _)
  map_smul a c γ γ' h := by
    obtain rfl : γ' = scaleLoop C c a γ := GenLoop.ext _ _ h
    refine (congrArg (e.higher n) (equiv_smul M _ _)).trans ?_
    rw [e.higher_smul]
    exact (congrArg₂ (piSMul C) ((R.equiv.trans e.zeroth).apply_symm_apply _)
      ((M.equiv.trans (e.higher n).toEquiv).apply_symm_apply _)).trans (piSMul_mk C c a γ)

/-- Maps to isomorphic ring spaces that correspond to each other are both flat. -/
theorem isFlat (e : PiIso B C) {f : EInfinityRingSpace.Hom A B} {f' : EInfinityRingSpace.Hom A C}
    (h₀ : ∀ a, e.zeroth (.mk (f.toContinuousMap a)) = .mk (f'.toContinuousMap a))
    (h : ∀ (n : ℕ) (γ : Ω^ (Fin (n + 1)) A.carrier A.zero)
      (δ : Ω^ (Fin (n + 1)) B.carrier B.zero) (δ' : Ω^ (Fin (n + 1)) C.carrier C.zero),
      (∀ t, δ t = f.toContinuousMap (γ t)) → (∀ t, δ' t = f'.toContinuousMap (γ t)) →
        e.higher n ⟦δ⟧ = ⟦δ'⟧)
    (hf : f.IsFlat) : f'.IsFlat := by
  obtain ⟨F⟩ := hf
  refine ⟨⟨F.R, e.pi0Ring F.S, F.φ, fun a => ?_, F.flat, F.M, fun n => e.homotopyModule (F.N n),
    F.tensorMap, fun n γ δ' s hδ' => ?_, F.bijective⟩⟩
  · exact (congrArg e.zeroth (F.φ_mk a)).trans (h₀ a)
  · let δ : Ω^ (Fin (n + 1)) B.carrier B.zero :=
      loopMap f.toContinuousMap (hom_zero f) (n + 1) γ
    have hδ : (e.higher n).symm ⟦δ'⟧ = ⟦δ⟧ :=
      (e.higher n).symm_apply_eq.2 (h n γ δ δ' (fun _ => rfl) hδ').symm
    exact (F.tensorMap_tmul n γ δ s fun _ => rfl).trans
      (congrArg (fun c => (show F.S.ring from s) • (F.N n).equiv.symm c) hδ.symm)

/-- The isomorphisms induced by an equivalence of ring spaces. -/
theorem exists_of_isEquivalence {g : EInfinityRingSpace.Hom B C} (hg : g.IsEquivalence) :
    ∃ e : PiIso B C, (∀ b, e.zeroth (.mk b) = .mk (g.toContinuousMap b)) ∧
      ∀ (n : ℕ) (δ : Ω^ (Fin (n + 1)) B.carrier B.zero) (δ' : Ω^ (Fin (n + 1)) C.carrier C.zero),
        (∀ t, δ' t = g.toContinuousMap (δ t)) → e.higher n ⟦δ⟧ = ⟦δ'⟧ := by
  have key (n : ℕ) (c : C.carrier) (hc : g.toContinuousMap B.zero = c) :
      Function.Bijective (piMap g.toContinuousMap hc (n + 1)) := by
    subst hc
    exact hg.2 (n + 1) B.zero
  exact ⟨{
    zeroth := .ofBijective _ hg.1
    zeroth_add := pi0Map_pi0Add g
    zeroth_mul := pi0Map_pi0Mul g
    higher n := ⟨.ofBijective _ (key n C.zero (hom_zero g)), piMap_mul _ _ n⟩
    higher_smul _ := piMap_piSMul g }, fun _ => rfl, fun n δ δ' h =>
      congrArg homotopyClass (GenLoop.ext _ _ fun t => (h t).symm)⟩

end PiIso

/-- A map to a ring space is flat if and only if its composite with an equivalence is flat. -/
theorem isFlat_comp_iff (f : A ⟶ B) {g : B ⟶ C} (hg : EInfinityRingSpace.Hom.IsEquivalence g) :
    EInfinityRingSpace.Hom.IsFlat (f ≫ g) ↔ EInfinityRingSpace.Hom.IsFlat f := by
  obtain ⟨e, h₀, h⟩ := PiIso.exists_of_isEquivalence hg
  refine ⟨e.symm.isFlat (fun a => e.zeroth.symm_apply_eq.2 (h₀ _).symm) fun n γ δ δ' hδ hδ' => ?_,
    e.isFlat (fun a => h₀ _) fun n γ δ δ' hδ hδ' => h n δ δ' fun t => ?_⟩
  · refine (e.higher n).symm_apply_eq.2 (h n δ' δ fun t => ?_).symm
    rw [hδ, hδ']
    rfl
  · rw [hδ, hδ']
    rfl

end ComplementaryLemmas.Spectral
