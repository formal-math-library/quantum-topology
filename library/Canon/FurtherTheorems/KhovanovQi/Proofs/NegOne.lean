/-
The nilHecke algebras with the derivation `∂₋₁` categorify `u⁺_O(sl₂)`: proof.
-/
import Canon.FurtherTheorems.KhovanovQi.Statements
import Canon.RingTheory.NilHecke.PDG.Categorification.Proofs

/-!
# The derivation `∂₋₁`: proof

The theorem on both derivations `∂₁` and `∂₋₁` is read at `a = -1`, with the differential of the
twisted bimodule written as a sum over the last strands.
-/

open CategoryTheory PDG NilHecke
open scoped TensorProduct DirectSum

namespace FurtherTheorems.KhovanovQi

universe u

/-- Whether a functor is the derived twisted restriction depends on the twisting element alone. -/
theorem isDerivedTwistedRestriction_congr {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {A B : Alg k p 2} {ι : AlgHom B A} {c c' : A.carrier} (h : c = c') {hc : IsTwist ι c}
    {hc' : IsTwist ι c'} {F : DerivedCategory A ⥤ DerivedCategory B}
    (hF : IsDerivedTwistedRestriction ι hc F) : IsDerivedTwistedRestriction ι hc' F := by
  subst h
  exact hF

/-- The sum over all `n + m` strands of `n` times the dots on the last `m` of them. -/
theorem sum_ite_smul_dot_natAdd (k : Type u) [Field k] (n m : ℕ) :
    ∑ i : Fin (n + m), (if (i : ℕ) < n then 0 else (n : k)) • dot k i =
      ∑ i : Fin m, (n : k) • dot k (Fin.natAdd n i) := by
  simp [Fin.sum_univ_add]

/-- **The nilHecke algebras with the derivation `∂₋₁` categorify `u⁺_O(sl₂)`.**

Route: the published proof treats `a = 1` and carries the result to `a = -1` by the symmetry that
reflects the strands. So does `NilHecke.pdg_nilHecke_categorifies_smallQuantumPlus_proved`, which
has both signs and is read here at `a = -1`; its docstring names the lemma for each result that the
published proof cites, and the departures. The symmetry is `NilHecke.strandFlip`, with
`NilHecke.strandDerivation_strandFlip_crossing` and `NilHecke.rename_rev_weight`. -/
theorem exists_twistedBialgebraIso_neg_one_proved (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    ∃ (A : ℕ → Alg k p 2) (φ : ∀ n, StrandAlgebra k n ≃ₐ[k] (A n).carrier)
      (ι : ∀ n m, AlgHom (Alg.tensor (A n) (A m)) (A (n + m)))
      (hι : ∀ n m, IsTwist (ι n m) (φ (n + m) (∑ i : Fin m, (n : k) • dot k (Fin.natAdd n i))))
      (P : ∀ n, Mod (A n)) (hP : ∀ n, n < p → IsCompact.{u} (toDerived (P n)))
      (e : ∀ n, (P n).carrier ≃ₗ[k] MvPolynomial (Fin n) k),
      (∀ n, IsNilHeckePDG (-1) (A n) (φ n)) ∧
      (∀ n m, IsJuxtaposition (φ n) (φ m) (φ (n + m)) (ι n m)) ∧
      (∀ n, IsPolynomialModule (φ n) (fun i => -((i : ℕ) : k)) (P n) (e n)) ∧
      ∃ (_ : ∀ n, _root_.Module (SmallQuantumRing p) (GrothendieckGroup (A n)))
        (_ : ∀ n m,
          _root_.Module (SmallQuantumRing p) (GrothendieckGroup (Alg.tensor (A n) (A m)))),
        (∀ n (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)),
          ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
            (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
              GrothendieckGroup.of (toDerived (M.shift 1)) hM') ∧
        (∀ n m (M : Mod (Alg.tensor (A n) (A m))) (hM : IsCompact.{u} (toDerived M)),
          ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
            (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
              GrothendieckGroup.of (toDerived (M.shift 1)) hM') ∧
        ∃ (Φ : (⨁ n, GrothendieckGroup (A n)) ≃ₗ[SmallQuantumRing p] SmallQuantumPlus p)
          (box : ∀ n m,
            GrothendieckGroup (A n) ⊗[SmallQuantumRing p] GrothendieckGroup (A m)
              ≃ₗ[SmallQuantumRing p] GrothendieckGroup (Alg.tensor (A n) (A m)))
          (ind : ∀ n m, GrothendieckGroup (A n) →ₗ[SmallQuantumRing p]
            GrothendieckGroup (A m) →ₗ[SmallQuantumRing p] GrothendieckGroup (A (n + m)))
          (res : ∀ n m, GrothendieckGroup (A (n + m)) →ₗ[SmallQuantumRing p]
            GrothendieckGroup (A n) ⊗[SmallQuantumRing p] GrothendieckGroup (A m)),
          (∃ _ : GradedAlgebra fun n =>
              Submodule.span (SmallQuantumRing p) {SmallQuantumPlus.dividedPower p n},
            IsTwistedBialgebraIso (SmallQuantumRing.q p ^ 2)
              ((AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ))
              (fun n => Submodule.span (SmallQuantumRing p) {SmallQuantumPlus.dividedPower p n})
              (SmallQuantumPlus.comul p)
              (GrothendieckGroup.of (toDerived (P 0)) (hP 0 (Fact.out : p.Prime).pos))
              ind res Φ) ∧
          (∀ n (hn : n < p),
            Φ (DirectSum.lof (SmallQuantumRing p) ℕ (fun r => GrothendieckGroup (A r)) n
                (GrothendieckGroup.of (toDerived (P n)) (hP n hn))) =
              SmallQuantumPlus.dividedPower p n) ∧
          ∀ n m,
            (∀ (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)) (N : Mod (A m))
                (hN : IsCompact.{u} (toDerived N)),
              ∃ hMN : IsCompact.{u} (toDerived (M.box N)),
                box n m (GrothendieckGroup.of (toDerived M) hM ⊗ₜ[SmallQuantumRing p]
                    GrothendieckGroup.of (toDerived N) hN) =
                  GrothendieckGroup.of (toDerived (M.box N)) hMN) ∧
            (∃ (Ind : DerivedCategory (Alg.tensor (A n) (A m)) ⥤ DerivedCategory (A (n + m)))
                (_ : IsInduction (ι n m) Ind)
                (hInd : ∀ X, IsCompact.{u} X → IsCompact.{u} (Ind.obj X)),
              ∀ (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)) (N : Mod (A m))
                (hN : IsCompact.{u} (toDerived N))
                (hMN : IsCompact.{u} (toDerived (M.box N))),
                ind n m (GrothendieckGroup.of (toDerived M) hM)
                    (GrothendieckGroup.of (toDerived N) hN) =
                  GrothendieckGroup.of (Ind.obj (toDerived (M.box N))) (hInd _ hMN)) ∧
            ∃ (XRes : DerivedCategory (A (n + m)) ⥤ DerivedCategory (Alg.tensor (A n) (A m)))
                (hXRes : ∀ X, IsCompact.{u} X → IsCompact.{u} (XRes.obj X)),
              IsDerivedTwistedRestriction (ι n m) (hι n m) XRes ∧
              ∀ (M : Mod (A (n + m))) (hM : IsCompact.{u} (toDerived M)),
                box n m (res n m (GrothendieckGroup.of (toDerived M) hM)) =
                  GrothendieckGroup.of (XRes.obj (toDerived M)) (hXRes _ hM) := by
  obtain ⟨A, φ, hA, ι, hι, P, hP, e, hJ, hPol, i₁, i₂, h₁, h₂, Φ, box, ind, res, hiso, -, -, -, hΦ,
      hrest⟩ := pdg_nilHecke_categorifies_smallQuantumPlus_proved k p (-1)
    (fun n i => -((i : ℕ) : k)) (fun n m i => if (i : ℕ) < n then 0 else (n : k))
    (.inr ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩)
  have hc : ∀ n m, φ (n + m) (∑ i : Fin (n + m), (if (i : ℕ) < n then 0 else (n : k)) • dot k i) =
      φ (n + m) (∑ i : Fin m, (n : k) • dot k (Fin.natAdd n i)) := fun n m =>
    congrArg _ (sum_ite_smul_dot_natAdd k n m)
  exact ⟨A, φ, ι, fun n m => hc n m ▸ hι n m, P, hP, e, hA, hJ, hPol, i₁, i₂, h₁, h₂, Φ, box, ind,
    res, hiso, hΦ, fun n m =>
      let ⟨hbox, hInd, XRes, hXRes, hder, _, hval⟩ := hrest n m
      ⟨hbox, hInd, XRes, hXRes, isDerivedTwistedRestriction_congr (hc n m) hder, hval⟩⟩

end FurtherTheorems.KhovanovQi
