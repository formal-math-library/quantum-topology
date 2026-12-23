/-
The p-DG nilHecke algebras over any field of characteristic p, and with the derivation for a = -1:
statements.
-/
import Canon.Algebra.PDG.GrothendieckGroup
import Canon.Algebra.PDG.Induction
import Canon.Algebra.SmallQuantumGroup
import Canon.Algebra.TwistedBialgebraIso
import Canon.RingTheory.NilHecke.PDG.Categorification

/-!
# The twisted bialgebra of the p-DG nilHecke algebras

* `FurtherTheorems.KhovanovQi.exists_twistedBialgebraIso_neg_one`: the derivation `∂₋₁`.
* `FurtherTheorems.KhovanovQi.exists_twistedBialgebraIso`: both derivations `∂₁` and `∂₋₁`, over any
  field of characteristic `p`.
-/

open CategoryTheory PDG NilHecke
open scoped TensorProduct DirectSum

namespace FurtherTheorems.KhovanovQi

universe u

/-- **The nilHecke algebras with the derivation `∂₋₁` categorify `u⁺_O(sl₂)`.**  Let `k` be a field
of characteristic `p`, and let `NH_n` carry the derivation with `∂ x_i = x_i²` and
`∂ δ_i = -1 - 2 x_{i+1} δ_i`.  The groups `K₀(NH_n)` of the compact derived categories are modules
over `O_p`, where `q` shifts the grading by one, and `⨁ n, K₀(NH_n)` is isomorphic to `u⁺_O` as a
twisted bialgebra over `O_p`.  Here induction along `NH_n ⊗ NH_m → NH_{n+m}` is the multiplication,
the twisted restriction is the comultiplication, and the class of the polynomial module `P⁺_n`
goes to the divided power `E^(n)` for `n < p`.  The twisted bimodule is the mirror image of that for
`∂₁`, which itself would not do here (`NilHecke.not_forall_iso_box_of_neg_one`).

Catalogue: qt-thm-w-part-khovanov-qi-p-dg-1

See more: khovanov-qi-approach-categorification-some p.56

Convention: strands are numbered from `0`; `q` times the class of `M` is that of `M{1}`, with `(M{1})_i = M_{i-1}`; the twist on tensors is `q^(-2|x₂||y₁|)`, the one fitting the source's `Δ`; for `∂₋₁` the module `P⁺_n` and the twist of the restriction are those of `∂₁` reflected: `∂ 1 = -∑ i x_i` in `P⁺_n`, and `∂ 1 = n (x_n + ⋯ + x_{n+m-1})` in the bimodule. -/
theorem exists_twistedBialgebraIso_neg_one (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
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
                  GrothendieckGroup.of (XRes.obj (toDerived M)) (hXRes _ hM) :=
  sorry

/-- **Over every field of characteristic `p` the p-DG nilHecke algebras categorify `u⁺_O(sl₂)`.**
Let `k` be a field of characteristic `p` and `a = ±1`, and let `NH_n` be the nilHecke algebra over
`k` with the derivation `∂_a`.  The groups `K₀(NH_n)` of the compact derived categories are modules
over `O_p`, where `q` shifts the grading by one, and `⨁ n, K₀(NH_n)` is isomorphic to `u⁺_O` as a
twisted bialgebra over `O_p`.  Here induction along `NH_n ⊗ NH_m → NH_{n+m}` is the multiplication,
the twisted restriction is the comultiplication, and the class of the polynomial module `P⁺_n`
goes to the divided power `E^(n)` for `n < p`.  For `a = -1` the twisted bimodule is the mirror
image of that for `a = 1`, which itself would not do here
(`NilHecke.not_forall_iso_box_of_neg_one`).

Catalogue: qt-thm-w-part-khovanov-qi-p-dg-2

See more: khovanov-qi-approach-categorification-some p.56

Convention: strands are numbered from `0`; `q` times the class of `M` is that of `M{1}`, with `(M{1})_i = M_{i-1}`; the twist on tensors is `q^(-2|x₂||y₁|)`, the one fitting the source's `Δ`; for `a = -1` the coefficients of `P⁺_n` and of the twist of the restriction are those of `a = 1` read from right to left. -/
theorem exists_twistedBialgebraIso (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (a : k) (α : (n : ℕ) → Fin n → k) (β : (n m : ℕ) → Fin (n + m) → k)
    (h : (a = 1 ∧ (∀ n (i : Fin n), α n i = ((i : ℕ) : k) + 1 - (n : k)) ∧
          ∀ n m (i : Fin (n + m)), β n m i = if (i : ℕ) < n then (m : k) else 0) ∨
        (a = -1 ∧ (∀ n (i : Fin n), α n i = -((i : ℕ) : k)) ∧
          ∀ n m (i : Fin (n + m)), β n m i = if (i : ℕ) < n then 0 else (n : k))) :
    ∃ (A : ℕ → Alg k p 2) (φ : ∀ n, StrandAlgebra k n ≃ₐ[k] (A n).carrier)
      (ι : ∀ n m, AlgHom (Alg.tensor (A n) (A m)) (A (n + m)))
      (hι : ∀ n m, IsTwist (ι n m) (φ (n + m) (∑ i, β n m i • dot k i)))
      (P : ∀ n, Mod (A n)) (hP : ∀ n, n < p → IsCompact.{u} (toDerived (P n)))
      (e : ∀ n, (P n).carrier ≃ₗ[k] MvPolynomial (Fin n) k),
      (∀ n, IsNilHeckePDG a (A n) (φ n)) ∧
      (∀ n m, IsJuxtaposition (φ n) (φ m) (φ (n + m)) (ι n m)) ∧
      (∀ n, IsPolynomialModule (φ n) (α n) (P n) (e n)) ∧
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
                  GrothendieckGroup.of (XRes.obj (toDerived M)) (hXRes _ hM) :=
  sorry

end FurtherTheorems.KhovanovQi
