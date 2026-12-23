/-
Coloured quantum invariants of links as specialised skein values of satellites.
-/
import Canon.Homfly.AistonMorton
import Canon.Homfly.AnnulusClosureMap
import Canon.Homfly.FramedPolynomial
import Canon.Homfly.Satellite
import Canon.Homfly.Specialisation
import Canon.Homfly.YoungBlock
import Canon.Knot.SelfLinking
import Canon.QuantumInvariant.LinkValue
import Canon.RepresentationTheory.Modular.GAlgebra
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Coloured `SU(N)` invariants as satellites

* `Homfly.exists_framedHomfly_satellite_eq_linkValue`: the invariant coloured by `V_λ` is the
  specialised framed Homfly polynomial of the satellite by `Q_λ`.
-/

noncomputable section

namespace Homfly

open MvPolynomial Set QuantumGroup
open scoped Manifold

/-- Let `F` be the field of fractions of `ℤ[x, v, s]`, `z = s - s⁻¹`, `N ≥ 2`, and let `t` be the
indeterminate of `ℚ(t)`, which stands for `s^(1/N)`; the specialisation `X_N` at `x = s^(-1/N)`,
`v = s^(-N)` is `Homfly.IsSpecialisedFramedHomfly`. The skein of `ℝ³` is free of rank one on the
empty link, the coefficient being the framed Homfly polynomial `X`
(`Homfly.IsFramedHomflyPolynomial`), whose value on a link lies in
`ℤ[x^±1, v^±1, s^±1, z⁻¹]` and on the trivial circle with blackboard framing is `(v⁻¹ - v) / z`; the invariant of `L` coloured by the vector
module on every component is `X_N L`; each `e_λ² = α_λ e_λ`
for a scalar `α_λ` with a nonzero value at the specialisation, and the closure of every primitive
idempotent in the block of `λ` (`Homfly.youngBlock`) is that of `e_λ / α_λ`. Every framed
link `L` has tubes along its framing and integers `f`, one for each component, that are the
self-linking numbers of its components with their fields, and for colours `λ_i` with at most `N` rows the invariant of `L` at the highest
weights `∑ (λ_j - λ_(j+1)) ω_j` of `U_q(sl_N)`, the quantum group of the Cartan datum `C` of
type `A_(N-1)` at `v = t^N`, exists and is the value of `X_N`
at the satellite of `L` by the closures of the `e_λ / α_λ`.

Catalogue: qt-thm-w-coloured-su-n-homflypt-invariants-as-satellites
Convention: links of the 3-sphere are taken in `ℝ³`, the sphere less a point, with the same skein; `L` enters the invariant as its image in the sphere, its framing as self-linking numbers `f`, and the skein as its satellite by cores, closures of the one-strand braid; the circle is vertically framed.
First proved or stated (we believe): Aiston (1996), Skein theoretic idempotents of Hecke algebras and quantum group invariants (PhD thesis); published in Aiston, Morton (1998), Idempotents of Hecke algebras of type A. -/
theorem exists_framedHomfly_satellite_eq_linkValue (F : Type*) [Field F]
    [Algebra (MvPolynomial (Fin 3) ℤ) F] [IsFractionRing (MvPolynomial (Fin 3) ℤ) F]
    (x v s : Fˣ) (hx : (x : F) = algebraMap (MvPolynomial (Fin 3) ℤ) F (X 0))
    (hv : (v : F) = algebraMap (MvPolynomial (Fin 3) ℤ) F (X 1))
    (hs : (s : F) = algebraMap (MvPolynomial (Fin 3) ℤ) F (X 2))
    (N : ℕ) (hN : 2 ≤ N) (C : CartanDatum (Fin (N - 1))) (hC : C.cartan = CartanMatrix.A (N - 1))
    (hd : ∀ i, C.d i = 1) :
    let t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    ∃ H : ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F)) →ₗ[F] F,
      IsFramedHomflyPolynomial x v _ H ∧
      (∀ L : ClosedLink univ, H (ClosedSkein.mk x v _ L) ∈ Subring.closure
        ({(x : F), ↑x⁻¹, (v : F), ↑v⁻¹, (s : F), ↑s⁻¹, ((s : F) - ((s⁻¹ : Fˣ) : F))⁻¹} : Set F)) ∧
      (∀ (U : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
        (E : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (hE : IsTubularFamily U E), U.toLink = Knot.unknot → (∀ t, U.framing 0 t = !₂[0, 0, 1]) →
          H (ClosedSkein.pushMap hE.isEmbeddingFamily x v _ fun _ =>
              Annulus.braidClosure x v _ (1 : Braid.BraidGroup 1)) =
            ((↑v⁻¹ : F) - v) / ((s : F) - ((s⁻¹ : Fˣ) : F))) ∧
      (∀ μ : YoungDiagram, aistonMortonElement x s μ ≠ 0 ∧
        (∃ (α : F) (y : RatFunc ℚ), y ≠ 0 ∧
          IsSpecialisedFramedHomfly x v s N
            (α • ClosedSkein.mk x v _ (ClosedLink.empty univ)) y ∧
          aistonMortonElement x s μ * aistonMortonElement x s μ =
            α • aistonMortonElement x s μ) ∧
        ∀ (α : F) (u : SkeinAlgebra F (↑x⁻¹ : F) ((s : F) - ((s⁻¹ : Fˣ) : F)) μ.cells.card),
          aistonMortonElement x s μ * aistonMortonElement x s μ =
              α • aistonMortonElement x s μ →
            IsPrimitiveIdempotentElem u →
            u ∈ youngBlock x s μ →
              Annulus.closure x v _ μ.cells.card u =
                Annulus.closure x v _ μ.cells.card (α⁻¹ • aistonMortonElement x s μ)) ∧
      ∀ (k : ℕ) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k),
        (∃ E, IsTubularFamily L E) ∧
        (∃ f : Fin k → ℤ, ∀ (i : Fin k) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
          K.toFun 0 = L.toFun i → K.framing 0 = L.framing i → K.IsSelfLinkingNumber (f i)) ∧
        ∀ f : Fin k → ℤ,
          (∀ (i : Fin k) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
            K.toFun 0 = L.toFun i → K.framing 0 = L.framing i → K.IsSelfLinkingNumber (f i)) →
          (∀ (E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
            (hE : IsTubularFamily L E) (y : RatFunc ℚ),
            QuantumInvariant.IsLinkValue C t ⟨L.toLink.toSphere, f⟩
                (fun _ j => if (j : ℕ) = 0 then 1 else 0) y →
              IsSpecialisedFramedHomfly x v s N
                (ClosedSkein.pushMap hE.isEmbeddingFamily x v _ fun _ =>
                  Annulus.braidClosure x v _ (1 : Braid.BraidGroup 1)) y) ∧
          ∀ lam : Fin k → YoungDiagram, (∀ i, (lam i).colLen 0 ≤ N) →
            (∃ y, QuantumInvariant.IsLinkValue C t ⟨L.toLink.toSphere, f⟩
              (fun i j => ((lam i).rowLen j : ℤ) - (lam i).rowLen ((j : ℕ) + 1)) y) ∧
            ∀ y, QuantumInvariant.IsLinkValue C t ⟨L.toLink.toSphere, f⟩
                (fun i j => ((lam i).rowLen j : ℤ) - (lam i).rowLen ((j : ℕ) + 1)) y →
              ∀ (E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
                (hE : IsTubularFamily L E) (α : Fin k → F),
                (∀ i, α i ≠ 0 ∧
                  aistonMortonElement x s (lam i) * aistonMortonElement x s (lam i) =
                    α i • aistonMortonElement x s (lam i)) →
                IsSpecialisedFramedHomfly x v s N
                  (ClosedSkein.pushMap hE.isEmbeddingFamily x v _ fun i =>
                    Annulus.closure x v _ (lam i).cells.card
                      ((α i)⁻¹ • aistonMortonElement x s (lam i))) y := sorry

end Homfly
