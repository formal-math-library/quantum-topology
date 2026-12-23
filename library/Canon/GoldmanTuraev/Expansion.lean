/-
Special expansions that carry the operations of loops to those of cyclic words.
-/
import Canon.GoldmanTuraev.Expansion.Basic

/-!
# Expansions that carry the operations of loops

A special expansion is homomorphic if it carries the bracket and the framed cobracket of the loops
on a planar surface to the bracket and the cobracket `δ^alg` of cyclic words.

## Main definitions

* `GoldmanTuraev.CarriesOperations`: the expansion is homomorphic, and its transferred operations
  are the given ones.
-/

noncomputable section

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n}

/-- The special expansion `θ`, whose map of free classes is `f`, **carries the operations** of loops
on the surface with the blackboard framing to those of cyclic words: it is **homomorphic**.  The
transferred bracket `{ , }_θ` is `B`, which for a special `θ` is always the bracket of Kirillov,
Kostant and Souriau; the transferred framed cobracket `δ⁺_θ` is `D`, and this is `δ^alg`.

See more: akkn-goldman-turaev-lie p.32
See more: akkn-goldman-turaev-lie p.3
Convention: `{ , }` is p.22's `{α, β} = -∑ ε_p(α, β) |α_p β_p|`, minus Goldman's bracket though pp.3, 26 name it so (his goes to `-B`). `B` and `D` name `{ , }_θ` and `δ⁺_θ`, which `θ` determines; `κ_θ` and `μ_θ` of based loops play no part. -/
structure CarriesOperations (γ : Fin n → P.Pi) (θ : P.Pi →* Ass K (Fin n))
    (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
    (B : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n))
    (D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K) : Prop where
  /-- The expansion is special. -/
  isSpecialExpansion : IsSpecialExpansion γ θ
  /-- The transferred bracket `{ , }_θ` is `B`. -/
  carriesBracket : CarriesBracket γ θ f B
  /-- The transferred framed cobracket `δ⁺_θ` is `D`. -/
  carriesFramedCobracket : CarriesFramedCobracket γ θ f D
  /-- The transferred framed cobracket is `δ^alg`. -/
  eq_divCobracket : D = divCobracket

end GoldmanTuraev

end
