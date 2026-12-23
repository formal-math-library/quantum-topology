/-
The operations of loops on a planar surface, as maps.
-/
import Canon.GoldmanTuraev.Operations
import Canon.Lemmas.GoldmanTuraev.Geometry.CrossingFormulas
import Canon.Lemmas.GoldmanTuraev.Geometry.StandardSystem

/-!
# The operations of a planar surface

In characteristic zero Goldman's bracket, Turaev's cobracket and the framed cobracket of a planar
surface exist and are unique: they are defined here as maps, by their values on generic curves.

## Main definitions

* `GoldmanTuraev.goldmanBracket`: Goldman's bracket `[α, β]`.
* `GoldmanTuraev.curveBracket`: the bracket `{α, β} = -[α, β]` of Alekseev, Kawazumi, Kuno and Naef.
* `GoldmanTuraev.turaevCobracket`, `GoldmanTuraev.framedTuraevCobracket`: `δ` and `δ⁺`.
-/

open scoped TensorProduct

noncomputable section

-- Quotients of tensor products of `Finsupp` modules need this depth, Mathlib's own default.
set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

variable (K : Type*) [Field K] [CharZero K] {n : ℕ} (P : PlanarSurface n)

/-- A planar surface has exactly one Goldman bracket. -/
theorem existsUnique_isGoldmanBracket :
    ∃! br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P,
      IsGoldmanBracket K br := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨br, δ, hbr, hU, -⟩ := exists_operations K hγ
  exact ⟨br, hbr, hU⟩

/-- A planar surface has exactly one Turaev cobracket. -/
theorem existsUnique_isTuraevCobracket :
    ∃! δ : LoopModule K P →ₗ[K] (LoopModule K P ⊗[K] LoopModule K P) ⧸ trivialPairs K P,
      IsTuraevCobracket K δ := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨br, δ, -, -, -, -, -, hT, hTU, -⟩ := exists_operations K hγ
  exact ⟨_, hT, hTU⟩

/-- A planar surface has exactly one framed Turaev cobracket. -/
theorem existsUnique_isFramedTuraevCobracket :
    ∃! δ : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P,
      IsFramedTuraevCobracket K δ := by
  obtain ⟨γ, hγ⟩ := P.exists_isStandardSystem
  obtain ⟨br, δ, -, -, hδ, hU, -⟩ := exists_operations K hγ
  exact ⟨δ, hδ, hU⟩

/-- **Goldman's bracket** of the surface: the bilinear map with
`[α, β] = ∑ ε_p(α, β) |α_p β_p|` on every generic pair of closed curves.

See more: akkn-goldman-turaev-lie p.23
See more: akkn-goldman-turaev-lie p.22 -/
def goldmanBracket : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P :=
  (existsUnique_isGoldmanBracket K P).exists.choose

/-- The **bracket of free loops** `{α, β} = -∑ ε_p(α, β) |α_p β_p|`, which is minus Goldman's
bracket.

See more: akkn-goldman-turaev-lie p.22 -/
def curveBracket : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P :=
  -goldmanBracket K P

/-- **Turaev's cobracket** of the surface, with values in the square of `K|π|/K1`: on every generic
immersed closed curve it is the sum over the self-crossings.

See more: akkn-goldman-turaev-lie p.23
Convention: it is given on `K|π|`; it kills `1`, so it is a map on `K|π|/K1`. -/
def turaevCobracket :
    LoopModule K P →ₗ[K] (LoopModule K P ⊗[K] LoopModule K P) ⧸ trivialPairs K P :=
  (existsUnique_isTuraevCobracket K P).exists.choose

/-- The **framed Turaev cobracket** `δ⁺` of the blackboard framing on free homotopy classes: a
class is read on a representative of rotation number `0`, where `δ⁺` is the sum over the
self-crossings.

See more: akkn-goldman-turaev-lie p.24
See more: akkn-goldman-turaev-lie p.23
Convention: the source reads a class on `|i(γ)|⁺`, which has rotation number `0`; all such generic representatives give one value. -/
def framedTuraevCobracket : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P :=
  (existsUnique_isFramedTuraevCobracket K P).exists.choose

end GoldmanTuraev

end
