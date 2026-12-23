/-
A side flow extended over the slab of a sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic

/-!
# Extensions of a side flow over the slab of a sheet

A flow across a side extends one across a cut of it when it has the same field on the cut and,
over each of finitely many saddles of the sheet, two more zeros of each index: the middle ones
joined by the middle fibre, and the outer ones, each joined to the middle zero of the other index.
Everything else that the isolation of the extended state uses of the sheet and of the region
between the two edges is a field of the structure: which regular points have multiplicity zero
with those on the sheet and next to the sutures, and that a non-negative domain of the kind in
question is zero on the sheet.

## Main definitions

* `Canon.Sutured.SideFlow.forcedZero`, `Canon.Sutured.SideFlow.flatZero`
* `Canon.Sutured.SideFlow.IsSlabExtension`
* `Canon.Sutured.SideFlow.extendedState`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.SideFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s h₀ s₀ : N → ℝ}

/-- The regular points joined inside the regular set to the sheet `S` or to the sutures: there a
domain that is zero on the sheet is zero. -/
def forcedZero (F : SideFlow o h s) (S : Set N) : Set N :=
  {r | r ∈ F.regular ∧ ((connectedComponentIn F.regular r ∩ S).Nonempty ∨
    ∃ q, h q = 0 ∧ s q = 0 ∧ q ∈ closure (connectedComponentIn F.regular r))}

/-- The zeros of the child, the middle zeros over the saddles and the outer ones. -/
abbrev SlabIndex (d m : ℕ) : Type := Fin d ⊕ (Fin m ⊕ Fin m)

/-- The index of a middle zero. -/
abbrev mid {d m : ℕ} (z : Fin m) : SlabIndex d m := .inr (.inl z)

/-- The index of an outer zero. -/
abbrev outer {d m : ℕ} (z : Fin m) : SlabIndex d m := .inr (.inr z)

/-- The regular points and, of the discs out of the outer zeros of index one and into those of
index two, the points on no other disc: a domain in question takes one value next to each. -/
def wideRegular {d m : ℕ} (F : SideFlow o h s) (lo hi : SlabIndex d m ≃ Fin F.size) : Set N :=
  {x | 0 < h x ∧ (∀ i, x ∉ stableIn h F.field (F.low i)) ∧
    (∀ j, x ∉ unstableIn h F.field (F.high j)) ∧
    (∀ k, x ∈ unstableIn h F.field (F.low (lo k)) → ∃ z, k = outer z) ∧
    ∀ k, x ∈ stableIn h F.field (F.high (hi k)) → ∃ z, k = outer z}

/-- The points joined inside the wide regular set to a regular point of the sheet `S` or to the
sutures: there a domain that is zero on the sheet is zero. -/
def flatZero {d m : ℕ} (F : SideFlow o h s) (lo hi : SlabIndex d m ≃ Fin F.size) (S : Set N) :
    Set N :=
  {r | r ∈ F.wideRegular lo hi ∧
    ((connectedComponentIn (F.wideRegular lo hi) r ∩ (F.regular ∩ S)).Nonempty ∨
      ∃ q, h q = 0 ∧ s q = 0 ∧ q ∈ closure (connectedComponentIn (F.wideRegular lo hi) r))}

/-- `F` extends `F₀` over the slab of the sheet `S`, with `m` saddles. -/
structure IsSlabExtension (F : SideFlow o h s) (F₀ : SideFlow o h₀ s₀) (S : Set N) {m : ℕ}
    (lo hi : SlabIndex F₀.size m ≃ Fin F.size) : Prop where
  /-- The cut lies in the open side. -/
  side : ∀ x, 0 ≤ h₀ x → 0 < h x
  /-- The field is the same on the cut. -/
  field_eq : ∀ x, 0 ≤ h₀ x → F.field x = F₀.field x
  /-- The height has the sign of the cut's sign on its edge. -/
  height_edge : ∀ x, h₀ x = 0 →
    (0 < F.height x ↔ 0 < s₀ x) ∧ (F.height x = 0 ↔ s₀ x = 0)
  /-- The zeros of index one of the cut are kept. -/
  low_child : ∀ i, F.low (lo (.inl i)) = F₀.low i
  /-- The zeros of index two of the cut are kept. -/
  high_child : ∀ j, F.high (hi (.inl j)) = F₀.high j
  /-- The middle zeros and their orbits, and the branches of the outer ones, are off the cut. -/
  off_cut : ∀ z, ∀ x, 0 ≤ h₀ x →
    x ∉ unstableIn h F.field (F.low (lo (mid z))) ∧
    x ∉ stableIn h F.field (F.high (hi (mid z))) ∧
    x ∉ stableIn h F.field (F.low (lo (mid z))) ∧
    x ∉ unstableIn h F.field (F.high (hi (mid z))) ∧
    x ∉ stableIn h F.field (F.low (lo (outer z))) ∧
    x ∉ unstableIn h F.field (F.high (hi (outer z)))
  /-- A middle zero of index one is joined only to the two zeros of index two of its fibre. -/
  low_mid : ∀ z j, (F.connection (lo (mid z)) (hi j)).Nonempty → j = mid z ∨ j = outer z
  /-- A middle zero of index two is joined only to the two zeros of index one of its fibre. -/
  high_mid : ∀ z i, (F.connection (lo i) (hi (mid z))).Nonempty → i = mid z ∨ i = outer z
  /-- The middle fibre is one orbit. -/
  middle : ∀ z, IsConnected (F.connection (lo (mid z)) (hi (mid z)))
  /-- The fibre below is one orbit. -/
  below : ∀ z, IsConnected (F.connection (lo (mid z)) (hi (outer z)))
  /-- The fibre above is one orbit. -/
  above : ∀ z, IsConnected (F.connection (lo (outer z)) (hi (mid z)))
  /-- A non-negative domain between states one of which avoids all middle fibres is zero on the
  sheet, and then both states avoid them. -/
  pattern : ∀ x y D, F.IsState x → F.IsState y → F.IsDomain x y D →
    (∀ q ∈ F.regular, 0 ≤ D q) →
    ((∀ z, Disjoint x (F.connection (lo (mid z)) (hi (mid z)))) ∨
      ∀ z, Disjoint y (F.connection (lo (mid z)) (hi (mid z)))) →
    (∀ q ∈ F.regular ∩ S, D q = 0) ∧
      ∀ z, Disjoint x (F.connection (lo (mid z)) (hi (mid z))) ∧
        Disjoint y (F.connection (lo (mid z)) (hi (mid z)))
  /-- The disc out of an outer zero of index one starts next to forced zeros. -/
  outer_low : ∀ z, ∃ q ∈ unstableIn h F.field (F.low (lo (outer z))),
    q ≠ F.low (lo (outer z)) ∧ ∀ᶠ r in 𝓝[F.regular] q, r ∈ F.forcedZero S
  /-- The disc into an outer zero of index two starts next to forced zeros. -/
  outer_high : ∀ z, ∃ q ∈ stableIn h F.field (F.high (hi (outer z))),
    q ≠ F.high (hi (outer z)) ∧ ∀ᶠ r in 𝓝[F.regular] q, r ∈ F.forcedZero S
  /-- The sutures of the cut are joined to the sheet or to the sutures. -/
  suture : ∀ q, h₀ q = 0 → s₀ q = 0 → q ∈ F.flatZero lo hi S
  /-- Between the edges a regular point is joined to the sheet, to the sutures or to the cut. -/
  between : ∀ r ∈ F.regular, h₀ r ≤ 0 → r ∈ F.flatZero lo hi S ∨
    (connectedComponentIn (F.wideRegular lo hi) r ∩ {x | 0 < h₀ x}).Nonempty

/-- The state of the cut with, over each saddle, the two outer fibres. -/
def extendedState (F : SideFlow o h s) (F₀ : SideFlow o h₀ s₀) {m : ℕ}
    (lo hi : SlabIndex F₀.size m ≃ Fin F.size) (x₀ : Set N) : Set N :=
  x₀ ∪ ⋃ z, F.connection (lo (mid z)) (hi (outer z)) ∪ F.connection (lo (outer z)) (hi (mid z))

end Canon.Sutured.SideFlow
