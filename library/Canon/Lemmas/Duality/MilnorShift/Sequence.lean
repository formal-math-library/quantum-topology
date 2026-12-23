/-
Milnor's shift: cohomology with supports bounded on one side vanishes, and the connecting map
from supports in the family to bounded supports is bijective.
-/
import Canon.Lemmas.Duality.MilnorShift.Series
import Canon.Lemmas.Duality.SmallCochains

/-!
# Milnor's shift

On a space with a shift (`AlgebraicTopology.MilnorShift.ShiftData`) there are four complexes of
cochains: `proper` (supported in a member of the family), `above` and `below` (support bounded
below, resp. above) and `bounded`.  The cochains of `proper` are the sums of a cochain of `above`
and a cochain of `below`, and, up to coboundaries, the cochains in both `above` and `below` are
those of `bounded` (small cochains).  So there is a Mayer–Vietoris sequence, whose connecting
map sends the class of a cocycle `β = β₊ + β₋` to the class of `δ β₊`.

Over a field, if the cohomology of `proper` and of `bounded` is torsion for the action of the
shift, the cohomology of `above` and of `below` vanishes, being a module over Laurent series,
and the connecting map is bijective.  Everything is stated on representatives.

## Main definitions and statements

* `coboundariesOf C n`: the coboundaries, in degree `n`, of a family `C` of submodules of
  cochains.
* `ShiftData.exists_sub_coboundary_supportedIn_slab`: small cochains for the parts of a support
  above and below two heights.
* `ShiftData.IsTorsionAt C k`: every cocycle of `C` in degree `k` is killed, up to a coboundary
  of `C`, by a non-zero finite combination of powers of the shift.
* `ShiftData.mem_coboundariesOf_above_of_isTorsionAt`,
  `ShiftData.mem_coboundariesOf_below_of_isTorsionAt`: vanishing of the cohomology with support
  bounded on one side.
* `ShiftData.IsShift β ζ`: the connecting relation, `ζ = δ β₊` for a splitting `β = β₊ + β₋`.
* `ShiftData.exists_isShift`, `ShiftData.IsShift.mem_coboundariesOf_bounded`,
  `ShiftData.IsShift.mem_coboundariesOf_proper`, `ShiftData.exists_isShift_of_mem_bounded`: the
  relation is defined on all cocycles of `proper`, passes to cohomology, and is injective and
  surjective there under the torsion hypotheses.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology.MilnorShift

variable {X : Type u} [TopologicalSpace X] {R : Type w} [CommRing R] {A : Type v}
  [AddCommGroup A] [Module R A]

/-- The coboundaries of a family `C` of submodules of cochains: in degree `n + 1` the
coboundaries of the members of `C` of degree `n`; in degree zero only the zero cochain. -/
noncomputable def coboundariesOf (C : ∀ n, Submodule R (singularCochain X A n)) (n : ℕ) :
    Submodule R (singularCochain X A n) :=
  match n with
  | 0 => ⊥
  | n + 1 => (C n).map (singularCoboundary R X A n)

/-- In degree zero the only coboundary of a family is the zero cochain. -/
theorem mem_coboundariesOf_zero {C : ∀ n, Submodule R (singularCochain X A n)}
    {φ : singularCochain X A 0} : φ ∈ coboundariesOf C 0 ↔ φ = 0 :=
  Submodule.mem_bot R

/-- In degree `n + 1` the coboundaries of a family are the coboundaries of its members of
degree `n`. -/
theorem mem_coboundariesOf_succ {C : ∀ n, Submodule R (singularCochain X A n)} {n : ℕ}
    {φ : singularCochain X A (n + 1)} :
    φ ∈ coboundariesOf C (n + 1) ↔ ∃ γ ∈ C n, singularCoboundary R X A n γ = φ :=
  Submodule.mem_map

/-- The coboundaries of a family lie in the coboundaries of every larger family. -/
theorem coboundariesOf_mono {C C' : ∀ n, Submodule R (singularCochain X A n)}
    (h : ∀ n, C n ≤ C' n) (n : ℕ) : coboundariesOf C n ≤ coboundariesOf C' n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact Submodule.map_mono (h n)

namespace ShiftData

variable (D : ShiftData X)

/-! ### Small cochains -/

/-- **Small cochains** for the parts of a support `S` above a height `m` and below a height
`m'`: a cochain `ξ` supported in both parts whose coboundary is supported in the part between
`m` and `m'` is, up to the coboundary of a cochain supported in both parts, supported in the part
between `m` and `m'`.  It is the theorem on small simplices for the two open complements. -/
theorem exists_sub_coboundary_supportedIn_slab {S : Set X} (hS : S ∈ D.supports) (m m' : ℝ)
    {n : ℕ} {ξ : singularCochain X A (n + 1)} (h₁ : SupportedIn ξ (D.upper S m))
    (h₂ : SupportedIn ξ (D.lower S m'))
    (hδ : SupportedIn (singularCoboundary R X A (n + 1) ξ) (D.slab S m m')) :
    ∃ ζ : singularCochain X A n, SupportedIn ζ (D.upper S m) ∧ SupportedIn ζ (D.lower S m') ∧
      SupportedIn (ξ - singularCoboundary R X A n ζ) (D.slab S m m') := by
  have hU : IsOpen (D.upper S m)ᶜ := (D.isClosed_upper hS m).isOpen_compl
  have hV : IsOpen (D.lower S m')ᶜ := (D.isClosed_lower hS m').isOpen_compl
  have hUV : (D.upper S m)ᶜ ∪ (D.lower S m')ᶜ = (D.slab S m m')ᶜ := by
    rw [← Set.compl_inter, D.upper_inter_lower]
  rw [supportedIn_iff_isVanishingOn_compl] at h₁ h₂ hδ
  rw [← hUV] at hδ
  obtain ⟨ζ, hζU, hζV, hζ⟩ :=
    exists_isVanishingOn_sub_coboundary_union (R := R) hU hV ξ h₁ h₂ hδ
  rw [hUV] at hζ
  exact ⟨ζ, supportedIn_iff_isVanishingOn_compl.2 hζU, supportedIn_iff_isVanishingOn_compl.2 hζV,
    supportedIn_iff_isVanishingOn_compl.2 hζ⟩

variable {D}

/-- A cochain with support bounded below and bounded above whose coboundary has bounded support
differs by the coboundary of such a cochain from a cochain with bounded support. -/
theorem exists_sub_coboundary_mem_bounded {n : ℕ}
    {ξ : singularCochain X A (n + 1)} (h₁ : ξ ∈ D.above R A (n + 1))
    (h₂ : ξ ∈ D.below R A (n + 1))
    (hδ : singularCoboundary R X A (n + 1) ξ ∈ D.bounded R A (n + 2)) :
    ∃ ζ ∈ D.above R A n ⊓ D.below R A n,
      ξ - singularCoboundary R X A n ζ ∈ D.bounded R A (n + 1) := by
  obtain ⟨S, hS, m, m', hu, hl⟩ := D.exists_supportedIn_of_mem_above_of_mem_below h₁ h₂
  obtain ⟨T, hT, a, b, hδ'⟩ := hδ
  obtain ⟨W, hW, hsub⟩ := D.directed S hS T hT
  have hSW : S ⊆ W := Set.subset_union_left.trans hsub
  have hTW : T ⊆ W := Set.subset_union_right.trans hsub
  obtain ⟨ζ, hζ₁, hζ₂, hζ₃⟩ := D.exists_sub_coboundary_supportedIn_slab hW (min m a) (max m' b)
    (hu.mono (D.upper_mono hSW (min_le_left _ _)))
    (hl.mono (D.lower_mono hSW (le_max_left _ _)))
    (hδ'.mono (D.slab_mono hTW (min_le_right _ _) (le_max_right _ _)))
  exact ⟨ζ, ⟨⟨W, hW, _, hζ₁⟩, ⟨W, hW, _, hζ₂⟩⟩, ⟨W, hW, _, _, hζ₃⟩⟩

/-! ### Torsion and vanishing -/

section Field

variable {𝕜 : Type w} [Field 𝕜] {V : Type v} [AddCommGroup V] [Module 𝕜 V]

variable (D) in
/-- The cohomology of the family `C` of submodules of cochains is **torsion in degree `k`** for
the action of the shift: every cocycle of `C` of degree `k` is sent into the coboundaries of `C`
by a non-zero finite combination of powers of the shift. -/
def IsTorsionAt (C : ∀ n, Submodule 𝕜 (singularCochain X V n)) (k : ℕ) : Prop :=
  ∀ φ ∈ C k, singularCoboundary 𝕜 X V k φ = 0 →
    ∃ q : ℤ →₀ 𝕜, q ≠ 0 ∧ D.act 𝕜 V q k φ ∈ coboundariesOf C k

/-- A cochain with support bounded below which a non-zero finite combination of powers of the
shift sends to a coboundary of such cochains is a coboundary of such cochains. -/
theorem mem_coboundariesOf_above_of_act_mem {q : ℤ →₀ 𝕜} (hq : q ≠ 0) {k : ℕ}
    {φ : singularCochain X V k} (hφ : φ ∈ D.above 𝕜 V k)
    (h : D.act 𝕜 V q k φ ∈ coboundariesOf (D.above 𝕜 V) k) :
    φ ∈ coboundariesOf (D.above 𝕜 V) k := by
  cases k with
  | zero =>
    rw [mem_coboundariesOf_zero] at h ⊢
    exact D.eq_zero_of_act_eq_zero_above hq hφ h
  | succ k =>
    rw [mem_coboundariesOf_succ] at h ⊢
    obtain ⟨γ, hγ, e⟩ := h
    obtain ⟨γ', hγ', e'⟩ := D.exists_eq_coboundary_of_act_eq_coboundary_above hq hφ hγ e.symm
    exact ⟨γ', hγ', e'.symm⟩

/-- A cochain with support bounded above which a non-zero finite combination of powers of the
shift sends to a coboundary of such cochains is a coboundary of such cochains. -/
theorem mem_coboundariesOf_below_of_act_mem {q : ℤ →₀ 𝕜} (hq : q ≠ 0) {k : ℕ}
    {φ : singularCochain X V k} (hφ : φ ∈ D.below 𝕜 V k)
    (h : D.act 𝕜 V q k φ ∈ coboundariesOf (D.below 𝕜 V) k) :
    φ ∈ coboundariesOf (D.below 𝕜 V) k := by
  cases k with
  | zero =>
    rw [mem_coboundariesOf_zero] at h ⊢
    exact D.eq_zero_of_act_eq_zero_below hq hφ h
  | succ k =>
    rw [mem_coboundariesOf_succ] at h ⊢
    obtain ⟨γ, hγ, e⟩ := h
    obtain ⟨γ', hγ', e'⟩ := D.exists_eq_coboundary_of_act_eq_coboundary_below hq hφ hγ e.symm
    exact ⟨γ', hγ', e'.symm⟩

/-- **Vanishing of the cohomology with support bounded below.**  If the
cohomology with supports in the family and the cohomology with bounded supports are torsion in
degree `k`, every cocycle of degree `k` with support bounded below is the coboundary of a
cochain with support bounded below (is zero, for `k = 0`). -/
theorem mem_coboundariesOf_above_of_isTorsionAt {k : ℕ}
    (hp : D.IsTorsionAt (D.proper 𝕜 V) k) (hb : D.IsTorsionAt (D.bounded 𝕜 V) k)
    {φ : singularCochain X V k} (hφ : φ ∈ D.above 𝕜 V k)
    (hδ : singularCoboundary 𝕜 X V k φ = 0) : φ ∈ coboundariesOf (D.above 𝕜 V) k := by
  obtain ⟨q, hq, hact⟩ := hp φ (D.above_le_proper k hφ) hδ
  refine mem_coboundariesOf_above_of_act_mem hq hφ ?_
  cases k with
  | zero => exact hact
  | succ k =>
    obtain ⟨γ, hγ, e⟩ := mem_coboundariesOf_succ.1 hact
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := D.exists_add_of_mem_proper hγ
    -- the cocycle `u = q • φ - δ γ₁ = δ γ₂` has support bounded below and above
    set u : singularCochain X V (k + 1) := singularCoboundary 𝕜 X V k γ₂ with hu
    have hu' : u = D.act 𝕜 V q (k + 1) φ - singularCoboundary 𝕜 X V k γ₁ := by
      rw [← e, map_add, add_sub_cancel_left]
    have hu₁ : u ∈ D.above 𝕜 V (k + 1) := by
      rw [hu']
      exact Submodule.sub_mem _ (D.act_mem_above q hφ) (D.coboundary_mem_above hγ₁)
    have hu₂ : u ∈ D.below 𝕜 V (k + 1) := D.coboundary_mem_below hγ₂
    have huδ : singularCoboundary 𝕜 X V (k + 1) u = 0 := singularCoboundary_sq_apply 𝕜 X V k γ₂
    obtain ⟨ψ, hψ, hζ⟩ := exists_sub_coboundary_mem_bounded hu₁ hu₂
      (by rw [huδ]; exact Submodule.zero_mem _)
    set ζ : singularCochain X V (k + 1) := u - singularCoboundary 𝕜 X V k ψ with hζdef
    have hζδ : singularCoboundary 𝕜 X V (k + 1) ζ = 0 := by
      rw [hζdef, map_sub, huδ, singularCoboundary_sq_apply, sub_zero]
    obtain ⟨q', hq', hact'⟩ := hb ζ hζ hζδ
    have hζ' : ζ ∈ coboundariesOf (D.above 𝕜 V) (k + 1) :=
      mem_coboundariesOf_above_of_act_mem hq' (D.bounded_le_above _ hζ)
        (coboundariesOf_mono (fun n => D.bounded_le_above n) _ hact')
    obtain ⟨η, hη, e'⟩ := mem_coboundariesOf_succ.1 hζ'
    refine mem_coboundariesOf_succ.2 ⟨γ₁ + ψ + η, ?_, ?_⟩
    · exact Submodule.add_mem _ (Submodule.add_mem _ hγ₁ hψ.1) hη
    · rw [map_add, map_add, e', hζdef, hu']
      abel

/-- **Vanishing of the cohomology with support bounded above.**  If the
cohomology with supports in the family and the cohomology with bounded supports are torsion in
degree `k`, every cocycle of degree `k` with support bounded above is the coboundary of a
cochain with support bounded above (is zero, for `k = 0`). -/
theorem mem_coboundariesOf_below_of_isTorsionAt {k : ℕ}
    (hp : D.IsTorsionAt (D.proper 𝕜 V) k) (hb : D.IsTorsionAt (D.bounded 𝕜 V) k)
    {φ : singularCochain X V k} (hφ : φ ∈ D.below 𝕜 V k)
    (hδ : singularCoboundary 𝕜 X V k φ = 0) : φ ∈ coboundariesOf (D.below 𝕜 V) k := by
  obtain ⟨q, hq, hact⟩ := hp φ (D.below_le_proper k hφ) hδ
  refine mem_coboundariesOf_below_of_act_mem hq hφ ?_
  cases k with
  | zero => exact hact
  | succ k =>
    obtain ⟨γ, hγ, e⟩ := mem_coboundariesOf_succ.1 hact
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := D.exists_add_of_mem_proper hγ
    set u : singularCochain X V (k + 1) := singularCoboundary 𝕜 X V k γ₁ with hu
    have hu' : u = D.act 𝕜 V q (k + 1) φ - singularCoboundary 𝕜 X V k γ₂ := by
      rw [← e, map_add, add_sub_cancel_right]
    have hu₁ : u ∈ D.above 𝕜 V (k + 1) := D.coboundary_mem_above hγ₁
    have hu₂ : u ∈ D.below 𝕜 V (k + 1) := by
      rw [hu']
      exact Submodule.sub_mem _ (D.act_mem_below q hφ) (D.coboundary_mem_below hγ₂)
    have huδ : singularCoboundary 𝕜 X V (k + 1) u = 0 := singularCoboundary_sq_apply 𝕜 X V k γ₁
    obtain ⟨ψ, hψ, hζ⟩ := exists_sub_coboundary_mem_bounded hu₁ hu₂
      (by rw [huδ]; exact Submodule.zero_mem _)
    set ζ : singularCochain X V (k + 1) := u - singularCoboundary 𝕜 X V k ψ with hζdef
    have hζδ : singularCoboundary 𝕜 X V (k + 1) ζ = 0 := by
      rw [hζdef, map_sub, huδ, singularCoboundary_sq_apply, sub_zero]
    obtain ⟨q', hq', hact'⟩ := hb ζ hζ hζδ
    have hζ' : ζ ∈ coboundariesOf (D.below 𝕜 V) (k + 1) :=
      mem_coboundariesOf_below_of_act_mem hq' (D.bounded_le_below _ hζ)
        (coboundariesOf_mono (fun n => D.bounded_le_below n) _ hact')
    obtain ⟨η, hη, e'⟩ := mem_coboundariesOf_succ.1 hζ'
    refine mem_coboundariesOf_succ.2 ⟨γ₂ + ψ + η, ?_, ?_⟩
    · exact Submodule.add_mem _ (Submodule.add_mem _ hγ₂ hψ.2) hη
    · rw [map_add, map_add, e', hζdef, hu']
      abel

end Field

/-! ### The connecting relation -/

variable (D) in
/-- **The connecting relation of Milnor's shift.**  The cochain `ζ` of degree `n + 1` is the
shift of the cochain `β` of degree `n`: there is a splitting `β = β₊ + β₋` into a cochain `β₊`
with support bounded below and a cochain `β₋` with support bounded above such that
`ζ = δ β₊`. -/
def IsShift (R : Type w) [CommRing R] {A : Type v} [AddCommGroup A] [Module R A] {n : ℕ}
    (β : singularCochain X A n) (ζ : singularCochain X A (n + 1)) : Prop :=
  ∃ b ∈ D.above R A n, β - b ∈ D.below R A n ∧ singularCoboundary R X A n b = ζ

namespace IsShift

variable {n : ℕ} {β β' : singularCochain X A n} {ζ ζ' : singularCochain X A (n + 1)}

/-- The connecting relation is additive. -/
theorem add (h : D.IsShift R β ζ) (h' : D.IsShift R β' ζ') : D.IsShift R (β + β') (ζ + ζ') := by
  obtain ⟨b, hb, hb', e⟩ := h
  obtain ⟨c, hc, hc', e'⟩ := h'
  refine ⟨b + c, Submodule.add_mem _ hb hc, ?_, by rw [map_add, e, e']⟩
  have : β + β' - (b + c) = (β - b) + (β' - c) := by abel
  rw [this]
  exact Submodule.add_mem _ hb' hc'

/-- The connecting relation is compatible with scalar multiples. -/
theorem smul (r : R) (h : D.IsShift R β ζ) : D.IsShift R (r • β) (r • ζ) := by
  obtain ⟨b, hb, hb', e⟩ := h
  refine ⟨r • b, Submodule.smul_mem _ r hb, ?_, by rw [map_smul, e]⟩
  rw [← smul_sub]
  exact Submodule.smul_mem _ r hb'

/-- The connecting relation is compatible with every family of operators on cochains that
commutes with the coboundary and preserves the cochains with support bounded below and those
with support bounded above. -/
theorem map (h : D.IsShift R β ζ)
    (Φ : ∀ k, singularCochain X A k →ₗ[R] singularCochain X A k)
    (hΦδ : ∀ φ : singularCochain X A n,
      Φ (n + 1) (singularCoboundary R X A n φ) = singularCoboundary R X A n (Φ n φ))
    (ha : ∀ φ ∈ D.above R A n, Φ n φ ∈ D.above R A n)
    (hb : ∀ φ ∈ D.below R A n, Φ n φ ∈ D.below R A n) :
    D.IsShift R (Φ n β) (Φ (n + 1) ζ) := by
  obtain ⟨b, hb₁, hb₂, e⟩ := h
  refine ⟨Φ n b, ha b hb₁, ?_, by rw [← hΦδ, e]⟩
  rw [← map_sub]
  exact hb _ hb₂

/-- **The shift passes to cohomology.**  If `β` is a coboundary of the
cochains supported in the family and its shift `ζ` has bounded support, then `ζ` is the
coboundary of a cochain with bounded support. -/
theorem mem_coboundariesOf_bounded (h : D.IsShift R β ζ)
    (hβ : β ∈ coboundariesOf (D.proper R A) n) (hζ : ζ ∈ D.bounded R A (n + 1)) :
    ζ ∈ coboundariesOf (D.bounded R A) (n + 1) := by
  obtain ⟨b, hb, hb', rfl⟩ := h
  rw [mem_coboundariesOf_succ]
  cases n with
  | zero =>
    rw [mem_coboundariesOf_zero.1 hβ, zero_sub] at hb'
    have hb'' : b ∈ D.below R A 0 := by
      have := Submodule.neg_mem _ hb'
      rwa [neg_neg] at this
    exact ⟨b, D.mem_bounded_zero_of_mem_above_of_mem_below hb hb'', rfl⟩
  | succ k =>
    obtain ⟨γ, hγ, rfl⟩ := mem_coboundariesOf_succ.1 hβ
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩ := D.exists_add_of_mem_proper hγ
    set u : singularCochain X A (k + 1) := b - singularCoboundary R X A k γ₁ with hu
    have hu₁ : u ∈ D.above R A (k + 1) := Submodule.sub_mem _ hb (D.coboundary_mem_above hγ₁)
    have hu₂ : u ∈ D.below R A (k + 1) := by
      have h1 : u = singularCoboundary R X A k γ₂ -
          (singularCoboundary R X A k (γ₁ + γ₂) - b) := by
        rw [hu, map_add]
        abel
      rw [h1]
      exact Submodule.sub_mem _ (D.coboundary_mem_below hγ₂) hb'
    have huδ : singularCoboundary R X A (k + 1) u = singularCoboundary R X A (k + 1) b := by
      rw [hu, map_sub, singularCoboundary_sq_apply, sub_zero]
    obtain ⟨ψ, -, hψ⟩ := exists_sub_coboundary_mem_bounded hu₁ hu₂ (by rw [huδ]; exact hζ)
    refine ⟨u - singularCoboundary R X A k ψ, hψ, ?_⟩
    rw [map_sub, singularCoboundary_sq_apply, sub_zero, huδ]

/-- **The shift is injective on cohomology.**  Suppose that in degree `n` the cocycles with
support bounded below, resp. above, are coboundaries of such cochains.  If `β` is a cocycle
whose shift `ζ` is the coboundary of a cochain with bounded support, then `β` is a coboundary of
the cochains supported in the family. -/
theorem mem_coboundariesOf_proper (h : D.IsShift R β ζ)
    (hβ : singularCoboundary R X A n β = 0)
    (hζ : ζ ∈ coboundariesOf (D.bounded R A) (n + 1))
    (hva : ∀ φ ∈ D.above R A n, singularCoboundary R X A n φ = 0 →
      φ ∈ coboundariesOf (D.above R A) n)
    (hvb : ∀ φ ∈ D.below R A n, singularCoboundary R X A n φ = 0 →
      φ ∈ coboundariesOf (D.below R A) n) :
    β ∈ coboundariesOf (D.proper R A) n := by
  obtain ⟨b, hb, hb', rfl⟩ := h
  obtain ⟨η, hη, e⟩ := mem_coboundariesOf_succ.1 hζ
  have h1 : b - η ∈ coboundariesOf (D.above R A) n := by
    refine hva _ (Submodule.sub_mem _ hb (D.bounded_le_above n hη)) ?_
    rw [map_sub, e, sub_self]
  have h2 : β - b + η ∈ coboundariesOf (D.below R A) n := by
    refine hvb _ (Submodule.add_mem _ hb' (D.bounded_le_below n hη)) ?_
    rw [map_add, map_sub, hβ, e, zero_sub, neg_add_cancel]
  have h3 : β = (b - η) + (β - b + η) := by abel
  rw [h3]
  exact Submodule.add_mem _ (coboundariesOf_mono (fun k => D.above_le_proper k) n h1)
    (coboundariesOf_mono (fun k => D.below_le_proper k) n h2)

end IsShift

/-- **The shift is defined on every cocycle.**  Every cocycle `β` of the
cochains supported in the family has a shift `ζ` which is a cocycle with bounded support. -/
theorem exists_isShift {n : ℕ} {β : singularCochain X A n}
    (hβ : β ∈ D.proper R A n) (hδ : singularCoboundary R X A n β = 0) :
    ∃ ζ ∈ D.bounded R A (n + 1), singularCoboundary R X A (n + 1) ζ = 0 ∧ D.IsShift R β ζ := by
  obtain ⟨b, hb, c, hc, rfl⟩ := D.exists_add_of_mem_proper hβ
  set u : singularCochain X A (n + 1) := singularCoboundary R X A n b with hu
  have hu₁ : u ∈ D.above R A (n + 1) := D.coboundary_mem_above hb
  have hu₂ : u ∈ D.below R A (n + 1) := by
    have h1 : u = -singularCoboundary R X A n c := by
      rw [map_add] at hδ
      exact eq_neg_of_add_eq_zero_left hδ
    rw [h1]
    exact Submodule.neg_mem _ (D.coboundary_mem_below hc)
  have huδ : singularCoboundary R X A (n + 1) u = 0 := singularCoboundary_sq_apply R X A n b
  obtain ⟨ψ, hψ, hζ⟩ := exists_sub_coboundary_mem_bounded hu₁ hu₂
    (by rw [huδ]; exact Submodule.zero_mem _)
  refine ⟨u - singularCoboundary R X A n ψ, hζ, ?_, b - ψ, Submodule.sub_mem _ hb hψ.1, ?_, ?_⟩
  · rw [map_sub, huδ, singularCoboundary_sq_apply, sub_zero]
  · have : b + c - (b - ψ) = c + ψ := by abel
    rw [this]
    exact Submodule.add_mem _ hc hψ.2
  · rw [map_sub]

/-- **The shift is surjective on cohomology.**  Suppose that in degree `n + 1` the cocycles with
support bounded below, resp. above, are coboundaries of such cochains.  Then every cocycle `ζ`
of degree `n + 1` with bounded support is the shift of a cocycle `β` of the cochains supported
in the family. -/
theorem exists_isShift_of_mem_bounded {n : ℕ} {ζ : singularCochain X A (n + 1)}
    (hζ : ζ ∈ D.bounded R A (n + 1)) (hδ : singularCoboundary R X A (n + 1) ζ = 0)
    (hva : ∀ φ ∈ D.above R A (n + 1), singularCoboundary R X A (n + 1) φ = 0 →
      φ ∈ coboundariesOf (D.above R A) (n + 1))
    (hvb : ∀ φ ∈ D.below R A (n + 1), singularCoboundary R X A (n + 1) φ = 0 →
      φ ∈ coboundariesOf (D.below R A) (n + 1)) :
    ∃ β ∈ D.proper R A n, singularCoboundary R X A n β = 0 ∧ D.IsShift R β ζ := by
  obtain ⟨b, hb, e⟩ := mem_coboundariesOf_succ.1 (hva ζ (D.bounded_le_above _ hζ) hδ)
  obtain ⟨c, hc, e'⟩ := mem_coboundariesOf_succ.1 (hvb ζ (D.bounded_le_below _ hζ) hδ)
  refine ⟨b - c, Submodule.sub_mem _ (D.above_le_proper n hb) (D.below_le_proper n hc), ?_,
    b, hb, ?_, e⟩
  · rw [map_sub, e, e', sub_self]
  · have : b - c - b = -c := by abel
    rw [this]
    exact Submodule.neg_mem _ hc

end ShiftData

end AlgebraicTopology.MilnorShift
