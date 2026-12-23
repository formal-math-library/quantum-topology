/-
The colimit of the cables of a framed link under braids of equally directed parallels.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lasagna.CabledHomology

/-!
# The colimit of the cables of a framed link

Two kinds of cobordisms relate the `gl_N` homologies of the cables `L(k⁺, k⁻)` of a framed link.
Braids of the parallels that are directed like their component, and braids of those directed against
it, make the group `∏ᵢ (S_{k⁺ i} × S_{k⁻ i})` act on the homology of each cable.  Annuli with dots
that are born along a component lead to the cable with a further pair of opposite parallels.  The
colimit at a class `α` is the sum of the homologies of the cables with `k⁺ - k⁻ = α`, each moved in
quantum degree by `(1 - N)(|k⁺| + |k⁻|)`, modulo the action, the annuli with `N - 1` dots and the
images of the annuli with fewer dots.  Some components may be left out of this: they make a link in
the boundary of the 2-handlebody of the others.

## Main definitions

* `FurtherNotions.IsParallelAction K T k ρ`: `ρ` is the action of the permutations of equally directed
  parallels on the homology of a cable.
* `FurtherNotions.cableColimit K T J α`: the colimit of the cables, a bigraded module.
-/

open scoped Manifold DirectSum
open Metric Lasagna

noncomputable section

namespace FurtherNotions

universe v w

variable {m : ℕ}

/-- The braid braids equally directed parallels only: those directed like their component move in
the right half of the disc and those directed against it in the left half, where they start and end.
So for each component it consists of two braids side by side. -/
def IsParallelAction.KeepsSides {k : (Fin m → ℕ) × (Fin m → ℕ)} (b : CableBraid k) : Prop :=
  ∀ a, ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, 0 < a.direction * (b.path a ρ).re

/-- The cable with the multiplicities `k` is one at the class `α`: it has one parallel, directed like
its component, of each component in `J`, and `k⁺ - k⁻ = α` on the others, which carry the handles. -/
def cableColimit.HasClass (J : Finset (Fin m)) (α : Fin m → ℤ) (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    Prop :=
  (∀ i ∈ J, k.1 i = 1 ∧ k.2 i = 0) ∧ ∀ i ∉ J, (k.1 i : ℤ) - k.2 i = α i

/-- The multiplicities of the cables at the class `α`. -/
abbrev cableColimit.Index (J : Finset (Fin m)) (α : Fin m → ℤ) : Type :=
  {k : (Fin m → ℕ) × (Fin m → ℕ) // cableColimit.HasClass J α k}

/-- A further pair of opposite parallels of a component with a handle. -/
def cableColimit.Index.addPair {J : Finset (Fin m)} {α : Fin m → ℤ} (k : cableColimit.Index J α)
    {i : Fin m} (hi : i ∉ J) : cableColimit.Index J α :=
  ⟨Lasagna.addPair k.1 i, fun j hj => by
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simpa [Lasagna.addPair, Pi.single_eq_of_ne hji] using k.2.1 j hj, fun j hj => by
    have h := k.2.2 j hj
    simp only [Lasagna.addPair, Pi.add_apply, Nat.cast_add]
    omega⟩

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

section Theory

variable {R : Type w} [CommRing R] {N : ℕ}

/-- The homomorphism `ρ` is the action of the permutations of equally directed parallels: each acts
by the map of the cobordism of every braid of equally directed parallels that has this permutation,
such braids and their cobordisms existing. -/
def IsParallelAction.InTheory (A : Theory.{v} R N) (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (ρ : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d) : Prop :=
  ∀ σ, (∃ b : CableBraid k, IsParallelAction.KeepsSides b ∧ b.perm = σ) ∧
    ∀ b : CableBraid k, IsParallelAction.KeepsSides b → b.perm = σ →
      (∃ E : Diagram (fun _ : Unit => cable T k) (cable T k), E.IsBraid T b) ∧
      ∀ E : Diagram (fun _ : Unit => cable T k) (cable T k), E.IsBraid T b →
        ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
          DirectSum.of (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)
              (A.evaluate E (fun _ => d) fun _ => v) =
            DirectSum.of (fun p => A.space (cable T k) p) d (ρ σ d v)

/-- The direct sum of the homologies of the cables at the class `α`, of all bidegrees. -/
abbrev cableColimit.Sum (A : Theory.{v} R N) (T : Knot.Tube L) (J : Finset (Fin m))
    (α : Fin m → ℤ) : Type _ :=
  ⨁ q : cableColimit.Index J α × (ℤ × ℤ), A.space (cable T q.1.1) q.2

/-- The class `v` of a cable in this sum. -/
def cableColimit.of (A : Theory.{v} R N) (T : Knot.Tube L) {J : Finset (Fin m)} {α : Fin m → ℤ}
    (k : cableColimit.Index J α) (d : ℤ × ℤ) (v : A.space (cable T k.1) d) :
    cableColimit.Sum A T J α :=
  DirectSum.of (fun q : cableColimit.Index J α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k, d) v

/-- The image of the class `v` under an annulus that is born along a component with a handle, the
class `x` of the unknot being the label of its ball. -/
def cableColimit.annulus (A : Theory.{v} R N) {T : Knot.Tube L} {J : Finset (Fin m)} {α : Fin m → ℤ}
    (k : cableColimit.Index J α) {i : Fin m} (hi : i ∉ J)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
      (cable T (Lasagna.addPair k.1 i)))
    {j : ℤ} (x : A.space roundUnknot (0, j)) {d : ℤ × ℤ} (v : A.space (cable T k.1) d) :
    cableColimit.Sum A T J α :=
  letI := optionOrder Unit
  cableColimit.of A T (k.addPair hi)
    (E.surface.degree N fun b : Option Unit => b.elim (0, j) fun _ => d)
    (A.evaluate E (fun b : Option Unit => b.elim (0, j) fun _ => d) fun b => match b with
      | none => x
      | some () => v)

/-- What the colimit at the class `α` sets to zero: the differences of a class and its images under
the cobordisms of braids of equally directed parallels and under annuli with `N - 1` dots, and the
images under these annuli with fewer dots. -/
def cableColimit.relators (A : Theory.{v} R N) (T : Knot.Tube L) (J : Finset (Fin m))
    (α : Fin m → ℤ) : Set (cableColimit.Sum A T J α) :=
  {r | ∃ (k : cableColimit.Index J α) (b : CableBraid k.1)
      (E : Diagram (fun _ : Unit => cable T k.1) (cable T k.1)) (d : ℤ × ℤ)
      (v : A.space (cable T k.1) d), IsParallelAction.KeepsSides b ∧ E.IsBraid T b ∧
      r = cableColimit.of A T k d v -
        cableColimit.of A T k (E.surface.degree N fun _ => d)
          (A.evaluate E (fun _ => d) fun _ => v)} ∪
    {r | ∃ (k : cableColimit.Index J α) (i : Fin m) (hi : i ∉ J)
      (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
        (cable T (Lasagna.addPair k.1 i))) (d : ℤ × ℤ) (v : A.space (cable T k.1) d),
      E.IsDottedAnnulus T i ∧
      ((∃ x : A.space roundUnknot (0, (N : ℤ) - 1), A.IsDot x ∧
          r = cableColimit.of A T k d v - cableColimit.annulus A k hi E x v) ∨
        ∃ (j : ℤ) (x : A.space roundUnknot (0, j)), j < (N : ℤ) - 1 ∧
          r = cableColimit.annulus A k hi E x v)}

/-- The part of bidegree `p` of the quotient by these relations: a class of bidegree `d` of the
cable `L(k⁺, k⁻)` has the bidegree `d + (0, (1 - N)(|k⁺| + |k⁻|))` there, only parallels of
components with a handle being counted. -/
def cableColimit.part (A : Theory.{v} R N) (T : Knot.Tube L) (J : Finset (Fin m)) (α : Fin m → ℤ)
    (p : ℤ × ℤ) :
    Submodule R (cableColimit.Sum A T J α ⧸ Submodule.span R (cableColimit.relators A T J α)) :=
  Submodule.span R {y | ∃ (k : cableColimit.Index J α) (d : ℤ × ℤ) (v : A.space (cable T k.1) d),
    d + (0, (1 - (N : ℤ)) * ∑ i ∈ Jᶜ, ((k.1.1 i : ℤ) + k.1.2 i)) = p ∧
    y = Submodule.Quotient.mk (cableColimit.of A T k d v)}

end Theory

variable {R : Type} [CommRing R] {N : ℕ}

/-- **The action of the permutations of equally directed parallels** on the `gl_N` homology of the
cable `L(k⁺, k⁻)` is `ρ`: the group `∏ᵢ (S_{k⁺ i} × S_{k⁻ i})` acts by automorphisms of every
bidegree, each permutation by the cobordism of any braid that has it and braids equally directed
parallels only. So `ρ` is the homomorphism through which the cobordisms that braid equally directed
parallels act (`FurtherNotions.isParallelAction_iff`). Over `ℂ` there is exactly one `ρ` for `2 ≤ N`
(`FurtherNotions.existsUnique_isParallelAction_of_two_le`).

See more: hrw-kirby-color-khovanov p.71
Convention: `σ τ` is `τ` followed by `σ`; the two braids of a component lie side by side in the disc; `KhR_N` is any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`; that there is a `ρ` is a theorem. -/
def IsParallelAction (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ))
    (ρ : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d) : Prop :=
  IsParallelAction.InTheory K.1 T k ρ

/-- The **colimit of the cables** of a framed link at the class `α`, a bigraded module.  The
components in `J` are a link `𝓛₁` in the boundary; the handles are attached along the others, and
the colimit is the direct sum of the `gl_N` homologies of `𝓛₁` with the cables `L(k⁺, k⁻)` of the
others with `k⁺ - k⁻ = α`, each moved in quantum degree by `(1 - N)(|k⁺| + |k⁻|)`, modulo
* `v ~ g v` for the cobordisms `g` that braid equally directed parallels,
* `v ~ ψᵢ v` for the annuli with `N - 1` dots born along the components with a handle,
* `ψ v ~ 0` for these annuli with fewer than `N - 1` dots.

For `N = 2`, over a field of characteristic zero, the last relation may be stated inside one cable,
as HRW do: it kills the images of the annuli that cap a pair of opposite parallels off and bear it
anew (`FurtherNotions.exists_cableColimit_equiv_action`).  Together with the first relation it makes
every permutation of the parallels of a component act trivially
(`FurtherNotions.cableColimit.span_braid_union_capCup`).

See more: hrw-kirby-color-khovanov p.71
Convention: for every `N`, as Manolescu and Neithalath, where HRW take `N = 2`; `𝓛₁` is framed by its tube, and its values of `α` are not used; fewer than `N - 1` dots are a class of the unknot of degree `(0, j < N - 1)`; `KhR_N` is any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`. -/
def cableColimit (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    (J : Finset (Fin m)) (α : Fin m → ℤ) : ℤ × ℤ → ModuleCat.{0} R := fun p =>
  ModuleCat.of R (cableColimit.part K.1 T J α p)

end FurtherNotions

end
