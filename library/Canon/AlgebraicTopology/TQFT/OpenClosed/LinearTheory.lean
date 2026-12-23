/-
Ungraded open-closed topological field theories over a field.
-/
import Canon.Bordism.OpenClosed.RestrictedTQFT
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Topological field theories on open-closed surfaces

A topological field theory with a set `Λ` of D-branes and a ground field `k` is a symmetric
monoidal functor to `k`-vector spaces, with invertible structure maps, on the `k`-linear category
whose morphisms are combinations of compact oriented open-closed surfaces up to diffeomorphism.
No component of a surface is asked to have an incoming boundary.

## Main definition

* `OpenClosedLinearTFT k Λ`: such a theory, given on the classes of surfaces.

## Implementation notes

Objects are finite lists of sectors: `none` for a circle, `some (a, b)` for an interval from the
brane `a` to the brane `b`.  The space of a list is the tensor product of the spaces of its
sectors, so the structure maps are the canonical isomorphisms and the unit of the target is the
space of the empty list.  A linear functor on combinations of surfaces is the same as its values
on single surfaces.
-/

open Set TensorProduct OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

universe u v w

/-- A topological field theory on open-closed surfaces with D-branes in `Λ`, over the field `k`.

It has a vector space for the circle and for every interval with branes at its two ends, and a
linear map for every surface with enumerated incoming and outgoing boundaries.  The map depends
only on the surface up to diffeomorphism, turns sewing into composition, disjoint union into
tensor product, identity surfaces into identities and a new order of the boundaries into the
same order of the tensor factors.

See more: costello-tcft-calabi-yau p.10
See more: costello-tcft-calabi-yau p.10
Convention: objects are lists of sectors, a linear functor is given on classes of single surfaces, whose combinations are the morphisms; the strong monoidal structure is the canonical one of tensor products over lists; surfaces are oriented, boundaries up to oriented diffeomorphism, and may lack incoming ones. -/
structure OpenClosedLinearTFT (k : Type v) [Field k] (Λ : Type w) where
  /-- The space of a sector. -/
  H : Option (Λ × Λ) → Type v
  [addCommGroup : ∀ s, AddCommGroup (H s)]
  [module : ∀ s, Module k (H s)]
  /-- The linear map of a surface. -/
  map : ∀ {m n : ℕ} {a : Fin m → Option (Λ × Λ)} {b : Fin n → Option (Λ × Λ)}
    (S : OpenClosedBorderedSurface.{u} Λ) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
    IsEnumeration S a b inc out → ((⨂[k] i, H (a i)) →ₗ[k] ⨂[k] j, H (b j))
  /-- Diffeomorphic surfaces have the same map. -/
  map_congr {m n : ℕ} {a : Fin m → Option (Λ × Λ)} {b : Fin n → Option (Λ × Λ)}
    {S S' : OpenClosedBorderedSurface.{u} Λ} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    {inc' : Fin m → Fin S'.n} {out' : Fin n → Fin S'.n}
    (h : IsEnumeration S a b inc out) (h' : IsEnumeration S' a b inc' out') :
    IsEquivalent S S' inc out inc' out' → map S h = map S' h'
  /-- Sewing goes to composition. -/
  map_sewing {m n p : ℕ} {a : Fin m → Option (Λ × Λ)} {b : Fin n → Option (Λ × Λ)}
    {c : Fin p → Option (Λ × Λ)} {S₁ S₂ S : OpenClosedBorderedSurface.{u} Λ}
    {inc₁ : Fin m → Fin S₁.n} {out₁ : Fin n → Fin S₁.n} {inc₂ : Fin n → Fin S₂.n}
    {out₂ : Fin p → Fin S₂.n} {inc : Fin m → Fin S.n} {out : Fin p → Fin S.n}
    (h₁ : IsEnumeration S₁ a b inc₁ out₁) (h₂ : IsEnumeration S₂ b c inc₂ out₂)
    (h : IsEnumeration S a c inc out) :
    IsSewing S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out → map S h = map S₂ h₂ ∘ₗ map S₁ h₁
  /-- Identity surfaces go to identities. -/
  map_identity {m : ℕ} {a : Fin m → Option (Λ × Λ)} {S : OpenClosedBorderedSurface.{u} Λ}
    {inc out : Fin m → Fin S.n} (h : IsEnumeration S a a inc out) :
    IsIdentity S a inc out → map S h = LinearMap.id
  /-- A new order of the incoming boundaries permutes the tensor factors. -/
  map_reorder_in {m n : ℕ} {a : Fin m → Option (Λ × Λ)} {b : Fin n → Option (Λ × Λ)}
    {S : OpenClosedBorderedSurface.{u} Λ} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    (σ : Equiv.Perm (Fin m)) (h : IsEnumeration S a b inc out)
    (h' : IsEnumeration S (fun i => a (σ i)) b (fun i => inc (σ i)) out) :
    map S h' ∘ₗ (PiTensorProduct.reindex k (fun i => H (a i)) σ.symm).toLinearMap = map S h
  /-- A new order of the outgoing boundaries permutes the tensor factors. -/
  map_reorder_out {m n : ℕ} {a : Fin m → Option (Λ × Λ)} {b : Fin n → Option (Λ × Λ)}
    {S : OpenClosedBorderedSurface.{u} Λ} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    (τ : Equiv.Perm (Fin n)) (h : IsEnumeration S a b inc out)
    (h' : IsEnumeration S a (fun j => b (τ j)) inc fun j => out (τ j)) :
    map S h' = (PiTensorProduct.reindex k (fun j => H (b j)) τ.symm).toLinearMap ∘ₗ map S h
  /-- Disjoint union goes to the tensor product. -/
  map_union {m₁ n₁ m₂ n₂ : ℕ} {a₁ : Fin m₁ → Option (Λ × Λ)} {b₁ : Fin n₁ → Option (Λ × Λ)}
    {a₂ : Fin m₂ → Option (Λ × Λ)} {b₂ : Fin n₂ → Option (Λ × Λ)}
    {S₁ S₂ S : OpenClosedBorderedSurface.{u} Λ}
    {inc₁ : Fin m₁ → Fin S₁.n} {out₁ : Fin n₁ → Fin S₁.n} {inc₂ : Fin m₂ → Fin S₂.n}
    {out₂ : Fin n₂ → Fin S₂.n} {inc : Fin (m₁ + m₂) → Fin S.n}
    {out : Fin (n₁ + n₂) → Fin S.n}
    (h₁ : IsEnumeration S₁ a₁ b₁ inc₁ out₁) (h₂ : IsEnumeration S₂ a₂ b₂ inc₂ out₂)
    (h : IsEnumeration S (fun i => Sum.elim a₁ a₂ (finSumFinEquiv.symm i))
      (fun j => Sum.elim b₁ b₂ (finSumFinEquiv.symm j)) inc out) :
    IsFreeUnion S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out →
      map S h ∘ₗ (PiTensorProduct.reindex k (fun i => H (Sum.elim a₁ a₂ i))
          finSumFinEquiv).toLinearMap ∘ₗ
        (PiTensorProduct.tmulEquivDep k fun i => H (Sum.elim a₁ a₂ i)).toLinearMap =
      (PiTensorProduct.reindex k (fun j => H (Sum.elim b₁ b₂ j)) finSumFinEquiv).toLinearMap ∘ₗ
        (PiTensorProduct.tmulEquivDep k fun j => H (Sum.elim b₁ b₂ j)).toLinearMap ∘ₗ
          TensorProduct.map (map S₁ h₁) (map S₂ h₂)

namespace OpenClosedLinearTFT

variable {k : Type v} [Field k] {Λ : Type w} (T : OpenClosedLinearTFT.{u} k Λ)

instance (s : Option (Λ × Λ)) : AddCommGroup (T.H s) := T.addCommGroup s

instance (s : Option (Λ × Λ)) : Module k (T.H s) := T.module s

end OpenClosedLinearTFT
