import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology

namespace Field

variable (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks]

/-- The *absolute Galois group* `G_K = Gal(K^s/K)` of a field `K`, computed in a chosen separable
closure `K^s` of `K` (the hypothesis `IsSepClosure K Ks`: `Ks` is separably closed and separable
over `K`): the group of `K`-automorphisms of `K^s`, with the Krull topology (Mathlib's instance
`krullTopology`), under which it is profinite, `G_K = lim←_L Gal(L/K)` over the finite Galois
extensions `L` of `K` inside `K^s`. The source's standing assumption that `K` is a local field
plays no role in the definition, which is stated for every field.
The instance `[IsSepClosure K Ks]` is not read by the body, which is `Ks ≃ₐ[K] Ks` whatever the
instance. It is the standing context of the notion: the name is available only for a separable
closure, and a statement about `G_K` holds because of that hypothesis, which it has through this
binder.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.3.2, unnumbered prose, p. 190.
Catalogue: nt-def-absolute-galois-group-2. -/
abbrev absoluteGaloisGroupOf [IsSepClosure K Ks] : Type _ :=
  Ks ≃ₐ[K] Ks

end Field
