import Canon.Lemmas.Homfly.SkeinAlgebra
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The tower of HOMFLY skein algebras and its inductive limit

Adding straight strands after the last strand of a braid gives algebra maps
`Homfly.SkeinAlgebra.incl` from the skein algebra on `m` strands to the skein algebra on `n ≥ m`
strands.  The inductive limit of the tower is Mathlib's direct limit of the resulting directed
system of algebras; `Homfly.SkeinLimit` and `Homfly.SkeinAlgebra.toSkeinLimit` are short names
for it and for its canonical maps.
-/

namespace Homfly

namespace SkeinAlgebra

variable {K : Type*} [Field K] (t x : K)

/-- The map from the skein algebra on `m` strands to the skein algebra on `n ≥ m` strands that
places `n - m` straight strands after the last strand of every braid: the algebra map sending
the class of the Artin generator `σ i` of `B_m` to the class of the generator `σ i` of `B_n`
with the same index.  For `t ≠ 0` it is injective; for `t = 0` and `x ≠ 0`, where the algebras on
two or more strands are zero, the map from one strand to two is not.

Convention: the new strands come after the last strand, so every generator keeps its index; the sources write this map as an inclusion.

See more: andersen-ueno-rt-from-cft p.15 -/
noncomputable def incl {m n : ℕ} (h : m ≤ n) : SkeinAlgebra K t x m →ₐ[K] SkeinAlgebra K t x n :=
  lift t x
    ((ofBraid t x).comp (Braid.BraidGroup.lift
      (fun i : Fin (m - 1) => Braid.BraidGroup.σ (Fin.castLE (Nat.sub_le_sub_right h 1) i))
      (fun _ _ hij => Braid.BraidGroup.σ_comm hij) (fun _ _ hij => Braid.BraidGroup.σ_braid hij)))
    (fun i => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_inv, Braid.BraidGroup.lift_σ]
      exact ofBraid_skein t x _)

instance instDirectedSystem :
    DirectedSystem (SkeinAlgebra K t x) (fun _ _ h => ⇑(incl t x h)) where
  map_self n y := by
    have : incl t x (le_refl n) = AlgHom.id K _ :=
      algHom_ext t x fun i => by simp [incl, lift_ofBraid]
    rw [this]
    rfl
  map_map k j i hij hjk y := by
    have : (incl t x hjk).comp (incl t x hij) = incl t x (hij.trans hjk) :=
      algHom_ext t x fun i => by simp [incl, lift_ofBraid]
    exact congrArg (fun f => f y) this

end SkeinAlgebra

/-- The inductive limit of the tower of skein algebras along the maps
`Homfly.SkeinAlgebra.incl` that add strands, as Mathlib's direct limit of a directed system of
algebras; it is a ring and a `K`-algebra.  The tower is indexed from `k = 0` strands; the
algebras on zero and on one strand are both the ground field. -/
abbrev SkeinLimit (K : Type*) [Field K] (t x : K) : Type _ :=
  DirectLimit (SkeinAlgebra K t x) (fun _ _ h => SkeinAlgebra.incl t x h)

namespace SkeinAlgebra

variable {K : Type*} [Field K] (t x : K)

/-- The canonical algebra map from the skein algebra on `n` strands to the inductive limit of
the tower. -/
noncomputable def toSkeinLimit (n : ℕ) : SkeinAlgebra K t x n →ₐ[K] SkeinLimit K t x :=
  DirectLimit.Algebra.of (SkeinAlgebra K t x) (fun _ _ h => incl t x h) n

end SkeinAlgebra

end Homfly
