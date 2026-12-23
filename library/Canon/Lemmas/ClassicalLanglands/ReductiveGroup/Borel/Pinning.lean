/-
Pinnings from root decompositions.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Radical

/-!
# Pinnings from root decompositions

A maximal torus with a root decomposition gives, for every base of the root datum, a Borel
subgroup with that torus and a pinning whose based root datum is the given one.

## Main results

* `HopfAlgebra.RootDecomposition.toBorelTorus`: the Borel subgroup with its torus and radical.
* `HopfAlgebra.RootDecomposition.toPinning`, with
  `HopfAlgebra.RootDecomposition.hasBasedRootDatum_toPinning`: the pinning.
-/

noncomputable section

open RootPairing Set

universe u v

namespace HopfAlgebra.RootDecomposition

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} [Finite ι] {Y : Type u}
  [AddCommGroup Y] {R : RootDatum ι X Y} [R.IsReduced] (F : RootDecomposition φ R)
  (hT : Minimal (IsOppositeBorelPair.IsTorus k)
    (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)))
  (b : R.Base)

/-- The Borel subgroup of a base with its torus and unipotent radical. -/
def toBorelTorus : BorelTorus k H X where
  borel := F.borelIdeal b
  torus := φ
  radical := F.radicalIdeal b
  torus_surjective := F.surjective
  borel_le_ker_torus := F.borelIdeal_le_ker hT.prop b
  isBorel := F.isBorel b
  isMaximalTorus := hT
  isUnipotentRadical := F.isUnipotentRadical b

open Classical in
/-- The pinning of a base by the root vectors of its simple roots. -/
def toPinning : Pinning k H X where
  __ := F.toBorelTorus hT b
  rootVector α := if h : ∃ i ∈ b.support, R.root i = α then F.rootVec h.choose else 0
  rootVector_mem α := by
    split_ifs with h
    · exact (F.toBorelTorus hT b).mem_weightSpace_iff_forall_lie.2 fun l ↦ by
        exact (F.lie_torus l _).trans (congrArg (fun x ↦ l x • F.rootVec h.choose) h.choose_spec.2)
    · exact zero_mem _
  rootVector_ne_zero_iff α := by
    rw [(show RootDecomposition (F.toBorelTorus hT b).torus R from F).simpleRoots_eq (b := b) rfl]
    constructor
    · intro h
      split_ifs at h with h'
      · exact ⟨_, h'.choose_spec.1, h'.choose_spec.2⟩
      · exact absurd rfl h
    · rintro ⟨i, hi, rfl⟩
      rw [dif_pos ⟨i, hi, rfl⟩]
      exact F.rootVec_ne_zero _

/-- The pinning of a base has that based root datum. -/
theorem hasBasedRootDatum_toPinning : (F.toPinning hT b).HasBasedRootDatum R b :=
  (show RootDecomposition (F.toBorelTorus hT b).torus R from F).hasBasedRootDatum rfl

end HopfAlgebra.RootDecomposition
