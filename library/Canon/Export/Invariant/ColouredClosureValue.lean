import Canon.ReshetikhinTuraev.Invariant

/-!
# The value of a braid closure coloured strand by strand

For a family `J` of objects with a direct sum and a colouring `g` of the strands of a braid `β`,
the value of the coloured closure is the trace of `β` acting on the tensor power of the direct
sum, cut down at the position `p` to the summand `J (g p)`, read as a scalar.

## Main definition

* `Export.colouredClosureValue`: this scalar.
-/

noncomputable section

universe w v u

namespace Export

open CategoryTheory MonoidalCategory Limits

/-- The Reshetikhin–Turaev value of the closure of the braid `β`, blackboard framed, its strand
`p` coloured by `J (g p)`: the trace with respect to `θ` of the action of `β` on the tensor power
of `⨁ J`, cut down at each position `p` to the summand `J (g p)`, as a scalar.

See more: standard textbooks
Convention: a positive crossing is the braiding; the source's case is a ribbon `θ` and a colouring constant on each component of the closure (any, if `β` is pure), the same trace being taken for all data; the value is `0` when the trace is no unique multiple of the unit's identity, never so when `End 𝟙 = k`. -/
def colouredClosureValue (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    (θ : 𝟭 C ≅ 𝟭 C) {ι : Type*} (J : ι → C) [HasBiproduct J] {n : ℕ}
    (β : Braid.BraidGroup n) (g : Fin n → ι) : k :=
  TensorCat.endScalar k (TensorCat.ribbonTrace θ
    (ReshetikhinTuraev.braidClosureValue.tensorPowMap n
        (fun p => biproduct.π J (g p) ≫ biproduct.ι J (g p)) ≫
      (BraidRep.rep (⨁ J) n β).hom))

end Export
