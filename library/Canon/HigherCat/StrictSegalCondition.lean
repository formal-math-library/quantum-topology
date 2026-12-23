import Canon.HigherCat.NUple
import Canon.HigherCat.WeakEquivalence

/-!
# The strict Segal condition

For a simplicial space `Z` and `k > 0` the `k`-th Segal map sends the level `Z_k` to the ordinary
fibre product `Z_1 ×_{Z_0} ⋯ ×_{Z_0} Z_1` of `k` copies of `Z_1`, by restricting a `k`-simplex to
its `k` successive edges. The Segal condition asks that the corresponding maps into the homotopy
fibre products be weak homotopy equivalences; the strict Segal condition asks this of the Segal
maps themselves. For an n-uple simplicial space the condition is imposed in the first direction,
for all values of the other indices.

## Main definitions

* `HigherCat.spineSpace Z k`: the ordinary fibre product of `k` copies of `Z_1` over `Z_0`.
* `HigherCat.strictSegalMap Z k`: the `k`-th Segal map of `Z`.
* `HigherCat.SatisfiesStrictSegalCondition X`: the strict Segal condition.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable (Z : SimplicialObject SSet.{u})

/-- The ordinary fibre product `Z_1 ×_{Z_0} ⋯ ×_{Z_0} Z_1` of `k` copies of the level `Z_1` of a
simplicial space `Z` over the level `Z_0`. Its `m`-simplices are the chains of `k` composable
`m`-simplices of `Z_1`: the families `a_0, …, a_{k-1}` in which the target of each member, its
image under the face map `d_0 : Z_1 ⟶ Z_0`, is the source of the next one, its image under the
face map `d_1`. Without factors, for `k = 0`, it is a point. -/
def spineSpace (k : ℕ) : SSet.{u} where
  obj m := {a : Fin k → (Z _⦋1⦌).obj m //
    ∀ i j : Fin k, i.val + 1 = j.val → (Z.δ 0).app m (a i) = (Z.δ 1).app m (a j)}
  map {m m'} f := ↾fun a => ⟨fun i => (Z _⦋1⦌).map f (a.1 i), fun i j h => by
    show (Z.δ 0).app m' ((Z _⦋1⦌).map f (a.1 i)) = (Z.δ 1).app m' ((Z _⦋1⦌).map f (a.1 j))
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, a.2 i j h]⟩

/-- The `k`-th Segal map of a simplicial space `Z`, from the level `Z_k` to the ordinary fibre
product of `k` copies of `Z_1` over `Z_0`: a simplex of `Z_k` goes to the chain of its
restrictions to the successive edges `{i, i + 1}` of the `k`-simplex. -/
def strictSegalMap (k : ℕ) : Z _⦋k⦌ ⟶ spineSpace Z k where
  app m := ↾fun x => ⟨fun i => (Z.map (SimplexCategory.mkOfSucc i).op).app m x, fun i j h => by
    show (Z.map (SimplexCategory.mkOfSucc i).op ≫ Z.δ 0).app m x =
      (Z.map (SimplexCategory.mkOfSucc j).op ≫ Z.δ 1).app m x
    rw [SimplicialObject.δ_def, SimplicialObject.δ_def, ← Z.map_comp, ← Z.map_comp, ← op_comp,
      ← op_comp, SimplexCategory.δ_zero_mkOfSucc, SimplexCategory.δ_one_mkOfSucc,
      show i.succ = j.castSucc from Fin.ext (by simpa using h)]⟩
  naturality m m' f := by
    ext x
    exact Subtype.ext (funext fun i =>
      NatTrans.naturality_apply (Z.map (SimplexCategory.mkOfSucc i).op) f x)

/-- An n-uple simplicial space `X` with `n ≥ 1`, regarded as a simplicial object `X_•` in
(n-1)-uple simplicial spaces through its first index, satisfies the strict Segal condition when
for every `k > 0` the `k`-th Segal map, from `X_k` to the ordinary fibre product
`X_1 ×_{X_0} ⋯ ×_{X_0} X_1` of `k` copies of `X_1`, is a levelwise weak homotopy equivalence:
for all values `j` of the other indices, the `k`-th Segal map of the simplicial space
`X_{•, j}` is a weak homotopy equivalence. The fibre products are ordinary ones, formed
levelwise, where the Segal condition has homotopy fibre products.

See more: schommer-pries-invertible-tft p.33
Convention: a space is a simplicial set, not required to be a Kan complex, and a weak homotopy equivalence is a weak equivalence of the Kan–Quillen model structure; the number of directions is written `n + 1`, and the entry of `j` at the first index is not used. -/
def SatisfiesStrictSegalCondition {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ j : Fin (n + 1) → SimplexCategory,
    IsWeakEquivalence (strictSegalMap (X.slice 0 j) k)

end HigherCat
