import Canon.InfinityCat.Cofinal
import Canon.InfinityCat.TensorColimits

/-!
# Good symmetric monoidal infinity-categories

A symmetric monoidal infinity-category is good if it has small sifted colimits and its tensor
product preserves them.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A map `q : V ⟶ N(Fin_*)` is a *good* symmetric monoidal infinity-category, also called
sifted-complete or `⊗`-sifted cocomplete, if it is a symmetric monoidal infinity-category and
is compatible with `K`-indexed colimits for every small sifted simplicial set `K`: the
underlying infinity-category has colimits of all diagrams indexed by `K`, and the tensor
products preserve them separately in each variable. Here `V` lives in the universe `u + 1`,
and `K` is small if its sets of simplices are small with respect to the universe `u`.

See more: lurie-classification-tft-cobordism-hypothesis p.88 ; lurie-ha p.972 ; ayala-francis-tanaka-stratified p.12
Convention: this is the symmetric monoidal notion of Higher Algebra (Definition 5.5.2.2) and Ayala–Francis–Tanaka (Definition 1.15); Definition 4.1.7 of the paper on field theories is the monoidal one; preservation is asked in each variable separately, which for sifted shapes amounts to joint preservation. -/
structure IsGood {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) : Prop where
  /-- The map is a symmetric monoidal infinity-category. -/
  isSymmetricMonoidal : IsSymmetricMonoidal q
  /-- Small sifted colimits exist and the tensor products preserve them in each variable. -/
  compatible : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
    IsCompatibleWithColimitsOfShape K (𝟙 _) q

end InfinityCat
