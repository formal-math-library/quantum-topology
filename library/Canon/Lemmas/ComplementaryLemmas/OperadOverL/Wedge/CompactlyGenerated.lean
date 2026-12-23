import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Wedge.Formula

/-!
# The free-algebra monad on spectra of compactly generated spaces

On a spectrum `X` of compactly generated spaces the free-algebra monad of an operad `C` over the
linear isometries operad has the value `⋁ C(n) ⋉ X^(n) / Σₙ` of the usual formula.

## Main statements

* `ComplementaryLemmas.OperadMonad.existsUnique_wedge`: the universal property of the wedge.
-/

universe u

open CategoryTheory CoordinateFree

namespace ComplementaryLemmas.OperadMonad

/-- **The free-algebra monad is given by `TX = ⋁ C(n) ⋉ X^(n) / Σₙ`** on a spectrum `X` of compactly
generated spaces: a sequence of maps `gₙ` from the twisted half-smash products `C(n) ⋉ X^(n)` to a
spectrum `Y` that are invariant under the symmetric groups is given by exactly one map of spectra
`TX → Y`. -/
theorem existsUnique_wedge {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {C : OperadOverL.{u, u} U} (T : OperadMonad.{u, u, u} C)
    (X : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U))
    [∀ V, UCompactlyGeneratedSpace.{u} (X.obj.space V)]
    {Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
    (g : ∀ n, SmashFamily (C.aug n) (fun _ => X.obj) Y.obj)
    (hg : ∀ {n : ℕ} (c : C.ops n) (σ : Equiv.Perm (Fin n))
      (V : Fin n → (IndexingSet.univ : IndexingSet U)) W h h' (x : ∀ i, X.obj.space (V i)),
        (g n).map (C.act c σ) (fun i => V (σ i)) W h' (fun i => x (σ i)) = (g n).map c V W h x) :
    ∃! φ : T.toMonad.obj X ⟶ Y, ∀ {n : ℕ} (c : C.ops n)
      (V : Fin n → (IndexingSet.univ : IndexingSet U)) W h (x : ∀ i, X.obj.space (V i)),
        φ.hom.map W (((T.action X).family n).map c V W h fun i =>
          (T.toMonad.η.app X).hom.map (V i) (x i)) = (g n).map c V W h x :=
  Wedge.existsUnique_freeAlgebra T FunctionSpectrum.isTested_of_compactlyGenerated hg

end ComplementaryLemmas.OperadMonad
