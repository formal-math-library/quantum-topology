import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare
import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
import Canon.InfinityCat.FullSubcomplex

/-!
# Spectra as the limit of the tower of loop functors

For a pointed ∞-category `C` with finite limits, the loop functor is a section of the trivial
fibration "lower right corner" `M_Ω ⟶ C` followed by the upper left corner, `M_Ω` being the
∞-category of loop squares.  So the tower of loop functors `⋯ ⟶ C ⟶ C ⟶ C` has as a homotopy
limit the strict limit of the iterated fibre products of `M_Ω` over `C`: the ∞-category of
sequences of loop squares, each starting at the corner where the previous one ends.  Such a
sequence is the same as a diagram in `C` on the staircase, the union in the nerve of `ℕ × ℕ` of
the squares `[n, n + 1] × [n, n + 1]`, any two of which meet at most in a vertex.

## Main definitions

* `InfinityFoundations.spectra.objects C`: the sequences of loop squares of `C`, for pointed `C`
  with finite limits the limit of the tower of loop functors.
* `InfinityFoundations.spectra`: the ∞-category `Sp` of spectra, the case of pointed spaces.
* `InfinityFoundations.omegaInfinity`: `Ω^∞`, from spectra to spaces.
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityFoundations

/-- The staircase: the simplices of the nerve of `ℕ × ℕ` whose vertices all lie in one square
`[n, n + 1] × [n, n + 1]` on the diagonal. -/
def staircase : (nerve (ULift.{u} (ℕ × ℕ))).Subcomplex where
  obj m := {σ | ∃ n : ℕ, ∀ i : Fin (m.unop.len + 1),
    n ≤ (σ.obj i).down.1 ∧ (σ.obj i).down.1 ≤ n + 1 ∧
      n ≤ (σ.obj i).down.2 ∧ (σ.obj i).down.2 ≤ n + 1}
  map {_ _} f _ := fun ⟨n, hn⟩ ↦ ⟨n, fun i ↦ hn (f.unop.toOrderHom i)⟩

/-- The vertex `(n, n)` of the staircase. -/
def staircaseVertex (n : ℕ) : (staircase.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨nerveEquiv.symm ⟨(n, n)⟩,
    n, fun _ ↦ ⟨le_rfl, Nat.le_succ n, le_rfl, Nat.le_succ n⟩⟩

/-- The `n`-th square of the staircase: the corner `(i, j)` goes to `(n + i, n + j)`. -/
def staircaseSquare (n : ℕ) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (staircase.{u} : SSet.{u}) where
  app m := ↾fun s ↦
    ⟨Monotone.functor
      (f := fun i : Fin (m.unop.len + 1) ↦ ULift.up.{u}
        (n + ((SSet.stdSimplex.objEquiv s.1).toOrderHom i).val,
          n + ((SSet.stdSimplex.objEquiv s.2).toOrderHom i).val))
      (fun _ _ h ↦ ⟨Nat.add_le_add_left ((SSet.stdSimplex.objEquiv s.1).toOrderHom.monotone h) n,
        Nat.add_le_add_left ((SSet.stdSimplex.objEquiv s.2).toOrderHom.monotone h) n⟩),
      n, fun i ↦ ⟨Nat.le_add_right _ _,
        Nat.add_le_add_left (Nat.lt_succ_iff.1 ((SSet.stdSimplex.objEquiv s.1).toOrderHom i).2) n,
        Nat.le_add_right _ _,
        Nat.add_le_add_left (Nat.lt_succ_iff.1 ((SSet.stdSimplex.objEquiv s.2).toOrderHom i).2) n⟩⟩
  naturality _ _ _ := rfl

/-- The diagrams in `C` on the staircase whose restriction to each square `[n, n + 1] × [n, n + 1]`
is a loop square, a pullback with zero objects at `(n + 1, n)` and `(n, n + 1)`.  For a pointed
∞-category with finite limits this is the limit of the tower `⋯ ⟶ C ⟶ C ⟶ C` of loop functors
(Higher Algebra, Proposition 1.4.2.24): the term `n` is the value at `(n, n)`, and the square `n`
says that it is the loop object of the term `n + 1`. -/
def spectra.objects (C : SSet.{u}) :
    ((ihom (staircase.{u} : SSet.{u})).obj C).Subcomplex :=
  InfinityCat.fullSubcomplex _ {F | ∀ n : ℕ,
    ((MonoidalClosed.pre (staircaseSquare.{u} n)).app C).app _ F ∈
      (loopDiagrams C).obj (op ⦋0⦌)}

/-- The last term of the tower: the value at `(0, 0)` of an object of `spectra.objects C`. -/
def spectrumObjectsOmegaInfinity (C : SSet.{u}) : (spectra.objects C : SSet.{u}) ⟶ C :=
  (spectra.objects C).ι ≫ CartesianMonoidalCategory.lift (SSet.const (staircaseVertex 0)) (𝟙 _) ≫
    (ihom.ev _).app C

/-- The ∞-category `Sp` of spectra: the limit of the tower of loop functors of the ∞-category of
pointed small spaces. It is equivalent to the ∞-category of reduced excisive functors from pointed
finite spaces to spaces, compatibly with `Ω^∞`
(`InfinityFoundations.exists_isEquivalence_spectra_excSpectrumObjects`).

See more: lurie-ha p.150 ; lurie-ha p.147
Convention: spaces are `w`-small, so `Sp` lies in the universe `w + 1`; the homotopy limit of the tower is the strict limit of the equivalent tower of iterated fibre products of loop squares of pointed spaces, so that no loop functor is chosen: a spectrum is a diagram on the staircase made of loop squares. -/
def spectra : SSet.{w + 1} :=
  (spectra.objects (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) :
    SSet.{w + 1})

/-- `Ω^∞ : Sp ⟶ Spaces`: the value at `(0, 0)`, the last term of the tower, followed by the
functor that forgets the base point. For spectra as reduced excisive functors on pointed finite
spaces it is the value at the pointed sphere of dimension zero
(`InfinityFoundations.exists_isEquivalence_spectra_excSpectrumObjects`).

See more: lurie-ha p.156 ; lurie-ha p.157
Convention: it ends in unpointed spaces. -/
def omegaInfinity : spectra.{w} ⟶ infinityCategoryOfSpaces.{w} :=
  spectrumObjectsOmegaInfinity (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) ≫
    pointedObjectCategory.forget infinityCategoryOfSpaces.{w}

end InfinityFoundations
