/-
Monoidal homomorphism data on the chaotic bicategory of a monoid, with arbitrary 1-cells, and the
letters that make the 1-cells of such data visible in a free monoid.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.Lemmas.Bicategory.ChaoticSymmetric

/-!
# Monoidal homomorphism data on the chaotic bicategory of a monoid

In the bicategory `MonoidalSingleObj (ChaoticMonoid M)` of a monoid `M` (one object, the elements
of `M` as 1-cells, exactly one 2-cell between any two 1-cells) every equation between 2-cells
holds, so monoidal homomorphism data are given by their 1-cells alone, with no condition: a
function `h : M → M`, the homomorphism on 1-cells, which need not be multiplicative, and elements
`c`, `i`, the components of `χ` and `ι`. For a free monoid a composite 1-cell is the word of its
factors, in order, so that a path of 1-cells can be read off.

* `ChaoticSymmetric.unitOf t a l r`: the unit with left unitor of component `l` and right unitor
  `X → X ⊗ 1` of component `r`, over the tensor `t` with associator of component `a`.
* `ChaoticSymmetric.mapOf h`: the homomorphism with the function `h` on 1-cells.
* `ChaoticSymmetric.homDataOf h c i`: the monoidal homomorphism data on `mapOf h` with `χ` of
  component `c` and `ι` of component `i`.
* `ChaoticSymmetric.Letter`: letters for these 1-cells; `ChaoticSymmetric.wordHomData`: the data
  in the free monoid on them in which every 1-cell is its own letter, `H` puts the letter `F`
  before a word and the two tensor products put `T`, `T'` between their factors.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ChaoticSymmetric

variable {M : Type} [Monoid M]

/-- The unit of the chaotic bicategory over the tensor `t` with associator component `a`, with
left unitor `1 ⊗ X → X` of component `l` and right unitor of component `1` whose adjoint inverse
`X → X ⊗ 1` has component `r`. -/
def unitOf (t : M → M → M) (a l r : M) : TensorUnit (assoc t a) :=
  ⟨MonoidalSingleObj.star _, equiv _ _ (fun _ => cell l) (fun _ => cell 1),
    equiv _ _ (fun _ => cell 1) (fun _ => cell r)⟩

/-- The homomorphism of the chaotic bicategory with a given function on 1-cells. -/
def mapOf (h : M → M) :
    MonoidalSingleObj (ChaoticMonoid M) ⥤ᵖ MonoidalSingleObj (ChaoticMonoid M) where
  obj _ := MonoidalSingleObj.star _
  map f := cell (h (elt f))
  map₂ _ := (twoCellIso _ _).hom
  mapId _ := twoCellIso _ _
  mapComp _ _ := twoCellIso _ _
  map₂_id _ := twoCell_eq _ _
  map₂_comp _ _ := twoCell_eq _ _
  map₂_whisker_left _ _ _ _ := twoCell_eq _ _
  map₂_whisker_right _ _ := twoCell_eq _ _
  map₂_associator _ _ _ := twoCell_eq _ _
  map₂_left_unitor _ := twoCell_eq _ _
  map₂_right_unitor _ := twoCell_eq _ _

/-- Monoidal homomorphism data on `mapOf h` between two structures of the chaotic bicategory,
with `χ` of component `c` and `ι` of component `i`: the 2-cells `ω`, `γ`, `δ` are the only ones
there are. -/
def homDataOf (h : M → M) (c i : M) (t : M → M → M) (a l r : M) (t' : M → M → M) (a' l' r' : M) :
    MonoidalHomomorphismData (unitOf t a l r) (unitOf t' a' l' r') where
  toPseudofunctor := mapOf h
  χ := equiv _ _ (fun _ => cell c) (fun _ => cell 1)
  ι :=
    { hom := cell i
      inv := cell 1
      unit := twoCellIso _ _
      counit := twoCellIso _ _
      left_triangle := Iso.ext (twoCell_eq _ _) }
  ω _ _ _ := twoCellIso _ _
  ω_naturality _ _ _ := twoCell_eq _ _
  γ _ := twoCellIso _ _
  γ_naturality _ := twoCell_eq _ _
  δ _ := twoCellIso _ _
  δ_naturality _ := twoCell_eq _ _

/-- Letters for the 1-cells of monoidal homomorphism data: the components `chi` of `χ` and
`iota` of `ι`, the mark `F` of an application of the homomorphism, the associators `a`, `a'`, the
left unitors `l`, `l'` and the right unitors `r`, `r'` (from `X` to `X ⊗ 1`) of the source and of
the target, and the marks `T`, `T'` of their tensor products. -/
inductive Letter
  | chi | iota | F | a | a' | l | l' | r | r' | T | T'
  deriving DecidableEq

open Letter in
/-- The monoidal homomorphism data in the chaotic bicategory of the free monoid on `Letter` in
which every structure 1-cell is its own letter: the homomorphism sends the word `w` to `F w`, the
tensor product of the source sends `(u, v)` to `u T v` and that of the target to `u T' v`. -/
def wordHomData :
    MonoidalHomomorphismData
      (unitOf (fun u v => u * FreeMonoid.of T * v) (FreeMonoid.of a) (FreeMonoid.of l)
        (FreeMonoid.of r))
      (unitOf (fun u v => u * FreeMonoid.of T' * v) (FreeMonoid.of a') (FreeMonoid.of l')
        (FreeMonoid.of r')) :=
  homDataOf (fun w => FreeMonoid.of F * w) (FreeMonoid.of chi) (FreeMonoid.of iota) _ _ _ _ _ _ _ _

end CategoryTheory.Bicategory.ChaoticSymmetric
