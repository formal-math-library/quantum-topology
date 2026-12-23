import Canon.AlgebraicTopology.Chromatic.Filtration
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Topology.Category.TopCat.OpenNhds
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Sheaves.Presheaf

universe w v u

open CategoryTheory Limits TopologicalSpace Opposite

section Remainder

variable (X : Type u) [TopologicalSpace X]

/-- The *remainder* (growth) `∂βX = βX \ ι(X)` of the Stone–Čech compactification, the
complement of the image of `ι : X → βX`. For discrete `X` its points are the non-principal
ultrafilters on `X`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §6.3, unnumbered.
Catalogue: ht-def-remainder-of-the-stone-ech-compactification. -/
def stoneCechRemainder : Set (StoneCech X) :=
  (Set.range (stoneCechUnit : X → StoneCech X))ᶜ

end Remainder

namespace TopCat

variable {C : Type u} [Category.{v} C]

/-- The *naive completion* `F̂` of a presheaf `F` on `X` to the Stone–Čech compactification: the
composite `Open(βX)ᵒᵖ → Open(X)ᵒᵖ → C` of the inverse image `V ↦ ι⁻¹ V` along `ι : X → βX` with
`F`, i.e. the pushforward `ι_* F`. So `F̂(V) = F(ι⁻¹ V)`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §6.3, unnumbered; formula (6.19).
Catalogue: ht-con-naive-completion-of-a-presheaf-to-the-stone-ech-compactifica. -/
def Presheaf.naiveCompletion {X : TopCat.{w}} (F : X.Presheaf C) :
    (TopCat.of (StoneCech X)).Presheaf C :=
  (Presheaf.pushforward C (TopCat.ofHom ⟨stoneCechUnit, continuous_stoneCechUnit⟩)).obj F

/-- The presheaf of categories `U ↦ ∏_{x ∈ U} D x` on `X`: its sections over `U` are families of
objects (and morphisms) of the fibres `D x`, `x ∈ U`, and restriction is projection. It is the
presheaf of sections of the bundle `⊔_x D x` over `X`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §6.3, unnumbered.
Catalogue: ht-con-compactified-bundle-of-k-n-local-categories-over-the-primes. -/
def presheafToCat (X : TopCat.{w}) (D : X → Cat.{v, u}) : X.Presheaf Cat.{max w v, max w u} where
  obj U := Cat.of (∀ x : U.unop, D x)
  map {U V} i := (Functor.pi' fun x : V.unop => Pi.eval (fun y : U.unop => D y) (i.unop x)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

end TopCat

namespace CategoryTheory

section MoravaLocal

/-- The set of primes, with its discrete topology. -/
local notation "𝒫" => Subtype Nat.Prime

/-- `βP`, the Stone–Čech compactification of the discrete set `P` of primes, as an object of
`TopCat`. -/
local notation "β𝒫" => TopCat.of (StoneCech 𝒫)

variable (C : 𝒫 → Type u) [∀ p, Category.{v} (C p)] [∀ p, Preadditive (C p)]
  [∀ p, HasShift (C p) ℤ] [∀ p, MonoidalCategory (C p)] (K : ∀ p, C p)

/-- The *compactified bundle of `K(n)`-local categories over the primes*: the naive completion to
`βP` of the presheaf `A ↦ ∏_{p ∈ A} Sp_{K(n)}` on the discrete set `P` of primes, for a fixed
height `n`. Its sections over `V ⊆ βP` are `∏_{p ∈ ι⁻¹ V} Sp_{K(n)}`. Here `C p` is the `p`-local
stable homotopy category, `K p` the height-`n` Morava K-theory at `p`, and `Sp_{K(n)}` the full
subcategory `isKLocal (K p)` of `K p`-local objects.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §6.3, unnumbered.
Catalogue: ht-con-compactified-bundle-of-k-n-local-categories-over-the-primes. -/
def moravaLocalBundle : (β𝒫).Presheaf Cat.{v, u} :=
  (TopCat.presheafToCat (TopCat.of 𝒫) fun p => Cat.of (isKLocal (K p)).FullSubcategory)
    |>.naiveCompletion

/-- The *ultraproduct* `∏_U Sp_{K(n)}` of the `K(n)`-local categories at `U ∈ βP`: the stalk of
the compactified bundle `moravaLocalBundle C K` at `U`, the colimit in `Cat` of its sections over
the open neighbourhoods of `U`. This is `colim_{A ∈ U} ∏_{p ∈ A} Sp_{K(n)}` by (6.19). At a
principal ultrafilter `ι p` it is `Sp_{K(n)}` at `p`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, §6.3, unnumbered.
Catalogue: ht-con-compactified-bundle-of-k-n-local-categories-over-the-primes. -/
noncomputable def moravaLocalUltraproduct (U : β𝒫)
    [HasColimit ((OpenNhds.inclusion U).op ⋙ moravaLocalBundle C K)] : Cat.{v, u} :=
  colimit ((OpenNhds.inclusion U).op ⋙ moravaLocalBundle C K)

end MoravaLocal

end CategoryTheory
