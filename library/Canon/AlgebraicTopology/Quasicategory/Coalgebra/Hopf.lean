import Canon.AlgebraicTopology.Quasicategory.Coalgebra
import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.FiberedCategory.Cartesian

/-!
# Hopf algebra objects

A bialgebra object `H` of a symmetric monoidal ∞-category `C` is a Hopf algebra when its spectrum,
the functor `B ↦ Map(H, B)` from commutative algebras to commutative monoids, takes values in
groups. The tensor product `H ⊗ H` is the coproduct of `H` with itself in `CAlg(C)`, so this says
that `H` is a cogroup of `CAlg(C)`: its shear map `H ⊗ H → H ⊗ H` is an equivalence.

## Main definitions

* `CategoryTheory.IsCogroupSection F σ`: the coalgebra `σ`, a section of the Cartesian presentation
  `F` of a symmetric monoidal category, is a cogroup.
* `SSet.BialgebraObject.IsHopfAlgebra H`: the bialgebra object `H` is a Hopf algebra.
-/

noncomputable section

universe v u

open CategoryTheory Opposite MonoidalCategory Simplicial

/-- The based map `⟨1⟩ → ⟨2⟩` that sends `1` to `1`.
See more: Lurie, Elliptic Cohomology I, Definition 3.9.7.
Catalogue: ht-def-hopf-algebra-5. -/
def FinBasedSet.first : (show Skel from (1 : ℕ)) ⟶ (show Skel from (2 : ℕ)) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun x => x.map fun _ => 0, rfl⟩)

namespace CategoryTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] (F : 𝒳 ⥤ FinBasedSet.Skelᵒᵖ) (σ : FinBasedSet.Skelᵒᵖ ⥤ 𝒳)

/-- Let `F : 𝒳 ⥤ Fin∗ᵒᵖ` present a symmetric monoidal category `𝒜` whose unit `𝟙` is initial: the
fibre over `⟨n⟩` is `𝒜ⁿ`, and a map from `(xᵢ)` to `(yⱼ)` over `β : ⟨m⟩ → ⟨n⟩` is a family of maps
from `xᵢ` to the tensor product of the `yⱼ` with `β j = i`. Let the section `σ` of `F` be a
commutative coalgebra `H` of `𝒜`, with `σ⟨n⟩ = (H, …, H)`. The map `j : H ⟶ (H, H)` over
`⟨2⟩ → ⟨1⟩`, that is `j : H ⟶ H ⊗ H`, is the inclusion of the first factor `h ↦ h ⊗ 1`: it is
`H = H ⊗ 𝟙 ⟶ H ⊗ H`. Here `(H, 𝟙)` is an object `Y` with a map `v : Y ⟶ (H, H)` over the identity
whose composite with `(H, H) ⟶ H` over `⟨1⟩ → ⟨2⟩` is Cartesian, and `c : H ⟶ Y` is the map over
`⟨2⟩ → ⟨1⟩` inverse to this composite.
See more: Lurie, Elliptic Cohomology I, Definition 3.9.7.
Catalogue: ht-def-hopf-algebra-5. -/
def IsFirstFactor (j : σ.obj (op (1 : ℕ)) ⟶ σ.obj (op (2 : ℕ))) : Prop :=
  ∃ (Y : 𝒳) (c : σ.obj (op (1 : ℕ)) ⟶ Y) (v : Y ⟶ σ.obj (op (2 : ℕ))),
    F.IsHomLift (FinBasedSet.fold 2).op c ∧
    F.IsHomLift (𝟙 (op (2 : ℕ) : FinBasedSet.Skelᵒᵖ)) v ∧
    F.IsStronglyCartesian FinBasedSet.first.op (v ≫ σ.map FinBasedSet.first.op) ∧
    c ≫ v ≫ σ.map FinBasedSet.first.op = 𝟙 _ ∧ c ≫ v = j

/-- Let `F : 𝒳 ⥤ Fin∗ᵒᵖ` present a symmetric monoidal category `𝒜` whose tensor product is the
coproduct, as in `IsFirstFactor`, and let the section `σ` be a commutative coalgebra `H` of `𝒜`.
It is a *cogroup*: on `X = H ⊗ H`, the source of the Cartesian map `x` to `(H, H)` over
`⟨2⟩ → ⟨1⟩`, the inclusion `i : h ↦ h ⊗ 1` and the comultiplication `d` are the two inclusions of a
coproduct. So for all maps `f` and `g` from `H` to an object `B` of `𝒜` there is exactly one `f'`
with `f * f' = g`, where `f * f'` is the convolution product: the commutative monoid `𝒜(H, B)` is a
group.
See more: Lurie, Elliptic Cohomology I, Definition 3.9.7.
Catalogue: ht-def-hopf-algebra-5. -/
def IsCogroupSection : Prop :=
  ∃ (X : 𝒳) (x : X ⟶ σ.obj (op (2 : ℕ))) (i d : σ.obj (op (1 : ℕ)) ⟶ X),
    F.IsStronglyCartesian (FinBasedSet.fold 2).op x ∧
    F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) i ∧
    F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) d ∧
    IsFirstFactor F σ (i ≫ x) ∧ d ≫ x = σ.map (FinBasedSet.fold 2).op ∧
    ∀ (B : 𝒳) (f g : σ.obj (op (1 : ℕ)) ⟶ B),
      F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) f →
      F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) g →
      ∃! m : X ⟶ B,
        F.IsHomLift (𝟙 (op (1 : ℕ) : FinBasedSet.Skelᵒᵖ)) m ∧ i ≫ m = f ∧ d ≫ m = g

end CategoryTheory

namespace SSet

variable {E : SSet.{u}}
  (r : E ⟶ nerve (AsSmall.{u} FinBasedSet.Skel) ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ)

/-- The projection `CAlg(C)^∨ ⟶ N(Fin∗)ᵒᵖ` on homotopy categories: the Cartesian presentation of the
homotopy category of `CAlg(C)`.
See more: Lurie, Elliptic Cohomology I, Definition 3.9.7.
Catalogue: ht-def-hopf-algebra-5. -/
def homotopyAlgebraFamilyProj :
    hoFunctor.obj (commAlgebraFamily r : SSet.{u}) ⥤ FinBasedSet.Skelᵒᵖ :=
  Truncated.HomotopyCategory.descOfTruncation ((truncation 2).map (commAlgebraFamilyProj r)) ⋙
    AsSmall.down.op

variable {r}

/-- The section of `CAlg(C)^∨ ⟶ N(Fin∗)ᵒᵖ` that a bialgebra object is, on homotopy categories.
See more: Lurie, Elliptic Cohomology I, Definition 3.9.7.
Catalogue: ht-def-hopf-algebra-5. -/
def BialgebraObject.homotopySection (H : BialgebraObject r) :
    FinBasedSet.Skelᵒᵖ ⥤ hoFunctor.obj (commAlgebraFamily r : SSet.{u}) :=
  AsSmall.up.op ⋙ nerveToHomotopyCategory _ ⋙ (hoFunctor.map H.sec).toFunctor

/-- The bialgebra object `H` of `C` is a *Hopf algebra*: `Spec_C(H) : CAlg(C) → CMon`,
`B ↦ Map(H, B)` with the convolution product, is grouplike, i.e. every `π₀ Map(H, B)` is a group.
Since `H ⊗ H` is the coproduct of `H` with itself in `CAlg(C)`, this is the condition
`CategoryTheory.IsCogroupSection` on the comultiplication of `H`, in the homotopy category of
`CAlg(C)`. The functor `Spec_C(H)` itself is not constructed. The condition is written for every
map `r`; it has this sense when `r` presents a symmetric monoidal ∞-category `C`.
See more: Lurie, Elliptic Cohomology I, Definition 3.9.7.
Catalogue: ht-def-hopf-algebra-5. -/
def BialgebraObject.IsHopfAlgebra (H : BialgebraObject r) : Prop :=
  IsCogroupSection (homotopyAlgebraFamilyProj r) H.homotopySection

end SSet

end
