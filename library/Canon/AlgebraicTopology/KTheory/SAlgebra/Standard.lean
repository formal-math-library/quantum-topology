import Canon.AlgebraicTopology.KTheory.Waldhausen.HomotopyCategory
import Canon.AlgebraicTopology.KTheory.SAlgebra.Waldhausen
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.ObjectProperty.Small

universe w v u u' v'

open CategoryTheory Limits ZeroObject

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- `𝒳 = P` is *standard* for `cof`: small (relative to the hom universe `v`), containing a trivial
(zero) object, and a pushout of every diagram `B ↢ A → B'` of `𝒳` along a cofibration.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-waldhausen-structure-on-a-subcategory-of-r-modules. -/
structure IsStandardSubcategory (cof : MorphismProperty C) (P : ObjectProperty C) : Prop where
  /-- `𝒳` is small (relative to the hom universe `v`) -/
  small : ObjectProperty.Small.{v} P
  /-- `𝒳` contains a trivial (zero) object -/
  exists_isZero : ∃ X, P X ∧ IsZero X
  /-- `𝒳` is closed under pushouts along cofibrations -/
  pushout_mem {A B B' : C} (i : A ⟶ B) (f : A ⟶ B') : cof i → P A → P B → P B' →
    ∃ (Q : C) (u : B ⟶ Q) (u' : B' ⟶ Q), IsPushout f i u' u ∧ P Q

/-- The full subcategory `𝒳 = P` with its *standard Waldhausen structure*: w-cofibrations the maps
of `𝒳` in `cof`, weak equivalences the maps of `𝒳` in `W`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-waldhausen-structure-on-a-subcategory-of-r-modules. -/
def StandardWaldhausen (_cof _W : MorphismProperty C) (P : ObjectProperty C) : Type u :=
  P.FullSubcategory

variable (cof W : MorphismProperty C) (P : ObjectProperty C)

/-- The category structure of `𝒳`, full in `C`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-waldhausen-structure-on-a-subcategory-of-r-modules. -/
instance : Category.{v} (StandardWaldhausen cof W P) := inferInstanceAs (Category P.FullSubcategory)

/-- The inclusion `𝒳 ⥤ C`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-waldhausen-structure-on-a-subcategory-of-r-modules. -/
def StandardWaldhausen.ι : StandardWaldhausen cof W P ⥤ C := P.ι

/-- The w-cofibrations of the standard structure: the maps of `𝒳` that are cofibrations.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-waldhausen-structure-on-a-subcategory-of-r-modules. -/
instance : CategoryWithCofibrations (StandardWaldhausen cof W P) :=
  ⟨cof.inverseImage (StandardWaldhausen.ι cof W P)⟩

/-- The weak equivalences of the standard structure: the maps of `𝒳` in `W`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-waldhausen-structure-on-a-subcategory-of-r-modules. -/
instance : CategoryWithWeakEquivalences (StandardWaldhausen cof W P) :=
  ⟨W.inverseImage (StandardWaldhausen.ι cof W P)⟩

/-- `(T, i₁, i₂, p)` on `𝒟 ⥤ C` is the *standard cylinder functor* for `c` (`X ↦ X ∧ I₊`): `Tf`
is the mapping cylinder, a pushout of `A ∧ I₊ ← A → B` (ends `c.i₁`, `f`) by `j f` and `i₂`, with
`i₁ = j f ∘ c.i₂`, `p ∘ j f = f ∘ c.p`, `p ∘ i₂ = 1`; `j` is natural, so on `φ = (a, b)` the map
`Tφ` is `(a ∧ I₊) ∪ b`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-cylinder-functor. -/
def IsStandardCylinderFunctor {D : Type u'} [Category.{v'} D] (ι : D ⥤ C) (c : CylinderData C)
    (T : Arrow D ⥤ D) (i₁ : Arrow.leftFunc ⟶ T) (i₂ : Arrow.rightFunc ⟶ T)
    (p : T ⟶ Arrow.rightFunc) : Prop :=
  ∃ j : ∀ f : Arrow D, c.I.obj (ι.obj f.left) ⟶ ι.obj (T.obj f),
    (∀ f : Arrow D, IsPushout (c.i₁.app (ι.obj f.left)) (ι.map f.hom) (j f) (ι.map (i₂.app f)) ∧
      c.i₂.app (ι.obj f.left) ≫ j f = ι.map (i₁.app f) ∧
      j f ≫ ι.map (p.app f) = c.p.app (ι.obj f.left) ≫ ι.map f.hom ∧
      ι.map (i₂.app f) ≫ ι.map (p.app f) = 𝟙 (ι.obj f.right)) ∧
    ∀ {f g : Arrow D} (φ : f ⟶ g), j f ≫ ι.map (T.map φ) = c.I.map (ι.map φ.left) ≫ j g

variable {cof} [HasZeroObject C] [HasPushouts C]

/-- The stages `𝒜₀ ⊂ 𝒜₁ ⊂ ⋯`: `𝒜₀ = 𝒜 ∪ {0}`; `𝒜ₙ₊₁` adds the chosen pushout of each diagram
`B ↢ A → B'` of `𝒜ₙ` along a cofibration, and `F X` for `X ∈ 𝒜ₙ`, `F ∈ S` (EKMM: `S = ∅`, or
`S = {- ∧ I₊}` for the variant with standard cylinder functor).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-smallest-standard-waldhausen-category-containing-a-set-of-r. -/
def standardClosureSeq (cof : MorphismProperty C) (S : Set (C ⥤ C)) (𝒜 : ObjectProperty C) :
    ℕ → ObjectProperty C
  | 0 => fun X => 𝒜 X ∨ X = 0
  | n + 1 => fun X => standardClosureSeq cof S 𝒜 n X ∨
      (∃ (A B B' : C) (i : A ⟶ B) (f : A ⟶ B'), standardClosureSeq cof S 𝒜 n A ∧
        standardClosureSeq cof S 𝒜 n B ∧ standardClosureSeq cof S 𝒜 n B' ∧ cof i ∧
        X = pushout f i) ∨
      ∃ F ∈ S, ∃ Y, standardClosureSeq cof S 𝒜 n Y ∧ X = F.obj Y

/-- `ℬ = ⋃ₙ 𝒜ₙ`, the smallest standard Waldhausen category containing `𝒜` (with `S = {- ∧ I₊}`:
with standard cylinder functor), given the standard structure `StandardWaldhausen cof W ℬ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-smallest-standard-waldhausen-category-containing-a-set-of-r. -/
def standardClosure (cof : MorphismProperty C) (S : Set (C ⥤ C)) (𝒜 : ObjectProperty C) :
    ObjectProperty C :=
  fun X => ∃ n, standardClosureSeq cof S 𝒜 n X

end HomotopicalAlgebra
open HomotopicalAlgebra

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃}

namespace LSmashStructure.SAlgebra

variable {R : L.SAlgebra} {S D : ℤ → R.Mod} (i : ∀ n, S n ⟶ D n)

variable (R) in
/-- The *cofibrations* of `𝓜_R`: the maps `j : A → X` with the homotopy extension property in
`𝓜_R`. For every `f : X → N` and homotopy `H : j ≫ f ≃ g` of `R`-modules there are `f'` and a
homotopy `H' : f ≃ f'` whose stages restrict along `j` to those of `H`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.1.
See more: Blumberg–Mandell, The localization sequence for the algebraic K-theory of topological
K-theory, arXiv:math/0606513, §1, before Theorem 1.1; Cohen, Bundles, Homotopy, and Manifolds,
Definition 7.6; Cohen, Bundles, Manifolds, and Homotopy, Definition 4.6.
Catalogue: ht-def-standard-waldhausen-structure-on-a-subcategory-of-r-modules. -/
def Mod.cofibrations : MorphismProperty R.Mod := fun A X j =>
  ∀ (N : R.Mod) (f : X ⟶ N) (g : A ⟶ N) (H : Mod.Homotopy R (j ≫ f) g),
    ∃ (f' : X ⟶ N) (H' : Mod.Homotopy R f f'),
      ∀ t, ((Mod.forget R).map j).hom ≫ H'.homotopy.stage t = H.homotopy.stage t

/-- A full subcategory `𝒳` of `𝓜_R` with its standard Waldhausen structure.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-waldhausen-structure-on-a-subcategory-of-r-modules. -/
abbrev Mod.StandardWaldhausen (P : ObjectProperty R.Mod) :=
  HomotopicalAlgebra.StandardWaldhausen (Mod.cofibrations R) (Mod.weakEquivalences R) P

/-- `M` is a *cell `R`-module*: it has a cell structure relative to an initial `R`-module.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-cellular-waldhausen-structure. -/
def IsCellModule : ObjectProperty R.Mod := fun M =>
  ∃ (X : R.Mod) (f : X ⟶ M), Nonempty (IsInitial X) ∧ Nonempty (RelCellStructure.{w} i f)

/-- The maps isomorphic (in `Arrow 𝓜_R`) to the inclusion of a subcomplex of a cell `R`-module.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-cellular-waldhausen-structure. -/
def subcomplexInclusions : MorphismProperty R.Mod := fun _ _ g =>
  ∃ (X M : R.Mod) (f : X ⟶ M) (_ : IsInitial X) (c : RelCellStructure.{w} i f)
    (K : c.Subcomplex), Nonempty (Arrow.mk g ≅ Arrow.mk K.ι)

/-- `ℭ = P` is *standard cellular*: a small (hom-universe) subcategory of cell `R`-modules
containing `*`, closed under pushouts along maps isomorphic to subcomplex inclusions.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-cellular-waldhausen-structure. -/
def IsStandardCellular (P : ObjectProperty R.Mod) : Prop :=
  P ≤ IsCellModule.{w} i ∧ IsStandardSubcategory (subcomplexInclusions.{w} i) P

/-- `ℭ = P` with its *standard cellular Waldhausen structure*.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-cellular-waldhausen-structure. -/
abbrev Mod.StandardCellular (P : ObjectProperty R.Mod) :=
  HomotopicalAlgebra.StandardWaldhausen (subcomplexInclusions.{w} i) (Mod.weakEquivalences R) P

/-- A *standard WH category*: a standard cellular Waldhausen category `ℭ` with a cylinder
functor `T` that is the standard one for the cylinder `c` (`X ↦ X ∧ I₊`) of `𝓜_R`. The library
has no `R`-module `M ∧ I₊`; `c` is pinned by asking that maps `c.I M → N` with ends `f`, `g` are
exactly the `R`-module homotopies `f ≃ g` (maps `M ∧ I₊ → N`, `Mod.Homotopy`), that the collapse
`c.I M → M` is a weak equivalence (as `M ∧ I₊ → M` is), and that the end `c.i₁` along which `Tf`
is glued is a cofibration of `𝓜_R`, a map with the homotopy extension property (as `M → M ∧ I₊` is,
for every `M`). These are what the gluing lemma needs to make the collapse `Tf → B` a weak
equivalence.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory; Warner, Topics in
Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-standard-wh-category. -/
structure IsStandardWH (P : ObjectProperty R.Mod) (c : CylinderData R.Mod)
    [HasBinaryCoproducts (Mod.StandardCellular.{w} i P)]
    [HasZeroObject (Mod.StandardCellular.{w} i P)]
    (T : CylinderFunctor (Mod.StandardCellular.{w} i P)) : Prop where
  /-- `ℭ` is a standard cellular subcategory -/
  isStandardCellular : IsStandardCellular.{w} i P
  /-- `c` represents `R`-module homotopies: `f ≃ g` iff some `H : c.I M → N` has ends `f`, `g` -/
  represents_homotopy (M N : R.Mod) (f g : M ⟶ N) : Nonempty (Mod.Homotopy R f g) ↔
    ∃ H : c.I.obj M ⟶ N, c.i₁.app M ≫ H = f ∧ c.i₂.app M ≫ H = g
  /-- the collapse `c.p : c.I M → M` is a weak equivalence of `R`-modules -/
  p_weq (M : R.Mod) : Mod.weakEquivalences R (c.p.app M)
  /-- the gluing end `c.i₁ : M → c.I M` is a cofibration of `𝓜_R` (has the HEP) -/
  cofibration_i₁ (M : R.Mod) : Mod.cofibrations R (c.i₁.app M)
  /-- `T` is the standard cylinder functor -/
  isStandardCylinderFunctor :
    IsStandardCylinderFunctor (StandardWaldhausen.ι _ _ P) c T.T T.i₁ T.i₂ T.p

end LSmashStructure.SAlgebra

end CoordinateFree
