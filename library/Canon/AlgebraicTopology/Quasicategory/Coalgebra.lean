import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Spectrum.SModule.Duality
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
/-!
# Coalgebras and bialgebras in symmetric monoidal ∞-categories

A symmetric monoidal ∞-category may be given by a Cartesian fibration over the opposite of the nerve
of finite pointed sets. Its commutative coalgebras are the sections that keep inert edges Cartesian,
and bialgebras are coalgebras among the commutative algebras. The last part is about locally rigid
stable monoidal categories, on their homotopy categories.
-/

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed Simplicial

noncomputable section

set_option hygiene false in
local notation "N(Fin∗)" => nerve (AsSmall.{u} FinBasedSet.Skel)
set_option hygiene false in
local notation "N(Fin∗)ᵒᵖ" => nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ

/-- A based map `f : ⟨m⟩ → ⟨n⟩` is *inert*: every point of `⟨n⟩` other than `∗` has exactly one
preimage. The Segal maps `ρⁱ` are inert, the fold map `⟨2⟩ → ⟨1⟩` is not.
See more: Lurie, Elliptic Cohomology I, Definition 3.1.1.
Catalogue: ht-def-coalgebra-object. -/
def FinBasedSet.IsInert {m n : FinBasedSet.Skel} (f : m ⟶ n) : Prop :=
  ∀ y : Option (Fin n), y ≠ none → ∃! x : Option (Fin m), f.hom.hom.toFun x = y

namespace SSet

/-- An edge of `N(Fin∗)` is *inert* when the based map it names is.
See more: Lurie, Elliptic Cohomology I, Definition 3.3.1.
Catalogue: ht-def-bialgebra-object. -/
def IsInertEdge (e : N(Fin∗) _⦋1⦌) : Prop :=
  FinBasedSet.IsInert (AsSmall.down.map e.hom)

/-- An edge of `N(Fin∗)ᵒᵖ` is *inert* when the based map it names (read in `Fin∗`) is.
See more: Lurie, Elliptic Cohomology I, Definition 3.1.1.
Catalogue: ht-def-coalgebra-object. -/
def IsInertOpEdge (e : N(Fin∗)ᵒᵖ _⦋1⦌) : Prop :=
  FinBasedSet.IsInert (AsSmall.down.map e.hom.unop)

variable {E : SSet.{u}}

/-- A *commutative coalgebra object* of the symmetric monoidal ∞-category `C` presented by the
Cartesian fibration `q : C^∨ ⟶ N(Fin∗)ᵒᵖ`: a section of `q` carrying inert edges to `q`-Cartesian
edges. Equivalently, a commutative algebra object of `Cᵒᵖ`. Its value at `⟨1⟩` is the underlying
object `A`, its values on the opposites of the fold maps are the comultiplication `A → A ⊗ A` and
the counit `A → 𝟙`.
See more: Lurie, Elliptic Cohomology I, Definition 3.1.1.
Catalogue: ht-def-coalgebra-object. -/
structure CommCoalgebraObject (q : E ⟶ N(Fin∗)ᵒᵖ) where
  /-- The section `N(Fin∗)ᵒᵖ ⟶ C^∨`. -/
  sec : N(Fin∗)ᵒᵖ ⟶ E
  sec_proj : sec ≫ q = 𝟙 _
  map_inert (e : N(Fin∗)ᵒᵖ _⦋1⦌) (he : IsInertOpEdge e) : IsCartesianEdge q (sec.app _ e)

/-- The ∞-category `cCAlg(C) = CAlg(Cᵒᵖ)ᵒᵖ`: in the fibre of `Fun(N(Fin∗)ᵒᵖ, C^∨) ⟶
Fun(N(Fin∗)ᵒᵖ, N(Fin∗)ᵒᵖ)` over the identity (the ∞-category of sections of `q`), the full
simplicial subset on the sections carrying inert edges to `q`-Cartesian edges.
See more: Lurie, Elliptic Cohomology I, Definition 3.1.1.
Catalogue: ht-def-coalgebra-object. -/
def commCoalgebraObjects (q : E ⟶ N(Fin∗)ᵒᵖ) :
    (fiber ((ihom N(Fin∗)ᵒᵖ).map q) (diagramVertex (𝟙 N(Fin∗)ᵒᵖ))).Subcomplex :=
  fullSubcomplex _ fun v => ∀ e, IsInertOpEdge e →
    IsCartesianEdge q ((homOfVertex ((pullback.fst ((ihom N(Fin∗)ᵒᵖ).map q)
      (const (X := Δ[0]) (diagramVertex (𝟙 N(Fin∗)ᵒᵖ)))).app (op ⦋0⦌) v)).app _ e)

variable (r : E ⟶ N(Fin∗) ⊗ N(Fin∗)ᵒᵖ)

/-- The total space of the family `n ↦ Fun(N(Fin∗), C^⊠_{(−,n)})`, the pullback of
`Fun(N(Fin∗), C^⊠) ⟶ Fun(N(Fin∗), N(Fin∗) × N(Fin∗)ᵒᵖ)` along `n ↦ (m ↦ (m, n))`.
Its vertices over `n` are the maps `N(Fin∗) ⟶ C^⊠` over `N(Fin∗) × {n}`.
See more: Lurie, Elliptic Cohomology I, Definition 3.3.1.
Catalogue: ht-def-bialgebra-object. -/
abbrev sectionFamily : SSet.{u} :=
  pullback ((ihom N(Fin∗)).map r) (curry (𝟙 (N(Fin∗) ⊗ N(Fin∗)ᵒᵖ)))

/-- `CAlg(C)^∨`: the full simplicial subset of `sectionFamily r` on the sections over
`N(Fin∗) × {n}` carrying inert edges to `r`-coCartesian edges. Its fibre over `⟨n⟩` is
`CAlg(C^{(−)∧⟨n⟩}) ≃ CAlg(C)ⁿ`.
See more: Lurie, Elliptic Cohomology I, Definition 3.3.1.
Catalogue: ht-def-bialgebra-object. -/
def commAlgebraFamily : (sectionFamily r).Subcomplex :=
  fullSubcomplex _ fun v => ∀ e, IsInertEdge e →
    IsCocartesianEdge r ((homOfVertex ((pullback.fst ((ihom N(Fin∗)).map r)
      (curry (𝟙 (N(Fin∗) ⊗ N(Fin∗)ᵒᵖ)))).app (op ⦋0⦌) v)).app _ e)

/-- The projection `CAlg(C)^∨ ⟶ N(Fin∗)ᵒᵖ`, the Cartesian presentation of the symmetric monoidal
structure on `CAlg(C)` (HA Construction 3.2.4.1).
See more: Lurie, Elliptic Cohomology I, Definition 3.3.1.
Catalogue: ht-def-bialgebra-object. -/
def commAlgebraFamilyProj : (commAlgebraFamily r : SSet.{u}) ⟶ N(Fin∗)ᵒᵖ :=
  (commAlgebraFamily r).ι ≫ pullback.snd _ _

/-- A *bialgebra object* (commutative and cocommutative) of `C`: a commutative coalgebra object
of `CAlg(C)`, i.e. of the Cartesian presentation `commAlgebraFamilyProj r`.
See more: Lurie, Elliptic Cohomology I, Definition 3.3.1.
Catalogue: ht-def-bialgebra-object. -/
abbrev BialgebraObject : Type u := CommCoalgebraObject (commAlgebraFamilyProj r)

/-- The ∞-category `bAlg(C) = cCAlg(CAlg(C))` of bialgebra objects.
See more: Lurie, Elliptic Cohomology I, Definition 3.3.1.
Catalogue: ht-def-bialgebra-object. -/
abbrev bialgebraObjects := commCoalgebraObjects (commAlgebraFamilyProj r)

end SSet

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- An object `x` of an additive category is *compact*: every map `x ⟶ ∐ⱼ fⱼ` to a `w`-small
coproduct is a finite sum of maps through the summands, so `Hom(x, −)` preserves coproducts.
See more: Lurie, Elliptic Cohomology I, §4.5, unnumbered.
Catalogue: ht-def-locally-rigid-stable-monoidal-category. -/
def IsCoproductCompact [Preadditive C] (x : C) : Prop :=
  ∀ (J : Type w) (f : J → C) [HasCoproduct f] (φ : x ⟶ ∐ f),
    ∃ (S : Finset J) (g : ∀ j, x ⟶ f j), φ = ∑ j ∈ S, g j ≫ Sigma.ι f j

/-- A stable monoidal ∞-category is *locally rigid*, read on its homotopy category `C`
(pretriangulated, monoidal): (i) `C` has `w`-small coproducts and a `w`-small set of compact
objects `G` such that `Hom(g⟦n⟧, x) = 0` for all `g ∈ G`, `n ∈ ℤ` forces `x ≅ 0`; (ii) `⊗`
preserves small colimits separately in each variable, read on `C` as: `x ⊗ −` and `− ⊗ x` are
triangulated (they commute with the shift and keep distinguished triangles) and preserve
`w`-small coproducts; (iii) the compact objects are exactly the dualizable (left and right
dualizable) ones. This is the homotopy-category shadow of the definition; the comparison with
the stable ∞-category is not claimed here. The commutation with the shift is only asked to exist,
for each `x` separately; no naturality in `x`, no coherence with the associator or between left
and right is asked.
See more: Lurie, Elliptic Cohomology I, §4.5, unnumbered.
Catalogue: ht-def-locally-rigid-stable-monoidal-category. -/
structure Pretriangulated.IsLocallyRigid (C : Type u) [Category.{v} C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [MonoidalCategory C] : Prop where
  hasCoproducts : HasCoproducts.{w} C
  compactlyGenerated : ∃ (ι : Type w) (G : ι → C), (∀ i, IsCoproductCompact.{w} (G i)) ∧
    ∀ x : C, (∀ i (n : ℤ) (φ : (G i)⟦n⟧ ⟶ x), φ = 0) → IsZero x
  tensorLeft_preserves (J : Type w) (x : C) : PreservesColimitsOfShape (Discrete J) (tensorLeft x)
  tensorRight_preserves (J : Type w) (x : C) :
    PreservesColimitsOfShape (Discrete J) (tensorRight x)
  tensorLeft_triangulated (x : C) :
    ∃ _ : (tensorLeft x).CommShift ℤ, (tensorLeft x).IsTriangulated
  tensorRight_triangulated (x : C) :
    ∃ _ : (tensorRight x).CommShift ℤ, (tensorRight x).IsTriangulated
  compact_iff_dualizable (x : C) :
    IsCoproductCompact.{w} x ↔ Nonempty (HasRightDual x) ∧ Nonempty (HasLeftDual x)

end CategoryTheory
