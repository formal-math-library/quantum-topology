import Canon.AlgebraicTopology.Quasicategory.MappingSpaceFunctor
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
import Canon.CategoryTheory.InfinityOne.Cat
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Bicategory.InducedBicategory

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet

/-- A simplicial set `K` is a *classifying space of a finite abelian group* if it is a Kan complex
and is simplicially homotopy equivalent to `BH = N(SingleObj H)` for some finite abelian group
`H`: there are maps `K ⟶ BH` and `BH ⟶ K` whose two composites are simplicially homotopic to the
identities. Between Kan complexes this is homotopy equivalence of spaces.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.1.1.
Catalogue: ht-def-the-infinity-category-t-of-classifying-spaces-of-finite-abel. -/
def IsFiniteAbelianClassifyingSpace (K : SSet.{u}) : Prop :=
  KanComplex K ∧ ∃ (H : CommGrpCat.{u}) (_ : Finite H) (f : K ⟶ nerve (SingleObj H))
    (g : nerve (SingleObj H) ⟶ K), Nonempty (Homotopy (f ≫ g) (𝟙 K)) ∧
      Nonempty (Homotopy (g ≫ f) (𝟙 _))

/-- The ∞-category `T`: the full subcomplex of `S = SSet.kanComplexNerve` spanned by the
classifying spaces of finite abelian groups, that is, by the Kan complexes `K` that are homotopy
equivalent to `BH` for a finite abelian group `H`. Here `S` is the simplicial nerve of the Kan
complexes in universe `u`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.1.1.
Catalogue: ht-def-the-infinity-category-t-of-classifying-spaces-of-finite-abel. -/
def finiteAbelianClassifyingSpaces : kanComplexNerve.{u}.Subcomplex :=
  fullSubcomplex _ fun s => IsFiniteAbelianClassifyingSpace (EnrichedFunctor.obj s ⟨⟨0⟩⟩).obj

/-- The strict 2-category `Group+`: groups, homomorphisms, and as 2-morphisms `φ ⟶ ψ` the
elements `h` with `ψ(g) = h φ(g) h⁻¹`, realised as the full sub-bicategory of `Cat` on the
one-object groupoids `SingleObj G`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 3.1.3.
Catalogue: ht-def-the-2-category-group-and-its-equivalence-with-classifying-sp. -/
abbrev GroupPlus : Type (u + 1) :=
  Bicategory.InducedBicategory Cat.{u, 0} fun G : GrpCat.{u} => Cat.of (SingleObj G)

/-- The vertex of `S` at a Kan complex `K`, the simplicial functor on the thickening of
`[0]` constant at `K`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.1.5.
Catalogue: ht-def-underlying-space-of-an-orbispace-and-the-forgetful-functor. -/
def kanComplexNerve.vertexOf (K : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) :
    kanComplexNerve.{u} _⦋0⦌ where
  obj _ := K
  map _ _ := toUnit _ ≫ eId SSet.{u} K
  map_id _ := by
    rw [← Category.assoc, comp_toUnit, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  map_comp _ _ _ := by
    rw [comp_toUnit_assoc, ← tensorHom_comp_tensorHom,
      show toUnit _ ⊗ₘ toUnit _ = toUnit _ ≫ (λ_ (𝟙_ SSet.{u})).inv from
        CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _),
      Category.assoc, Category.assoc, MonoidalCategory.tensorHom_def', Category.assoc,
      ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]

/-- The final object `{*}` of `T`: the point `Δ[0]`, which is `B` of the trivial group.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.1.5.
Catalogue: ht-def-underlying-space-of-an-orbispace-and-the-forgetful-functor. -/
def finiteAbelianClassifyingSpaces.point : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌ :=
  ⟨kanComplexNerve.vertexOf ⟨Δ[0], by
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    infer_instance⟩, fun f => by
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, Functor.map_id_apply]
    refine ⟨ObjectProperty.FullSubcategory.property _, CommGrpCat.of PUnit, inferInstance,
      const (nerveEquiv.symm (SingleObj.star _)), stdSimplex.isTerminalObj₀.from _, ⟨?_⟩, ⟨?_⟩⟩
    · exact RelativeMorphism.Homotopy.ofEq (congrArg _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
    · exact RelativeMorphism.Homotopy.ofEq (congrArg _ (by
        ext n x
        exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => rfl)))⟩

/-- The ∞-category of orbispaces `OS = Fun(Tᵒᵖ, S)`: its `n`-simplices are the maps
`Tᵒᵖ ⊗ Δ[n] ⟶ S`, and its vertices are the orbispaces.

See more: lurie-ec3 p.57
See more: lurie-ec3 p.58
See more: lurie-ec3 p.56
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 3.1.4.
Catalogue: ht-def-orbispace-2. -/
abbrev orbispaces : SSet.{u + 1} := presheaves.{u} finiteAbelianClassifyingSpaces.{u}

/-- An *orbispace*: a functor `X : Tᵒᵖ ⟶ S`, i.e. a vertex of `OS`.

See more: lurie-ec3 p.57
See more: lurie-ec3 p.58
See more: lurie-ec3 p.56
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 3.1.4.
Catalogue: ht-def-orbispace-2. -/
abbrev Orbispace : Type (u + 1) := orbispaces.{u} _⦋0⦌

/-- Evaluation `OS ⟶ S`, `X ↦ X_T`, at an object `T` of `T`. -/
def Orbispace.eval (T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌) :
    orbispaces.{u} ⟶ kanComplexNerve.{u} :=
  evalAt _ (opObjEquiv.symm T)

/-- The value `X_T ∈ S` of an orbispace `X` at `T ∈ T`: the image of `T`, as an object of `Tᵒᵖ`,
under the functor `X`.

See more: lurie-ec3 p.57
See more: lurie-ec3 p.58
See more: lurie-ec3 p.56
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 3.1.4.
Catalogue: ht-def-orbispace-2. -/
def Orbispace.value (X : Orbispace.{u}) (T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌) :
    kanComplexNerve.{u} _⦋0⦌ :=
  (Orbispace.eval T).app _ X

/-- The constant-orbispace functor `S ⟶ OS`, `X ↦ X_`, the constant diagram on `Tᵒᵖ`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Example 3.1.8.
Catalogue: ht-def-the-constant-orbispace-associated-to-a-space. -/
def constOrbispace : kanComplexNerve.{u} ⟶ orbispaces.{u} := constDiagram _ _

/-- The *constant orbispace* `X_` of a space `X`: the constant functor `Tᵒᵖ → {X} ⊆ S`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Example 3.1.8.
Catalogue: ht-def-the-constant-orbispace-associated-to-a-space. -/
def Orbispace.const (X : kanComplexNerve.{u} _⦋0⦌) : Orbispace.{u} := constOrbispace.app _ X

/-- The *represented orbispace* functor `S ⟶ OS`, `X ↦ X^(-)`: the Yoneda functor
`X ↦ Map(-, X)` of `S`, restricted along `Tᵒᵖ ⊆ Sᵒᵖ`. Its value at `T ∈ T` is the Kan complex
`X^T` of maps from `T` to `X`, and a map of `T` acts by precomposition. On `T ∈ T` it gives the
representable orbispace `T(-)`.

See more: lurie-ec3 p.58
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Example 3.1.6.
Catalogue: ht-def-the-represented-orbispace-x-of-a-space. -/
def representedOrbispace : kanComplexNerve.{u} ⟶ orbispaces.{u} :=
  kanComplexNerve.yoneda ≫
    (pre (opFunctor.map (Subcomplex.ι _))).app _

/-- The *forgetful functor* `OS ⟶ S`, `X ↦ |X|`: evaluation at the final object `{*}` of `T`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.1.5.
Catalogue: ht-def-underlying-space-of-an-orbispace-and-the-forgetful-functor. -/
def Orbispace.forget : orbispaces.{u} ⟶ kanComplexNerve.{u} :=
  Orbispace.eval finiteAbelianClassifyingSpaces.point

/-- The *underlying space* `|X| = X_{*}` of an orbispace `X`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.1.5.
Catalogue: ht-def-underlying-space-of-an-orbispace-and-the-forgetful-functor. -/
def Orbispace.underlying (X : Orbispace.{u}) : kanComplexNerve.{u} _⦋0⦌ :=
  Orbispace.forget.app _ X

/-- The ∞-category `T_{/X} = T ×_{OS} OS_{/X}` of pairs `(T, η : T(-) → X)`: the pullback of the
Yoneda functor `T ⟶ OS`, `T ↦ T(-)`, and the projection `OS_{/X} ⟶ OS`. Its opposite
`T_{/X}ᵒᵖ` is `(Orbispace.over X).op`.

See more: lurie-ec3 p.149
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 5.1.1.
Catalogue: ht-def-the-infinity-category-t-x-of-objects-of-t-over-an-orbispace. -/
abbrev Orbispace.over (X : Orbispace.{u}) : SSet.{u + 1} :=
  pullback (Subcomplex.ι finiteAbelianClassifyingSpaces.{u} ≫ representedOrbispace.{u})
    (overCategory.π (yonedaEquiv.symm X))

/-- The projection `T_{/X} ⟶ T`, `(T, η) ↦ T`.

See more: lurie-ec3 p.149
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 5.1.1.
Catalogue: ht-def-the-infinity-category-t-x-of-objects-of-t-over-an-orbispace. -/
def Orbispace.over.π (X : Orbispace.{u}) :
    Orbispace.over X ⟶ finiteAbelianClassifyingSpaces.{u} :=
  pullback.fst _ _

end SSet
