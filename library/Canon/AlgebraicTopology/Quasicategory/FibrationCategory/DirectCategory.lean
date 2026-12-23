import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.AlgebraicTopology.Quasicategory.Slice
import Canon.AlgebraicTopology.Reedy.Latching
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.Lattice.Nat
/-!
# Direct categories and boundaries of presheaves

The lengths of the objects of a direct category, the filtration by length and its boundaries, and
the boundary value of a presheaf at an object, for presheaves with values in a category and in a
quasi-category.
-/

universe v u v' u'

open CategoryTheory Limits Opposite

namespace CategoryTheory

variable {I : Type u} [Category.{v} I]

/-- An object `i` has length at most `n`: every chain `f₁ : i₀ → i₁, …, f_m : i_{m-1} → i_m = i`
of composable non-identity morphisms ending at `i` has `m ≤ n`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.3.18.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 9.1.1;
Szumiło, Two Models for the Homotopy Theory of Cocomplete Homotopy Theories, arXiv:1411.0303,
Definition 1.15.
Catalogue: ht-def-length-of-an-object-in-a-cycle-free-category. -/
def HasLengthLE (i : I) (n : ℕ) : Prop :=
  ∀ (m : ℕ) (F : ComposableArrows I m), F.right = i →
    (∀ (k : ℕ) (hk : k < m), ¬ MorphismProperty.identities I (F.map' k (k + 1))) → m ≤ n

/-- The length `ℓ(i) ∈ ℕ∞` of an object `i`: the least `n` such that every chain of `m`
composable non-identity morphisms ending at `i` has `m ≤ n`, and `⊤` if there is no such `n`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.3.18.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 9.1.1;
Szumiło, Two Models for the Homotopy Theory of Cocomplete Homotopy Theories, arXiv:1411.0303,
Definition 1.15.
Catalogue: ht-def-length-of-an-object-in-a-cycle-free-category. -/
noncomputable def objLength (i : I) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : HasLengthLE i n), (n : ℕ∞)

/-- The complement full subcategory `I \ S`: the full subcategory of `I` on the objects not in
the set `S`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.1.
See more: Sharifi, Homological Algebra, Definition 1.2.12; Sharifi, Abstract Algebra, Definition
9.2.5.
Catalogue: ht-not-complement-full-subcategory-i-s. -/
abbrev ComplFullSubcategory (S : Set I) : Type u :=
  ObjectProperty.FullSubcategory fun i : I ↦ i ∉ S

variable (I)

/-- The `n`th stage `I^(n)` of the length filtration: the full subcategory of `I` on the objects of
length at most `n`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.1.
See more: Sharifi, Homological Algebra, Definition 1.2.12; Sharifi, Abstract Algebra, Definition
9.2.5.
Catalogue: ht-con-length-filtration-of-a-direct-category. -/
abbrev LengthFiltration (n : ℕ) : Type u :=
  ObjectProperty.FullSubcategory fun i : I ↦ objLength i ≤ n

/-- The boundary `∂I^(n)` of the `n`th stage: the full subcategory of `I^(n)` on the objects of
length less than `n` (empty for `n = 0`).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.1.
See more: Sharifi, Homological Algebra, Definition 1.2.12; Sharifi, Abstract Algebra, Definition
9.2.5.
Catalogue: ht-def-boundary-of-the-n-th-stage-of-the-length-filtration. -/
abbrev LengthFiltration.Boundary (n : ℕ) : Type u :=
  ComplFullSubcategory {j : LengthFiltration I n | objLength j.obj = n}

/-- `I` has finite length: `I^(n) = I` for some `n`, i.e. every object has length at most `n`.
Such an `I` is a direct category.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.1.
See more: Sharifi, Homological Algebra, Definition 1.2.12; Sharifi, Abstract Algebra, Definition
9.2.5.
Catalogue: ht-def-direct-category-of-finite-length. -/
def HasFiniteLength : Prop :=
  ∃ n : ℕ, ∀ i : I, objLength i ≤ n

variable {I}

/-- The length `ℓ(I)` of a direct category of finite length: the least `n` with `I^(n) = I`
(`0` for the empty category and for discrete categories). The finiteness hypothesis makes the set
of such `n` nonempty.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.1.
See more: Sharifi, Homological Algebra, Definition 1.2.12; Sharifi, Abstract Algebra, Definition
9.2.5.
Catalogue: ht-def-direct-category-of-finite-length. -/
noncomputable def categoryLength (_h : HasFiniteLength I) : ℕ :=
  sInf {n : ℕ | ∀ i : I, objLength i ≤ n}

/-- The boundary `∂I = ∂I^(ℓ(I))` of a direct category of finite length: the full subcategory on the
objects of length less than `ℓ(I)` (empty when `ℓ(I) = 0`).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.1.
See more: Sharifi, Homological Algebra, Definition 1.2.12; Sharifi, Abstract Algebra, Definition
9.2.5.
Catalogue: ht-def-boundary-of-a-direct-category-of-finite-length. -/
abbrev HasFiniteLength.Boundary (h : HasFiniteLength I) : Type u :=
  LengthFiltration.Boundary I (categoryLength h)

/-- The boundary category `∂I/i` at an object `i`: the full subcategory of the slice `I/i` on
the objects whose length (in `I/i`) is strictly less than `ℓ(i)`, i.e. `(I/i)^(ℓ(i)-1)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.1.
See more: Sharifi, Homological Algebra, Definition 1.2.12; Sharifi, Abstract Algebra, Definition
9.2.5.
Catalogue: ht-con-boundary-category-at-an-object. -/
abbrev Over.Boundary (i : I) : Type (max u v) :=
  ObjectProperty.FullSubcategory fun x : Over i ↦ objLength x < objLength i

namespace Functor

variable {C : Type u'} [Category.{v'} C] (F : Iᵒᵖ ⥤ C) (i : I)

/-- The restriction `F/i = p*(F)` of a presheaf `F` on `I` to the slice `I/i`, along the
canonical functor `p : I/i ⥤ I`, `(j → i) ↦ j`; 1-categorical version (`C` an ordinary category),
see `SSet.restrictOver` for `C` a quasi-category.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in Homotopy Theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ).
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-category. -/
abbrev restrictOver : (Over i)ᵒᵖ ⥤ C :=
  (Over.forget i).op ⋙ F

/-- The restriction `∂F/i` of `F/i` to the boundary `∂I/i ⊂ I/i`; 1-categorical version, see
`SSet.restrictOverBoundary`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in Homotopy Theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ).
Catalogue: ht-con-restriction-of-a-presheaf-to-the-boundary-of-a-slice-categor. -/
abbrev restrictOverBoundary : (Over.Boundary i)ᵒᵖ ⥤ C :=
  (ObjectProperty.ι _).op ⋙ F.restrictOver i

/-- `F` is representable at the boundary of `i` when the limit of `∂F/i` exists in `C`;
1-categorical version (Mathlib's limits), see `SSet.IsRepresentableAtBoundary`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in Homotopy Theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ).
Catalogue: ht-def-representability-of-a-presheaf-at-the-boundary-of-an-object. -/
abbrev IsRepresentableAtBoundary : Prop :=
  HasLimit (F.restrictOverBoundary i)

/-- The boundary value `∂F(i) = lim ∂F/i` of a presheaf representable at the boundary of `i`;
1-categorical version, see `SSet.boundaryValue`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in Homotopy Theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ).
Catalogue: ht-def-representability-of-a-presheaf-at-the-boundary-of-an-object. -/
noncomputable abbrev boundaryValue [HasLimit (F.restrictOverBoundary i)] : C :=
  limit (F.restrictOverBoundary i)

/-- The canonical map `F(i) ⟶ ∂F(i)`. Since `(i, 𝟙 i)` is final in `I/i`, `F(i)`, the value of
`F/i` at `(i, 𝟙 i)`, is the apex of a limit cone on `F/i` (Mathlib's `coneOfDiagramInitial`). The
canonical map is the lift of that cone restricted to `∂I/i`, whose leg at `u : j → i` is
`F(u) : F(i) ⟶ F(j)`. 1-categorical version, see `SSet.toBoundaryValue`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ); Shulman, Univalence for inverse diagrams and
homotopy canonicity, arXiv:1203.3253.
Catalogue: ht-con-canonical-map-from-a-presheaf-s-value-to-its-boundary-value. -/
noncomputable def toBoundaryValue [HasLimit (F.restrictOverBoundary i)] :
    (F.restrictOver i).obj (op (Over.mk (𝟙 i))) ⟶ F.boundaryValue i :=
  limit.lift (F.restrictOverBoundary i)
    ((coneOfDiagramInitial Over.mkIdTerminal.op (F.restrictOver i)).whisker _)

end Functor

end CategoryTheory

open Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory

namespace SSet

variable {I : Type u} [SmallCategory I] {C : SSet.{u}} (F : nerve Iᵒᵖ ⟶ C) (i : I)

/-- The restriction `F/i = p*(F)` of a presheaf `F : N(I)ᵒᵖ = N(Iᵒᵖ) ⟶ C` with values in a
quasi-category `C` to the slice `I/i`: precomposition with the nerve of `pᵒᵖ`, where
`p : I/i ⥤ I`, `(j → i) ↦ j`, is the canonical functor.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in Homotopy Theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ).
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-category. -/
noncomputable abbrev restrictOver : nerve (Over i)ᵒᵖ ⟶ C :=
  nerveMap (Over.forget i).op ≫ F

/-- The restriction `∂F/i` of `F/i` to the boundary `∂I/i ⊂ I/i`: precomposition with the nerve
of the opposite of the inclusion.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in Homotopy Theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ).
Catalogue: ht-con-restriction-of-a-presheaf-to-the-boundary-of-a-slice-categor. -/
noncomputable abbrev restrictOverBoundary : nerve (Over.Boundary i)ᵒᵖ ⟶ C :=
  nerveMap (ObjectProperty.ι _).op ≫ restrictOver F i

/-- `F` is representable at the boundary of `i` when `∂F/i` has a limit in the quasi-category `C`:
some cone over `∂F/i` is a limit cone, a terminal vertex of the cone quasi-category
(`SSet.IsLimitCone`, Cisinski, Definition 6.2.2).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ); Shulman, Univalence for inverse diagrams and
homotopy canonicity, arXiv:1203.3253.
Catalogue: ht-def-representability-of-a-presheaf-at-the-boundary-of-an-object. -/
def IsRepresentableAtBoundary [C.Quasicategory] : Prop :=
  ∃ c : (coneSpace (restrictOverBoundary F i)) _⦋0⦌, IsLimitCone c

/-- The boundary value `∂F(i) = lim ∂F/i`: the apex of a chosen limit cone over `∂F/i`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in Homotopy Theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ).
Catalogue: ht-def-representability-of-a-presheaf-at-the-boundary-of-an-object. -/
noncomputable def boundaryValue [C.Quasicategory] (h : IsRepresentableAtBoundary F i) :
    C _⦋0⦌ :=
  coneApex h.choose

/-- The tautological cone in `Iᵒᵖ` over the opposite of `∂I/i ⥤ I`, with apex `op i` and
leg `u.hom.op` at `u : j → i`, as a functor `[1] × (∂I/i)ᵒᵖ ⥤ Iᵒᵖ`: at `0` the constant functor
at `op i`, at `1` the diagram. Its legs are those of Mathlib's `coneOfDiagramInitial` at the
final object `(i, 𝟙 i)` of `I/i`, whiskered to `∂I/i`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ); Shulman, Univalence for inverse diagrams and
homotopy canonicity, arXiv:1203.3253.
Catalogue: ht-con-canonical-map-from-a-presheaf-s-value-to-its-boundary-value. -/
noncomputable def boundaryConeFunctor :
    Fin 2 × (Over.Boundary i)ᵒᵖ ⥤ Iᵒᵖ :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    ((coneOfDiagramInitial Over.mkIdTerminal.op (Over.forget i).op).whisker
      (ObjectProperty.ι _).op).π)

/-- The nerve of `SSet.boundaryConeFunctor`, a map `Δ¹ × N((∂I/i)ᵒᵖ) ⟶ N(Iᵒᵖ)`
(an `n`-simplex of `Δ¹` is a monotone map `[n] ⟶ [1]`, read as a functor).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ); Shulman, Univalence for inverse diagrams and
homotopy canonicity, arXiv:1203.3253.
Catalogue: ht-con-canonical-map-from-a-presheaf-s-value-to-its-boundary-value. -/
noncomputable def boundaryConeNerveMap : Δ[1] ⊗ nerve (Over.Boundary i)ᵒᵖ ⟶ nerve Iᵒᵖ where
  app n := ↾fun x ↦ ((stdSimplex.objEquiv x.1).toOrderHom.monotone.functor.prod' x.2) ⋙
    boundaryConeFunctor i
  naturality n m f := by
    ext x
    exact congrArg
      (fun G ↦ G.prod' ((SimplexCategory.toCat.map f.unop).toFunctor ⋙ x.2) ⋙ boundaryConeFunctor i)
      (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) :
        (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f x.1)).toOrderHom.monotone.functor =
          (SimplexCategory.toCat.map f.unop).toFunctor ⋙
            (stdSimplex.objEquiv x.1).toOrderHom.monotone.functor)

/-- The legs `N((∂I/i)ᵒᵖ) ⟶ C^{Δ¹}` of the cone over `∂F/i` with apex `F(i)`, the image
under `F` of the nerve of the tautological cone.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ); Shulman, Univalence for inverse diagrams and
homotopy canonicity, arXiv:1203.3253.
Catalogue: ht-con-canonical-map-from-a-presheaf-s-value-to-its-boundary-value. -/
noncomputable def boundaryConeLegs : nerve (Over.Boundary i)ᵒᵖ ⟶ sHom Δ[1] C :=
  (Functor.functorHomEquiv _ _ _).symm
    ((Functor.homObjEquiv _ _ _).symm (boundaryConeNerveMap i ≫ F))

/-- The cone over `∂F/i` with apex `F(i)` and leg `F(u) : F(i) ⟶ F(j)` at `u : j → i`,
a vertex of the cone quasi-category. (One can obtain it from `F(i) = lim F/i`, `(i, 𝟙 i)`
being final in `I/i`.)
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ); Shulman, Univalence for inverse diagrams and
homotopy canonicity, arXiv:1203.3253.
Catalogue: ht-con-canonical-map-from-a-presheaf-s-value-to-its-boundary-value. -/
noncomputable def boundaryCone : (coneSpace (restrictOverBoundary F i)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst _ Δ[0] ≫ boundaryConeLegs F i))
    (yonedaEquiv.symm (F.app _ (ComposableArrows.mk₀ (op i)))) (by
      have h0 : boundaryConeLegs F i ≫ C.evVertex 0 =
          const (F.app _ (ComposableArrows.mk₀ (op i))) ≫ C.toEHomStdSimplexZero := by
        ext n : 3
        funext k
        apply Functor.HomObj.ext
        funext d g
        ext z
        have hs : (stdSimplex.objEquiv (stdSimplex.const.{u} 1 0 d)).toOrderHom.monotone.functor =
            (Functor.const _).obj (0 : Fin 2) :=
          CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        have key : ((stdSimplex.objEquiv
            (stdSimplex.const.{u} 1 0 d)).toOrderHom.monotone.functor.prod'
            ((nerve (Over.Boundary i)ᵒᵖ).map g k)) ⋙ boundaryConeFunctor i =
            (nerve Iᵒᵖ).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
              (ComposableArrows.mk₀ (op i)) := by
          rw [hs]
          refine CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun a b f ↦ heq_of_eq ?_)
          change NatTrans.app ((ComposableArrows.mk₁ (C := (Over.Boundary i)ᵒᵖ ⥤ Iᵒᵖ) _).map
            (𝟙 (0 : Fin 2))) _ ≫ _ = _
          rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
          rfl
        refine (congrArg (F.app d) key).trans ((NatTrans.naturality_apply F _ _).trans ?_)
        change _ = C.map g (C.map (SimplexCategory.const n.unop ⦋0⦌ 0).op _)
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
        congr 2
      have h1 : boundaryConeLegs F i ≫ C.evVertex 1 =
          restrictOverBoundary F i ≫ C.toEHomStdSimplexZero := by
        ext n : 3
        funext k
        apply Functor.HomObj.ext
        funext d g
        ext z
        change F.app d (((stdSimplex.objEquiv
            (stdSimplex.const.{u} 1 1 d)).toOrderHom.monotone.functor.prod'
            ((nerve (Over.Boundary i)ᵒᵖ).map g k)) ⋙ boundaryConeFunctor i) =
          C.map g (F.app n (k ⋙ (ObjectProperty.ι _).op ⋙ (Over.forget i).op))
        refine (congrArg (F.app d) ?_).trans (NatTrans.naturality_apply F g
          (k ⋙ (ObjectProperty.ι _).op ⋙ (Over.forget i).op : (nerve Iᵒᵖ).obj n))
        have hs : (stdSimplex.objEquiv (stdSimplex.const.{u} 1 1 d)).toOrderHom.monotone.functor =
            (Functor.const _).obj (1 : Fin 2) :=
          CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        rw [hs]
        refine CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun a b f ↦ heq_of_eq ?_)
        change NatTrans.app ((ComposableArrows.mk₁ (C := (Over.Boundary i)ᵒᵖ ⥤ Iᵒᵖ) _).map
          (𝟙 (1 : Fin 2))) _ ≫ _ = _
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
        rfl
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst]
        rw [← curry_natural_right, ← curry_natural_left]
        congr 1
        rw [Category.assoc, h0, whiskerLeft_snd_assoc, yonedaEquiv_symm_zero,
          ← Category.assoc, comp_const, ← Category.assoc, comp_const]
      · simp only [Category.assoc, lift_snd]
        rw [← curry_natural_right, comp_const, diagramVertex, ← yonedaEquiv_symm_zero,
          Equiv.symm_apply_apply, Category.assoc, h1]
        simp only [restrictOverBoundary, restrictOver, Category.assoc]))

/-- The canonical map `F(i) ⟶ ∂F(i)` of a presheaf representable at the boundary of `i`: the
image in `C` (apex projection) of an edge of the cone quasi-category from the cone
`SSet.boundaryCone` (apex `F(i)`) to the chosen limit cone. Such edges exist since the limit cone
is terminal; they form a contractible space, so the map is determined up to contractible choice.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.4.3.
See more: Rădulescu-Banu, Cofibrations in Homotopy Theory, arXiv:math/0610009, Definitions 9.1.2,
9.1.3(2) (matching category and object, for Iᵒᵖ).
Catalogue: ht-con-canonical-map-from-a-presheaf-s-value-to-its-boundary-value. -/
noncomputable def toBoundaryValue [C.Quasicategory] (h : IsRepresentableAtBoundary F i) :
    Edge (F.app _ (ComposableArrows.mk₀ (op i))) (boundaryValue F i h) :=
  have hε : ∃ ε : (coneSpace (restrictOverBoundary F i)) _⦋1⦌,
      (coneSpace _).δ 1 ε = boundaryCone F i ∧ (coneSpace _).δ 0 ε = h.choose := by
    have ht := h.choose_spec (boundaryCone F i)
    have := ht (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq (Subcomplex.isInitialBot.to ((coneSpace _).homSpace (boundaryCone F i)
        h.choose)) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit _) (toUnit Δ[0]) :=
      ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
    obtain v := yonedaEquiv sq.lift
    unfold homSpace at v
    let x := yonedaEquiv.symm v
    have hm : const (yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
      rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hE (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
        const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) =
          x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
      · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
        exact hm
    have hw := x ≫= pullback.condition
    have h0 := hw =≫ fst _ _
    have h1 := hw =≫ snd _ _
    simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
    refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) ≫
      (ihom.ev Δ[1]).app _), ?_, ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
        yonedaEquiv_const]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
        yonedaEquiv_const]
  Edge.mk ((pullback.snd _ _ : coneSpace (restrictOverBoundary F i) ⟶ C).app _ hε.choose)
    (by
      rw [← δ_naturality_apply, hε.choose_spec.1, boundaryCone, ← yonedaEquiv_comp,
        pullback.lift_snd, Equiv.apply_symm_apply])
    (by rw [← δ_naturality_apply, hε.choose_spec.2]; rfl)

end SSet
