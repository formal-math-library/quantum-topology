import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Canon.AlgebraicTopology.ModelCategory.Equivariant.ModelStructure.Sanity

universe w v u
open CategoryTheory Limits HomotopicalAlgebra
namespace Action

section MixedModelERows

open MonoidalCategory CartesianMonoidalCategory Opposite

/-- The empty simplicial set.

Catalogue: ht-def-mixed-equivariant-model-structure. -/
abbrev emptySSet : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty

/-- A map between two simplicial sets that both map to the empty one is an isomorphism.

Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem isIso_of_toEmptySSet {A B : SSet.{0}} (g : A ⟶ B) (a : A ⟶ emptySSet)
    (b : B ⟶ emptySSet) : IsIso g :=
  ⟨⟨{ app n := ↾fun x => PEmpty.elim (b.app n x)
      naturality _ _ _ := by ext x; exact PEmpty.elim (b.app _ x) },
    by ext n x; exact PEmpty.elim (a.app n x), by ext n x; exact PEmpty.elim (b.app n x)⟩⟩

/-- For a `G`-simplicial set `E` with a vertex, the empty simplicial set represents
`A ↦ Hom_H(E, Map(A, ∅))`: `map(E, ∅)^H = ∅`.

Catalogue: ht-def-mixed-equivariant-model-structure. -/
noncomputable def reprEmptySSet {G : Type} [Group G] (E : Action SSet.{0} G) (H : Subgroup G)
    (e : E.V.obj (op (SimplexCategory.mk 0))) :
    ((homotopyFixedPointsFunctor (C := SSet.{0}) E H).obj
      (Action.trivial G emptySSet)).RepresentableBy emptySSet where
  homEquiv {A} :=
    { toFun g :=
        { app _ := (Functor.functorHomEquiv _ _ _).symm
            { app m _ := g.app m
              naturality _ _ := by ext x; exact PEmpty.elim (g.app _ x) }
          naturality _ _ _ := by
            ext n a
            refine Functor.functorHom_ext fun m f => ?_
            ext x
            exact PEmpty.elim (g.app _ x) }
      invFun τ :=
        { app m := ↾fun a => (Functor.functorHomEquiv _ _ _ (τ.app (SingleObj.star H))).app m
            (E.V.map (SimplexCategory.isTerminalZero.from m.unop).op e) a
          naturality _ _ _ := by
            ext a
            exact PEmpty.elim ((Functor.functorHomEquiv _ _ _ (τ.app (SingleObj.star H))).app _
              (E.V.map (SimplexCategory.isTerminalZero.from _).op e) a) }
      left_inv g := by ext m a; exact PEmpty.elim (g.app m a)
      right_inv τ := by
        refine NatTrans.ext (funext fun j => ?_)
        ext n a
        refine Functor.functorHom_ext fun m f => ?_
        ext x
        exact PEmpty.elim ((((τ.app j).app n a).app m f) x) }
  homEquiv_comp {A B} k g := by
    refine NatTrans.ext (funext fun j => ?_)
    ext n a
    refine Functor.functorHom_ext fun m f => ?_
    ext x
    exact PEmpty.elim (g.app _ (k.app _ x))

/-- For any `G`-simplicial set `E`, the point represents `A ↦ Hom_H(E, Map(A, ∗))`:
`map(E, ∗)^H = ∗`.

Catalogue: ht-def-mixed-equivariant-model-structure. -/
noncomputable def reprPointSSet {G : Type} [Group G] (E : Action SSet.{0} G) (H : Subgroup G) :
    ((homotopyFixedPointsFunctor (C := SSet.{0}) E H).obj
      (Action.trivial G (𝟙_ SSet.{0}))).RepresentableBy (𝟙_ SSet.{0}) where
  homEquiv {A} :=
    { toFun _ :=
        { app _ := (Functor.functorHomEquiv _ _ _).symm
            { app _ _ := toUnit _
              naturality _ _ := toUnit_unique _ _ }
          naturality _ _ _ := by
            ext n a
            refine Functor.functorHom_ext fun m f => ?_
            exact toUnit_unique _ _ }
      invFun _ := toUnit A
      left_inv _ := toUnit_unique _ _
      right_inv τ := by
        refine NatTrans.ext (funext fun j => ?_)
        ext n a
        refine Functor.functorHom_ext fun m f => ?_
        exact toUnit_unique _ _ }
  homEquiv_comp {A B} k g := by
    refine NatTrans.ext (funext fun j => ?_)
    ext n a
    refine Functor.functorHom_ext fun m f => ?_
    exact toUnit_unique _ _

/-- Probe at `E = EG` (`C = sSet` with the trivial model structure: weak equivalences the
isomorphisms, every map a fibration; `G = ℤ/2`): `∅ ⟶ ∗` of trivial `G`-simplicial sets is a
fibration of the mixed classes, a strict `G`-fibration at `EG` (`map(EG, ∅)^H = ∅`). The toy `C`
is a model category but not a simplicial one; the definition parts `E`, not the regime.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem MixedModel.categoryWithFibrations_emptyToPoint_simplicialEG_zmod :
    letI : CategoryWithWeakEquivalences SSet.{0} := ⟨MorphismProperty.isomorphisms _⟩
    letI : CategoryWithFibrations SSet.{0} := ⟨⊤⟩
    (MixedModel.categoryWithFibrations SSet.{0} (Multiplicative (ZMod 2))
        (simplicialEG (Multiplicative (ZMod 2)))).fibrations
      ({ hom := toUnit _, comm := fun _ => toUnit_unique _ _ } :
        Action.trivial (Multiplicative (ZMod 2)) emptySSet ⟶
          Action.trivial (Multiplicative (ZMod 2)) (𝟙_ SSet.{0})) := by
  let : CategoryWithWeakEquivalences SSet.{0} := ⟨MorphismProperty.isomorphisms _⟩
  let : CategoryWithFibrations SSet.{0} := ⟨⊤⟩
  refine ⟨fun _ => True.intro, fun H => ⟨emptySSet, 𝟙_ _,
    reprEmptySSet _ H (fun _ => equivShrink _ 1), reprPointSSet _ H, ?_⟩⟩
  exact ⟨toUnit_unique _ _, 𝟙_ _, emptySSet, _, 𝟙 _, 𝟙 _, 𝟙 _, toUnit _, toUnit _,
    toUnit_unique _ _, toUnit_unique _ _, toUnit_unique _ _, ⟨True.intro⟩,
    ⟨(inferInstance : IsIso (𝟙 _))⟩, ⟨(inferInstance : IsIso (𝟙 _))⟩,
    ⟨(inferInstance : IsIso (𝟙 _))⟩, ⟨True.intro⟩, ⟨True.intro⟩,
    ⟨isIso_of_toEmptySSet _ (limit.π ((fixedPointDiagram SSet.{0} H).obj
      (Action.trivial (Multiplicative (ZMod 2)) emptySSet)) (SingleObj.star _))
      (pullback.fst _ _)⟩⟩

/-- Probe outside the print, at `E = ∅` (same `C`, `G` and map as above): `∅ ⟶ ∗` is not a
fibration of the `E`-generic mixed classes, since `map(∅, −)^H = ∗` turns square (3.2) into
`∅^H ⟶ ∗^H` over the point; so the classes at `E = ∅` and at `E = EG` differ.
See more: Schwede, Symmetric spectra, §3, unnumbered, immediately after Definition 3.1.
Catalogue: ht-def-mixed-equivariant-model-structure. -/
theorem MixedModel.not_categoryWithFibrations_emptyToPoint_empty_zmod :
    letI : CategoryWithWeakEquivalences SSet.{0} := ⟨MorphismProperty.isomorphisms _⟩
    letI : CategoryWithFibrations SSet.{0} := ⟨⊤⟩
    ¬ (MixedModel.categoryWithFibrations SSet.{0} (Multiplicative (ZMod 2))
        (Action.trivial (Multiplicative (ZMod 2)) emptySSet)).fibrations
      ({ hom := toUnit _, comm := fun _ => toUnit_unique _ _ } :
        Action.trivial (Multiplicative (ZMod 2)) emptySSet ⟶
          Action.trivial (Multiplicative (ZMod 2)) (𝟙_ SSet.{0})) := fun h => by
  obtain ⟨ZX, ZY, RX, RY, -, Y', X', Z', y, x, z, p, q, -, -, hw, -, hy, -, -, -, -, hl⟩ :=
    h.2 ⊤
  have : IsIso (pullback.lift _ _ hw) := hl.1
  have : IsIso y := hy.1
  have hsub (a b : 𝟙_ SSet.{0} ⟶ ZY) : a = b :=
    RY.homEquiv.injective (NatTrans.ext (funext fun _ => by ext n e; exact PEmpty.elim e))
  let v : 𝟙_ SSet.{0} ⟶ ZX := RX.homEquiv.symm
    { app _ := (Functor.functorHomEquiv _ _ _).symm
        { app _ e := PEmpty.elim e
          naturality _ e := PEmpty.elim e }
      naturality _ _ _ := by ext n e; exact PEmpty.elim e }
  let w : 𝟙_ SSet.{0} ⟶ Z' := (MixedModelEGPlumbing.fixedPointsIsoOfTrivial (C := SSet.{0}) ⊤
    (Action.trivial (Multiplicative (ZMod 2)) (𝟙_ SSet.{0})) fun _ => rfl).inv ≫ z
  have hvw : (v ≫ x) ≫ p = w ≫ q := (cancel_mono (inv y)).1 (hsub _ _)
  exact PEmpty.elim ((pullback.lift _ _ hvw ≫ inv (pullback.lift _ _ hw) ≫
    limit.π ((fixedPointDiagram SSet.{0} ⊤).obj
      (Action.trivial (Multiplicative (ZMod 2)) emptySSet)) (SingleObj.star _)).app
        (op (SimplexCategory.mk 0)) PUnit.unit)

end MixedModelERows

end Action
