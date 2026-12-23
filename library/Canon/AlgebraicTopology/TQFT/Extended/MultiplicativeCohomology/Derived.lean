import Canon.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology
import Canon.AlgebraicTopology.TQFT.Extended.NCategoryCohomology
import Canon.AlgebraicTopology.HomotopyColimit.Replacement

open CategoryTheory Limits

noncomputable section

universe u

/-- Segal's `Γ^op`: the pointed sets `⟨l⟩ = Option (Fin l)` based at `none`, pointed maps. -/
local notation "Γᵒᵖ" => InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

namespace DeltaGenerated

variable {J : Type} [SmallCategory J]

/-- The underlying diagram of spaces of `C`, re-indexed by `AsSmall J` (in `Type u`), the shape
on which Dugger's `QX` is defined.
See more: Dugger, A primer on homotopy colimits, §9.2 (auxiliary; the printed notion is
`DerivedSectionSpace`).
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
abbrev barDiagram (C : J ⥤ DeltaGenerated.{u}) : AsSmall.{u} J ⥤ TopCat.{u} :=
  AsSmall.down ⋙ C ⋙ deltaGeneratedToTop

/-- The bar replacement `QC` of a diagram `C` of Delta-generated spaces: at `j`, the homotopy
colimit `hocolim_{(J↓j)} C` (Dugger's `QX` of the underlying diagram of spaces), made
Delta-generated.
See more: Dugger, A primer on homotopy colimits, §9.2 (auxiliary; the printed notion is
`DerivedSectionSpace`).
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def barReplacement (C : J ⥤ DeltaGenerated.{u}) : J ⥤ DeltaGenerated.{u} :=
  AsSmall.up ⋙ (barDiagram C).overHocolim ⋙ TopCat.toDeltaGenerated

/-- The augmentation `QC → C` (Dugger's `QX → X`, `Functor.overHocolimToSelf`), read in
Delta-generated spaces. Not claimed: that it is a levelwise weak equivalence.
See more: Dugger, A primer on homotopy colimits, §9.2 (auxiliary; the printed notion is
`DerivedSectionSpace`).
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def barAugmentation (C : J ⥤ DeltaGenerated.{u}) : barReplacement C ⟶ C where
  app j := ObjectProperty.homMk (TopCat.ofHom
    ⟨fun p => ((barDiagram C).overHocolimToSelf.app
        (AsSmall.up.obj j)).hom (Topology.WithGeneratedByTopology.equiv p),
      (ContinuousMap.continuous _).comp Topology.WithGeneratedByTopology.continuous_equiv⟩)
  naturality j j' f := by
    ext p
    exact congrArg (fun φ : (barDiagram C).overHocolim.obj (AsSmall.up.obj j) ⟶
        (barDiagram C).obj (AsSmall.up.obj j') => φ.hom p)
      ((barDiagram C).overHocolimToSelf.naturality (AsSmall.up.map f))

/-- The space of derived sections of `q : K → C`: the strict lifts through `q` of the
augmentation `QC → C` of the bar replacement, with the topology of `LiftSpace`; it stands for
the source's space of sections of `q`. Not claimed: that it computes the source's
sections unless `C` is levelwise of CW type and `q` a levelwise fibration, nor that it is
invariant under levelwise weak equivalences of `(C, K, q)`.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
abbrev DerivedSectionSpace {C K : J ⥤ DeltaGenerated.{u}} (q : K ⟶ C) : Type _ :=
  LiftSpace q (barAugmentation C)

/-- A strict section `s` of `q` as a derived section: `s` after the augmentation `QC → C`.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def DerivedSectionSpace.ofSection {C K : J ⥤ DeltaGenerated.{u}} {q : K ⟶ C}
    (s : SectionSpace q) : DerivedSectionSpace q :=
  ⟨barAugmentation C ≫ s.1, by rw [Category.assoc, s.2, Category.comp_id]⟩

end DeltaGenerated

namespace CategoryTheory.InftyNCategory.EilenbergMacLane

open DeltaGenerated

variable {n : ℕ} {C : InftyNCategory.{u} n} (E : C.EilenbergMacLane n)

/-- `H^m(C; A)` for `m < n`: the homotopy group `π_{n-m}` of the space of derived sections of
the projection `q : K(A, n) → C` of the Eilenberg–MacLane (∞,n)-category `E` of degree `n`,
based at the zero section `s₀`. The print has ⸤K(A, M )⸥. Not claimed: that the law of
`instGroup` is the one induced by `A × A → A`.
Not claimed: the printed group unless `C` is levelwise CW (see `DerivedSectionSpace`).
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def DerivedLowDegreeCohomology (m : ℕ) (_hm : m < n) : Type _ :=
  HomotopyGroup.Pi (n - m) (DerivedSectionSpace E.proj)
    (DerivedSectionSpace.ofSection E.zeroSection)

/-- `H^m(C; A)`, `m < n`, is a group: `π_{n-m}` of the space of derived sections, `n - m ≥ 1`.
Not claimed: commutativity when `n - m = 1`.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
instance DerivedLowDegreeCohomology.instGroup (m : ℕ) (hm : m < n) :
    Group (E.DerivedLowDegreeCohomology m hm) :=
  haveI : Nonempty (Fin (n - m)) := ⟨⟨0, by omega⟩⟩
  by unfold DerivedLowDegreeCohomology; infer_instance

/-- `H^m(C; A)` is abelian for `m + 2 ≤ n`: `π_{n-m}` of the space of derived sections,
`n - m ≥ 2`. Not claimed: commutativity when `n - m = 1`, which the source derives from the
addition `A × A → A` (not declared here).
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
instance DerivedLowDegreeCohomology.instCommGroup (m : ℕ) (hm : m < n) [Fact (m + 2 ≤ n)] :
    CommGroup (E.DerivedLowDegreeCohomology m hm) :=
  haveI : Nontrivial (Fin (n - m)) :=
    Fin.nontrivial_iff_two_le.2 (by have := (Fact.out : m + 2 ≤ n); omega)
  by unfold DerivedLowDegreeCohomology; infer_instance

/-- The small extension `Ĉ` of `C` determined by `η = [s] - [s']`, for `m ≥ n` and strict
sections `s, s'` (`SectionSpace`) of the projection `q : K(A, m + 1) → C` of the
Eilenberg–MacLane (∞,n)-category `F` of degree `m + 1`: the homotopy pullback of `s` and `s'`
over `K(A, m + 1)`, with its forgetful map `homotopyPullback.fst` to `C`. The bound `n ≤ m`
enters no body: it restricts where the declaration applies and changes no value. Not claimed:
that `Ĉ` depends only on `η`, nor that it is an (∞,n)-category.
Not claimed: that every class `η` comes from strict sections.
See more: Lurie, On the classification of topological field theories, Definition 3.5.15.
Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
def smallExtensionOfSections {m : ℕ} (F : C.EilenbergMacLane (m + 1)) (_hm : n ≤ m)
    (s s' : SectionSpace F.proj) : NFoldSimplicialObject n DeltaGenerated.{u} :=
  NFoldSimplicialObject.smallExtension s s'

end CategoryTheory.InftyNCategory.EilenbergMacLane

namespace CategoryTheory.NFoldSimplicialObject.MultiplicativeCoefficients

open DeltaGenerated

variable {n : ℕ} {C : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{u}} {m : ℕ}
  (M : MultiplicativeCoefficients C m)

/-- `H^m_⊗(C; A)`: path components of the space of derived symmetric monoidal sections of
`q : K(A, m) → C`, for `A` presented by `M`. Not claimed: that these are the isomorphism classes
of the source's symmetric monoidal sections (see `DerivedSectionSpace`).
See more: Lurie, On the classification of topological field theories, Variant 3.5.13.
Catalogue: qt-def-multiplicative-cohomology-h-m-c-a-of-a-symmetric-monoidal-n. -/
def DerivedMultiplicativeCohomology : Type _ :=
  ZerothHomotopy (DerivedSectionSpace (Functor.uncurry.map M.proj))

end CategoryTheory.NFoldSimplicialObject.MultiplicativeCoefficients
