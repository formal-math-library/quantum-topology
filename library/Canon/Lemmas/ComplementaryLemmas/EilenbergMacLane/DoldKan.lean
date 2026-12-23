import Canon.AlgebraicTopology.HigherStack.Gerbe
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.Cocycles
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.OmegaInfinity
import Mathlib.AlgebraicTopology.DoldKan.Equivalence

/-!
# The space of a complex and the Dold–Kan correspondence

The maps from a simplicial set `X` to the simplicial abelian group that the Dold–Kan correspondence
attaches to a chain complex `L` are the maps of complexes from the normalised chains of `X` to `L`.
The maps to the space of `L` are those from all chains.  Normalised chains are a deformation retract
of all chains, naturally in `X`, so the two simplicial sets are homotopy equivalent.  In particular
the space of an abelian group `A` in cohomological degree `-d` is the Eilenberg–MacLane space
`K(A, d)` of the Dold–Kan correspondence.

## Main definitions and results

* `ComplementaryLemmas.EilenbergMacLane.normalisedAdj`: the maps to the Dold–Kan simplicial set.
* `ComplementaryLemmas.EilenbergMacLane.exists_retract`: it is a deformation retract of the space.
* `ComplementaryLemmas.EilenbergMacLane.nonempty_iso_eilenbergMacLane`: the case of `K(A, d)`.
-/

open CategoryTheory Limits Simplicial AlgebraicTopology AlgebraicTopology.DoldKan Opposite
open InfinityCat
open InfinityCat.SpacesProduct (edgeOfHom homotopyHom_edgeOfHom_comp homotopyHom_eq_id_of_edgeOfHom)
open DerivedGeometry (homotopyHom_edgeOfHom_eq_iff)

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

/-- The free simplicial abelian group on a simplicial set. -/
abbrev freeGroup : SSet.{0} ⥤ SimplicialObject AddCommGrpCat.{0} :=
  (Functor.whiskeringRight _ _ _).obj (sigmaConst.obj (AddCommGrpCat.of ℤ))

/-- The simplicial set of a simplicial abelian group. -/
abbrev underlyingSet : SimplicialObject AddCommGrpCat.{0} ⥤ SSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat.{0})

/-- Maps from the integers to an abelian group are its elements. -/
def coyonedaIso : coyoneda.obj (op (AddCommGrpCat.of ℤ)) ≅ forget AddCommGrpCat.{0} :=
  NatIso.ofComponents
    (fun A => (ConcreteCategory.homEquiv.trans (zmultiplesHom A).symm :
      (AddCommGrpCat.of ℤ ⟶ A) ≃ A).toIso) fun _ => rfl

/-- The free simplicial abelian group is left adjoint to the underlying simplicial set. -/
def freeAdj : freeGroup ⊣ underlyingSet :=
  ((sigmaConstAdj (AddCommGrpCat.of ℤ)).ofNatIsoRight coyonedaIso).whiskerRight SimplexCategoryᵒᵖ

/-- Maps to the simplicial set that the Dold–Kan correspondence attaches to a complex are maps of
complexes from the normalised chains. -/
def normalisedAdj :
    freeGroup ⋙ normalizedMooreComplex AddCommGrpCat.{0} ⊣ Γ₀ ⋙ underlyingSet :=
  freeAdj.comp (CategoryTheory.Abelian.DoldKan.equivalence (A := AddCommGrpCat.{0})).toAdjunction

/-- The simplicial set that the Dold–Kan correspondence attaches to a complex is a deformation
retract of the space of the complex. -/
theorem exists_retract (L : ChainComplex AddCommGrpCat.{0} ℕ) :
    ∃ (f : (Γ₀ ⋙ underlyingSet).obj L ⟶ space.obj (L.extend ComplexShape.embeddingDownNat))
      (g : space.obj (L.extend ComplexShape.embeddingDownNat) ⟶ (Γ₀ ⋙ underlyingSet).obj L),
      f ≫ g = 𝟙 _ ∧ Nonempty (SSet.Homotopy (g ≫ f) (𝟙 _)) := by
  let e := ComplexShape.embeddingDownNat
  let K := (Γ₀ ⋙ underlyingSet).obj L
  let S := space.obj (L.extend e)
  let E := e.extendFunctor AddCommGrpCat.{0}
  let i (X : SSet.{0}) := inclusionOfMooreComplexMap (freeGroup.obj X)
  let r (X : SSet.{0}) := PInftyToNormalizedMooreComplex (freeGroup.obj X)
  have hir (X : SSet.{0}) : i X ≫ r X = 𝟙 _ :=
    (splitMonoInclusionOfMooreComplexMap (freeGroup.obj X)).id
  let t := (normalisedAdj.homEquiv K L).symm (𝟙 K)
  let w : S.chainComplex (AddCommGrpCat.of ℤ) ⟶ L :=
    E.preimage ((adj.homEquiv S (L.extend e)).symm (𝟙 S))
  have hw : E.map w = (adj.homEquiv S (L.extend e)).symm (𝟙 S) := E.map_preimage _
  let f : K ⟶ S := adj.homEquiv K (L.extend e) (E.map (r K ≫ t))
  let g : S ⟶ K := normalisedAdj.homEquiv S L (i S ≫ w)
  have hf : SSet.chainComplexMap f (AddCommGrpCat.of ℤ) ≫ w = r K ≫ t := by
    refine E.map_injective ((E.map_comp _ _).trans ((congrArg (_ ≫ ·) hw).trans ?_))
    exact (adj.homEquiv_naturality_left_symm f (𝟙 S)).symm.trans
      ((congrArg _ (Category.comp_id f)).trans (Equiv.symm_apply_apply _ _))
  refine ⟨f, g, ?_, ?_⟩
  · refine (normalisedAdj.homEquiv_naturality_left f (i S ≫ w)).symm.trans ?_
    refine (congrArg (normalisedAdj.homEquiv K L) ?_).trans (Equiv.apply_symm_apply _ (𝟙 K))
    have hn : (freeGroup ⋙ normalizedMooreComplex AddCommGrpCat.{0}).map f ≫ i S =
        i K ≫ SSet.chainComplexMap f (AddCommGrpCat.of ℤ) :=
      (inclusionOfMooreComplex AddCommGrpCat.{0}).naturality (freeGroup.map f)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (i K ≫ ·) hf).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) (hir K)).trans
          (Category.id_comp t))))))
  · have hg : SSet.chainComplexMap g (AddCommGrpCat.of ℤ) ≫ r K ≫ t = (r S ≫ i S) ≫ w := by
      have hn : SSet.chainComplexMap g (AddCommGrpCat.of ℤ) ≫ r K =
          r S ≫ (freeGroup ⋙ normalizedMooreComplex AddCommGrpCat.{0}).map g :=
        PInftyToNormalizedMooreComplex_naturality (freeGroup.map g)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) hn).trans
        ((Category.assoc _ _ _).trans ((congrArg (r S ≫ ·) ?_).trans (Category.assoc _ _ _).symm)))
      refine (normalisedAdj.homEquiv_naturality_left_symm g (𝟙 K)).symm.trans ?_
      exact (congrArg _ (Category.comp_id g)).trans (Equiv.symm_apply_apply _ _)
    have h : Homotopy ((r S ≫ i S) ≫ w) w :=
      (Homotopy.ofEq (congrArg (· ≫ w)
        (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap _))).trans
          (((homotopyPInftyToId (freeGroup.obj S)).compRight w).trans
            (Homotopy.ofEq (Category.id_comp w)))
    have h' := (nonempty_homotopy_iff (E.map ((r S ≫ i S) ≫ w)) (E.map w)).2 ⟨h.extend e⟩
    have h₀ : adj.homEquiv S (L.extend e) (E.map ((r S ≫ i S) ≫ w)) = g ≫ f := by
      refine Eq.trans (congrArg _ ?_) (adj.homEquiv_naturality_left g (E.map (r K ≫ t)))
      exact (congrArg E.map hg.symm).trans (E.map_comp _ _)
    have h₁ : adj.homEquiv S (L.extend e) (E.map w) = 𝟙 S :=
      (congrArg _ hw).trans (Equiv.apply_symm_apply _ _)
    exact h₀ ▸ h₁ ▸ h'

/-- Homotopy equivalent Kan complexes are isomorphic in the homotopy category of spaces. -/
theorem nonempty_iso_of_homotopy {X Y : InfinityCat.Kan.{0}} {f : X.obj ⟶ Y.obj}
    {g : Y.obj ⟶ X.obj} (hfg : Nonempty (SSet.Homotopy (f ≫ g) (𝟙 X.obj)))
    (hgf : Nonempty (SSet.Homotopy (g ≫ f) (𝟙 Y.obj))) :
    Nonempty (homotopyObj (CoherentNerve.vertexOf X) ≅ homotopyObj (CoherentNerve.vertexOf Y)) := by
  have key {X Y : InfinityCat.Kan.{0}} {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ X.obj}
      (h : Nonempty (SSet.Homotopy (f ≫ g) (𝟙 X.obj))) : mapClass f ≫ mapClass g = 𝟙 _ :=
    (homotopyHom_edgeOfHom_comp _ _).trans (((homotopyHom_edgeOfHom_eq_iff _ _).2 h).trans
      (homotopyHom_eq_id_of_edgeOfHom (edgeOfHom (𝟙 X)) rfl))
  exact ⟨⟨mapClass f, mapClass g, key hfg, key hgf⟩⟩

/-- The space of an abelian group in cohomological degree `-d` is the Eilenberg–MacLane space
`K(A, d)` of the Dold–Kan correspondence. -/
theorem nonempty_iso_eilenbergMacLane (A : AddCommGrpCat.{0}) (d : ℕ)
    (h : (SSet.eilenbergMacLane A d).KanComplex) :
    Nonempty (homotopyObj (CoherentNerve.vertexOf
        (⟨SSet.eilenbergMacLane A d, h⟩ : InfinityCat.Kan.{0})) ≅
      homotopyObj (CoherentNerve.vertexOf (spaceKan (shifted A d)))) := by
  let L := (HomologicalComplex.single AddCommGrpCat.{0} (.down ℕ) d).obj A
  let φ : L.extend ComplexShape.embeddingDownNat ≅ shifted A d :=
    HomologicalComplex.extendSingleIso _ A d _ (ComplexShape.embeddingDownNat_f d)
  obtain ⟨f, g, hfg, hgf⟩ := exists_retract L
  have h₁ := nonempty_iso_of_homotopy (X := ⟨SSet.eilenbergMacLane A d, h⟩) (Y := spaceKan _)
    ⟨.ofEq (congrArg _ hfg)⟩ hgf
  have h₂ := nonempty_iso_of_homotopy (X := spaceKan _) (Y := spaceKan _)
    ⟨.ofEq (congrArg _ (space.mapIso φ).hom_inv_id)⟩
    ⟨.ofEq (congrArg _ (space.mapIso φ).inv_hom_id)⟩
  exact ⟨h₁.some ≪≫ h₂.some⟩

end ComplementaryLemmas.EilenbergMacLane
