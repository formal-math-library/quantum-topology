import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Colimit
import Canon.Bridge.Proofs.InfinityCat.FilteredCones
import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.DerivedCategory.FilteredHomology.CoconeHomology
import Canon.Lemmas.InfinityCat.DerivedColimit.DiagramComplex
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# Filtered colimits of complexes without homology in positive degrees

In the derived infinity-category of a Grothendieck abelian category the colimit of a small
filtered diagram is a fibrant replacement of the apex of its universal cocone, which has no
homology in a degree in which the diagram has none.  So the objects without homology above a
given degree are closed under filtered colimits (Lurie, *Higher algebra*, Proposition 1.3.5.21).

## Main results

* `InfinityCat.isClosedUnderFilteredColimits_derivedLE`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite MonoidalCategory

noncomputable section

namespace InfinityCat

open EnrichedDGCategory DGNerve

variable (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- **The objects without homology above a degree are closed under filtered colimits.** -/
theorem isClosedUnderFilteredColimits_derivedLE (n : ℤ) :
    IsClosedUnderFilteredColimits.{w} (derivedInfinityCategory A) (derivedLE A n) := by
  intro K hK p e hfilt he hp
  have : Quasicategory (derivedInfinityCategory A) := quasicategory_derivedInfinityCategory A
  have : ∀ m, Small.{w} (K _⦋m⦌) := fun m => hK _
  have hcoprod : ∀ (I : Type (max u v)) [Small.{w} I], Limits.HasColimitsOfShape (Discrete I) A :=
    fun I _ => hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink I).symm)
  have : ∀ X, Limits.HasColimitsOfShape (Discrete (K.obj X)) A := fun X =>
    have := hK X
    hcoprod _
  have : ∀ m, Limits.HasColimitsOfShape (Discrete (K.nonDegenerate m)) A := fun m => hcoprod _
  have : HasCoproductsOfShape (Σ a : ℕ, K.nonDegenerate a) A := hcoprod _
  let q := p ≫ (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
    {x | IsFibrantComplex A (x.obj 0)}).ι
  obtain ⟨c, hc, -⟩ := DiagramComplex.exists_isUniversal q
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  have := (hη (DiagramComplex.diagramComplex q)).1
  have := (hη (DiagramComplex.diagramComplex q)).2
  have hc' : c.IsUniversal {M | IsFibrantComplex A M} :=
    ⟨fun _ => hc.eq_zero trivial, fun _ => hc.exists_comp_eq trivial⟩
  obtain ⟨h, x, hp₀, hh, hx⟩ := exists_isColimitCocone_derived c hc'
    (R.obj (DiagramComplex.diagramComplex q)).property (η.app (DiagramComplex.diagramComplex q))
  obtain ⟨f, hf⟩ := hh.exists_isInvertibleEdge (isColimitCocone_of_sset he)
    (hp₀.trans (ι₀_coconeCylinder e).symm)
  have hiso := (isInvertibleEdge_iff_isIso_class f).1 hf
  refine mem_derivedLE_of_iso ⟨@asIso _ _ _ _ _ hiso⟩
    fun i hi => ?_
  have hT : IsZero ((DiagramComplex.diagramComplex q).homology i) := by
    refine IsZero.of_iso (FilteredHomology.isZero_homology_of_isUniversal.{w}
      (FilteredHomology.hasFiniteCones_of_isCardinalFiltered hfilt) hc'
      (fun _ hM => hM) (-i) fun l => ?_) (homologyReindexIso _ (-i) i (neg_neg i)).symm
    refine IsZero.of_iso (hp l i hi) (homologyReindexIso _ (-i) i (neg_neg i) ≪≫ eqToIso ?_)
    rw [show (c.simplex l).obj 0 = derivedUnderlying A (p.app _ l) from
      congrFun (congrArg Simplex.obj (c.map_castSucc l)) 0]
  refine (congrArg (fun M => IsZero (HomologicalComplex.homology M i)) hx).mpr ?_
  exact hT.of_iso (asIso (HomologicalComplex.homologyMap
    (η.app (DiagramComplex.diagramComplex q)) i)).symm

end InfinityCat

end
