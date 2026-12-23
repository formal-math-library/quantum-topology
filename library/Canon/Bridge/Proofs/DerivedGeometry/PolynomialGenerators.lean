import Canon.Bridge.Proofs.DerivedGeometry.PolynomialDensity
import Canon.Bridge.Proofs.DerivedGeometry.PolynomialFullyFaithful
import Canon.Bridge.Proofs.DerivedGeometry.PolynomialSums
import Canon.DerivedGeometry.AlgebrasAgree
import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Polynomial algebras among animated algebras

Over a `ℚ`-algebra the constant points make the discrete animated algebra of a polynomial algebra
the animated algebra of that algebra in degree zero, naturally; polynomial algebras are embedded
fully faithfully and densely in animated algebras.

See more: Lurie, *Spectral algebraic geometry*, Section 25.1.1; *Higher topos theory*,
Proposition 5.5.8.22.

## Main results

* `DerivedGeometry.areNaturallyEquivalent_polynomialIncl`: the two inclusions agree.
* `DerivedGeometry.isFullyFaithful_polynomial`, `DerivedGeometry.isExtendedAt_proj_animated`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory SSet InfinityCat
open InfinityCat.FunctorNerve (smallNerve mapOfFunctor evalNerve ofFunctorNerve)

noncomputable section

namespace InfinityCat

/-- Maps of nerves of isomorphic functors are naturally equivalent. -/
theorem natEquiv_mapOfFunctor {A : Type} [Category.{u} A] {D : Type (u + 1)} [Category.{u} D]
    {F G : A ⥤ D} (e : F ≅ G) : SSet.NatEquiv (mapOfFunctor F) (mapOfFunctor G) := by
  let X : SSet.{u + 1} := nerve (A ⥤ D)
  have hv : ∀ F : A ⥤ D, (ofFunctorNerve A D).app (op ⦋0⦌) (nerveEquiv.symm F : X _⦋0⦌) =
      diagramVertex (mapOfFunctor F) := fun F => by
    refine (SSet.diagramVertex_homOfVertex_eq _).symm.trans
      (congrArg diagramVertex ((DerivedGeometry.homOfVertex_curry (evalNerve A D) _).trans ?_))
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine CategoryTheory.Functor.hext (fun i => rfl) fun i j f => heq_of_eq ?_
    exact Category.id_comp _
  have h : ((ihom (smallNerve.{u} A)).obj (nerve D)).VertexIso _ _ :=
    nonempty_hoIso_map (ofFunctorNerve A D) (a := (nerveEquiv.symm F : X _⦋0⦌))
      (b := (nerveEquiv.symm G : X _⦋0⦌))
      (nonempty_hoIso_of_edge (nerve.edgeMk e.hom) (isInvertibleEdge_edgeMk_of_isIso e.hom))
  rw [hv, hv] at h
  exact h

end InfinityCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The pairs of chains of polynomial algebras, as chains of pairs. -/
def pairChains : opIndex (PolynomialAlgebraCat k) ⊗ smallNerve.{u} (PolynomialAlgebraCat k) ⟶
    smallNerve.{u} ((PolynomialAlgebraCat k)ᵒᵖ × PolynomialAlgebraCat k) where
  app d := ↾fun (p : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len ×
      ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)) d.unop.len) =>
    Functor.prod' (p.1 ⋙ AsSmall.down) (p.2 ⋙ AsSmall.down) ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- The points of a polynomial algebra at another, as a functor of both. -/
def polynomialPairPoints : (PolynomialAlgebraCat k)ᵒᵖ × PolynomialAlgebraCat k ⥤ InfinityCat.Kan.{u} where
  obj p := (cyclePoints ((polynomialInclusion k).obj p.2).1).obj p.1
  map {p q} f := (cyclePoints ((polynomialInclusion k).obj p.2).1).map f.1 ≫
    (CoherentNerve.underlying (enrichedPointsAt q.1.unop)).map ((polynomialInclusion k).map f.2)
  map_id p := by
    rw [prod_id_fst, prod_id_snd, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans ((CoherentNerve.underlying (enrichedPointsAt p.1.unop)).map_id _)
  map_comp f g := by
    rw [prod_comp_fst, prod_comp_snd, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    rfl

variable [Algebra ℚ k]

/-- The constant points, as an isomorphism of functors of two polynomial algebras. -/
def constantPointsIso :
    AsSmall.up.{u, 0, u + 1}.prod (polynomialToCommAlg k) ⋙ algebraPoints k ≅
      polynomialPairPoints k :=
  NatIso.ofComponents (fun p => by
      exact (ObjectProperty.fullyFaithfulι _).preimageIso
        (@asIso _ _ _ _ (constantPoints p.2 p.1.unop).hom (isIso_constantPoints p.2 p.1.unop)))
    fun {p q} f => by
    apply ObjectProperty.hom_ext
    ext l g
    refine AlgHom.ext fun x => Subtype.ext ?_
    exact (congrArg (fun h : CommDGAlgCat.ofAlgebra k p.2.Ring ⟶ _ => h.hom.toAlgHom _)
      (constants_tensorFormsHom (polynomialMap f.2) l)).symm

omit [Algebra ℚ k] in
/-- The discrete points of polynomial algebras are given by a functor of two of them. -/
theorem polynomialIncl_algebraPointsMap :
    (opIndex (PolynomialAlgebraCat k) ◁ polynomialIncl k) ≫ algebraPointsMap k =
      pairChains k ≫ mapOfFunctor
          (AsSmall.up.{u, 0, u + 1}.prod (polynomialToCommAlg k) ⋙ algebraPoints k) ≫
        CoherentNerve.ofNerve InfinityCat.Kan.{u} := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

omit [Algebra ℚ k] in
/-- The cycle points of polynomial algebras are given by a functor of two of them. -/
theorem polynomialYoneda_pairing :
    (opIndex (PolynomialAlgebraCat k) ◁ polynomialYoneda k) ≫ pairing k =
      pairChains k ≫ mapOfFunctor (polynomialPairPoints k) ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u} := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

/-- **The discrete animated algebras of polynomial algebras are their images.** -/
theorem areNaturallyEquivalent_polynomialIncl [Quasicategory (animatedAlgebras k)] :
    AreNaturallyEquivalent (polynomialIncl k ≫ animatedAlgebras.ofAlgebraFunctor k)
      (polynomialYoneda k ≫ toAnimated k) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  refine areNaturallyEquivalent_of_comp_ι
    (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv ?_)
  change SSet.NatEquiv (polynomialIncl k ≫ curry (algebraPointsMap k))
    (polynomialYoneda k ≫ curry (pairing k))
  rw [← curry_natural_left, ← curry_natural_left, polynomialIncl_algebraPointsMap,
    polynomialYoneda_pairing]
  exact CobordismGeneral.Localisation.natEquiv_curry
    (CobordismGeneral.Localisation.natEquiv_comp_left _
      (CobordismGeneral.Localisation.natEquiv_comp_right
        (natEquiv_mapOfFunctor (constantPointsIso k)) _))

/-- **Polynomial algebras are embedded fully faithfully in animated algebras.** -/
theorem isFullyFaithful_polynomial [Quasicategory (animatedAlgebras k)] :
    InfinityCat.IsFullyFaithful (polynomialYoneda k ≫ toAnimated k) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  refine isFullyFaithful_iff.2 fun x y => ?_
  obtain ⟨a', rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨a, rfl⟩ : ∃ a, AsSmall.up.obj a = a' := ⟨AsSmall.down.obj a', rfl⟩
  obtain ⟨η, hη, hu⟩ := exists_universal_evalAt a
  exact IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap_of_comp_eq
    (polynomialYoneda k ≫ toAnimated k) (animatedValueAt k a) (polynomialYoneda_evalAt a) rfl η hu
    (fun e he => isUniversalArrow_of_corepresentable _ (coyoneda.obj (op a)) (polynomialPointsOut a)
      (fun b => isHomotopyEquivalence_constantPoints b a) a (𝟙 a)
      (fun b => ⟨fun f g h => by simpa using h, fun g => ⟨g, by simp⟩⟩) e (he.trans hη)) y

/-- Polynomial algebras are dense in animated algebras. -/
theorem isExtendedAt_proj_animated [Quasicategory (animatedAlgebras k)]
    (F : (animatedAlgebras k) _⦋0⦌) :
    KanExtensions.IsExtendedAt (mapCollage.IsSource (polynomialYoneda k ≫ toAnimated k))
      (mapCollage.proj (polynomialYoneda k ≫ toAnimated k))
      ((mapCollage.inclBase (polynomialYoneda k ≫ toAnimated k)).app _ F) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have hι : SSet.IsFullInclusion (animatedAlgebras.ι k) := isFullInclusion_infinityCat_fullSubcomplex _
  have h := isExtendedAt_proj_polynomial k ((animatedAlgebras.ι k).app _ F)
  have e : polynomialYoneda k ≫ toPresheaves k =
      (polynomialYoneda k ≫ toAnimated k) ≫ animatedAlgebras.ι k := rfl
  rw [e] at h
  exact isExtendedAt_proj_of_fullInclusion _ hι h

end DerivedGeometry

end
