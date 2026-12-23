import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.Corepresented
import Canon.Bridge.Proofs.DerivedGeometry.ConnectiveComplexes.PresentablyMonoidal
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.SiftedAlgebras
import Canon.Bridge.Proofs.InfinityCat.Sifted.Restriction
import Canon.InfinityCat.Conservative
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.Discrete
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.Monadicity.Transfer

/-!
# Properties of the maps out of polynomial algebra objects

When polynomial algebra objects are free on their variables, the values at a polynomial algebra of
the maps out of them are maps out of a free module of finite rank, evaluated on underlying
complexes.  So these values see discreteness and invertibility at one variable, and carry the
sifted colimits of polynomial algebra objects to colimits when maps out of the free modules carry
those of the underlying modules to colimits.

See more: Lurie, *Spectral algebraic geometry*, Proposition 25.1.2.2; *Higher algebra*,
Proposition 3.2.3.1.

## Main results

* `DerivedGeometry.mem_discreteAnimatedObjects_iff_oneVariable`
* `DerivedGeometry.mem_discreteAnimatedObjects_polynomialMaps_iff`
* `DerivedGeometry.isConservative_polynomialMaps`
* `DerivedGeometry.mapsToColimit_polynomialMaps`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat
open InfinityCat.FunctorNerve (smallNerve)

noncomputable section

namespace DerivedGeometry

/-- An animated algebra is discrete when its value at one variable is. -/
theorem mem_discreteAnimatedObjects_iff_oneVariable {k : Type u} [CommRing k]
    (A : (animatedAlgebras k) _⦋0⦌) :
    A ∈ discreteAnimatedObjects k ↔ SSet.infinityCategoryOfSpaces.IsDiscrete
      ((SSet.homOfVertex ((animatedAlgebras.ι k).app _ A)).app _
        (opVertex (⟨1⟩ : PolynomialAlgebraCat k))) := by
  refine ⟨fun h => h _, fun h => (mem_discreteAnimatedObjects_iff k A).2
    ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).1 A.2,
      (animatedAlgebras.isTruncated_zero_iff A).1 fun n hn => ?_⟩⟩
  have h' := (isDiscrete_iff_isHomotopyEquivalence_componentsUnit
    (valueKan k (SSet.homOfVertex A.1) (opVertex (⟨1⟩ : PolynomialAlgebraCat k))) _ rfl).1 h
  refine (animatedAlgebras.subsingleton_homotopyGroup_iff A n).2 ?_
  have hinj := animatedAlgebras.injective_evaluateClass_of_discrete
    (animatedAlgebras.value A ⟨1⟩) h' hn
  rw [← animatedAlgebras.kanObj_simplexValues] at hinj
  exact hinj

variable {k : Type u} [Field k] [CharZero k]
  [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})]
  (hX : HasSmallSimplices.{u} (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}))
  {Y : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶
    SSet.presheaves.{u} (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})}
  (hY : InfinityFoundations.IsYonedaEmbedding Y)
  {G : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶ animatedAlgebras k}
  (hGY : G ≫ animatedAlgebras.ι k = polynomialMaps Y)
  (hfree : ∀ R : PolynomialAlgebraCat k,
    IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k)) (variablesEdge R))

include hX hY hGY hfree

/-- An object goes to a discrete animated algebra exactly when its underlying complex is
discrete. -/
theorem mem_discreteAnimatedObjects_polynomialMaps_iff
    {g : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶
      SSet.kanComplexNerve.{u}}
    {θ : Edge SSet.kanComplexNerve.point (g.app _ ((moduleComplexes k).app (op ⦋0⦌)
      (nerveEquiv.symm (variablesModule (⟨1⟩ : PolynomialAlgebraCat k)))))}
    (hθ : IsUniversalArrow g θ)
    (hdisc : ∀ M, SSet.infinityCategoryOfSpaces.IsDiscrete (g.app _ M) ↔
      M ∈ discreteConnectiveComplexes k)
    (x : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌) :
    G.app _ x ∈ discreteAnimatedObjects k ↔
      (commutativeAlgebraForget (connectiveVectProj k)).app _ x ∈
        discreteConnectiveComplexes k := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have h := areNaturallyEquivalent_polynomialMaps_evalAt hX hY ⟨1⟩ (hfree _) hθ
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent h x
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  obtain ⟨e', he'⟩ := exists_isInvertibleEdge_of_iso i.symm
  have hv : (polynomialMaps Y ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
        (opVertex (⟨1⟩ : PolynomialAlgebraCat k))).app _ x =
      (SSet.homOfVertex ((animatedAlgebras.ι k).app _ (G.app _ x))).app _
        (opVertex (⟨1⟩ : PolynomialAlgebraCat k)) := by
    rw [← hGY]
    exact evalAt_app_eq_homOfVertex_app _ _
  rw [mem_discreteAnimatedObjects_iff_oneVariable, ← hv]
  exact ⟨fun hd => (hdisc _).1 (he.isDiscrete hd), fun hd => he'.isDiscrete ((hdisc _).2 hd)⟩

/-- The maps out of polynomial algebra objects are conservative. -/
theorem isConservative_polynomialMaps
    {g : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶
      SSet.kanComplexNerve.{u}}
    {θ : Edge SSet.kanComplexNerve.point (g.app _ ((moduleComplexes k).app (op ⦋0⦌)
      (nerveEquiv.symm (variablesModule (⟨1⟩ : PolynomialAlgebraCat k)))))}
    (hθ : IsUniversalArrow g θ) (hg : IsConservative g) : IsConservative G := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := isSymmetricMonoidal_connectiveVectProj k
  have h := areNaturallyEquivalent_polynomialMaps_evalAt hX hY ⟨1⟩ (hfree _) hθ
  intro a b e he
  refine isConservative_commutativeAlgebraForget _ (hg _ ?_)
  have h' := he.map (animatedAlgebras.ι k ≫
    SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (⟨1⟩ : PolynomialAlgebraCat k)))
  refine isInvertibleEdge_of_edge_eq rfl ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent h e).1
    (isInvertibleEdge_of_edge_eq ?_ h'))
  rw [← hGY]
  rfl

/-- Sifted colimits of polynomial algebra objects go to colimits of animated algebras. -/
theorem mapsToColimit_polynomialMaps
    (hcol : ∀ R : PolynomialAlgebraCat k,
      ∃ (g : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶
          SSet.kanComplexNerve.{u})
        (θ : Edge SSet.kanComplexNerve.point (g.app _ ((moduleComplexes k).app (op ⦋0⦌)
          (nerveEquiv.symm (variablesModule R))))),
        IsUniversalArrow g θ ∧ ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)),
          InfinityCat.IsSifted K → ∀ (q : K ⟶ smallNerve.{u} (PolynomialAlgebraCat k))
            (h : K ⊗ Δ[1] ⟶ (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})) z,
            ι₀ ≫ h =
              q ≫ polynomialIncl k ≫ nerveMap (algebraToModule k) ≫ moduleComplexes k →
              IsColimitCocone h z → IsColimitCocone (h ≫ g) (g.app _ z))
    (K : SSet.{u + 1}) (hK : ∀ n, Small.{u} (K.obj n)) (hs : InfinityCat.IsSifted K)
    (q : K ⟶ smallNerve.{u} (PolynomialAlgebraCat k))
    (c : (SSet.coconeSpace (q ≫ polynomialIncl k ≫ toAlgebraObjects k)) _⦋0⦌)
    (hc : SSet.IsColimitCocone c) : SSet.MapsToColimit G c := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := animatedAlgebras.quasicategory k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨connectiveVect k, connectiveVectProj k, isSymmetricMonoidal_connectiveVectProj k⟩
  have hU : InfinityCat.PreservesSiftedColimits.{u}
      (commutativeAlgebraForget (connectiveVectProj k)) :=
    preservesSiftedColimits_commutativeAlgebraForget (C := C)
      (isPresentablySymmetricMonoidal_connectiveVect k) ‹_›
  have hcU := InfinityCat.PreservesSiftedColimits.isColimitCocone_comp hU hK hs
    (isColimitCocone_of_sset hc)
  have h₀ : ι₀ ≫ coconeCylinder c ≫ commutativeAlgebraForget (connectiveVectProj k) =
      q ≫ polynomialIncl k ≫ nerveMap (algebraToModule k) ≫ moduleComplexes k := by
    rw [← Category.assoc, ι₀_coconeCylinder, ← toAlgebraObjects_forget]
    simp only [Category.assoc]
  refine (mapsToColimit_iff_isColimitCocone G c).2 (IsColimitCocone.of_fullInclusion
    (F := animatedAlgebras.ι k) (isFullInclusion_infinityCat_fullSubcomplex _)
    (isColimitCocone_of_evalAt ?_ fun r => ?_))
  · rw [← Category.assoc, ← Category.assoc, (isColimitCocone_of_sset hc).choose, const_comp,
      const_comp]
  · obtain ⟨R, rfl⟩ : ∃ R, r = opVertex R :=
      ⟨(AsSmall.down.obj (r.obj 0)).unop, ComposableArrows.ext₀ rfl⟩
    obtain ⟨g, θ, hθ, hg⟩ := hcol R
    have key := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent
      (areNaturallyEquivalent_polynomialMaps_evalAt hX hY R (hfree R) hθ)
      (isColimitCocone_of_sset hc).choose).2
        (by
          have hgU := hg K hK hs q _ _ h₀ hcU
          rw [Category.assoc] at hgU
          exact hgU)
    rw [← hGY] at key
    simpa only [Category.assoc, NatTrans.comp_app_apply] using key

end DerivedGeometry

end
