import Canon.Bridge.Proofs.DerivedGeometry.AlgebrasAgree.MapsFromPolynomials
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscretePartEquivalence
import Canon.Bridge.Proofs.InfinityCat.Sifted.UniversalElementEdges
import Canon.Lemmas.InfinityCat.EdgeFields
import Canon.Lemmas.InfinityCat.Proofs.ConservativeGeneration

/-!
# Maps out of polynomial algebras, compared with the algebra maps

Let `Y` be a Yoneda embedding of the commutative algebra objects in connective complexes and
suppose that polynomial algebra objects are free on their variables.  The elements of `Y` at the
identities of polynomial algebra objects show that a map `G` to animated algebras with values the
maps out of polynomial algebra objects takes ordinary algebras to their discrete animated algebras
and is fully faithful out of polynomial algebra objects.

See more: Lurie, *Spectral algebraic geometry*, Proposition 25.1.2.2 and Remark 25.1.1.3.

## Main results

* `DerivedGeometry.areNaturallyEquivalent_toAlgebraObjects_comp`
* `DerivedGeometry.isHomotopyEquivalence_mapSpaceMap_polynomial`
-/

universe w u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityFoundations

/-- A value of the adjoint functor is a value of evaluation at the source. -/
theorem adjointFunctor_app_eq {C : SSet.{w + 1}} (j : C ⟶ SSet.presheaves.{w} C) (a : C.op _⦋0⦌)
    (x : C _⦋0⦌) :
    (adjointFunctor j).app (op ⦋0⦌) (a, x) =
      (j ≫ SSet.evalAt SSet.kanComplexNerve.{w} a).app (op ⦋0⦌) x := by
  rw [← lift_const_adjointFunctor]
  exact congrArg (fun b => (adjointFunctor j).app (op ⦋0⦌) (b, x))
    (SSet.const_app_vertex a x).symm

end InfinityFoundations

namespace InfinityCat

/-- Universality of an edge passes along equalities of functors. -/
theorem IsUniversalArrow.of_map_eq {D E : SSet.{u}} {G G' : D ⟶ E} {c : E _⦋0⦌} {d d' : D _⦋0⦌}
    {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e) (hG : G' = G) (hd : d' = d)
    (e' : Edge c (G'.app _ d')) (h : e'.edge = e.edge) : IsUniversalArrow G' e' := by
  subst hG hd
  rwa [SSet.Edge.ext h]

end InfinityCat

namespace DerivedGeometry

open InfinityFoundations (adjointFunctor IsYonedaEmbedding)

variable {k : Type u} [Field k] [CharZero k]
  [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})]
  {Y : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶
    SSet.presheaves.{u} (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})}

omit [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})] in
/-- The maps out of polynomial algebra objects into ordinary algebras, in both variables. -/
theorem curry_polynomialSources_adjointFunctor :
    curry ((polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y) =
      toAlgebraObjects k ≫ polynomialMaps Y := by
  rw [adjointFunctor, InfinityFoundations.evaluation, MonoidalCategory.tensorHom_def, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← uncurry_eq, ← curry_pre_app, curry_uncurry,
    polynomialMaps, Category.assoc]

omit [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})] in
/-- The elements of a Yoneda embedding at polynomial algebra objects. -/
theorem exists_polynomialElements (hY : IsYonedaEmbedding Y) :
    ∃ η : ∀ R : PolynomialAlgebraCat k, Edge (X := SSet.infinityCategoryOfSpaces.{u})
        SSet.kanComplexNerve.point.{u}
        (((polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y).app _
          (opVertex R, nerveEquiv.symm (CommAlgCat.of k R.Ring))),
      (∀ R, ∃ η₁ : Edge SSet.kanComplexNerve.point.{u} ((Y ≫ SSet.evalAt SSet.kanComplexNerve.{u}
          ((polynomialSources k).app _ (opVertex R))).app _ (polynomialObject R)),
        η₁.edge = (η R).edge ∧ IsUniversalArrow (Y ≫ SSet.evalAt SSet.kanComplexNerve.{u}
          ((polynomialSources k).app _ (opVertex R))) η₁) ∧
      ∀ {R S : PolynomialAlgebraCat k} (h : R ⟶ S),
        HomotopyCategory.homMk (η R).toTruncated ≫ HomotopyCategory.homMk
          ((pointsEdge (𝟙 R) (CommAlgCat.ofHom h : CommAlgCat.of k R.Ring ⟶ _)).map
            ((polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y)).toTruncated =
        HomotopyCategory.homMk (η S).toTruncated ≫ HomotopyCategory.homMk
          ((pointsEdge h (𝟙 (CommAlgCat.of k S.Ring))).map
            ((polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y)).toTruncated := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory SSet.kanComplexNerve.{u} := SSet.quasicategory_kanComplexNerve
  obtain ⟨el, hel, hun⟩ := hY.exists_elements
  let a : PolynomialAlgebraCat k →
      (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}).op _⦋0⦌ :=
    fun R => (polynomialSources k).app _ (opVertex R)
  have ha : ∀ R, SSet.opObjEquiv (a R) = polynomialObject R := polynomialSources_opVertex
  have ht : ∀ R, ∃ η₁ : Edge SSet.kanComplexNerve.point.{u}
      ((Y ≫ SSet.evalAt SSet.kanComplexNerve.{u} (a R)).app _ (polynomialObject R)),
      η₁.edge = (el (TwistedArrow.idArrow (polynomialObject R))).edge ∧
        IsUniversalArrow (Y ≫ SSet.evalAt SSet.kanComplexNerve.{u} (a R)) η₁ := fun R => by
    obtain ⟨η, hη, hu⟩ := (hun (a R)).1
    refine ⟨η.ofEq rfl (congrArg ((Y ≫ SSet.evalAt SSet.kanComplexNerve.{u} (a R)).app _) (ha R)),
      hη.trans (congrArg (fun x => (el (TwistedArrow.idArrow x)).edge) (ha R)),
      hu.of_map_eq rfl (ha R).symm _ rfl⟩
  choose η₁ hη₁ hu₁ using ht
  let η : ∀ R : PolynomialAlgebraCat k, Edge (X := SSet.infinityCategoryOfSpaces.{u})
      SSet.kanComplexNerve.point.{u}
      (((polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y).app _
        (opVertex R, nerveEquiv.symm (CommAlgCat.of k R.Ring))) := fun R =>
    Edge.mk (η₁ R).edge (η₁ R).src_eq ((η₁ R).tgt_eq.trans
      (InfinityFoundations.adjointFunctor_app_eq Y (a R) (polynomialObject R)).symm)
  have hη : ∀ R, (η R).edge = (η₁ R).edge := fun R => edgeSimplex_mk _ _ _
  refine ⟨η, fun R => ⟨η₁ R, (hη R).symm, hu₁ R⟩, fun {R S} h => ?_⟩
  let J := toAlgebraObjects k
  let f : CommAlgCat.of k R.Ring ⟶ CommAlgCat.of k S.Ring := CommAlgCat.ofHom h
  -- the edge of `h`, and the twisted arrows of the identities of its ends
  obtain ⟨w, ε₁, ε₂, h₁, h₂⟩ := TwistedArrow.exists_edges_idArrow ((nerve.edgeMk f).map J :
    Edge (polynomialObject R) (polynomialObject S))
  have hid : ∀ T : PolynomialAlgebraCat k, (Edge.id (polynomialObject T)).edge =
      J.app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 (CommAlgCat.of k T.Ring))) := fun T =>
    congrArg Edge.edge ((Edge.map_id _ J).symm.trans
      (congrArg (Edge.map · J) (nerve.edgeMk_id (CommAlgCat.of k T.Ring)).symm))
  have hsrc : ∀ {R' S' : PolynomialAlgebraCat k} (h' : R' ⟶ S'),
      (polynomialSources k).app (op ⦋1⦌) (opEdge h') =
        SSet.opObjEquiv.symm (J.app (op ⦋1⦌) (ComposableArrows.mk₁
          (CommAlgCat.ofHom h' : CommAlgCat.of k R'.Ring ⟶ CommAlgCat.of k S'.Ring))) :=
    fun h' => congrArg (J.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  have p₁ : (ε₁.map (twistedDiagonal _)).edge = (polynomialSources k ⊗ₘ J).app (op ⦋1⦌)
      (pointsEdge h (𝟙 (CommAlgCat.of k S.Ring))).edge :=
    h₁.trans (Prod.ext (hsrc h).symm (hid S))
  have p₂ : (ε₂.map (twistedDiagonal _)).edge = (polynomialSources k ⊗ₘ J).app (op ⦋1⦌)
      (pointsEdge (𝟙 R) f).edge :=
    h₂.trans (Prod.ext ((congrArg SSet.opObjEquiv.symm (hid R)).trans (hsrc (𝟙 R)).symm) rfl)
  have q₁ : ((ε₁.map (twistedDiagonal _)).map (adjointFunctor Y)).edge =
      ((pointsEdge h (𝟙 (CommAlgCat.of k S.Ring))).map
        ((polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y)).edge :=
    congrArg ((adjointFunctor Y).app (op ⦋1⦌)) p₁
  have q₂ : ((ε₂.map (twistedDiagonal _)).map (adjointFunctor Y)).edge =
      ((pointsEdge (𝟙 R) f).map
        ((polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y)).edge :=
    congrArg ((adjointFunctor Y).app (op ⦋1⦌)) p₂
  let c : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
      (((polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y).app _
        (opVertex R, nerveEquiv.symm (CommAlgCat.of k S.Ring))) :=
    Edge.mk (el w).edge (el w).src_eq ((el w).tgt_eq.trans
      ((Edge.tgt_eq _).symm.trans ((congrArg _ q₂).trans (Edge.tgt_eq _))))
  have hel' : ∀ T, (el (TwistedArrow.idArrow (polynomialObject T))).edge = (η T).edge :=
    fun T => (hη₁ T).symm.trans (hη T).symm
  refine (homMk_comp_congr rfl ?_ ?_ (f' := η R) (hel' R) q₂ (k' := c) rfl (hel ε₂)).trans
    (homMk_comp_congr rfl ?_ ?_ (f' := η S) (hel' S) q₁ (k' := c) rfl (hel ε₁)).symm
  · exact (Edge.tgt_eq _).symm.trans ((congrArg _ (hel' R)).trans (η R).tgt_eq)
  · exact (Edge.tgt_eq _).symm.trans ((congrArg _ q₂).trans (Edge.tgt_eq _))
  · exact (Edge.tgt_eq _).symm.trans ((congrArg _ (hel' S)).trans (η S).tgt_eq)
  · exact (el w).tgt_eq.symm.trans c.tgt_eq

variable (hY : IsYonedaEmbedding Y)
  (hfree : ∀ R : PolynomialAlgebraCat k,
    IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k)) (variablesEdge R))

omit [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})] in
/-- Fixing the polynomial algebra gives maps out of its algebra object, on algebras. -/
theorem lift_const_opVertex_adjointFunctor (R : PolynomialAlgebraCat k) :
    lift (SSet.const (opVertex R)) (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) ≫
        (polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y =
      toAlgebraObjects k ≫ Y ≫ SSet.evalAt SSet.kanComplexNerve.{u}
        ((polynomialSources k).app _ (opVertex R)) := by
  rw [← InfinityFoundations.lift_const_adjointFunctor,
    CartesianMonoidalCategory.lift_map_assoc, SSet.const_comp, Category.id_comp,
    CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const, Category.comp_id]

include hY hfree in
/-- The elements at polynomial algebra objects are universal, and natural. -/
theorem exists_universal_polynomialElements :
    ∃ η : ∀ R : PolynomialAlgebraCat k, Edge (X := SSet.infinityCategoryOfSpaces.{u})
        SSet.kanComplexNerve.point.{u}
        (((polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y).app _
          (opVertex R, nerveEquiv.symm (CommAlgCat.of k R.Ring))),
      (∀ R, IsUniversalArrow
        (lift (SSet.const (opVertex R)) (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) ≫
          (polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y)
        (d := nerveEquiv.symm (CommAlgCat.of k R.Ring)) (η R)) ∧
      (∀ R, ∃ η₁ : Edge SSet.kanComplexNerve.point.{u} ((Y ≫ SSet.evalAt SSet.kanComplexNerve.{u}
          ((polynomialSources k).app _ (opVertex R))).app _ (polynomialObject R)),
        η₁.edge = (η R).edge ∧ IsUniversalArrow (Y ≫ SSet.evalAt SSet.kanComplexNerve.{u}
          ((polynomialSources k).app _ (opVertex R))) η₁) ∧
      ∀ {R S : PolynomialAlgebraCat k} (h : R ⟶ S),
        HomotopyCategory.homMk (η R).toTruncated ≫ HomotopyCategory.homMk
          ((pointsEdge (𝟙 R) (CommAlgCat.ofHom h : CommAlgCat.of k R.Ring ⟶ _)).map
            ((polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y)).toTruncated =
        HomotopyCategory.homMk (η S).toTruncated ≫ HomotopyCategory.homMk
          ((pointsEdge h (𝟙 (CommAlgCat.of k S.Ring))).map
            ((polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y)).toTruncated := by
  obtain ⟨η, hη, hnat⟩ := exists_polynomialElements hY
  refine ⟨η, fun R => ?_, hη, hnat⟩
  obtain ⟨η₁, h₁, hu₁⟩ := hη R
  obtain ⟨η₂, h₂, hu₂⟩ := exists_isUniversalArrow_toAlgebraObjects_comp R (hfree R) hu₁
  exact hu₂.of_map_eq (lift_const_opVertex_adjointFunctor R) rfl (η R) (h₂.trans h₁).symm

variable {G : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶ animatedAlgebras k}

include hY hfree in
/-- **Ordinary algebras go to their discrete animated algebras.** -/
theorem areNaturallyEquivalent_toAlgebraObjects_comp
    (hG : G ≫ animatedAlgebras.ι k = polynomialMaps Y) :
    AreNaturallyEquivalent (toAlgebraObjects k ≫ G) (animatedAlgebras.ofAlgebraFunctor k) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨η, hu, -, hnat⟩ := exists_universal_polynomialElements hY hfree
  refine areNaturallyEquivalent_of_comp_ι ?_
  have h : AreNaturallyEquivalent (toAlgebraObjects k ≫ polynomialMaps Y)
      (curry (algebraPointsMap k)) :=
    Eq.subst (motive := fun m => AreNaturallyEquivalent m (curry (algebraPointsMap k)))
      (curry_polynomialSources_adjointFunctor (Y := Y))
      (animatedAlgebras.areNaturallyEquivalent_curry
        (areNaturallyEquivalent_algebraPointsMap hu hnat).symm)
  show AreNaturallyEquivalent ((toAlgebraObjects k ≫ G) ≫ animatedAlgebras.ι k)
    (animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.ι k)
  rw [Category.assoc, hG]
  exact h

omit [Quasicategory (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})]
  [Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1})] in
/-- The functor of maps into an ordinary algebra is a slice of the maps in both variables. -/
theorem lift_id_const_adjointFunctor (A : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
    lift (𝟙 (opIndex (PolynomialAlgebraCat k))) (SSet.const A) ≫
        (polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y =
      SSet.homOfVertex ((polynomialMaps Y).app (op ⦋0⦌)
        ((toAlgebraObjects k).app (op ⦋0⦌) A)) := by
  rw [homOfVertex_polynomialMaps, ← InfinityFoundations.lift_adjointFunctor_const,
    CartesianMonoidalCategory.lift_map_assoc, SSet.const_comp, Category.id_comp,
    CartesianMonoidalCategory.comp_lift_assoc, SSet.comp_const, Category.comp_id]

include hY hfree in
/-- **Maps out of polynomial algebra objects are seen by animated algebras.** -/
theorem isHomotopyEquivalence_mapSpaceMap_polynomial
    (hG : G ≫ animatedAlgebras.ι k = polynomialMaps Y)
    (c : (FunctorNerve.smallNerve.{u} (PolynomialAlgebraCat k)) _⦋0⦌)
    (y : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap G ((polynomialIncl k ≫ toAlgebraObjects k).app _ c) y) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory SSet.kanComplexNerve.{u} := SSet.quasicategory_kanComplexNerve
  have : ∀ n, Small.{u} ((opIndex (PolynomialAlgebraCat k)).obj n) :=
    CoherentNerve.Subdiagram.small_opIndex _
  have : ∀ n, Small.{u} ((Δ[0] : SSet.{u + 1}).obj n) := fun n =>
    small_map SSet.stdSimplex.objEquiv
  obtain ⟨R, hc⟩ : ∃ R, (polynomialIncl k ≫ toAlgebraObjects k).app _ c = polynomialObject R :=
    ⟨AsSmall.down.obj (nerveEquiv c), congrArg ((toAlgebraObjects k).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)⟩
  rw [hc]
  obtain ⟨η, hu, hη, hnat⟩ := exists_universal_polynomialElements hY hfree
  obtain ⟨η₁, h₁, hu₁⟩ := hη R
  obtain ⟨η', hη', hu'⟩ := exists_isUniversalArrow_pointsVariable hu hnat R rfl
  let p := lift (𝟙 (opIndex (PolynomialAlgebraCat k)))
      (SSet.const (nerveEquiv.symm (CommAlgCat.of k R.Ring) :
        (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)) ≫
    (polynomialSources k ⊗ₘ toAlgebraObjects k) ≫ adjointFunctor Y
  obtain ⟨ψ, hψ, hψu⟩ := exists_universalArrow_evalAt_of_isUniversalArrow (opVertex R) p η' hu'
    (fun F => hasColimitsAlong_of_hasColimitsOfShape _ hasSmallSimplices_of_small
      (fun _ hK => hasColimitsOfShape_kanComplexNerve hK) F)
    (fun d χ hχ => isColimitCylinder_of_isWeakEquivalence_points _ _ χ rfl
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hχ))
  have hp : (polynomialMaps Y).app _ (polynomialObject R) = diagramVertex p :=
    (SSet.diagramVertex_homOfVertex_eq _).symm.trans
      (congrArg diagramVertex (lift_id_const_adjointFunctor _).symm)
  refine MapSpace.isHomotopyEquivalence_of_comp _ (mapSpaceMap (animatedAlgebras.ι k) _ _)
    (isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι _) _ _) ?_
  refine mapSpaceMap_comp G (animatedAlgebras.ι k) (polynomialObject R) y ▸ ?_
  have key : ∀ F : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) ⟶
      (ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u},
      F = polynomialMaps Y →
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F (polynomialObject R) y) := by
    rintro F rfl
    exact IsUniversalArrow.isHomotopyEquivalence_mapSpaceMap_of_comp_eq (polynomialMaps Y)
      (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex R))
      ((Category.assoc Y _ _).trans (congrArg (Y ≫ ·)
        (SSet.pre_app_comp_evalAt (polynomialSources k) SSet.kanComplexNerve.{u} (opVertex R))))
      hp ψ hψu
      (fun e he => hu₁.of_map_eq rfl rfl e (he.trans (hψ.trans (hη'.trans h₁.symm)))) y
  exact key _ hG

end DerivedGeometry

end
