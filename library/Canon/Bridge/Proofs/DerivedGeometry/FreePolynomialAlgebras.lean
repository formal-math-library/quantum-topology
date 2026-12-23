import Canon.Bridge.Proofs.DerivedGeometry.LinearEndsCone
import Canon.Bridge.Proofs.DerivedGeometry.PolynomialCone
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.FreeAlgebras
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.StepOneUniversal
import Canon.Bridge.Proofs.InfinityCat.SectionKan.StepTwoUniversal
import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.VariablesEdge
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories

/-!
# Polynomial algebras are free commutative algebra objects

When the connective complexes over a field of characteristic zero are presentably symmetric
monoidal, the complex of a polynomial algebra receives a universal arrow from the module on its
variables: the linear map of `k ⊕ kι` to the polynomials and the inclusion of `kι` give the two
steps of the construction of free algebras (Lurie, *Higher algebra*, Proposition 3.1.3.13).

## Main results

* `DerivedGeometry.SymmetricPowers.isUniversalArrow_lettersEdge`
* `DerivedGeometry.isUniversalArrow_variablesEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SectionKan DerivedGeometry.Koszul

noncomputable section

namespace InfinityCat

/-- Universality passes along an equality of subcomplexes. -/
theorem IsUniversalArrow.of_subcomplex_eq {Y Z : SSet.{u}} {A A' : Y.Subcomplex}
    {Z' : Z.Subcomplex} (h : A = A') (g : Y ⟶ Z) {f : (A : SSet.{u}) ⟶ Z'}
    {f' : (A' : SSet.{u}) ⟶ Z'} (hf : f ≫ Z'.ι = A.ι ≫ g) (hf' : f' ≫ Z'.ι = A'.ι ≫ g)
    {c : (Z' : SSet.{u}) _⦋0⦌} {d : (A : SSet.{u}) _⦋0⦌} {d' : (A' : SSet.{u}) _⦋0⦌}
    (hd : d.1 = d'.1) (e : Edge c (f.app _ d)) {e' : Edge c (f'.app _ d')}
    (he : e.edge = e'.edge) (hu : IsUniversalArrow f' e') : IsUniversalArrow f e := by
  subst h
  obtain rfl : f = f' := (cancel_mono Z'.ι).1 (hf.trans hf'.symm)
  exact hu.of_edge_eq (Subtype.ext hd) he

/-- A triangle with the edge of a universal arrow and the image of an invertible edge gives a
universal arrow. -/
theorem IsUniversalArrow.of_triangle {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {G : D ⟶ C} {c y z : C _⦋0⦌} {d d' : D _⦋0⦌} {a : Edge c y} {hy : y = G.app _ d}
    (he : IsUniversalArrow G (a.ofEq rfl hy)) (g : Edge d d') (hg : IsInvertibleEdge g)
    {b : Edge y z} {r : Edge c z} (s : Edge.CompStruct a b r) (hb : b.edge = (g.map G).edge)
    (hz : z = G.app _ d') : IsUniversalArrow G (r.ofEq rfl hz) := by
  subst hy hz
  exact he.of_isInvertibleEdge g hg (Edge.CompStruct.mk s.simplex s.d₂ (s.d₀.trans hb) s.d₁)

/-- A triangle with the edge of a universal arrow and an invertible edge before it gives a
universal arrow. -/
theorem IsUniversalArrow.of_triangle_source {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {G : D ⟶ C} {c c' y : C _⦋0⦌} {d : D _⦋0⦌} {a : Edge c y} {hy : y = G.app _ d}
    (he : IsUniversalArrow G (a.ofEq rfl hy)) (g : Edge c' c) (hg : IsInvertibleEdge g)
    {r : Edge c' y} (s : Edge.CompStruct g a r) : IsUniversalArrow G (r.ofEq rfl hy) := by
  subst hy
  have h₀ : IsUniversalArrow (𝟙 C) (g : Edge c' ((𝟙 C : C ⟶ C).app _ c)) :=
    (isUniversalArrow_id c').of_isInvertibleEdge (e' := g) g hg
      (Edge.CompStruct.mk (Edge.CompStruct.idComp g).simplex (Edge.CompStruct.idComp g).d₂
        (Edge.CompStruct.idComp g).d₀ (Edge.CompStruct.idComp g).d₁)
  exact IsUniversalArrow.comp_of_compStruct (G := 𝟙 C) (H := G) (e := r.ofEq rfl rfl) h₀ he
    (Edge.CompStruct.mk s.simplex s.d₂ s.d₀ s.d₁)

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- The underlying complex of an algebra object of an algebra is the complex of its module. -/
theorem forget_toAlgebraObjects [CharZero k] (A : CommAlgCat.{u} k) :
    (commutativeAlgebraForget (connectiveVectProj k)).app (op ⦋0⦌)
        ((toAlgebraObjects k).app (op ⦋0⦌) (nerveEquiv.symm A)) =
      (moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm ((algebraToModule k).obj A)) := by
  refine Eq.trans ?_ (congrArg ((moduleComplexes k).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl : (nerveMap (algebraToModule k)).app (op ⦋0⦌)
      (nerveEquiv.symm A) = _))
  exact congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm A)) (toAlgebraObjects_forget k)

/-- The complex of a linear map is that of its tuples in degree zero. -/
theorem moduleComplexes_app_mk₁ {V W : ModuleCat.{u} k} (f : V ⟶ W) :
    ((moduleComplexes k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)).1 =
      (zeroTupleForms k).app (op ⦋1⦌) (ComposableArrows.mk₁ ((moduleZeroTuples k).map f)) :=
  congrArg ((zeroTupleForms k).app (op ⦋1⦌)) (nerveMap_app_mk₁ (moduleZeroTuples k) f)

/-- An edge of chains of a diagram is that of its value. -/
theorem diagramChains_app_mk₁ {J : Type (u + 1)} [Category.{0} J]
    (D : J ⥤ (IsZeroTuple k).FullSubcategory) {a b : J} (f : a ⟶ b) :
    (diagramChains D).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (D.map f) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

namespace SymmetricPowers

variable (k) (ι : Type u) [Fintype ι]

/-- The letters in the polynomials. -/
def lettersMap : lettersModule k ι ⟶ (algebraToModule k).obj (polynomials k ι) :=
  lettersInr k ι ≫
    ModuleCat.ofHom (Y := MvPolynomial ι k) (squareZeroLift k ι)

/-- The stage of semi-inert maps lies over pointed finite sets. -/
theorem squareZeroStage_toFinPtd :
    squareZeroStage k ι ⋙ (IsZeroTuple k).ι ⋙ SemifreeOperators.toFinPtd (groundAlgebra k) =
      Stage.proj _ _ := by
  refine CategoryTheory.Functor.hext (fun a => ?_) fun a b f => ?_
  · obtain ⟨a, t, h⟩ := a
    match t, h with
    | 0, _ => rfl
    | 1, _ => rfl
  · obtain ⟨a, ta, ha⟩ := a
    obtain ⟨b, tb, hb⟩ := b
    match ta, ha, tb, hb with
    | 1, _, 0, _ => exact absurd (show (1 : Fin 2) ≤ 0 from f.2.1) (by decide)
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => exact heq_of_eq (Category.id_comp _)
    | 1, _, 1, _ => rfl

/-- At time `0` the stage has the tuples of the square-zero extension. -/
theorem bottom_squareZeroStage :
    Stage.bottom (fun _ : FinPtd.{u + 1} => True) FinPtd.semiInert.{u + 1} ⋙ squareZeroStage k ι =
      subIncl FinPtd.semiInert.{u + 1} ⋙ algebraZeroTuples (squareZero k ι) :=
  CategoryTheory.Functor.hext
    (fun a => by
      obtain ⟨⟨a, t, h⟩, ht⟩ := a
      obtain rfl : t = 0 := ht
      rfl)
    fun a b f => by
      obtain ⟨⟨a, t, h⟩, ht⟩ := a
      obtain rfl : t = 0 := ht
      obtain ⟨⟨b, t, h'⟩, ht⟩ := b
      obtain rfl : t = 0 := ht
      exact HEq.rfl

/-- The map to time `1` at `{*, 1}` is the lift of the square-zero extension. -/
theorem squareZeroStage_toTop :
    (squareZeroStage k ι).map ((Stage.toTop _ _).app bottomOne.{u + 1}) =
      (moduleZeroTuples k).map
        (ModuleCat.ofHom (X := squareZero k ι) (Y := MvPolynomial ι k) (squareZeroLift k ι)) := by
  refine ObjectProperty.hom_ext _ ((linearStage_map_cross (A := squareZero k ι)
    (P := polynomials k ι) (squareZeroLift k ι) (squareZeroLift_one k ι)
    (𝟙 (FinPtd.of.{u + 1} 1))).trans ?_)
  refine Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun j x => ?_)
  refine congrArg (moduleToCoords ((algebraToModule k).obj (polynomials k ι))) ?_
  refine (linearProduct_apply (A := squareZero k ι) (P := polynomials k ι) (squareZeroLift k ι)
    (fibre (indexMap (𝟙 (FinPtd.of.{u + 1} 1))) j) fun a =>
      moduleOfCoords ((algebraToModule k).obj (squareZero k ι)) (x a).val).trans ?_
  exact (Finset.prod_congr (show fibre (indexMap (𝟙 (FinPtd.of.{u + 1} 1))) j = {j} from
    ModuleTuple.fibre_id j) fun _ _ => rfl).trans ((Finset.prod_singleton _ _).trans rfl)

variable [CharZero k]

/-- **The letters make the polynomials a free commutative algebra object.** -/
theorem isUniversalArrow_lettersEdge (hsm : IsSymmetricMonoidal (connectiveVectProj k))
    (hC : SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{u}
      (⟨connectiveVect k, connectiveVectProj k, hsm⟩ : SymmetricMonoidalInfinityCategory.{u + 1})) :
    IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k))
      (((nerve.edgeMk (lettersMap k ι)).map (moduleComplexes k)).ofEq rfl
        (forget_toAlgebraObjects (polynomials k ι)).symm) := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨connectiveVect k, connectiveVectProj k, hsm⟩
  let p : (connectiveVect k : SSet.{u + 1}) ⟶ nerve FinPtd.{u + 1} := connectiveVectProj k
  have hp : IsCoCartesianFibration p := hsm.isCoCartesianFibration
  have := hp.1
  have := quasicategory_connectiveComplexes k
  have : Quasicategory (connectiveVect k : SSet.{u + 1}) := quasicategory_of_innerFibration p
  let t₁ := diagramChains (squareZeroStage k ι) ≫ zeroTupleForms k
  let t₂ := diagramChains (squareZeroPointedStage k ι) ≫ zeroTupleForms k
  have hbot : nerveMap (Stage.bottom (fun _ : FinPtd.{u + 1} => True) FinPtd.semiInert.{u + 1}) ≫
      t₁ = diagramChains (subIncl FinPtd.semiInert.{u + 1} ⋙ algebraZeroTuples (squareZero k ι)) ≫
        zeroTupleForms k :=
    congrArg (fun F => diagramChains F ≫ zeroTupleForms k) (bottom_squareZeroStage k ι)
  obtain ⟨d₁, c₁, e₁, hd₁, hc₁, he₁, hu₁⟩ := exists_isUniversalArrow_restrictSub (C := C) hC t₁
    (diagramChains_zeroTupleForms_comp (squareZeroStage_toFinPtd k ι))
    (hbot ▸ mem_cartesianCondition_algebraZeroTuples (squareZero k ι)
      (subIncl FinPtd.semiInert.{u + 1}))
    (mem_cartesianCondition_algebraZeroTuples (polynomials k ι) (𝟭 FinPtd.{u + 1}))
    (isColimitOver_polynomialCone k ι hsm hC)
  obtain ⟨d₂, c₂, e₂, hd₂, hc₂, he₂, hu₂⟩ :=
    FinPtd.isPointedPair.{u + 1}.exists_isUniversalArrow_evalSub (p := p) (I := FinPtd.inertMaps)
      hp C.isFinalOver_zero C.exists_vertex_zero (hC.exists_endsCone _) C.hasSegalCells
      (fun a => FinPtd.isPointedPair.exists_isInitialOver_restrictToLow hp C.isFinalOver_zero
        C.hasSegalCells FinPtd.not_inertMaps_null
        (fun t ht h => finPtd_sub_mem_cartesianCondition hsm t ht h) a)
      t₂ (diagramChains_zeroTupleForms_comp (squareZeroPointedStage_toFinPtd k ι))
      (mem_cartesianCondition_algebraZeroTuples (squareZero k ι)
        (subIncl FinPtd.semiInert.{u + 1}))
      (isFreeOnCospan_squareZeroPointedStage k ι hsm)
  obtain rfl : d₂ = c₁ := Subtype.ext (hd₂.trans ((congrArg (homVertexEquiv _ _) hbot).symm.trans
    hc₁.symm))
  let G := evalSub FinPtd.semiInert.{u + 1} FinPtd.inertMaps p (toSub _ (FinPtd.of.{u + 1} 1))
  let H := restrictSub FinPtd.semiInert.{u + 1} p FinPtd.inertMaps
  have := quasicategory_fullSections p (nerveMap (subIncl FinPtd.semiInert.{u + 1}))
    (cartesianCondition p (nerveMap (subIncl FinPtd.semiInert.{u + 1})) FinPtd.inertMaps)
  have := quasicategory_fullSections p (𝟙 (nerve FinPtd.{u + 1}))
    (cartesianCondition p (𝟙 (nerve FinPtd.{u + 1})) FinPtd.inertMaps)
  have : Quasicategory (InfinityCat.fibre p (nerveEquiv.symm
      ((subIncl FinPtd.semiInert.{u + 1}).obj (toSub _ (FinPtd.of.{u + 1} 1)))) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  -- the edges of the two steps are the complexes of the linear maps
  have h₂ : e₂.edge = (moduleComplexes k).app (op ⦋1⦌) (ComposableArrows.mk₁ (lettersInr k ι)) := by
    refine Subtype.ext (he₂.trans (Eq.trans ?_ (moduleComplexes_app_mk₁ _).symm))
    refine congrArg ((zeroTupleForms k).app (op ⦋1⦌)) ((diagramChains_app_mk₁ _ _).trans ?_)
    refine congrArg ComposableArrows.mk₁ ?_
    change (lettersTupleHom k ι ≫ 𝟙 _) ≫
      (algebraZeroTuples (squareZero k ι)).map (𝟙 (FinPtd.of.{u + 1} 1)) = lettersTupleHom k ι
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact Category.comp_id _
  have h₁ : (e₁.map G).edge = (moduleComplexes k).app (op ⦋1⦌) (ComposableArrows.mk₁
      (ModuleCat.ofHom (X := squareZero k ι) (Y := MvPolynomial ι k) (squareZeroLift k ι))) := by
    refine Subtype.ext (he₁.trans (Eq.trans ?_ (moduleComplexes_app_mk₁ _).symm))
    exact congrArg ((zeroTupleForms k).app (op ⦋1⦌)) ((diagramChains_app_mk₁ _ _).trans
      (congrArg ComposableArrows.mk₁ (squareZeroStage_toTop k ι)))
  let f₂ := (nerve.edgeMk (lettersInr k ι)).map (moduleComplexes k)
  let f₁ := (nerve.edgeMk (ModuleCat.ofHom (X := squareZero k ι) (Y := MvPolynomial ι k)
    (squareZeroLift k ι))).map (moduleComplexes k)
  obtain ⟨s₀⟩ := (nerve.nonempty_compStruct_iff (lettersInr k ι)
    (ModuleCat.ofHom (X := squareZero k ι) (Y := MvPolynomial ι k) (squareZeroLift k ι))
    (lettersMap k ι)).2 rfl
  let s := s₀.map (moduleComplexes k)
  let U : SSet.{u + 1} := InfinityCat.underlying (connectiveVectProj k)
  let m := (nerve.edgeMk (lettersMap k ι)).map (moduleComplexes k)
  have hc : (moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm (lettersModule k ι)) = c₂ :=
    f₂.src_eq.symm.trans ((congrArg (U.δ 1) h₂.symm).trans e₂.src_eq)
  let e : Edge c₂ ((H ≫ G).app _ d₁) := m.ofEq hc
    (f₁.tgt_eq.symm.trans ((congrArg (U.δ 0) h₁.symm).trans (e₁.map G).tgt_eq))
  have hcomp := IsUniversalArrow.comp_of_compStruct (e := e) hu₂ hu₁
    (Edge.CompStruct.mk s.simplex (s.d₂.trans h₂.symm) (s.d₀.trans h₁.symm) s.d₁)
  have hf' : (H ≫ G) ≫ (InfinityCat.fibre p (nerveEquiv.symm
      ((subIncl FinPtd.semiInert.{u + 1}).obj (toSub _ (FinPtd.of.{u + 1} 1))))).ι =
      (fullSections p (𝟙 (nerve FinPtd.{u + 1}))
        (cartesianCondition p (𝟙 (nerve FinPtd.{u + 1})) FinPtd.inertMaps)).ι ≫
          evalVertex _ (NFin.pt.{u + 1} 1) := by
    refine (Category.assoc _ _ _).trans ((congrArg (H ≫ ·) (evalSub_ι _)).trans
      ((Category.assoc _ _ _).symm.trans ?_))
    refine (congrArg (· ≫ evalVertex _ _) (restrict_ι _ _ _)).trans
      ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) ((pre_evalVertex _ _).trans (congrArg (evalVertex _)
      (ComposableArrows.ext₀ rfl)))
  have hd : ((toAlgebraObjects k).app (op ⦋0⦌) (nerveEquiv.symm (polynomials k ι))).1 = d₁.1 :=
    (toAlgebraObjects_app_val (polynomials k ι)).trans hd₁.symm
  have hf : commutativeAlgebraForget (connectiveVectProj k) ≫
      (InfinityCat.underlying (connectiveVectProj k)).ι =
      (operadAlgebras (𝟙 NFin.{u + 1}) (connectiveVectProj k)).ι ≫
        evalVertex _ (NFin.pt.{u + 1} 1) := Subcomplex.lift_ι _ _
  exact IsUniversalArrow.of_subcomplex_eq (Z' := InfinityCat.underlying (connectiveVectProj k))
    (f := commutativeAlgebraForget (connectiveVectProj k)) (f' := H ≫ G)
    (c := (moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm (lettersModule k ι)))
    (d := (toAlgebraObjects k).app (op ⦋0⦌) (nerveEquiv.symm (polynomials k ι))) (d' := d₁)
    (commutativeAlgebras_eq p) (evalVertex _ (NFin.pt.{u + 1} 1)) hf hf' hd _
    (e' := e.ofEq hc.symm rfl) rfl (IsUniversalArrow.of_endpoints_eq hcomp hc.symm rfl _ rfl)

end SymmetricPowers

/-- **Universal arrows of modules to algebras are kept by isomorphisms.** -/
theorem isUniversalArrow_moduleEdge_of_iso [CharZero k]
    (hsm : IsSymmetricMonoidal (connectiveVectProj k)) {V V' : ModuleCat.{u} k}
    {A A' : CommAlgCat.{u} k} (v : V ⟶ (algebraToModule k).obj A) (b : V' ≅ V) (a : A ≅ A')
    (v' : V' ⟶ (algebraToModule k).obj A')
    (hv : b.hom ≫ v ≫ (algebraToModule k).map a.hom = v')
    (h : IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k))
      (((nerve.edgeMk v).map (moduleComplexes k)).ofEq rfl (forget_toAlgebraObjects A).symm)) :
    IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k))
      (((nerve.edgeMk v').map (moduleComplexes k)).ofEq rfl
        (forget_toAlgebraObjects A').symm) := by
  let G := commutativeAlgebraForget (connectiveVectProj k)
  have := quasicategory_connectiveComplexes k
  have := hsm.isCoCartesianFibration.1
  have := quasicategory_commutativeAlgebras (q := connectiveVectProj k)
  let ga := (nerve.edgeMk a.hom).map (toAlgebraObjects k)
  have hga : (ga.map G).edge =
      ((nerve.edgeMk ((algebraToModule k).map a.hom)).map (moduleComplexes k)).edge :=
    (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ a.hom))
      (toAlgebraObjects_forget k)).trans
        (congrArg ((moduleComplexes k).app (op ⦋1⦌)) (nerveMap_app_mk₁ (algebraToModule k) a.hom))
  obtain ⟨s₁⟩ := (nerve.nonempty_compStruct_iff v ((algebraToModule k).map a.hom)
    (v ≫ (algebraToModule k).map a.hom)).2 rfl
  have h₁ := IsUniversalArrow.of_triangle (G := G) h ga
    ((isInvertibleEdge_edgeMk_of_isIso a.hom).map (toAlgebraObjects k))
    (s₁.map (moduleComplexes k)) hga.symm (forget_toAlgebraObjects A').symm
  obtain ⟨s₂⟩ := (nerve.nonempty_compStruct_iff b.hom (v ≫ (algebraToModule k).map a.hom) v').2 hv
  exact h₁.of_triangle_source ((nerve.edgeMk b.hom).map (moduleComplexes k))
    ((isInvertibleEdge_edgeMk_of_isIso b.hom).map (moduleComplexes k))
    (s₂.map (moduleComplexes k))

/-- **Polynomial algebras are free** on their variables among commutative algebra objects of
connective complexes. -/
theorem isUniversalArrow_variablesEdge [CharZero k]
    (hsm : IsSymmetricMonoidal (connectiveVectProj k))
    (hC : SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{u}
      (⟨connectiveVect k, connectiveVectProj k, hsm⟩ : SymmetricMonoidalInfinityCategory.{u + 1}))
    (R : PolynomialAlgebraCat k) :
    IsUniversalArrow (commutativeAlgebraForget (connectiveVectProj k)) (variablesEdge R) := by
  classical
  let ι : Type u := ULift.{u} (Fin R.arity)
  let b : variablesModule R ≅ SymmetricPowers.lettersModule k ι :=
    (LinearEquiv.funCongrLeft k k Equiv.ulift).toModuleIso
  let a : SymmetricPowers.polynomials k ι ≅ CommAlgCat.of k R.Ring :=
    CommAlgCat.isoMk (MvPolynomial.renameEquiv k Equiv.ulift)
  refine isUniversalArrow_moduleEdge_of_iso hsm (SymmetricPowers.lettersMap k ι) b a
    (variablesMap R) ?_ (SymmetricPowers.isUniversalArrow_lettersEdge k ι hsm hC)
  refine ModuleCat.hom_ext ((Pi.basisFun k (Fin R.arity)).ext fun i => ?_)
  refine Eq.trans ?_ (variablesMap_basisFun R i).symm
  change (MvPolynomial.renameEquiv k Equiv.ulift) (SymmetricPowers.squareZeroLift k ι
    (TrivSqZeroExt.inr (fun j : ι => Pi.basisFun k (Fin R.arity) i j.down))) = _
  have e : TrivSqZeroExt.inr (fun j : ι => Pi.basisFun k (Fin R.arity) i j.down) =
      SymmetricPowers.squareZeroBasis k ι (some ⟨i⟩) := by
    refine (SymmetricPowers.squareZeroBasis k ι).repr.injective (Finsupp.ext fun o => ?_)
    rw [Module.Basis.repr_self, SymmetricPowers.squareZeroBasis_repr]
    cases o with
    | none => simp
    | some j =>
      obtain ⟨j⟩ := j
      by_cases h : i = j
      · subst h
        simp
      · have h' : (⟨i⟩ : ι) ≠ ⟨j⟩ := fun e => h (congrArg ULift.down e)
        simp [Ne.symm h, h']
  rw [e, SymmetricPowers.squareZeroLift_basis]
  exact MvPolynomial.rename_X _ _

end DerivedGeometry

end
