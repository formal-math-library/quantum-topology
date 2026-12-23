import Canon.Lemmas.DerivedGeometry.Cotangent.StrictDerivation
import Canon.Lemmas.DerivedGeometry.EtaleLift.UniversalDerivation
import Canon.Lemmas.InfinityCat.StrictArrows

/-!
# Strict derivations with a zero cotangent complex

A map of arrows of functors to Kan complexes gives a morphism in the homotopy category of arrows
of functors to spaces, functorially.  For a strict derivation `D` of a map that is equivalent to
one with a zero cotangent complex, the square of `D` and that of the zero section have the same
image.

## Main definitions and results

* `DerivedGeometry.arrowClasses`: the functor to the homotopy category of arrows.
* `DerivedGeometry.StrictDerivation.arrowClasses_eq_of_sectionsAgree`, `arrowClasses_eq`: the two
  images are equal.
-/

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

noncomputable section

namespace DerivedGeometry

/-- Two maps into the same object are equal when a map between their sources that commutes with
identities carries one to the other. -/
theorem eq_of_heq_id {J : Type v} [Category.{w} J] {a b c d A B : J} (ha : a = A) (hb : b = A)
    (hc : c = A) (hd : d = B) {x : a ⟶ b} {j : b ⟶ c} {i : a ⟶ c} {g : b ⟶ d} {h : a ⟶ d}
    (hx : x ≫ j = i) (hx' : x ≫ g = h) {g' h' : A ⟶ B} (hj : j ≍ 𝟙 A) (hi : i ≍ 𝟙 A)
    (hg : g ≍ g') (hh : h ≍ h') : h' = g' := by
  subst ha hb hc hd
  obtain rfl := eq_of_heq hj
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  rw [← hx', (Category.comp_id x).symm.trans hx, Category.id_comp]

variable (C : Type) [Category.{u} C]

/-- Arrows of functors to Kan complexes, as arrows of functors to spaces. -/
def arrowPresheaves :
    nerve (Arrow (Cᵒᵖ ⥤ InfinityCat.Kan.{u})) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj
      ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) :=
  curry (InfinityCat.arrowsEvaluation _ ≫ kanPresheaves C)

/-- The functor from arrows of functors to Kan complexes to the homotopy category of arrows of
functors to spaces. -/
def arrowClasses :
    Arrow (Cᵒᵖ ⥤ InfinityCat.Kan.{u}) ⥤
      Prism.ArrowsHo ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) :=
  InfinityCat.nerveClasses (arrowPresheaves C)

namespace StrictDerivation

open DerivationShape Prism InfinityCat

variable {k : Type u} [CommRing k] (D : StrictDerivation k)

/-- The base is the least vertex of the shape. -/
theorem base_le : ∀ x : DerivationShape, base ≤ x := by
  rintro (_ | ⟨_ | _⟩ | _ | _) <;> decide

/-- The map out of the base. -/
def baseTo (x : ULift.{u + 1} DerivationShape) : ULift.up.{u + 1} base ⟶ x :=
  homOfLE (ULift.down_le.1 (base_le x.down))

/-- The arrows out of the base of the strict diagram. -/
def shapeArrows : ULift.{u + 1} DerivationShape ⥤
    Arrow ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) where
  obj x := Arrow.mk (D.shapeFunctor.map (baseTo x))
  map {x y} g := Arrow.homMk (𝟙 _) (D.shapeFunctor.map g)
    ((Category.id_comp _).trans ((congrArg D.shapeFunctor.map (Subsingleton.elim (baseTo y) (baseTo x ≫ g))).trans
      (D.shapeFunctor.map_comp _ g)))
  map_id x := Arrow.hom_ext _ _ rfl (D.shapeFunctor.map_id x)
  map_comp g g' := Arrow.hom_ext _ _ (Category.id_comp _).symm (D.shapeFunctor.map_comp g g')

/-- The chain of arrows out of the base along a chain of the prism. -/
def prismArrows : prism.{u + 1} ⟶
    nerve (Arrow ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u})) :=
  collapse ≫ { app := fun _ => ↾fun x => x ⋙ D.shapeArrows
               naturality := fun _ _ _ => rfl }

/-- The arrows out of the first vertex of the diagram are those of the strict diagram. -/
theorem arrows_shapeDiagram :
    Prism.arrows (collapse ≫ D.shapeDiagram) =
      D.prismArrows ≫ arrowPresheaves (PolynomialAlgebraCat k) := by
  rw [Prism.arrows, arrowPresheaves, ← curry_natural_left]
  refine congrArg curry ?_
  rw [shapeDiagram]
  simp only [← Category.assoc]
  refine congrArg (· ≫ kanPresheaves (PolynomialAlgebraCat k)) ?_
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  let p : Fin (d.unop.len + 1) →o Fin 2 := SSet.stdSimplex.asOrderHom x.1
  refine CategoryTheory.Functor.hext (fun i => ?_) fun i j g => ?_
  · change D.shapeObj (vertexMap (if SSet.stdSimplex.asOrderHom x.1 i = 0 then 0 else
      SSet.stdSimplex.asOrderHom x.2.1 i) (if SSet.stdSimplex.asOrderHom x.1 i = 0 then 0 else
      SSet.stdSimplex.asOrderHom x.2.2 i)) =
      (ComposableArrows.mk₁ (D.shapeArrows.obj (ULift.up (vertexMap
        (SSet.stdSimplex.asOrderHom x.2.1 i) (SSet.stdSimplex.asOrderHom x.2.2 i)))).hom).obj
        (SSet.stdSimplex.asOrderHom x.1 i)
    generalize SSet.stdSimplex.asOrderHom x.1 i = t
    fin_cases t <;> rfl
  · let v : Fin 2 → ULift.{u + 1} DerivationShape → DerivationShape :=
      fun t y => if t = 0 then base else y.down
    have hv : ∀ {t t' : Fin 2} (_ : t ≤ t') {y y' : ULift.{u + 1} DerivationShape} (_ : y ⟶ y'),
        v t y ≤ v t' y' := fun {t t'} ht {y y'} φ => by
      fin_cases t <;> fin_cases t'
      · exact le_rfl
      · exact base_le _
      · exact absurd ht (by decide)
      · exact ULift.down_le.2 (leOfHom φ)
    have key : ∀ {t t' : Fin 2} (ht : t ⟶ t') {y y' : ULift.{u + 1} DerivationShape} (φ : y ⟶ y')
        (a a' : DerivationShape) (_ : a = v t y) (_ : a' = v t' y') (h : a ≤ a'),
        D.shapeMap a a' h ≍ (ComposableArrows.mk₁ (D.shapeArrows.obj y).hom).map ht ≫
          (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ (D.shapeArrows.obj y).hom)
            (G := ComposableArrows.mk₁ (D.shapeArrows.obj y').hom) (D.shapeArrows.map φ).left
            (D.shapeArrows.map φ).right (D.shapeArrows.map φ).w.symm).app t' := by
      rintro t t' ht y y' φ a a' rfl rfl h
      have hle := leOfHom ht
      fin_cases t <;> fin_cases t'
      · exact heq_of_eq (Category.id_comp _).symm
      · exact heq_of_eq (D.shapeFunctor.map_comp (baseTo y) φ)
      · exact absurd hle (by decide)
      · exact heq_of_eq (Category.id_comp _).symm
    have hc : ∀ (t : Fin 2) (c : Fin 3) (r : Fin 2),
        vertexMap (if t = 0 then 0 else c) (if t = 0 then 0 else r) =
          v t (ULift.up (vertexMap c r)) := by decide
    exact key (p.monotone.functor.map g) ((collapse.app d x.2).map g) _ _ (hc _ _ _) (hc _ _ _) _

/-- The square of a map in the arrows out of the base. -/
abbrev square {Y : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}}
    (g : (PolynomialModuleCat.zeroModule k).op ⋙ D.pair ⟶ Y) :
    Arrow.mk D.structureMap ⟶ Arrow.mk (D.structureMap ≫ g) :=
  Arrow.homMk (𝟙 _) g (by simp)

/-- The derivation of a strict derivation is that of a rigid family with the strict diagram. -/
theorem exists_rigid_diagramAt :
    ∃ e : (Δ[0] : SSet.{u + 1}) ⟶ Cotangent.trianglesUnder D.mapVertex,
      Cotangent.IsRigid e ∧ Cotangent.diagramAt e = collapse ≫ D.shapeDiagram ∧
      Cotangent.pairOf e = Cotangent.fibrePair (SSet.const
        ⟨D.toDerivation, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 D.toMap_toDerivation⟩) := by
  let g : (Δ[0] : SSet.{u + 1}) ⟶ (InfinityCat.fibre (derivations.toMap k) D.mapVertex : SSet.{u + 1}) :=
    SSet.const ⟨D.toDerivation, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 D.toMap_toDerivation⟩
  obtain ⟨e, he, hep, hed⟩ := Cotangent.exists_rigid_of_derivation g
  refine ⟨e, he, ?_, hep⟩
  have hg : g ≫ Cotangent.fibreι D.mapVertex ≫ derivationData.diagram k =
      SSet.const (SSet.diagramVertex D.shapeDiagram) := by
    simp only [g]
    rfl
  rw [Cotangent.diagramAt, hed, Cotangent.fibreDiagram, hg, Cotangent.uncurry_const,
    SSet.homOfVertex_diagramVertex_eq, whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp]

/-- When the two sections in the diagram of a strict derivation agree, the derivation and the zero
section give the same morphism in the homotopy category of arrows. -/
theorem arrowClasses_eq_of_sectionsAgree (hS : SectionsAgree (collapse ≫ D.shapeDiagram)) :
    (arrowClasses (PolynomialAlgebraCat k)).map (D.square D.derivation) =
      (arrowClasses (PolynomialAlgebraCat k)).map
        (Arrow.homMk (𝟙 _) (Functor.whiskerRight (NatTrans.op (PolynomialModuleCat.ofDifferentials k))
          D.pair) (by simp [D.structureMap_derivation]) :
          Arrow.mk D.structureMap ⟶ Arrow.mk (D.structureMap ≫ D.derivation)) := by
  have hlink : ∀ {c c' : Fin 3} {r r' : Fin 2} (hc : c ≤ c') (hr : r ≤ r')
      {a b : Arrow ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u})} (φ : a ⟶ b),
      D.prismArrows.app _ (pointEdge hc hr).edge = ComposableArrows.mk₁ φ →
        link (collapse ≫ D.shapeDiagram) hc hr ≍
          (arrowClasses (PolynomialAlgebraCat k)).map φ := fun hc hr _ _ φ h => by
    unfold link node
    rw [arrows_shapeDiagram]
    exact homMk_map_heq (arrowPresheaves _) ((pointEdge hc hr).map D.prismArrows) φ h
  obtain ⟨x, hx, hx'⟩ := hS
  have hj := hlink (c := 0) (c' := 2) (r := 1) (r' := 1) (Fin.zero_le 2) le_rfl
    (𝟙 (Arrow.mk D.structureMap)) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  have hi := hlink (c := 1) (c' := 2) (r := 0) (r' := 1) (by decide) (Fin.zero_le 1)
    (𝟙 (Arrow.mk D.structureMap)) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  have hD := hlink (c := 1) (c' := 1) (r := 0) (r' := 1) le_rfl (Fin.zero_le 1)
    (D.square D.derivation) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  have hZ := hlink (c := 0) (c' := 1) (r := 1) (r' := 1) (Fin.zero_le 1) le_rfl
    (Arrow.homMk (𝟙 _) (Functor.whiskerRight (NatTrans.op (PolynomialModuleCat.ofDifferentials k))
      D.pair) ((Category.id_comp _).trans D.structureMap_derivation.symm) :
        Arrow.mk D.structureMap ⟶ Arrow.mk (D.structureMap ≫ D.derivation))
    (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  have hnode : ∀ (c : Fin 3) (r : Fin 2), node (collapse ≫ D.shapeDiagram) c r =
      (arrowClasses (PolynomialAlgebraCat k)).obj
        (D.shapeArrows.obj (ULift.up (vertexMap c r))) := fun c r => by
    unfold node
    rw [arrows_shapeDiagram]
    refine congrArg Truncated.HomotopyCategory.mk (congrArg ((arrowPresheaves _).app _) ?_)
    exact ComposableArrows.ext₀ rfl
  rw [CategoryTheory.Functor.map_id] at hj hi
  exact eq_of_heq_id (hnode 1 0) (hnode 0 1) (hnode 2 1) (hnode 1 1) hx hx' hj hi hZ hD

/-- For a strict derivation of a map equivalent to one with a zero cotangent complex, the
derivation and the zero section give the same morphism in the homotopy category of arrows. -/
theorem arrowClasses_eq {f : (animatedAlgebraMaps k) _⦋0⦌} {d : (derivationsOf f) _⦋0⦌}
    (hd : IsCotangentComplex f d) (hz : animatedModules.IsZero (derivationsOf.pair d))
    (s : SSet.Edge f D.mapVertex) (hs : (animatedAlgebraMaps k).IsInvertibleEdge s.edge) :
    (arrowClasses (PolynomialAlgebraCat k)).map (D.square D.derivation) =
      (arrowClasses (PolynomialAlgebraCat k)).map
        (Arrow.homMk (𝟙 _) (Functor.whiskerRight (NatTrans.op (PolynomialModuleCat.ofDifferentials k))
          D.pair) (by simp [D.structureMap_derivation]) :
          Arrow.mk D.structureMap ⟶ Arrow.mk (D.structureMap ≫ D.derivation)) := by
  obtain ⟨e, he, hed, -⟩ := D.exists_rigid_diagramAt
  exact D.arrowClasses_eq_of_sectionsAgree
    (hed ▸ Cotangent.sectionsAgree_of_equivalence hd hz s hs e he)

end StrictDerivation

end DerivedGeometry

end
