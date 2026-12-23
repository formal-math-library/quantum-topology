import Canon.DerivedGeometry.Derivation
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroTriangle
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.SpacesComponents
import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations of ordinary algebras as derivations of animated algebras

For a `k`-algebra `A`, an `A`-algebra `B` and a `B`-module `M`, an `A`-derivation `D : B → M` gives
a diagram of presheaves of sets of the shape of a derivation: the points of `A`, of `B`, of the
pair at the differentials and of `B` again, with `D` giving the map from the first copy of `B`.
Seen in discrete spaces it is a derivation of animated algebras.

## Main definitions

* `DerivedGeometry.discretePresheaves C`: presheaves of sets as functors to discrete spaces.
* `DerivedGeometry.discreteDerivation D`: the derivation of animated algebras of `D`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat.FunctorNerve

namespace DerivedGeometry

section discretePresheaves

variable (C : Type) [Category.{u} C]

/-- Presheaves of sets, as functors to discrete spaces. -/
noncomputable def discretePresheaves :
    (nerve (Cᵒᵖ ⥤ Type u) : SSet.{u + 1}) ⟶
      (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u} :=
  ofFunctorNerve Cᵒᵖ (Type u) ≫ (ihom (opIndex C)).map InfinityCat.discreteMap

/-- The discrete functor of a presheaf of sets is the functor to spaces of that presheaf. -/
theorem discretePresheaves_vertex (F : Cᵒᵖ ⥤ Type u) :
    (discretePresheaves C).app (op ⦋0⦌) (ComposableArrows.mk₀ F) =
      SSet.diagramVertex (spacesOfFunctor (F ⋙ discreteKanComplex)) := by
  refine (SSet.diagramVertex_homOfVertex_eq _).symm.trans (congrArg SSet.diagramVertex ?_)
  rw [discretePresheaves, ofFunctorNerve, ← curry_natural_right]
  refine (homOfVertex_curry _ _).trans ?_
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    (congrArg discreteKanComplex.map (Category.id_comp _))

/-- Composing values with a functor commutes with naming maps of nerves. -/
theorem ofFunctorNerve_map (G : Type u ⥤ Type u) :
    ofFunctorNerve Cᵒᵖ (Type u) ≫ (ihom (opIndex C)).map (nerveMap G) =
      nerveMap ((Functor.whiskeringRight Cᵒᵖ (Type u) (Type u)).obj G) ≫
        ofFunctorNerve Cᵒᵖ (Type u) := by
  rw [ofFunctorNerve, ← curry_natural_right, ← curry_natural_left]
  refine congrArg curry (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_))
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (G.map_comp _ _)

/-- The components of discrete functors are the components of their values. -/
theorem discretePresheaves_components :
    discretePresheaves C ≫ (ihom (opIndex C)).map InfinityCat.componentsMap ≫
        toFunctorNerve Cᵒᵖ (Type u) =
      nerveMap ((Functor.whiskeringRight Cᵒᵖ (Type u) (Type u)).obj
        (discreteKanComplex ⋙ InfinityCat.componentsFunctor)) := by
  rw [discretePresheaves, Category.assoc, ← Category.assoc ((ihom (opIndex C)).map _),
    ← Functor.map_comp, InfinityCat.discreteMap_comp_componentsMap,
    reassoc_of% (ofFunctorNerve_map C _), ofFunctorNerve_toFunctorNerve, Category.comp_id]

end discretePresheaves

variable {k : Type u} [CommRing k] {A B M : Type u} [CommRing A] [CommRing B] [Algebra k A]
  [Algebra k B] [Algebra A B] [IsScalarTower k A B] [AddCommGroup M] [Module B M] [Module A M]
  (D : Derivation A B M)

section shape

open DerivationShape PolynomialModuleCat

/-- The value of a derivation at a polynomial in elements of `B`. -/
theorem derivation_algHom_apply {n : ℕ} (φ : MvPolynomial (Fin n) k →ₐ[k] B)
    (p : MvPolynomial (Fin n) k) :
    D (φ p) = ∑ l, φ (MvPolynomial.pderiv l p) • D (φ (MvPolynomial.X l)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      IsScalarTower.algebraMap_apply k A B, Derivation.map_algebraMap]
    simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp, Finset.smul_sum, add_comm]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, add_smul, Finset.sum_add_distrib,
      MvPolynomial.pderiv_X, Pi.single_apply, apply_ite φ, map_zero, mul_ite, mul_one,
      mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]

/-- The presheaves at the vertices of the shape. -/
noncomputable def shapeObj (A B M : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [AddCommGroup M] [Module B M] (x : DerivationShape) : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u :=
  match x with
  | .base => PolynomialAlgebraCat.points A
  | .overBase _ => (zeroModule k).op ⋙ points B M
  | .extension => (differentials k).op ⋙ points B M
  | .target => (zeroModule k).op ⋙ points B M

variable (k A B M) in
/-- The map from the points of `A` to those of `B`. -/
noncomputable def structureMap :
    (PolynomialAlgebraCat.points A : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) ⟶
      (zeroModule k).op ⋙ points B M where
  app R := ↾fun (φ : R.unop.Ring →ₐ[k] A) =>
    (((IsScalarTower.toAlgHom k A B).comp φ, fun i => i.elim0) :
      (R.unop.Ring →ₐ[k] B) × (Fin 0 → M))
  naturality R S f := by
    ext φ
    exact Prod.ext rfl (funext fun i => i.elim0)

/-- The map from the points of `B` to those of the pair at the differentials given by a
derivation: a point goes to itself with the derivatives of the images of the variables. -/
noncomputable def derivationMap :
    ((zeroModule k).op ⋙ points B M : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) ⟶
      (differentials k).op ⋙ points B M where
  app R := ↾fun (x : (R.unop.Ring →ₐ[k] B) × (Fin 0 → M)) =>
    ((x.1, fun i => D (x.1 (MvPolynomial.X i))) :
      (R.unop.Ring →ₐ[k] B) × (Fin R.unop.arity → M))
  naturality R S f := by
    apply ConcreteCategory.hom_ext
    intro (x : (R.unop.Ring →ₐ[k] B) × (Fin 0 → M))
    exact Prod.ext rfl (funext fun i => derivation_algHom_apply D x.1
      ((show S.unop.Ring →ₐ[k] R.unop.Ring from f.unop) (MvPolynomial.X i)))

variable (k B M) in
/-- The zero section. -/
noncomputable def zeroSection :
    ((zeroModule k).op ⋙ points B M : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) ⟶
      (differentials k).op ⋙ points B M :=
  Functor.whiskerRight (NatTrans.op (ofDifferentials k)) (points B M)

variable (k B M) in
/-- The projection. -/
noncomputable def projection :
    ((differentials k).op ⋙ points B M : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) ⟶
      (zeroModule k).op ⋙ points B M :=
  Functor.whiskerRight (NatTrans.op (toDifferentials k)) (points B M)

theorem zeroSection_projection : zeroSection k B M ≫ projection k B M = 𝟙 _ := by
  rw [zeroSection, projection, ← Functor.whiskerRight_comp, ← NatTrans.op_comp,
    toDifferentials_comp_ofDifferentials, NatTrans.op_id, Functor.whiskerRight_id']

theorem derivationMap_projection : derivationMap D ≫ projection k B M = 𝟙 _ := by
  refine NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact Prod.ext (AlgHom.comp_id _) (funext fun i => i.elim0)

theorem structureMap_zeroSection :
    structureMap k A B M ≫ zeroSection k B M = structureMap k A B M ≫ derivationMap D := by
  refine NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun φ => ?_)
  exact Prod.ext (AlgHom.comp_id _) (funext fun i => (D.map_algebraMap _).symm)

/-- The maps between the vertices of the shape. -/
noncomputable def shapeMap (x y : DerivationShape) (h : x ≤ y) :
    shapeObj (k := k) A B M x ⟶ shapeObj A B M y :=
  match x, y, h with
  | .base, .base, _ => 𝟙 _
  | .base, .overBase _, _ => structureMap k A B M
  | .base, .extension, _ => structureMap k A B M ≫ derivationMap D
  | .base, .target, _ => structureMap k A B M
  | .overBase true, .overBase true, _ => 𝟙 _
  | .overBase false, .overBase false, _ => 𝟙 _
  | .overBase true, .extension, _ => derivationMap D
  | .overBase false, .extension, _ => zeroSection k B M
  | .overBase _, .target, _ => 𝟙 _
  | .extension, .extension, _ => 𝟙 _
  | .extension, .target, _ => projection k B M
  | .target, .target, _ => 𝟙 _
  | .overBase true, .base, h => absurd h (by decide)
  | .overBase false, .base, h => absurd h (by decide)
  | .overBase true, .overBase false, h => absurd h (by decide)
  | .overBase false, .overBase true, h => absurd h (by decide)
  | .extension, .base, h => absurd h (by decide)
  | .extension, .overBase true, h => absurd h (by decide)
  | .extension, .overBase false, h => absurd h (by decide)
  | .target, .base, h => absurd h (by decide)
  | .target, .overBase true, h => absurd h (by decide)
  | .target, .overBase false, h => absurd h (by decide)
  | .target, .extension, h => absurd h (by decide)

/-- The diagram of presheaves of sets of a derivation. -/
noncomputable def shapeFunctor :
    ULift.{u + 1} DerivationShape ⥤ ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) where
  obj x := shapeObj A B M x.down
  map {x y} f := shapeMap D x.down y.down (leOfHom (X := ULift.{u + 1} DerivationShape) f)
  map_id := by
    rintro ⟨x⟩
    rcases x with _ | ⟨_ | _⟩ | _ | _ <;> rfl
  map_comp := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ f g
    have hf : x ≤ y := (leOfHom f : (ULift.up x : ULift.{u + 1} DerivationShape) ≤ ULift.up y)
    have hg : y ≤ z := (leOfHom g : (ULift.up y : ULift.{u + 1} DerivationShape) ≤ ULift.up z)
    change shapeMap D x z (hf.trans hg) = shapeMap D x y hf ≫ shapeMap D y z hg
    rcases x with _ | ⟨_ | _⟩ | _ | _ <;> rcases y with _ | ⟨_ | _⟩ | _ | _ <;>
      rcases z with _ | ⟨_ | _⟩ | _ | _ <;>
      first
        | exact absurd hf (by decide)
        | exact absurd hg (by decide)
        | exact (Category.id_comp _).symm
        | exact (Category.comp_id _).symm
        | exact (structureMap_zeroSection D).symm
        | exact (zeroSection_projection (k := k) (B := B) (M := M)).symm
        | exact (derivationMap_projection D).symm
        | exact ((Category.assoc _ _ _).trans ((congrArg (structureMap k A B M ≫ ·)
            (derivationMap_projection D)).trans (Category.comp_id _))).symm

/-- The diagram, as a map of nerves. -/
noncomputable def shapeNerve :
    (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}) ⟶
      nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) where
  app _ := ↾fun x => x ⋙ shapeFunctor D
  naturality _ _ _ := rfl

/-- The diagram in discrete spaces. -/
noncomputable def shapeDiagram :
    (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}) ⟶ algebraPresheaves k :=
  shapeNerve D ≫ discretePresheaves (PolynomialAlgebraCat k)

/-- The edge from the base to the target. -/
def baseTargetEdge : (nerve (ULift.{u} DerivationShape)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show (ULift.up base : ULift.{u} DerivationShape) ≤
    ULift.up target from show base ≤ target from Or.inr (by decide)))

theorem sourceTriangle_shapeFunctor :
    sourceTriangle.{u + 1} ≫ shapeNerve (k := k) D =
      SSet.stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm baseTargetEdge ≫ shapeNerve (k := k) D := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem algebraTriangle_shapeFunctor :
    algebraTriangle.{u + 1} ≫ shapeNerve (k := k) D =
      SSet.stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm baseTargetEdge ≫ shapeNerve (k := k) D := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The square-zero homotopy followed by the points of the pair is the part of the diagram at
`b ≤ e ≤ b'`. -/
theorem squareZeroHomotopy_points :
    squareZeroHomotopy k ≫ spacesOfFunctor (modulePointsFunctor (k := k) B M) =
      (opIndex (PolynomialAlgebraCat k) ◁ (extensionTriangle ≫ shapeNerve D)) ≫
        evalNerve (PolynomialAlgebraCat k)ᵒᵖ (Type u) ≫ InfinityCat.discreteMap := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨y, i⟩ := x
  let y' : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) d.unop.len := y
  let i' : Fin (d.unop.len + 1) →o Fin 3 := SSet.stdSimplex.asOrderHom i
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  let v : Fin 3 → DerivationShape := ![overBase false, extension, target]
  have hv : Monotone v := Fin.monotone_iff_le_succ.2 (by decide)
  have ho : ∀ (s : Fin 3) (R : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ),
      (points (k := k) B M).obj (AsSmall.down.obj (((squareZeroChain k).obj s).obj R)) =
        (shapeObj A B M (v s)).obj (AsSmall.down.obj R) := by
    intro s R
    fin_cases s <;> rfl
  refine CategoryTheory.Functor.hext (fun l => congrArg discreteKanComplex.obj
    (ho (i' l.down) (y'.obj l.down))) fun a b g => ?_
  have hm : ∀ {s t : Fin 3} (h : s ⟶ t) {R S : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ}
      (r : R ⟶ S),
      HEq (discreteKanComplex.map ((points (k := k) B M).map (AsSmall.down.map
          (((squareZeroChain k).map h).app R ≫ ((squareZeroChain k).obj t).map r))))
        (discreteKanComplex.map ((shapeMap D (v s) (v t) (hv (leOfHom h))).app (AsSmall.down.obj R) ≫
          (shapeObj A B M (v t)).map (AsSmall.down.map r))) := by
    intro s t h R S r
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hle := leOfHom h
    fin_cases s <;> fin_cases t
    all_goals first
      | exact absurd hle (by decide)
      | (rw [Subsingleton.elim h (𝟙 _)]
         refine heq_of_eq (congrArg discreteKanComplex.map ?_)
         rw [CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
           CategoryTheory.Functor.map_id]
         rfl)
      | (rw [Subsingleton.elim h (homOfLE (by decide))]
         refine heq_of_eq (congrArg discreteKanComplex.map ?_)
         rfl)
  exact hm (i'.monotone.functor.map ((CoherentNerve.down _).map g)) (y'.map ((CoherentNerve.down _).map g))

/-- The triangle at `b, e, b'` of the diagram is the triangle of the square-zero extension. -/
theorem extensionTriangle_shapeDiagram :
    SSet.diagramVertex (extensionTriangle ≫ shapeDiagram D) =
      (squareZeroTriangle k).app (op ⦋0⦌) (animatedModules.ofModule (k := k) B M) := by
  have hι : SSet.homOfVertex ((animatedModules.ι k).app (op ⦋0⦌)
      (animatedModules.ofModule (k := k) B M)) = spacesOfFunctor (modulePointsFunctor B M) :=
    SSet.homOfVertex_diagramVertex_eq _
  rw [← SSet.diagramVertex_homOfVertex_eq
    ((squareZeroTriangle k).app (op ⦋0⦌) (animatedModules.ofModule (k := k) B M))]
  refine congrArg SSet.diagramVertex ?_
  rw [squareZeroTriangle, homOfVertex_curry, ← curry_natural_left, shapeDiagram,
    discretePresheaves, ofFunctorNerve, ← curry_natural_right, ← curry_natural_left,
    ← curry_natural_left]
  refine congrArg curry ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← squareZeroHomotopy_points D, ← hι,
    SSet.homOfVertex]
  let H := squareZeroHomotopy k
  let X := animatedModules.ofModule (k := k) B M
  have e : (opIndex (PolynomialAlgebraCat k) ◁ lift (𝟙 (Δ[2] : SSet.{u + 1})) (SSet.const X)) ≫
      (α_ _ _ _).inv ≫ (H ▷ animatedModules k) ≫
        (opIndex (PolynomialModuleCat k) ◁ animatedModules.ι k) =
      lift H (SSet.const ((animatedModules.ι k).app _ X)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
      simp only [Category.assoc, whiskerLeft_fst, whiskerRight_fst]
      rw [← Category.assoc, ← Category.assoc]
      convert Category.id_comp H using 2
      ext <;> simp
    · rw [lift_snd]
      simp
  rw [reassoc_of% e, MonoidalClosed.uncurry_eq, ← Category.assoc (lift _ _), ← Category.assoc]
  refine congrArg (· ≫ (ihom.ev _).app _) ?_
  rw [lift_whiskerLeft, comp_lift, Category.comp_id, SSet.yonedaEquiv_symm_zero, SSet.comp_const,
    SSet.comp_const]

/-- A vertex of the diagram is the discrete functor of the presheaf there. -/
theorem shapeDiagram_vertex (x : ULift.{u + 1} DerivationShape) :
    (shapeDiagram (k := k) D).app (op ⦋0⦌) (ComposableArrows.mk₀ x) =
      SSet.diagramVertex (spacesOfFunctor (shapeObj A B M x.down ⋙ discreteKanComplex)) := by
  refine Eq.trans (congrArg ((discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌)) ?_)
    (discretePresheaves_vertex _ _)
  exact ComposableArrows.ext₀ rfl

/-- The presheaf at the target is the algebra of the pair. -/
theorem shapeDiagram_target :
    (shapeDiagram (k := k) D).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up target)) =
      ((animatedModules.toAlgebra k).app (op ⦋0⦌) (animatedModules.ofModule (k := k) B M)).1 := by
  rw [shapeDiagram_vertex, ← SSet.diagramVertex_homOfVertex_eq
    ((animatedModules.toAlgebra k).app (op ⦋0⦌) (animatedModules.ofModule (k := k) B M)).1,
    animatedModules.homOfVertex_toAlgebra]
  refine congrArg SSet.diagramVertex ?_
  rw [show SSet.homOfVertex (animatedModules.ofModule (k := k) B M).1 =
    spacesOfFunctor (modulePointsFunctor B M) from SSet.homOfVertex_diagramVertex_eq _]
  rfl

theorem baseTargetEdge_vertex (i : Fin 2) :
    (SSet.yonedaEquiv.symm baseTargetEdge.{u + 1}).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) =
      ComposableArrows.mk₀ (ULift.up (![base, target] i)) := by
  fin_cases i
  · exact (SSet.yonedaEquiv_symm_app_vertex_zero _).trans (ComposableArrows.ext₀ rfl)
  · exact (SSet.yonedaEquiv_symm_app_vertex_one _).trans (ComposableArrows.ext₀ rfl)

theorem range_baseTarget_le :
    SSet.Subcomplex.range (SSet.yonedaEquiv.symm baseTargetEdge ≫ shapeDiagram (k := k) D) ≤
      InfinityCat.fullSubcomplex ((ihom (opIndex (PolynomialAlgebraCat k))).obj
        SSet.infinityCategoryOfSpaces.{u}) {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)} := by
  rintro n _ ⟨t, rfl⟩ v
  rw [← NatTrans.naturality_apply]
  obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{u + 1}).map v.op t)
  rw [← hi]
  change IsProductPreservingAlgebra k (SSet.homOfVertex ((shapeDiagram (k := k) D).app (op ⦋0⦌)
    ((SSet.yonedaEquiv.symm baseTargetEdge).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i))))
  rw [baseTargetEdge_vertex]
  fin_cases i
  · change IsProductPreservingAlgebra k (SSet.homOfVertex ((shapeDiagram (k := k) D).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (ULift.up base))))
    rw [shapeDiagram_vertex, SSet.homOfVertex_diagramVertex_eq]
    exact ⟨takesToPoint_pointsFunctor A, takesToProduct_pointsFunctor A⟩
  · change IsProductPreservingAlgebra k (SSet.homOfVertex ((shapeDiagram (k := k) D).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (ULift.up target))))
    rw [shapeDiagram_target]
    have h := ((animatedModules.toAlgebra k).app (op ⦋0⦌)
      (animatedModules.ofModule (k := k) B M)).2 (𝟙 _)
    rw [op_id, CategoryTheory.Functor.map_id_apply] at h
    exact h

variable (k) in
/-- The map `A ⟶ B`, as a map of animated algebras. -/
noncomputable def discreteDerivationMap : (animatedAlgebraMaps k) _⦋0⦌ :=
  SSet.diagramVertex (SSet.Subcomplex.lift (SSet.yonedaEquiv.symm baseTargetEdge ≫ shapeDiagram D)
    (range_baseTarget_le D))

variable (k) in
/-- The datum of the derivation `D`. -/
noncomputable def discreteDerivationData : (derivationData k) _⦋0⦌ :=
  (discreteDerivationMap k D, animatedModules.ofModule B M, SSet.diagramVertex (shapeDiagram D))

theorem map_diagramVertex_ι {K X Y : SSet.{u + 1}} (g : X ⟶ Y) (p : K ⟶ X) :
    ((ihom K).map g).app (op ⦋0⦌) (SSet.diagramVertex p) = SSet.diagramVertex (p ≫ g) := by
  rw [SSet.diagramVertex, SSet.diagramVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right,
    Category.assoc]

theorem map_discreteDerivationData :
    (derivationData.map k).app (op ⦋0⦌) (discreteDerivationData k D) =
      SSet.diagramVertex (SSet.yonedaEquiv.symm baseTargetEdge ≫ shapeDiagram D) :=
  map_diagramVertex_ι (animatedAlgebras.ι k) _

theorem discreteDerivationData_mem :
    discreteDerivationData k D ∈ (derivations k).obj (op ⦋0⦌) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((animatedModules.toAlgebra k).app (op ⦋0⦌) (animatedModules.ofModule (k := k) B M)).1 =
      (SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm 1)).app _
        ((derivationData.map k).app (op ⦋0⦌) (discreteDerivationData k D))
    rw [map_discreteDerivationData, SSet.evalAt_app_diagramVertex]
    exact (shapeDiagram_target D).symm.trans
      (congrArg ((shapeDiagram (k := k) D).app (op ⦋0⦌)) (baseTargetEdge_vertex 1).symm)
  · change ((pre sourceTriangle).app _).app _ (SSet.diagramVertex (shapeDiagram D)) =
      ((pre (SSet.stdSimplex.σ 1)).app _).app _
        ((derivationData.map k).app (op ⦋0⦌) (discreteDerivationData k D))
    rw [map_discreteDerivationData, SSet.pre_app_diagramVertex, SSet.pre_app_diagramVertex]
    refine congrArg SSet.diagramVertex ?_
    rw [shapeDiagram, reassoc_of% (sourceTriangle_shapeFunctor (k := k) D)]
  · change ((pre algebraTriangle).app _).app _ (SSet.diagramVertex (shapeDiagram D)) =
      ((pre (SSet.stdSimplex.σ 1)).app _).app _
        ((derivationData.map k).app (op ⦋0⦌) (discreteDerivationData k D))
    rw [map_discreteDerivationData, SSet.pre_app_diagramVertex, SSet.pre_app_diagramVertex]
    refine congrArg SSet.diagramVertex ?_
    rw [shapeDiagram, reassoc_of% (algebraTriangle_shapeFunctor (k := k) D)]
  · change ((pre extensionTriangle).app (algebraPresheaves k)).app (op ⦋0⦌)
        (SSet.diagramVertex (shapeDiagram D)) =
      (squareZeroTriangle k).app (op ⦋0⦌) (animatedModules.ofModule (k := k) B M)
    rw [SSet.pre_app_diagramVertex]
    exact extensionTriangle_shapeDiagram D

variable (k) in
/-- The derivation of animated algebras of the derivation `D`. -/
noncomputable def discreteDerivation : (derivations k : SSet.{u + 1}) _⦋0⦌ :=
  ⟨discreteDerivationData k D, discreteDerivationData_mem D⟩

end shape

end DerivedGeometry
