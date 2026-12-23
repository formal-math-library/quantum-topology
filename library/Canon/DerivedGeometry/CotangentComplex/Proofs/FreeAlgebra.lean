import Canon.DerivedGeometry.CotangentComplex.Proofs.FreeMiddle
import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.Discrete
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.Universal
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The cotangent complex of a polynomial algebra

Over `k ⟶ k[x₁, …, xₙ]` the partial derivatives give the universal derivation, into the discrete
free module: an arrow out of the triangle `k ⟶ R ⟶ R` is a point at `n` variables of the middle
value, and so is a map out of the discrete pair `(R, Rⁿ)`.

## Main results

* `DerivedGeometry.FreeAlgebra.exists_isCotangentComplex_polynomial`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat InfinityCat.FunctorNerve
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.FreeAlgebra

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

section abstract

/-- An arrow that maps to another and back keeps the identity. -/
theorem comp_map_comp_eq_comp_map_id {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x : D}
    {a b : C} (p : x ⟶ F.obj a) (q : x ⟶ F.obj b) (u : a ⟶ b) (v : b ⟶ a)
    (hu : p ≫ F.map u = q) (hv : q ≫ F.map v = p) : p ≫ F.map (u ≫ v) = p ≫ F.map (𝟙 a) := by
  rw [F.map_comp, reassoc_of% hu, hv, F.map_id, Category.comp_id]

variable {A T E : SSet.{u}} [SSet.Quasicategory A] [SSet.Quasicategory T] [SSet.Quasicategory E]
  {S : A ⟶ T} {ev : T ⟶ E}

/-- Composites of edges on the same simplices agree between renamed ends. -/
theorem homMk_comp_eq_homMk_of_edge_eq {a b c a' b' c' : E _⦋0⦌} {p : SSet.Edge a b} {q : SSet.Edge b c}
    {r : SSet.Edge a c} {p' : SSet.Edge a' b'} {q' : SSet.Edge b' c'} {r' : SSet.Edge a' c'}
    (hp : p'.edge = p.edge) (hq : q'.edge = q.edge) (hr : r'.edge = r.edge)
    (h : HomotopyCategory.homMk p.toTruncated ≫ HomotopyCategory.homMk q.toTruncated =
      HomotopyCategory.homMk r.toTruncated) :
    HomotopyCategory.homMk p'.toTruncated ≫ HomotopyCategory.homMk q'.toTruncated =
      HomotopyCategory.homMk r'.toTruncated := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h
  exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk s.simplex
    (s.d₂.trans hp.symm) (s.d₀.trans hq.symm) (s.d₁.trans hr.symm)⟩

omit [SSet.Quasicategory E] in
/-- An arrow through which the maps out of its object are the points of an evaluation is
universal, when these points determine arrows and some universal arrow exists. -/
theorem isUniversalArrow_of_evaluation {pt : E _⦋0⦌} {c : T _⦋0⦌} {Q X₀ : A _⦋0⦌}
    {e : SSet.Edge c (S.app _ Q)} {e₀ : SSet.Edge c (S.app _ X₀)} (he₀ : IsUniversalArrow S e₀)
    (ξ : SSet.Edge pt (ev.app _ c)) (η : SSet.Edge pt ((S ≫ ev).app _ Q))
    (hη : HomotopyCategory.homMk ξ.toTruncated ≫ HomotopyCategory.homMk (e.map ev).toTruncated =
      HomotopyCategory.homMk η.toTruncated)
    (hb : ∀ Y : A _⦋0⦌, Function.Bijective
      fun g : HomotopyCategory.mk (V := (SSet.truncation 2).obj A) Q ⟶ HomotopyCategory.mk Y =>
        HomotopyCategory.homMk η.toTruncated ≫
          (mapHomotopyCategory ((SSet.truncation 2).map (S ≫ ev))).map g)
    (hinj : ∀ (Y : A _⦋0⦌) (h h' : SSet.Edge c (S.app _ Y)),
      HomotopyCategory.homMk ξ.toTruncated ≫ HomotopyCategory.homMk (h.map ev).toTruncated =
        HomotopyCategory.homMk ξ.toTruncated ≫ HomotopyCategory.homMk (h'.map ev).toTruncated →
      HomotopyCategory.homMk h.toTruncated = HomotopyCategory.homMk h'.toTruncated) :
    IsUniversalArrow S e := by
  let HS := mapHomotopyCategory ((SSet.truncation 2).map S)
  let Hev := mapHomotopyCategory ((SSet.truncation 2).map ev)
  have hΦ : ∀ {a b : A _⦋0⦌} (g : HomotopyCategory.mk (V := (SSet.truncation 2).obj A) a ⟶
      HomotopyCategory.mk b), (mapHomotopyCategory ((SSet.truncation 2).map (S ≫ ev))).map g =
        Hev.map (HS.map g) := fun g => by
    obtain ⟨l, rfl⟩ := TwoCells.exists_homMk_eq g
    rfl
  -- composites with the arrow, evaluated
  have key : ∀ {Y : A _⦋0⦌} (g : HomotopyCategory.mk (V := (SSet.truncation 2).obj A) Q ⟶
      HomotopyCategory.mk Y), HomotopyCategory.homMk ξ.toTruncated ≫
        Hev.map (HomotopyCategory.homMk e.toTruncated ≫ HS.map g) =
      HomotopyCategory.homMk η.toTruncated ≫
        (mapHomotopyCategory ((SSet.truncation 2).map (S ≫ ev))).map g := fun g =>
    ((congrArg (fun w => HomotopyCategory.homMk ξ.toTruncated ≫ w) (Hev.map_comp _ _)).trans
      (Category.assoc _ _ _).symm).trans (congrArg₂ (fun a b => a ≫ b) hη (hΦ g).symm)
  obtain ⟨u, hu⟩ := (he₀.bijective_homMk Q).2 (HomotopyCategory.homMk e.toTruncated)
  obtain ⟨v, hv⟩ := (hb X₀).2
    (HomotopyCategory.homMk ξ.toTruncated ≫ Hev.map (HomotopyCategory.homMk e₀.toTruncated))
  -- the arrow followed by `v` is the universal one
  have hv' : HomotopyCategory.homMk e.toTruncated ≫ HS.map v =
      HomotopyCategory.homMk e₀.toTruncated := by
    obtain ⟨l, hl⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e.toTruncated ≫ HS.map v)
    refine hl.symm.trans (hinj X₀ l e₀ ?_)
    exact ((congrArg (fun t => HomotopyCategory.homMk ξ.toTruncated ≫ Hev.map t) hl).trans
      (key v)).trans hv
  have h₁ : u ≫ v = 𝟙 _ := by
    refine (he₀.bijective_homMk X₀).1 ?_
    change HomotopyCategory.homMk e₀.toTruncated ≫ HS.map (u ≫ v) =
      HomotopyCategory.homMk e₀.toTruncated ≫
        HS.map (𝟙 (HomotopyCategory.mk (V := (SSet.truncation 2).obj A) X₀))
    have hu' : HomotopyCategory.homMk e₀.toTruncated ≫ HS.map u =
      HomotopyCategory.homMk e.toTruncated := hu
    exact comp_map_comp_eq_comp_map_id HS _ _ u v hu' hv'
  have h₂ : v ≫ u = 𝟙 _ := by
    refine (hb Q).1 ((key _).symm.trans (Eq.trans ?_ (key _)))
    have hu' : HomotopyCategory.homMk e₀.toTruncated ≫ HS.map u =
      HomotopyCategory.homMk e.toTruncated := hu
    exact congrArg (fun t : (HomotopyCategory.mk (V := (SSet.truncation 2).obj T) c ⟶
      HS.obj (HomotopyCategory.mk Q)) => HomotopyCategory.homMk ξ.toTruncated ≫ Hev.map t)
      (comp_map_comp_eq_comp_map_id HS _ _ v u hv' hu')
  obtain ⟨γ, rfl⟩ := TwoCells.exists_homMk_eq u
  have : IsIso (HomotopyCategory.homMk γ.toTruncated) := ⟨v, h₁, h₂⟩
  exact he₀.of_homMk_eq γ hu

omit [SSet.Quasicategory A] [SSet.Quasicategory T] [SSet.Quasicategory E] in
/-- Bijectivity of composition with an element is kept by renaming the functor and the ends. -/
theorem bijective_homMk_of_eq {Φ Ψ : A ⟶ E} (h : Φ = Ψ) {pt : E _⦋0⦌} {Q : A _⦋0⦌}
    (η : SSet.Edge pt (Φ.app _ Q)) (η' : SSet.Edge pt (Ψ.app _ Q)) (hη : η.edge = η'.edge)
    (Y : A _⦋0⦌)
    (hb : Function.Bijective
      fun g : HomotopyCategory.mk (V := (SSet.truncation 2).obj A) Q ⟶ HomotopyCategory.mk Y =>
        HomotopyCategory.homMk η'.toTruncated ≫
          (mapHomotopyCategory ((SSet.truncation 2).map Ψ)).map g) :
    Function.Bijective
      fun g : HomotopyCategory.mk (V := (SSet.truncation 2).obj A) Q ⟶ HomotopyCategory.mk Y =>
        HomotopyCategory.homMk η.toTruncated ≫
          (mapHomotopyCategory ((SSet.truncation 2).map Φ)).map g := by
  subst h
  rwa [SSet.Edge.ext hη]

/-- Restriction to a full subcategory keeps bijectivity of composition with a universal
element. -/
theorem bijective_homMk_fullSubcomplex {X : SSet.{u}} [SSet.Quasicategory X] {P : Set (X _⦋0⦌)}
    {ψ : X ⟶ E} {pt : E _⦋0⦌} {Q : (fullSubcomplex X P : SSet.{u}) _⦋0⦌}
    {η : SSet.Edge pt (ψ.app _ Q.1)} (hu : IsUniversalArrow ψ η)
    (Y : (fullSubcomplex X P : SSet.{u}) _⦋0⦌) :
    Function.Bijective fun g : HomotopyCategory.mk
          (V := (SSet.truncation 2).obj (fullSubcomplex X P : SSet.{u})) Q ⟶
        HomotopyCategory.mk Y =>
      HomotopyCategory.homMk (η.ofEq rfl (show ψ.app _ Q.1 =
          ((fullSubcomplex X P).ι ≫ ψ).app _ Q from rfl)).toTruncated ≫
        (mapHomotopyCategory ((SSet.truncation 2).map ((fullSubcomplex X P).ι ≫ ψ))).map g := by
  refine ⟨fun g g' h => ?_, fun w => ?_⟩
  · obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨a', rfl⟩ := TwoCells.exists_homMk_eq g'
    exact InfinityCat.homMk_eq_of_map_ι_eq ((hu.bijective_homMk Y.1).1 h)
  · obtain ⟨m, hm⟩ := (hu.bijective_homMk Y.1).2 w
    obtain ⟨m, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨a, rfl⟩ := InfinityCat.exists_map_ι_eq (x := Q) (y := Y) m
    exact ⟨HomotopyCategory.homMk a.toTruncated, hm⟩

/-- Composition with a universal element, restricted to a full subcategory, is bijective, with
the functor and the ends renamed. -/
theorem bijective_homMk_of_fullSubcomplex {X : SSet.{u}} [SSet.Quasicategory X] {P : Set (X _⦋0⦌)}
    {Φ : (fullSubcomplex X P : SSet.{u}) ⟶ E} {ψ : X ⟶ E}
    (h : Φ = (fullSubcomplex X P).ι ≫ ψ) {pt : E _⦋0⦌}
    {Q : (fullSubcomplex X P : SSet.{u}) _⦋0⦌} (η : SSet.Edge pt (Φ.app _ Q))
    {η₀ : SSet.Edge pt (ψ.app _ Q.1)} (hu : IsUniversalArrow ψ η₀) (hη : η.edge = η₀.edge)
    (Y : (fullSubcomplex X P : SSet.{u}) _⦋0⦌) :
    Function.Bijective fun g : HomotopyCategory.mk
          (V := (SSet.truncation 2).obj (fullSubcomplex X P : SSet.{u})) Q ⟶
        HomotopyCategory.mk Y =>
      HomotopyCategory.homMk η.toTruncated ≫
        (mapHomotopyCategory ((SSet.truncation 2).map Φ)).map g :=
  bijective_homMk_of_eq h η _ hη Y (bijective_homMk_fullSubcomplex hu Y)

end abstract

/-- The point of an element is kept by restriction along a functor. -/
theorem elementEdge_restrict {C C' : Type} [Category.{u} C] [Category.{u} C'] (F : C' ⥤ C)
    (G : Cᵒᵖ ⥤ Type u) (a : C') (t : G.obj (op (F.obj a))) :
    (elementEdge (F.op ⋙ G) a t).edge = (elementEdge G (F.obj a) t).edge :=
  rfl

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The partial derivatives, as one derivation. -/
def partialDerivatives :
    Derivation k (MvPolynomial (Fin n) k) (Fin n → MvPolynomial (Fin n) k) :=
  Derivation.mk' (LinearMap.pi fun j => (MvPolynomial.pderiv j).toLinearMap)
    fun p q => funext fun j => (MvPolynomial.pderiv j).leibniz p q

theorem partialDerivatives_apply (p : MvPolynomial (Fin n) k) (j : Fin n) :
    partialDerivatives k n p j = MvPolynomial.pderiv j p :=
  rfl

/-- The variables, as a point of the algebra of the pair at `n` variables. -/
def variablesPoint : ((PolynomialModuleCat.zeroModule k).op ⋙
    PolynomialModuleCat.points (MvPolynomial (Fin n) k) (Fin n → MvPolynomial (Fin n) k)).obj
      (op (⟨n⟩ : PolynomialAlgebraCat k)) :=
  ((AlgHom.id k (MvPolynomial (Fin n) k), Fin.elim0) :
    (MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) ×
      (Fin 0 → Fin n → MvPolynomial (Fin n) k))

/-- The differentials of the variables, as a point of the pair. -/
def differentialsPoint :
    (PolynomialModuleCat.points (k := k) (MvPolynomial (Fin n) k)
      (Fin n → MvPolynomial (Fin n) k)).obj
        (op ((PolynomialModuleCat.differentials k).obj ⟨n⟩)) :=
  ((derivationMap (k := k) (partialDerivatives k n)).app (op (⟨n⟩ : PolynomialAlgebraCat k))
    (variablesPoint k n))

theorem bijective_variablesPoint (y : (PolynomialAlgebraCat k)ᵒᵖ) :
    Function.Bijective fun g : op (⟨n⟩ : PolynomialAlgebraCat k) ⟶ y =>
      ((PolynomialModuleCat.zeroModule k).op ⋙ PolynomialModuleCat.points (MvPolynomial (Fin n) k)
        (Fin n → MvPolynomial (Fin n) k)).map g (variablesPoint k n) := by
  refine ⟨fun g g' h => Quiver.Hom.unop_inj ?_, fun x => ?_⟩
  · have h' : (AlgHom.id k (MvPolynomial (Fin n) k)).comp g.unop =
        (AlgHom.id k (MvPolynomial (Fin n) k)).comp g'.unop := congrArg Prod.fst h
    exact h'
  · refine ⟨Quiver.Hom.op (show y.unop ⟶ (⟨n⟩ : PolynomialAlgebraCat k) from x.1), ?_⟩
    exact Prod.ext (AlgHom.id_comp _) (funext fun i : Fin 0 => i.elim0)

theorem bijective_differentialsPoint (y : (PolynomialModuleCat k)ᵒᵖ) :
    Function.Bijective fun g : op ((PolynomialModuleCat.differentials k).obj ⟨n⟩) ⟶ y =>
      (PolynomialModuleCat.points (MvPolynomial (Fin n) k)
        (Fin n → MvPolynomial (Fin n) k)).map g (differentialsPoint k n) := by
  classical
  let R := MvPolynomial (Fin n) k
  have hval : ∀ (g : y.unop ⟶ (PolynomialModuleCat.differentials k).obj ⟨n⟩) i,
      (∑ j : Fin n, (AlgHom.id k R) (g.matrix i j) •
        partialDerivatives k n ((AlgHom.id k R) (MvPolynomial.X j))) = g.matrix i := by
    intro g i
    funext l
    simp [partialDerivatives_apply, MvPolynomial.pderiv_X, Pi.single_apply]
    rfl
  refine ⟨fun g g' h => Quiver.Hom.unop_inj ?_, fun x => ?_⟩
  · refine PolynomialModuleCat.hom_ext ?_ (funext fun i => ?_)
    · have h' : (AlgHom.id k R).comp g.unop.algebraMap = (AlgHom.id k R).comp g'.unop.algebraMap :=
        congrArg Prod.fst h
      exact h'
    · exact (hval g.unop i).symm.trans ((congrFun (congrArg Prod.snd h) i).trans (hval g'.unop i))
  · let g : y.unop ⟶ (PolynomialModuleCat.differentials k).obj ⟨n⟩ := ⟨x.1, x.2⟩
    exact ⟨g.op, Prod.ext (AlgHom.id_comp _) (funext (hval g))⟩

/-- The map of a derivation out of the ground ring starts at the ground ring. -/
theorem evalAt_zero_discreteDerivationMap {B M : Type u} [CommRing B] [Algebra k B]
    [AddCommGroup M] [Module B M] [Module k M] (D : Derivation k B M) :
    (SSet.evalAt (animatedAlgebras k) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
      (discreteDerivationMap k D) = animatedAlgebras.ofAlgebra k := by
  refine Subtype.ext ?_
  rw [discreteDerivationMap, SSet.evalAt_app_diagramVertex]
  exact (congrArg ((shapeDiagram (k := k) D).app (op ⦋0⦌)) (baseTargetEdge_vertex 0)).trans
    (shapeDiagram_vertex D _)

/-- The values of a square-zero triangle are animated algebras. -/
theorem exists_algebra_squareZeroTriangle {k : Type u} [CommRing k] (Y : (animatedModules k) _⦋0⦌)
    (v : (Δ[2] : SSet.{u + 1}) _⦋0⦌) :
    ∃ s, (animatedAlgebras.ι k).app _ s =
      (SSet.evalAt (algebraPresheaves k) v).app _ ((squareZeroTriangle k).app _ Y) := by
  obtain ⟨j, rfl⟩ := (SSet.stdSimplex.obj₀Equiv (n := 2)).symm.surjective v
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (squareZeroTriangle_vertex k j)
    (op ⦋0⦌)) Y
  fin_cases j
  · exact ⟨(animatedModules.toAlgebra k).app _ Y, h.symm⟩
  · exact ⟨(animatedModules.trivialSquareZero k).app _ Y, h.symm⟩
  · exact ⟨(animatedModules.toAlgebra k).app _ Y, h.symm⟩

/-- The vertical edge of the middle column. -/
theorem column_one :
    SSet.yonedaEquiv (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3)))
        (𝟙 (Δ[1] : SSet.{u + 1})) ≫ Prism.collapse.{u + 1}) =
      (ComposableArrows.mk₁ (derivations.arrow (x := .overBase true) (y := .extension)
        (Or.inr Nat.one_lt_two)) :
        (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}) _⦋1⦌) :=
  Prism.shape_ext fun j => by fin_cases j <;> rfl

/-- The middle column of the diagram of a derivation of algebras is the derivation on points. -/
theorem discreteDerivation_column_one {B M : Type u} [CommRing B] [Algebra k B] [AddCommGroup M]
    [Module B M] [Module k M] (D : Derivation k B M) :
    (SSet.homOfVertex ((derivationData.diagram k).app _
      (discreteDerivationVertex k D).1.1)).app (op ⦋1⦌)
        (SSet.yonedaEquiv (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 3)))
          (𝟙 (Δ[1] : SSet.{u + 1})) ≫ Prism.collapse.{u + 1})) =
      (discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (derivationMap (k := k) D)) := by
  rw [column_one, show SSet.homOfVertex ((derivationData.diagram k).app _
    (discreteDerivationVertex k D).1.1) = shapeDiagram D from
      SSet.homOfVertex_diagramVertex_eq _, shapeDiagram]
  exact congrArg ((discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The ends of an edge named by a natural map are its discrete functors. -/
theorem ends_of_discretePresheaves {C : Type} [Category.{u} C] {G G' : Cᵒᵖ ⥤ Type u}
    (τ : G ⟶ G') {x y : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
    (q : SSet.Edge x y)
    (hq : q.edge = (discretePresheaves C).app (op ⦋1⦌) (ComposableArrows.mk₁ τ)) :
    x = discreteFunctor G ∧ y = discreteFunctor G' := by
  let T := (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}
  constructor
  · refine q.src_eq.symm.trans ((congrArg (T.δ (1 : Fin 2)) hq).trans ?_)
    refine (SSet.δ_naturality_apply (discretePresheaves C) _ _).symm.trans
      (Eq.trans (congrArg ((discretePresheaves C).app (op ⦋0⦌))
        (?_ : _ = ComposableArrows.mk₀ G)) (discretePresheaves_vertex _ _))
    exact ComposableArrows.ext₀ rfl
  · refine q.tgt_eq.symm.trans ((congrArg (T.δ (0 : Fin 2)) hq).trans ?_)
    refine (SSet.δ_naturality_apply (discretePresheaves C) _ _).symm.trans
      (Eq.trans (congrArg ((discretePresheaves C).app (op ⦋0⦌))
        (?_ : _ = ComposableArrows.mk₀ G')) (discretePresheaves_vertex _ _))
    exact ComposableArrows.ext₀ rfl

/-- An arrow whose image is named by a natural map moves the point of an element to the
point of its image. -/
theorem exists_points_of_middle {C : Type} [Category.{u} C] {G G' : Cᵒᵖ ⥤ Type u} (τ : G ⟶ G')
    (a : C) (t : G.obj (op a)) {T : SSet.{u + 1}}
    (ev : T ⟶ (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) {x y : T _⦋0⦌}
    (e : SSet.Edge x y)
    (hm : (e.map ev).edge = (discretePresheaves C).app (op ⦋1⦌) (ComposableArrows.mk₁ τ))
    : ∃ (ξ : SSet.Edge SSet.kanComplexNerve.point.{u}
        ((ev ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app _ x))
      (η : SSet.Edge SSet.kanComplexNerve.point.{u}
        ((ev ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app _ y)),
      ξ.edge = (elementEdge G a t).edge ∧ η.edge = (elementEdge G' a (τ.app (op a) t)).edge ∧
      HomotopyCategory.homMk ξ.toTruncated ≫ HomotopyCategory.homMk
          (e.map (ev ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a))).toTruncated =
        HomotopyCategory.homMk η.toTruncated := by
  obtain ⟨hx, hy⟩ := ends_of_discretePresheaves τ (e.map ev) hm
  let evn := SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)
  refine ⟨(elementEdge G a t).ofEq rfl (congrArg (evn.app _) hx.symm),
    (elementEdge G' a (τ.app (op a) t)).ofEq rfl (congrArg (evn.app _) hy.symm), rfl, rfl, ?_⟩
  refine homMk_comp_eq_homMk_of_edge_eq ?_ ?_ ?_
    (homMk_elementEdge_comp τ a t (e := (e.map ev).ofEq hx hy) hm)
  all_goals rfl

/-- Edges are determined by their composites with the point of a representing element, once
evaluated. -/
theorem homMk_eq_of_points {C : Type} [Category.{u} C] {G : Cᵒᵖ ⥤ Type u} (a : C)
    {t : G.obj (op a)} (ht : ∀ y : Cᵒᵖ, Function.Bijective fun g : op a ⟶ y => G.map g t)
    {T : SSet.{u + 1}} (ev : T ⟶ (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u})
    {x y : T _⦋0⦌} (hx : ev.app _ x = discreteFunctor G)
    {ξ : SSet.Edge SSet.kanComplexNerve.point.{u}
      ((ev ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app _ x)}
    (hξ : ξ.edge = (elementEdge G a t).edge) {h h' : SSet.Edge x y}
    (hh : HomotopyCategory.homMk ξ.toTruncated ≫ HomotopyCategory.homMk
        (h.map (ev ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a))).toTruncated =
      HomotopyCategory.homMk ξ.toTruncated ≫ HomotopyCategory.homMk
        (h'.map (ev ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a))).toTruncated) :
    HomotopyCategory.homMk (h.map ev).toTruncated =
      HomotopyCategory.homMk (h'.map ev).toTruncated := by
  let evn := SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)
  have hu : IsUniversalArrow evn
      (ξ.ofEq rfl rfl : SSet.Edge SSet.kanComplexNerve.point.{u} (evn.app _ (ev.app _ x))) :=
    IsUniversalArrow.of_edge_eq (isUniversalArrow_elementEdge G a t ht) hx hξ
  exact (hu.bijective_homMk _).1 hh

/-- The arrow of the partial derivatives is universal. -/
theorem isUniversalArrow_of_middle {f : (animatedAlgebraMaps k) _⦋0⦌}
    (hf : (SSet.evalAt (animatedAlgebras k) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _ f =
      animatedAlgebras.ofAlgebra k)
    {X₀ : (animatedModules k) _⦋0⦌}
    {e₀ : SSet.Edge (SSet.diagramVertex (Cotangent.topTriangle f))
      ((squareZeroTriangle k).app _ X₀)}
    (he₀ : IsUniversalArrow (squareZeroTriangle k) e₀)
    (e : SSet.Edge (SSet.diagramVertex (Cotangent.topTriangle f))
      ((squareZeroTriangle k).app _
        (animatedModules.ofModule (MvPolynomial (Fin n) k) (Fin n → MvPolynomial (Fin n) k))))
    (hm : (e.map (SSet.evalAt (algebraPresheaves k) (SSet.stdSimplex.obj₀Equiv.symm 1))).edge =
      (discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (derivationMap (k := k) (partialDerivatives k n)))) :
    IsUniversalArrow (squareZeroTriangle k) e := by
  let v₁ : (Δ[2] : SSet.{u + 1}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  let a : PolynomialAlgebraCat k := ⟨n⟩
  let P := (PolynomialModuleCat.differentials k).obj a
  let Qm := PolynomialModuleCat.points (k := k) (MvPolynomial (Fin n) k)
    (Fin n → MvPolynomial (Fin n) k)
  let ev₁ := SSet.evalAt (algebraPresheaves k) v₁
  let evn := SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)
  let τ := derivationMap (k := k) (partialDerivatives k n)
  obtain ⟨hc₁, -⟩ := ends_of_discretePresheaves τ (e.map ev₁) hm
  -- evaluation of pairs at the differentials
  have hΦ : squareZeroTriangle k ≫ ev₁ ≫ evn =
      animatedModules.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex P) := by
    rw [reassoc_of% squareZeroTriangle_vertex k 1]
    refine congrArg (animatedModules.ι k ≫ ·) ((SSet.pre_app_comp_evalAt _ _ _).trans
      (congrArg (SSet.evalAt _) ?_))
    exact ComposableArrows.ext₀ rfl
  let t := variablesPoint k n
  obtain ⟨ξ, η, hξ, hη, hξη⟩ := exists_points_of_middle τ a t ev₁ e hm
  refine isUniversalArrow_of_evaluation (ev := ev₁ ≫ evn) he₀ ξ η hξη (fun Y => ?_)
    fun Y h h' hh => ?_
  · exact bijective_homMk_of_fullSubcomplex
      (X := (ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u})
      (P := {F | IsProductPreservingModule k (SSet.homOfVertex F)})
      (Q := animatedModules.ofModule (MvPolynomial (Fin n) k) (Fin n → MvPolynomial (Fin n) k))
      hΦ η
      (η₀ := elementEdge Qm P (differentialsPoint k n))
      (isUniversalArrow_elementEdge Qm P (differentialsPoint k n)
        (bijective_differentialsPoint k n))
      (hη.trans (elementEdge_restrict (PolynomialModuleCat.differentials k) Qm a
        (differentialsPoint k n))) Y
  · exact homMk_eq_of_middle (hf ▸ isStronglyInitial_ofAlgebra)
      (exists_algebra_squareZeroTriangle Y)
      (homMk_eq_of_points a (bijective_variablesPoint k n) ev₁ hc₁ hξ hh)

/-- **The cotangent complex of a polynomial algebra.**  Over `k ⟶ k[x₁, …, xₙ]` it is the
derivation of the partial derivatives, into the free module on the differentials of the
variables. -/
theorem exists_isCotangentComplex_polynomial
    (hu : ∀ U, ∃ x : (underObjects (squareZeroTriangle k) U) _⦋0⦌, IsStronglyInitial x) :
    ∃ f : (animatedAlgebraMaps k) _⦋0⦌,
      (SSet.evalAt (animatedAlgebras k) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _ f =
        animatedAlgebras.ofAlgebra k ∧
      ∃ d, IsCotangentComplex (k := k) f d ∧
        derivationsOf.pair d =
          animatedModules.ofModule (MvPolynomial (Fin n) k) (Fin n → MvPolynomial (Fin n) k) ∧
        ∃ a l, derivationsOf.InducesOnComponents (A₀ := k) (B₀ := MvPolynomial (Fin n) k)
          (M₀ := Fin n → MvPolynomial (Fin n) k) d a l fun p j => MvPolynomial.pderiv j p := by
  let D := partialDerivatives k n
  let f := discreteDerivationMap k D
  let d := discreteDerivationVertex k D
  have hf := evalAt_zero_discreteDerivationMap k D
  refine ⟨f, hf, d, ?_, rfl, exists_inducesOnComponents_discreteDerivationVertex D⟩
  -- the universal arrow and the arrow of the derivation
  obtain ⟨x, hx⟩ := hu (SSet.diagramVertex (Cotangent.topTriangle f))
  obtain ⟨d₀, hd₀⟩ := Cotangent.exists_isCotangentComplex_of_initial x hx
  obtain ⟨e₀, he₀, -, -, -⟩ := Cotangent.exists_universalArrow hx hd₀
  obtain ⟨R, -, hR⟩ := Cotangent.exists_toTrianglesUnder f
  obtain ⟨e, he, hev, -⟩ := Cotangent.exists_derivationArrow hR d
  have huni : IsUniversalArrow (squareZeroTriangle k) e :=
    isUniversalArrow_of_middle k n hf he₀ e ((hev 1).trans (discreteDerivation_column_one k D))
  -- the derivation is initial and rigid
  let g : (Δ[0] : SSet.{u + 1}) ⟶ (InfinityCat.fibre (derivations.toMap k) f : SSet.{u + 1}) :=
    SSet.yonedaEquiv.symm d
  obtain ⟨r, hr, hrp, hrd⟩ := Cotangent.exists_rigid_of_derivation g
  have hgR : g ≫ R = r := Cotangent.trianglesUnder_ext ((hR g).1.trans hrp.symm)
    ((hR g).2.trans hrd.symm)
  have hd : SSet.yonedaEquiv r = R.app _ d := by
    rw [← hgR, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have key := Cotangent.isCotangentComplex_of_rigid hr
    (hd.symm ▸ he ▸ underObjects.isStronglyInitial_of_isUniversalArrow huni) (g := g) hrp.symm (by
      rw [hrd, ← comp_whiskerRight_assoc, Prism.expand_collapse, id_whiskerRight,
        Category.id_comp])
  rwa [Equiv.apply_symm_apply] at key

end DerivedGeometry.FreeAlgebra
