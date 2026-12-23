import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.Lemmas.ClassicalLanglands.Mukai.MonoidalArrows
import Canon.Lemmas.ClassicalLanglands.Mukai.MonoidalTensor
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CartesianCounit
import Canon.Lemmas.InfinityCat.LinearAdjoint.ComparisonExistence
import Canon.Lemmas.InfinityCat.LinearAdjoint.RelativeOfMates
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleMap
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Derived pushforward as a linear functor

Let `q` be a coCartesian family of derived categories that satisfies the projection formula along
`f : Z ⟶ Y`, and let a monoidal infinity-category `A` act on `D(Y)` through a monoidal functor.
Then derived pushforward along `f` underlies a functor linear over `A`, from `D(Z)` acted on
through monoidal pullback to `D(Y)` (Lurie, *Higher algebra*, Example 7.3.2.8): the comparison
`a ⊗ Rf_* n ⟶ Rf_* (Lf^* a ⊗ n)` is invertible, being the comparison of two cartesian arrows.

## Main results

* `AlgebraicGeometry.Scheme.SatisfiesProjectionFormula.exists_linearPushforward`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat InfinityCat.HomotopyAction CategoryTheory.SegalAction
open InfinityCat.leftModuleOfFunctor
open InfinityCat.MapEdge (component)

noncomputable section

namespace InfinityCat

/-- Forgetting, in `[2]` with its last vertex marked, to the two last vertices is the second inert
map. -/
theorem cut_addMarked_δ_zero : (NDelta.cut.{u} 1).app _ (NDelta.addMarked.app _
    (NDelta.edgeOf.{u} (SimplexCategory.δ (n := 0) 0)).edge) =
      ComposableArrows.mk₁ (FinPtd.rho.{u} 2 1) := by
  refine (congrArg _ (nerveMap_app_mk₁ _ _)).trans
    ((nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_))
  funext i
  fin_cases i <;> rfl

/-- Leaving out the middle vertex of `[2]` is the fold. -/
theorem cut_addMarked_δ_one : (NDelta.cut.{u} 1).app _ (NDelta.addMarked.app _
    (NDelta.edgeOf.{u} (SimplexCategory.δ (n := 0) 1)).edge) =
      ComposableArrows.mk₁ (FinPtd.fold.{u} 2) := by
  refine (congrArg _ (nerveMap_app_mk₁ _ _)).trans
    ((nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_))
  funext i
  fin_cases i <;> rfl

/-- The degenerate edge at `[n]`, with a marked vertex added, gives an identity. -/
theorem cut_addMarked_σ (n : ℕ) : (NDelta.cut.{u} 1).app _ (NDelta.addMarked.app _
    ((NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋n⦌))) =
      ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} (DeltaN.numCells fun _ : Fin 1 => ⦋n + 1⦌))) := by
  refine (congrArg ((NDelta.cut.{u} 1).app _) ((congrArg (NDelta.addMarked.app _)
    (nerve.σ₀_mk₀_eq (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌)))).trans
      (nerveMap_app_mk₁ _ _))).trans
    ((nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_))
  exact (congrArg (DeltaN.cut 1).map (DeltaN.addMarked.op.map_id _)).trans
    ((DeltaN.cut 1).map_id _)

/-- The degenerate edge at `[1]` gives an identity. -/
theorem cut_σ_one : (NDelta.cut.{u} 1).app _ ((NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋1⦌)) =
    ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} 1)) := by
  refine (congrArg ((NDelta.cut.{u} 1).app _)
    (nerve.σ₀_mk₀_eq (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌)))).trans
    ((nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_))
  exact (DeltaN.cut 1).map_id _

variable {A B C X : SSet.{u}} [Quasicategory X] {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {g : A ⟶ B} {g' : A ⟶ C} {F : B ⟶ C} {φ : leftModuleOfFunctor qB g ⟶ leftModuleOfFunctor qC g'}

/-- A transformation `iB ⟶ F ≫ iC`, at the source and the target of an arrow of a module, commutes
with the arrow and its image. -/
theorem homMk_arrowSquare {iB : B ⟶ X} {iC : C ⟶ X}
    (hφ : φ ≫ arrow qC g' = arrow qB g ≫ (ihom (Δ[1] : SSet.{u})).map F)
    {h : B ⊗ Δ[1] ⟶ X} (h₀ : ι₀ ≫ h = iB) (h₁ : ι₁ ≫ h = F ≫ iC)
    (x : (leftModuleOfFunctor qB g) _⦋0⦌) {a b c d : X _⦋0⦌} {e₀ : Edge a b} {aC : Edge b d}
    {aB : Edge a c} {e₁ : Edge c d}
    (he₀ : e₀.edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ source qB g ▷ Δ[1] ≫ h))
    (haC : aC.edge = SSet.yonedaEquiv (lift (SSet.const (φ.app _ x)) (𝟙 Δ[1]) ≫
      arrowTransformation qC g' ≫ iC))
    (haB : aB.edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
      arrowTransformation qB g ≫ iB))
    (he₁ : e₁.edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
      (toAlgebra qB g ≫ g) ▷ Δ[1] ≫ h)) :
    HomotopyCategory.homMk e₀.toTruncated ≫ HomotopyCategory.homMk aC.toTruncated =
      HomotopyCategory.homMk aB.toTruncated ≫ HomotopyCategory.homMk e₁.toTruncated := by
  let αe := component (arrowTransformation qB g) ι₀_arrowTransformation ι₁_arrowTransformation x
  refine homMk_square_congr ?_ ?_ ?_ ?_ (homMk_component_square h h₀ h₁ αe)
  · exact (congrArg SSet.yonedaEquiv (by rw [lift_whiskerRight_assoc, const_comp])).trans he₀.symm
  · refine (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ arrowTransformation qB g)
      (F ≫ iC)).symm.trans ((congrArg SSet.yonedaEquiv ?_).trans haC.symm)
    rw [Category.assoc, ← reassoc_of% (arrowTransformation_map hφ), lift_whiskerRight_assoc,
      const_comp]
  · exact (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ arrowTransformation qB g)
      iB).symm.trans ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans haB.symm)
  · exact (congrArg SSet.yonedaEquiv (by rw [lift_whiskerRight_assoc, const_comp])).trans he₁.symm

end InfinityCat

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {q : E ⟶ operatorBase P} {A : SSet.{u + 1}} {p : A ⟶ NDelta.{u + 1} 1}

/-- The objects of `D(X)`, as tensored over `A`, in the family. -/
abbrev moduleToFamily (q : E ⟶ operatorBase P) {X : P.FullSubcategory}
    (g : A ⟶ monoidalQCoh q X) : leftModuleOfFunctor (monoidalQCoh.proj q X) g ⟶ E :=
  source (monoidalQCoh.proj q X) g ≫ monoidalQCoh.incl q X

/-- The component at `x` of a transformation to a composite, followed by the image of an edge out
of the image of `x`.  Over variables, so that the two ends are compared without unfolding. -/
abbrev componentComp {K D C : SSet.{u + 1}} [Quasicategory C] {f₀ : K ⟶ C} {φ : K ⟶ D}
    {m : D ⟶ C} (H : K ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ H = f₀) (h₁ : ι₁ ≫ H = φ ≫ m)
    (x : K _⦋0⦌) {y : D _⦋0⦌} (e : Edge (φ.app _ x) y) :
    HomotopyCategory.mk (V := (truncation 2).obj C) (f₀.app _ x) ⟶
      HomotopyCategory.mk (V := (truncation 2).obj C) (m.app _ y) :=
  HomotopyCategory.homMk
      (Edge.toTruncated (x₁ := m.app _ (φ.app _ x)) (component H h₀ h₁ x)) ≫
    HomotopyCategory.homMk (e.map m).toTruncated

/-- An edge out of the source, followed by a component composed with an edge, is a component
composed with an edge. -/
theorem homMk_map_componentComp {K D C : SSet.{u + 1}} [Quasicategory C] {f₀ : K ⟶ C} {φ : K ⟶ D}
    {m : D ⟶ C} {H : K ⊗ Δ[1] ⟶ C} {h₀ : ι₀ ≫ H = f₀} {h₁ : ι₁ ≫ H = φ ≫ m}
    {x w : K _⦋0⦌} {y : D _⦋0⦌} (r : Edge x w) {ε : Edge (φ.app _ w) y} {t : Edge (φ.app _ x) y}
    (σ : Edge.CompStruct (r.map φ) ε t) :
    HomotopyCategory.homMk (r.map f₀).toTruncated ≫ componentComp H h₀ h₁ w ε =
      componentComp H h₀ h₁ x t :=
  ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (homMk_component_square H h₀ h₁ r).symm).trans (Category.assoc _ _ _))).trans
      (congrArg (_ ≫ ·) (HomotopyCategory.homMk_comp_homMk (σ.map m).toTruncated))

/-- A component composed with an edge, followed by the image of an edge, is a component composed
with their composite. -/
theorem componentComp_homMk_map {K D C : SSet.{u + 1}} [Quasicategory C] {f₀ : K ⟶ C} {φ : K ⟶ D}
    {m : D ⟶ C} {H : K ⊗ Δ[1] ⟶ C} {h₀ : ι₀ ≫ H = f₀} {h₁ : ι₁ ≫ H = φ ≫ m}
    {x : K _⦋0⦌} {y z : D _⦋0⦌} {v : Edge (φ.app _ x) y} (r' : Edge y z)
    {t : Edge (φ.app _ x) z} (σ : Edge.CompStruct v r' t) :
    componentComp H h₀ h₁ x v ≫ HomotopyCategory.homMk (r'.map m).toTruncated =
      componentComp H h₀ h₁ x t :=
  (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (HomotopyCategory.homMk_comp_homMk (σ.map m).toTruncated))

/-- The edge of a span of an object of `D(X)`, as tensored over `A`, is strongly cocartesian in
the family. -/
theorem isStronglyCocartesian_spanEdge [Quasicategory E] (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration p) {X : P.FullSubcategory} {g : A ⟶ monoidalQCoh q X}
    (hg : IsMonoidalFunctor p (monoidalQCoh.proj q X) g)
    {x w : (leftModuleOfFunctor (monoidalQCoh.proj q X) g) _⦋0⦌} (e : Edge x w) {i : Fin 2}
    {α : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1}
    (hd : (toAlgebra (monoidalQCoh.proj q X) g ≫ p).app _ e.edge =
      (NDelta.edgeOf.{u + 1} (SimplexCategory.δ (n := 0) i)).edge)
    (hc : IsCoCartesianEdge (toAlgebra (monoidalQCoh.proj q X) g ≫ p) e.edge)
    (hα : (NDelta.cut.{u + 1} 1).app _ (NDelta.addMarked.app _
      (NDelta.edgeOf.{u + 1} (SimplexCategory.δ (n := 0) i)).edge) = ComposableArrows.mk₁ α) :
    (indexFunctor q).IsStronglyCocartesian (operatorBase.hom (𝟙 X) α)
      (HomotopyCategory.homMk (e.map (moduleToFamily q g)).toTruncated) := by
  have hXc := isCoCartesianFibration_monoidalQCoh hq X
  refine monoidalQCoh.isStronglyCocartesian_incl hq (e.map (source (monoidalQCoh.proj q X) g))
    ((hg.isCoCartesianEdge_module_iff hp hXc e.edge).1 hc).2 ?_
  rw [Edge.map_edge]
  refine (congrArg ((NDelta.cut 1).app _)
    (congrArg (fun m => m.app _ e.edge) (source_comp hg.1))).trans ?_
  rw [NatTrans.comp_app_apply, hd]
  exact hα

/-- An edge over an identity of an object `a` of `A` lifts identities in the family, and between
images of objects of `A` it is invertible. -/
theorem isHomLift_map_of_id [Quasicategory E] {Z : P.FullSubcategory}
    {g : A ⟶ monoidalQCoh q Z} (hg : g ≫ monoidalQCoh.proj q Z = p)
    {a : A _⦋0⦌} (ha : p.app _ a = NDelta.pt fun _ => ⦋1⦌)
    {x x' : (leftModuleOfFunctor (monoidalQCoh.proj q Z) g) _⦋0⦌} (v : Edge x x')
    (hv : (toAlgebra (monoidalQCoh.proj q Z) g).app _ v.edge = (Edge.id a).edge) :
    (indexFunctor q).IsHomLift (operatorBase.hom (𝟙 Z) (𝟙 (FinPtd.of 2)))
        (HomotopyCategory.homMk (v.map (moduleToFamily q g)).toTruncated) ∧
      (indexFunctor q).IsHomLift (operatorBase.hom (𝟙 Z) (𝟙 (FinPtd.of 1)))
        (HomotopyCategory.homMk (v.map (toAlgebra (monoidalQCoh.proj q Z) g ≫ g ≫
          monoidalQCoh.incl q Z)).toTruncated) ∧
      IsIso (HomotopyCategory.homMk (v.map (toAlgebra (monoidalQCoh.proj q Z) g ≫ g ≫
          monoidalQCoh.incl q Z)).toTruncated) := by
  refine ⟨isHomLift_homMk q _ _ ?_, isHomLift_homMk q _ _ ?_,
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 ?_)⟩
  · have h : moduleToFamily q g ≫ q = (toAlgebra (monoidalQCoh.proj q Z) g ≫ p) ≫
        NDelta.addMarked ≫ operatorBase.ofScheme Z := by
      rw [Category.assoc, (isPullback_monoidalQCoh q Z).w, ← Category.assoc, source_comp hg,
        Category.assoc]
    refine (congrArg (fun m => m.app _ v.edge) h).trans (operatorBase.ofScheme_edge Z ?_)
    refine (congrArg (fun d => (NDelta.cut 1).app _ (NDelta.addMarked.app _ (p.app _ d))) hv).trans ?_
    rw [Edge.id_edge, σ_naturality_apply, ha]
    exact cut_addMarked_σ 1
  · have h : (toAlgebra (monoidalQCoh.proj q Z) g ≫ g ≫ monoidalQCoh.incl q Z) ≫ q =
        toAlgebra (monoidalQCoh.proj q Z) g ≫ p ≫ operatorBase.ofScheme Z := by
      rw [Category.assoc, Category.assoc, (isPullback_monoidalQCoh q Z).w, reassoc_of% hg]
    refine (congrArg (fun m => m.app _ v.edge) h).trans (operatorBase.ofScheme_edge Z ?_)
    refine (congrArg (fun d => (NDelta.cut 1).app _ (p.app _ d)) hv).trans ?_
    rw [Edge.id_edge, σ_naturality_apply, ha]
    exact cut_σ_one
  · refine isInvertibleEdge_of_edge_eq
      (f := (Edge.id a).map (g ≫ monoidalQCoh.incl q Z)) ?_ ((isInvertibleEdge_id _).map _)
    exact congrArg ((g ≫ monoidalQCoh.incl q Z).app _) hv.symm

variable {Y Z : P.FullSubcategory} {f : Z ⟶ Y} {g : A ⟶ monoidalQCoh q Y}
  {F : monoidalQCoh q Y ⟶ monoidalQCoh q Z} {h : monoidalQCoh q Y ⊗ Δ[1] ⟶ E}

/-- The component of a monoidal pullback at the marked source of an object is strongly
cocartesian. -/
theorem isStronglyCocartesian_sourceComponent [Quasicategory E]
    (hh : h ≫ q = monoidalQCoh.pullbackBase q f)
    (hc : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)))
    (hg : g ≫ monoidalQCoh.proj q Y = p)
    (w : (leftModuleOfFunctor (monoidalQCoh.proj q Y) g) _⦋0⦌) {k : ℕ}
    {d : (NDelta.{u + 1} 1) _⦋0⦌}
    (hd : (toAlgebra (monoidalQCoh.proj q Y) g ≫ p).app _ w = d)
    (hk : (NDelta.cut.{u + 1} 1).app _ (NDelta.addMarked.app _ d) = NFin.pt k) {x y : E _⦋0⦌}
    (e : Edge x y) (he : e.edge = SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫
      source (monoidalQCoh.proj q Y) g ▷ Δ[1] ≫ h)) :
    (indexFunctor q).IsStronglyCocartesian (operatorBase.hom f (𝟙 (FinPtd.of k)))
      (HomotopyCategory.homMk e.toTruncated) := by
  refine monoidalQCoh.isStronglyCocartesian_component hh hc
    ((source (monoidalQCoh.proj q Y) g).app _ w) ?_ _ ?_
  · rw [← NatTrans.comp_app_apply, reassoc_of% (source_comp hg)]
    exact (congrArg (fun d => (NDelta.cut 1).app _ (NDelta.addMarked.app _ d)) hd).trans hk
  · rw [he, lift_whiskerRight_assoc, const_comp]

variable {φ : leftModuleOfFunctor (monoidalQCoh.proj q Y) g ⟶
    leftModuleOfFunctor (monoidalQCoh.proj q Z) (g ≫ F)}
  (hφl : IsLinearFunctor p (toAlgebra (monoidalQCoh.proj q Y) g)
    (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F)) φ)
  [hM₀ : Quasicategory (tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Y) g) : SSet.{u + 1})]
  [hN₀ : Quasicategory
    (tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F)) : SSet.{u + 1})]
  {rY : Subcomplex.range ((tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Y) g)).ι ≫
    moduleToFamily q g) ≤ familyValue q Y}
  {rZ : Subcomplex.range ((tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F))).ι ≫
    moduleToFamily q (g ≫ F)) ≤ familyValue q Z}
  {G : (⟨_, hN₀⟩ : QCat.{u + 1}) ⟶ ⟨_, hM₀⟩}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk hφl.underlying) G)

/-- **Counit arrows are cartesian**, over variables: if the components of `H` over a fibre are
strongly cocartesian and transport has a right adjoint, a component at a value of the right
adjoint followed by the counit is cartesian. -/
theorem isCartesian_componentComp_counit [Quasicategory E] [InnerFibration q]
    {M N : SSet.{u + 1}} {M₀ : M.Subcomplex} {N₀ : N.Subcomplex}
    [hM₁ : Quasicategory (M₀ : SSet.{u + 1})] [hN₁ : Quasicategory (N₀ : SSet.{u + 1})]
    {φ : M ⟶ N} {mY : M ⟶ E} {mZ : N ⟶ E} {H : M ⊗ Δ[1] ⟶ E} (hη₀ : ι₀ ≫ H = mY)
    (hη₁ : ι₁ ≫ H = φ ≫ mZ) {hu : Subcomplex.range (M₀.ι ≫ φ) ≤ N₀}
    {s t : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}} (α : nerveEquiv (operatorBase.pt s.1.unop 1) ⟶
      nerveEquiv (operatorBase.pt t.1.unop 1))
    {rY : Subcomplex.range (M₀.ι ≫ mY) ≤ fibre q (operatorBase.pt s.1.unop 1)}
    {rZ : Subcomplex.range (N₀.ι ≫ mZ) ≤ fibre q (operatorBase.pt t.1.unop 1)}
    {G : (⟨_, hN₁⟩ : QCat.{u + 1}) ⟶ ⟨_, hM₁⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (Subcomplex.lift _ hu)) G)
    (hEY : IsEquivalence (Subcomplex.lift _ rY)) (hEZ : IsEquivalence (Subcomplex.lift _ rZ))
    (hcart : ∀ x : (M₀ : SSet.{u + 1}) _⦋0⦌, (indexFunctor q).IsStronglyCocartesian α
      (HomotopyCategory.homMk (component H hη₀ hη₁ x.1).toTruncated))
    (w : (N₀ : SSet.{u + 1}) _⦋0⦌) (ε : Edge ((Subcomplex.lift _ hu).app _ (G.hom.app _ w)) w)
    (hε : ε.edge = SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ adj.counit)) :
    (indexFunctor q).IsCartesian α
      (componentComp H hη₀ hη₁ (G.hom.app _ w).1 (ε.map N₀.ι)) := by
  let K := M₀.ι ▷ Δ[1] ≫ H
  have H₀ : ι₀ ≫ K = Subcomplex.lift _ rY ≫ (fibre q (operatorBase.pt s.1.unop 1)).ι := by
    rw [ι₀_comp_assoc, hη₀, Subcomplex.lift_ι]
  have H₁ : ι₁ ≫ K =
      (Subcomplex.lift _ hu ≫ Subcomplex.lift _ rZ) ≫ (fibre q (operatorBase.pt t.1.unop 1)).ι := by
    rw [ι₁_comp_assoc, hη₁, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      Category.assoc]
  have key := exists_isCartesian_counit (p := q) (s := operatorBase.pt s.1.unop 1)
    (t := operatorBase.pt t.1.unop 1) (C := ⟨_, hM₁⟩) (C' := ⟨_, hN₁⟩) α adj
    (Subcomplex.lift _ rY) (Subcomplex.lift _ rZ)
    (isEquivalence_hoFunctor_map hEY) (isEquivalence_hoFunctor_map hEZ) K H₀ H₁
    (fun k => by
      refine (congrArg ((indexFunctor q).IsStronglyCocartesian α) (congrArg
        (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated) (Edge.ext ?_))).mp (hcart k)
      exact congrArg SSet.yonedaEquiv (by rw [lift_whiskerRight_assoc, const_comp]; rfl)) w ε hε
  refine (congrArg ((indexFunctor q).IsCartesian α)
    (congrArg₂ (· ≫ ·) (congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated)
      (Edge.ext ?_)) rfl)).mp key
  exact congrArg SSet.yonedaEquiv (by rw [lift_whiskerRight_assoc, const_comp]; rfl)

/-- **Counit arrows are cartesian**: the component of the pullback at a value of the right
adjoint, followed by the counit, is cartesian over `f`. -/
theorem isCartesian_counitArrow [Quasicategory E] [InnerFibration q]
    (hh : h ≫ q = monoidalQCoh.pullbackBase q f)
    (hc : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)))
    (hg : g ≫ monoidalQCoh.proj q Y = p)
    (hη₀ : ι₀ ≫ source (monoidalQCoh.proj q Y) g ▷ Δ[1] ≫ h = moduleToFamily q g)
    (hη₁ : ι₁ ≫ source (monoidalQCoh.proj q Y) g ▷ Δ[1] ≫ h = φ ≫ moduleToFamily q (g ≫ F))
    (hEY : IsEquivalence (Subcomplex.lift _ rY)) (hEZ : IsEquivalence (Subcomplex.lift _ rZ))
    (w : (tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F)) : SSet.{u + 1}) _⦋0⦌)
    (ε : Edge (hφl.underlying.app _ (G.hom.app _ w)) w)
    (hε : ε.edge = SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ adj.counit)) :
    (indexFunctor q).IsCartesian (operatorBase.hom f (𝟙 (FinPtd.of 1)))
      (componentComp _ hη₀ hη₁ (G.hom.app _ w).1 (ε.map (tensoredUnderlying p _).ι)) := by
  exact isCartesian_componentComp_counit (s := (op Y, FinPtd.of 1)) (t := (op Z, FinPtd.of 1))
    hη₀ hη₁ (hu := range_le_fibre _ _ _ (by
      rw [Category.assoc, reassoc_of% hφl.1, fibre_ι_comp]))
    (operatorBase.hom f (𝟙 (FinPtd.of 1))) adj hEY hEZ
    (fun k => isStronglyCocartesian_sourceComponent hh hc hg k.1
      ((vertex_mem_fibre_iff _ _ _).1 k.2) (ComposableArrows.ext₀ rfl) _ rfl) w ε hε

/-- **The comparisons of the right adjoint are invertible** under the projection formula. -/
theorem isInvertibleEdge_pushforwardComparison (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration p) (hproj : SatisfiesProjectionFormula q f)
    (hgY : IsMonoidalFunctor p (monoidalQCoh.proj q Y) g)
    (hgZ : IsMonoidalFunctor p (monoidalQCoh.proj q Z) (g ≫ F))
    (hF : IsMonoidalPullback q f F)
    (hφ : φ ≫ toAlgebra (monoidalQCoh.proj q Z) (g ≫ F) = toAlgebra (monoidalQCoh.proj q Y) g)
    (hφa : φ ≫ arrow (monoidalQCoh.proj q Z) (g ≫ F) =
      arrow (monoidalQCoh.proj q Y) g ≫ (ihom (Δ[1] : SSet.{u + 1})).map F)
    (hφs : φ ≫ source (monoidalQCoh.proj q Z) (g ≫ F) = source (monoidalQCoh.proj q Y) g ≫ F)
    (hEY : IsEquivalence (Subcomplex.lift _ rY)) (hEZ : IsEquivalence (Subcomplex.lift _ rZ))
    (a : (deltaUnderlying 1 p : SSet.{u + 1}) _⦋0⦌)
    (n : (tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F)) : SSet.{u + 1}) _⦋0⦌)
    (ψ : (tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Y) g) : SSet.{u + 1}) _⦋1⦌)
    (hψ : IsRightAdjointComparison hφl G.hom adj.counit a n ψ) :
    SSet.IsInvertibleEdge _ ψ := by
  have := hq.1
  have : Quasicategory (operatorBase P) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory E := quasicategory_of_innerFibration q
  obtain ⟨x, x', y, z, π, c, π', c', v, εn, εz, θ, e, d, d', rfl, hεn, hεz, hs, hs', hv,
    ⟨s₁⟩, ⟨s₂⟩, ⟨s₃⟩, ⟨s₄⟩, ⟨s₅⟩⟩ := hψ
  rw [SSet.isInvertibleEdge_iff_isIso_homMk]
  obtain ⟨h, h₀, h₁, hh, hc⟩ := hF.exists_transformation
  have hη₀ : ι₀ ≫ source (monoidalQCoh.proj q Y) g ▷ Δ[1] ≫ h = moduleToFamily q g := by
    rw [ι₀_comp_assoc, h₀]
  have hη₁ : ι₁ ≫ source (monoidalQCoh.proj q Y) g ▷ Δ[1] ≫ h =
      φ ≫ moduleToFamily q (g ≫ F) := by
    rw [ι₁_comp_assoc, h₁, reassoc_of% hφs]
  have hμ₀ : ι₀ ≫ (toAlgebra (monoidalQCoh.proj q Y) g ≫ g) ▷ Δ[1] ≫ h =
      toAlgebra (monoidalQCoh.proj q Y) g ≫ g ≫ monoidalQCoh.incl q Y := by
    rw [ι₀_comp_assoc, h₀, Category.assoc]
  have hμ₁ : ι₁ ≫ (toAlgebra (monoidalQCoh.proj q Y) g ≫ g) ▷ Δ[1] ≫ h =
      φ ≫ toAlgebra (monoidalQCoh.proj q Z) (g ≫ F) ≫ (g ≫ F) ≫ monoidalQCoh.incl q Z := by
    rw [ι₁_comp_assoc, h₁, reassoc_of% hφ, Category.assoc, Category.assoc]
  have hαY₀ : ι₀ ≫ arrowTransformation (monoidalQCoh.proj q Y) g ≫ monoidalQCoh.incl q Y =
      moduleToFamily q g := by rw [← Category.assoc, ι₀_arrowTransformation]
  have hαY₁ : ι₁ ≫ arrowTransformation (monoidalQCoh.proj q Y) g ≫ monoidalQCoh.incl q Y =
      toAlgebra (monoidalQCoh.proj q Y) g ≫ g ≫ monoidalQCoh.incl q Y := by
    rw [← Category.assoc, ι₁_arrowTransformation, Category.assoc]
  have hαZ₀ : ι₀ ≫ arrowTransformation (monoidalQCoh.proj q Z) (g ≫ F) ≫ monoidalQCoh.incl q Z =
      moduleToFamily q (g ≫ F) := by rw [← Category.assoc, ι₀_arrowTransformation]
  have hαZ₁ : ι₁ ≫ arrowTransformation (monoidalQCoh.proj q Z) (g ≫ F) ≫ monoidalQCoh.incl q Z =
      toAlgebra (monoidalQCoh.proj q Z) (g ≫ F) ≫ (g ≫ F) ≫ monoidalQCoh.incl q Z := by
    rw [← Category.assoc, ι₁_arrowTransformation, Category.assoc]
  have hax : p.app _ a.1 = NDelta.pt fun _ => ⦋1⦌ := (vertex_mem_fibre_iff _ _ _).1 a.2
  have hx : (toAlgebra (monoidalQCoh.proj q Y) g ≫ p).app _ x = NDelta.pt fun _ => ⦋1⦌ := by
    rw [NatTrans.comp_app_apply, hs.1, hax]
  have hx' : (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F) ≫ p).app _ x' =
      NDelta.pt fun _ => ⦋1⦌ := by
    rw [NatTrans.comp_app_apply, hs'.1, hax]
  obtain ⟨hvτ, hvν, hvi⟩ := isHomLift_map_of_id hgZ.1 hax v hv
  let φA := componentComp _ hη₀ hη₁ x v
  let δ := componentComp _ hη₀ hη₁ y.1 (θ.map (tensoredUnderlying p _).ι)
  have hbase : ∀ w : (tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Y) g) :
      SSet.{u + 1}) _⦋0⦌, (indexFunctor q).IsStronglyCocartesian
        (operatorBase.hom f (𝟙 (FinPtd.of 1)))
        (HomotopyCategory.homMk (component _ hη₀ hη₁ w.1).toTruncated) := fun w =>
    isStronglyCocartesian_sourceComponent hh hc hgY.1 w.1 ((vertex_mem_fibre_iff _ _ _).1 w.2)
      (ComposableArrows.ext₀ rfl) _ rfl
  -- the squares over the span maps
  have sq : ∀ {w : (leftModuleOfFunctor (monoidalQCoh.proj q Y) g) _⦋0⦌}
      {w' : (leftModuleOfFunctor (monoidalQCoh.proj q Z) (g ≫ F)) _⦋0⦌} (r : Edge x w)
      (r' : Edge x' w') (ε : Edge (φ.app _ w) w') (t : Edge (φ.app _ x) w'),
      Edge.CompStruct (r.map φ) ε t → Edge.CompStruct v r' t →
      HomotopyCategory.homMk (r.map (moduleToFamily q g)).toTruncated ≫
          componentComp _ hη₀ hη₁ w ε =
        φA ≫ HomotopyCategory.homMk (r'.map (moduleToFamily q (g ≫ F))).toTruncated := by
    intro w w' r r' ε t σ σ'
    exact (homMk_map_componentComp r σ).trans (componentComp_homMk_map r' σ').symm
  have hδl : (indexFunctor q).IsHomLift (operatorBase.hom f (𝟙 (FinPtd.of 1))) δ :=
    Functor.isHomLift_comp_of_id (hbase y).toIsHomLift (isHomLift_homMk q _ _
      ((app_fibre_edge q (operatorBase.pt Z 1) ((Subcomplex.lift _ rZ).app _ θ.edge)).trans
        (mk₁_id_eq _).symm))
  have hδ : (indexFunctor q).IsCartesian (operatorBase.hom f (𝟙 (FinPtd.of 1))) δ := by
    refine hproj (HomotopyCategory.homMk (component _ hαY₀ hαY₁ x).toTruncated)
      (HomotopyCategory.homMk (π.map (moduleToFamily q g)).toTruncated)
      (HomotopyCategory.homMk (c.map (moduleToFamily q g)).toTruncated)
      (HomotopyCategory.homMk (component _ hαZ₀ hαZ₁ x').toTruncated)
      (HomotopyCategory.homMk (π'.map (moduleToFamily q (g ≫ F))).toTruncated)
      (HomotopyCategory.homMk (c'.map (moduleToFamily q (g ≫ F))).toTruncated)
      φA (HomotopyCategory.homMk (component _ hμ₀ hμ₁ x).toTruncated ≫
        HomotopyCategory.homMk (v.map (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F) ≫ (g ≫ F) ≫
          monoidalQCoh.incl q Z)).toTruncated)
      _ δ (monoidalQCoh.isStronglyCocartesian_arrow hq hgY.1 x hx _ rfl)
      (isStronglyCocartesian_spanEdge hq hp hgY π hs.2.1.1 hs.2.1.2 cut_addMarked_δ_zero)
      (isStronglyCocartesian_spanEdge hq hp hgY c hs.2.2.1 hs.2.2.2 cut_addMarked_δ_one)
      (monoidalQCoh.isStronglyCocartesian_arrow hq hgZ.1 x' hx' _ rfl)
      (isStronglyCocartesian_spanEdge hq hp hgZ π' hs'.2.1.1 hs'.2.1.2 cut_addMarked_δ_zero)
      (isStronglyCocartesian_spanEdge hq hp hgZ c' hs'.2.2.1 hs'.2.2.2 cut_addMarked_δ_one)
      (Functor.isHomLift_comp_of_id (isStronglyCocartesian_sourceComponent hh hc hgY.1 x
        (k := 2) hx (ComposableArrows.ext₀ rfl) _ rfl).toIsHomLift hvτ)
      ?_ ?_ (Functor.isStronglyCocartesian_comp_of_id ?_ hvν hvi)
      (isCartesian_counitArrow hφl adj hh hc hgY.1 hη₀ hη₁ hEY hEZ n εn hεn) hδl ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (homMk_component_square _ hαZ₀ hαZ₁ v).symm).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (homMk_arrowSquare hφa h₀ h₁ x rfl rfl rfl rfl)).trans (Category.assoc _ _ _))
    · exact (sq π π' (εn.map (tensoredUnderlying p _).ι) d s₁ s₂).symm
    · refine monoidalQCoh.isStronglyCocartesian_component hh hc
        ((toAlgebra (monoidalQCoh.proj q Y) g ≫ g).app _ x) ?_ _ ?_
      · rw [← NatTrans.comp_app_apply, Category.assoc, reassoc_of% hgY.1]
        exact (congrArg ((NDelta.cut 1).app _) hx).trans (ComposableArrows.ext₀ rfl)
      · exact congrArg SSet.yonedaEquiv (by rw [lift_whiskerRight_assoc, const_comp])
    · exact sq c c' (θ.map (tensoredUnderlying p _).ι) d' s₃ s₄
  -- compare two cartesian arrows
  let ρz := componentComp _ hη₀ hη₁ (G.hom.app _ z).1 (εz.map (tensoredUnderlying p _).ι)
  have hρz : (indexFunctor q).IsCartesian (operatorBase.hom f (𝟙 (FinPtd.of 1))) ρz :=
    isCartesian_counitArrow hφl adj hh hc hgY.1 hη₀ hη₁ hEY hEZ z εz hεz
  let ξ := HomotopyCategory.homMk ((e.map (tensoredUnderlying p _).ι).map
    (moduleToFamily q g)).toTruncated
  have hξ : (indexFunctor q).IsHomLift (𝟙 ((op Y, FinPtd.of 1) :
      P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})) ξ :=
    isHomLift_homMk q _ _ ((app_fibre_edge q (operatorBase.pt Y 1)
      ((Subcomplex.lift _ rY).app _ e.edge)).trans (mk₁_id_eq _).symm)
  have hξρ : ξ ≫ ρz = δ :=
    homMk_map_componentComp (e.map (tensoredUnderlying p _).ι)
      (s₅.map (tensoredUnderlying p _).ι)
  have hξi : IsIso ξ := by
    rw [@Functor.IsCartesian.map_uniq _ _ _ _ (indexFunctor q) _ _ _ _
      (operatorBase.hom f (𝟙 (FinPtd.of 1))) ρz hρz _ δ hδl ξ hξ hξρ]
    exact (Functor.IsCartesian.domainUniqueUpToIso (indexFunctor q)
      (operatorBase.hom f (𝟙 (FinPtd.of 1))) ρz δ).isIso_hom
  have : (mapHomotopyCategory ((truncation 2).map (Subcomplex.lift _ rY))).IsEquivalence :=
    isEquivalence_hoFunctor_map hEY
  have := isEquivalence_fibreToFiber q (operatorBase.pt Y 1)
  refine @isIso_of_reflects_iso _ _ _ _ _ _ (HomotopyCategory.homMk e.toTruncated)
    (mapHomotopyCategory ((truncation 2).map (Subcomplex.lift _ rY)) ⋙
      fibreToFiber q (operatorBase.pt Y 1)) ?_ _
  exact Functor.Fiber.isIso_of_isIso_map _ hξi

omit hM₀ hN₀ in
/-- **Pushforward is linear.**  Under the projection formula a right adjoint of pullback along `f`
underlies a linear functor between `D(Z)` and `D(Y)`, as tensored over `A`. -/
theorem SatisfiesProjectionFormula.exists_linearPushforward (hq : IsCoCartesianFibration q)
    {A : SSet.{u + 1}} {p : A ⟶ NDelta.{u + 1} 1} (hp : IsDeltaMonoidal 1 p)
    {Y Z : P.FullSubcategory} (hY : IsDeltaMonoidal 1 (monoidalQCoh.proj q Y))
    (hZ : IsDeltaMonoidal 1 (monoidalQCoh.proj q Z)) {f : Z ⟶ Y}
    (hproj : SatisfiesProjectionFormula q f)
    {g : A ⟶ monoidalQCoh q Y} (hg : IsMonoidalFunctor p (monoidalQCoh.proj q Y) g)
    {F : monoidalQCoh q Y ⟶ monoidalQCoh q Z} (hF : IsMonoidalPullback q f F)
    (hgF : (g ≫ F) ≫ monoidalQCoh.proj q Z = p)
    {R : (familyValue q Z : SSet.{u + 1}) ⟶ familyValue q Y} (hR : IsFamilyPushforward q f R)
    {UY : (tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Y) g) : SSet.{u + 1}) ⟶
      familyValue q Y}
    (hUY : UY ≫ (familyValue q Y).ι =
      Subcomplex.ι _ ≫ source (monoidalQCoh.proj q Y) g ≫ monoidalQCoh.incl q Y)
    {UZ : (tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F)) : SSet.{u + 1}) ⟶
      familyValue q Z}
    (hUZ : UZ ≫ (familyValue q Z).ι =
      Subcomplex.ι _ ≫ source (monoidalQCoh.proj q Z) (g ≫ F) ≫ monoidalQCoh.incl q Z) :
    ∃ (R' : leftModuleOfFunctor (monoidalQCoh.proj q Z) (g ≫ F) ⟶
        leftModuleOfFunctor (monoidalQCoh.proj q Y) g)
      (hR' : IsLinearFunctor p (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F))
        (toAlgebra (monoidalQCoh.proj q Y) g) R'),
      AreNaturallyEquivalent (hR'.underlying ≫ UY) (UZ ≫ R) := by
  have := quasicategory_nDelta_one.{u + 1}
  have := hq.1
  have : Quasicategory (operatorBase P) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory E := quasicategory_of_innerFibration q
  have hA := hp.isCoCartesianFibration
  have hYc := hY.isCoCartesianFibration
  have hZc := hZ.isCoCartesianFibration
  have hFm := hF.isMonoidalFunctor hq
  have hgFm : IsMonoidalFunctor p (monoidalQCoh.proj q Z) (g ≫ F) :=
    ⟨hgF, fun e he => hFm.2 _ (hg.2 e he)⟩
  obtain ⟨φ, hφ, hφa⟩ := IsMonoidalFunctor.exists_moduleMap g hFm
  have hφs := IsMonoidalFunctor.moduleMap_source hφa
  have hφl : IsLinearFunctor p (toAlgebra (monoidalQCoh.proj q Y) g)
      (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F)) φ :=
    ⟨hφ, fun e he => IsMonoidalFunctor.isCoCartesianEdge_moduleMap hφ hφa hFm hg hA hYc hZc he⟩
  have hM := hg.isLeftTensored_module hp hY
  have hN := hgFm.isLeftTensored_module hp hZ
  let M : SSet.QCat.{u + 1} := ⟨leftModuleOfFunctor (monoidalQCoh.proj q Y) g, hM.isIsofibration.1⟩
  let N : SSet.QCat.{u + 1} :=
    ⟨leftModuleOfFunctor (monoidalQCoh.proj q Z) (g ≫ F), hN.isIsofibration.1⟩
  have := hA.1
  have := hYc.1
  have := hZc.1
  have := (hg.isCoCartesianFibration_module hA hYc).1
  have := (hgFm.isCoCartesianFibration_module hA hZc).1
  have : Quasicategory (leftModuleOfFunctor (monoidalQCoh.proj q Y) g) := hM.isIsofibration.1
  have : Quasicategory (leftModuleOfFunctor (monoidalQCoh.proj q Z) (g ≫ F)) := hN.isIsofibration.1
  have := fun t => quasicategory_fibre (monoidalQCoh.proj q Y) t
  have := fun t => quasicategory_fibre (monoidalQCoh.proj q Z) t
  have hM₀ : Quasicategory (tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Y) g) :
    SSet.{u + 1}) := quasicategory_fibre _ _
  have hN₀ : Quasicategory (tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F)) :
    SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨jY, hjY⟩ := exists_deltaUnderlyingIso q Y
  obtain ⟨jZ, hjZ⟩ := exists_deltaUnderlyingIso q Z
  have eUY : UY = fibreSource hg.1 0 ≫ jY.hom := by
    refine (cancel_mono (familyValue q Y).ι).1 (hUY.trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hjY)).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ monoidalQCoh.incl q Y)
      (fibreMapTo_ι _ _ _).symm).trans (Category.assoc _ _ _))
  have eUZ : UZ = fibreSource hgF 0 ≫ jZ.hom := by
    refine (cancel_mono (familyValue q Z).ι).1 (hUZ.trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hjZ)).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ monoidalQCoh.incl q Z)
      (fibreMapTo_ι _ _ _).symm).trans (Category.assoc _ _ _))
  have hEY : IsEquivalence UY := by
    have := ((isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hY hg)).iso_comp_iso (Iso.refl _) jY
    rw [eUY]
    rwa [Iso.refl_hom, Category.id_comp] at this
  have hEZ : IsEquivalence UZ := by
    have := ((isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hZ hgFm)).iso_comp_iso (Iso.refl _) jZ
    rw [eUZ]
    rwa [Iso.refl_hom, Category.id_comp] at this
  -- the right adjoint of the underlying functor
  obtain ⟨F₀, hYq, hZq, hF₀, ⟨adjR⟩⟩ := hR
  have hu : hφl.underlying ≫ (tensoredUnderlying p _).ι =
      (tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Y) g)).ι ≫ φ := by
    rw [IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
  have hsq : AreNaturallyEquivalent (hφl.underlying ≫ UZ) (UY ≫ F₀) := by
    have e : hφl.underlying ≫ UZ =
        UY ≫ (jY.inv ≫ fibreMap F hF.1 (NDelta.corolla 1) ≫ jZ.hom) := by
      rw [eUY, eUZ]
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _))).symm
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine congrArg (· ≫ jZ.hom) ((cancel_mono (Subcomplex.ι _)).1 ?_)
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (fibreMapTo_ι _ _ _))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (show fibreMap F hF.1 (NDelta.corolla 1) ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ F by
          rw [fibreMap, Subcomplex.lift_ι]))).symm
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ source _ _) hu).trans
        (Category.assoc _ _ _))).trans ?_
      rw [hφs]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) (fibreMapTo_ι _ _ _).symm).trans
        (Category.assoc _ _ _))
    rw [e]
    exact (IsAssociatedFunctor.areNaturallyEquivalent hq rfl
      (hF.isDerivedPullback hjY hjZ) hF₀).comp_left UY
  have rY : Subcomplex.range ((tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Y) g)).ι ≫
      source (monoidalQCoh.proj q Y) g ≫ monoidalQCoh.incl q Y) ≤ familyValue q Y :=
    range_le_fibre _ _ _ (by rw [← hUY, Category.assoc, fibre_ι_comp, comp_const])
  have rZ : Subcomplex.range ((tensoredUnderlying p (toAlgebra (monoidalQCoh.proj q Z)
      (g ≫ F))).ι ≫ source (monoidalQCoh.proj q Z) (g ≫ F) ≫ monoidalQCoh.incl q Z) ≤
        familyValue q Z :=
    range_le_fibre _ _ _ (by rw [← hUZ, Category.assoc, fibre_ι_comp, comp_const])
  obtain rfl : UY = Subcomplex.lift _ rY :=
    (cancel_mono (familyValue q Y).ι).1 (hUY.trans (Subcomplex.lift_ι _ _).symm)
  obtain rfl : UZ = Subcomplex.lift _ rZ :=
    (cancel_mono (familyValue q Z).ι).1 (hUZ.trans (Subcomplex.lift_ι _ _).symm)
  obtain ⟨G, ⟨adj⟩, hG⟩ := exists_rightAdjoint_square (C := ⟨_, hM₀⟩) (D := ⟨_, hN₀⟩)
    (C' := ⟨_, hYq⟩) (D' := ⟨_, hZq⟩) (ObjectProperty.homMk hφl.underlying) adjR
    (ΦC := ObjectProperty.homMk _) (ΦD := ObjectProperty.homMk _) hEY hEZ hsq
  suffices hmate : ∀ a, ∀ {G₀ : (toBaseHo (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F)) ⋙
        baseFunctor p).Fiber (ordinal 0) ⥤
        (toBaseHo (toAlgebra (monoidalQCoh.proj q Y) g) ⋙ baseFunctor p).Fiber (ordinal 0)}
      (adj₀ : (hφl.homotopyLinearHom hM hN).fibreFunctor ⊣ G₀) (k),
      IsIso (adj₀.homEquiv ((act hM.isTensored_homotopy (objectWord p a)).obj (G₀.obj k))
        ((act hN.isTensored_homotopy (objectWord p a)).obj k)
        (((hφl.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy
          (objectWord p a)).hom.app (G₀.obj k) ≫
            (act hN.isTensored_homotopy (objectWord p a)).map (adj₀.counit.app k))) by
    obtain ⟨R', -, -, hR', hnat⟩ := IsLinearFunctor.exists_linear_rightAdjoint_of_mates
      (M := M) (N := N) (F := ObjectProperty.homMk φ) hM hN hφl (hM₀ := hM₀) (hN₀ := hN₀) adj
      hmate
    exact ⟨R'.hom, hR', ((areNaturallyEquivalent_iff_natEquiv.2 hnat).comp_right _).trans hG⟩
  intro a G₀ adj₀ k
  -- reduce to the objects of the underlying infinity-category
  have := hM.isCoCartesianFibration.quasicategory_nDelta
  have := isEquivalence_fibreHo (p := p) (r := toAlgebra (monoidalQCoh.proj q Z) (g ≫ F))
    hN.isCoCartesianFibration.1 0
  let E' := fibreHo p (toAlgebra (monoidalQCoh.proj q Z) (g ≫ F)) 0
  obtain ⟨n, hn⟩ := HomotopyCategory.mk_surjective (E'.objPreimage k)
  let α := ((hφl.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy
    (objectWord p a)).hom
  let m : G₀ ⋙ act hM.isTensored_homotopy (objectWord p a) ⟶
      act hN.isTensored_homotopy (objectWord p a) ⋙ G₀ :=
    { app := fun k => adj₀.homEquiv _ _ (α.app (G₀.obj k) ≫
        (act hN.isTensored_homotopy (objectWord p a)).map (adj₀.counit.app k))
      naturality := fun k k' i => by
        have h := α.naturality (G₀.map i)
        simp only [Functor.comp_map] at h ⊢
        rw [← adj₀.homEquiv_naturality_left, ← adj₀.homEquiv_naturality_right, Category.assoc,
          ← Functor.map_comp, ← adj₀.counit_naturality, reassoc_of% h, Functor.map_comp] }
  suffices IsIso (m.app (E'.obj (HomotopyCategory.mk n))) from
    (NatTrans.isIso_app_iff_of_iso m
      ((eqToIso (congrArg E'.obj hn)) ≪≫ E'.objObjPreimageIso k)).1 this
  obtain ⟨ψ, hψ⟩ := hφl.exists_isRightAdjointComparison hM hN adj a n
  exact (hφl.isInvertibleEdge_rightComparison_iff hM hN adj a adj₀ n ψ hψ).1
    (isInvertibleEdge_pushforwardComparison hφl adj hq hA hproj hg hgFm hF hφ hφa hφs hEY hEZ a n
      ψ hψ)

end AlgebraicGeometry.Scheme
