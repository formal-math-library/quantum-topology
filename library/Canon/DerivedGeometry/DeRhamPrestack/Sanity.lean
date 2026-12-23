import Canon.DerivedGeometry.DeRhamPrestack
import Canon.DerivedGeometry.HomotopyAlgebra.Sanity
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QCoh.Sanity
import Canon.Lemmas.DerivedGeometry.NilpotentInvariance
import Canon.Lemmas.DerivedGeometry.ReducedPoints.SpecPoints
import Canon.Lemmas.DerivedGeometry.SpecSheafModules
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.DerivedGeometry.ToDeRhamUnique
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Canon.Lemmas.InfinityCat.UpwardClosed
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates.SmoothIndecomposables
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.RingTheory.ReducedQuotient.Sanity
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic

/-!
# Tests for de Rham prestacks

* `(π₀ A)_red` is reduced, and is the reduced quotient for a discrete algebra
  (`reducedPiZeroDiscreteIso`); as an animated algebra it has this quotient as its `π₀`
  (`piZeroReducedPointsIso`).
* The points of `Y_dR` over `A` are those of `Y` over `(π₀ A)_red` (`deRhamPointsIso`).  For an
  affine scheme they are the maps of algebras to `(π₀ A)_red`, for affine space the tuples of its
  elements.  The de Rham prestack of the point is the point.
* A point with a tangent vector is not the point, but its de Rham prestack is
  (`trivialFibrations_deRham_and_not`).  Over `ℤ` the prestack of the algebras under `ℤ/2` has
  no point over `ℤ/4`, while its de Rham prestack has one (`exists_isEmpty_nonempty_deRham`).
* The maps of de Rham prestacks are functorial and see the points over reduced algebras alone: a
  tangent vector of the affine line has the same one as the constant map (`exists_ne_deRhamMap_eq`).
* The natural maps `A → (π₀ A)_red` and `Y → Y_dR` exist.  The first is bijective on `π₀` for
  reduced `π₀` and is no constant homotopy; the second keeps the summands of two copies of the
  point, so its composite with their exchange is not natural.
* Each point moves along an edge over a reduction to its image in `Y_dR`
  (`exists_edge_of_isToDeRham`).
* The natural maps are unique: all maps `A → (π₀ A)_red` are equal on `π₀`, and all maps
  `Y → Y_dR` have equivalent values (`exists_edge_of_isToDeRham_of_isToDeRham`).
* A D-module takes at each dg point of `Y_dR` a module over its algebra, the point being a point
  of `Y` over the reduced algebra, and it respects base change.  On a prestack without points
  there is one tuple of each length, and on the point they are the quasi-coherent sheaves.
* On a point with a tangent vector D-modules are the complexes over the ground field, and
  quasi-coherent sheaves are not (`exists_trivialFibration_dmod_and_not_qcoh`).
-/

namespace DerivedGeometry.DeRhamSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  HomotopyAlgebraSanity

noncomputable section

variable {k : Type u} [CommRing k]

/-- Along discrete algebras the functor is the reduced quotient. -/
def reducedPiZeroDiscreteIso {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) :
    ((animatedAlgebras.reducedPiZero k).app m (discreteSimplex x) :
      ComposableArrows (CommAlgCat.{u} k) m.unop.len) ≅ x ⋙ CommAlgCat.nilradicalReduction k :=
  Functor.isoWhiskerRight (piZeroDiscreteIso x) (CommAlgCat.nilradicalReduction k)

/-- The values are reduced. -/
theorem isReduced_reducedPiZero {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    (i : Fin (m.unop.len + 1)) :
    IsReduced (((animatedAlgebras.reducedPiZero k).app m σ :
      ComposableArrows (CommAlgCat.{u} k) m.unop.len).obj i) :=
  CommAlgCat.ReducedQuotientSanity.isReduced_nilradicalReduction k _

/-- The value as an animated algebra has the reduced quotient as its `π₀`. -/
def piZeroReducedPointsIso {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m) :
    ((animatedAlgebras.piZero k).app m ((animatedAlgebras.reducedPoints k).app m σ) :
      ComposableArrows (CommAlgCat.{u} k) m.unop.len) ≅
      (animatedAlgebras.reducedPiZero k).app m σ :=
  piZeroDiscreteIso _

/-- The value as an animated algebra is discrete. -/
theorem subsingleton_homotopyGroup_reducedPoints (n : ℕ) {m : SimplexCategoryᵒᵖ}
    (σ : (animatedAlgebras k).obj m) (i : Fin (m.unop.len + 1)) :
    Subsingleton (animatedAlgebras.homotopyGroup (n + 1)
      ((animatedAlgebras.reducedPoints k).app m σ) i) :=
  subsingleton_homotopyGroup n _ i

/-- A point of `Y_dR` gives a point of `Y` over the reduced algebra. -/
theorem proj_fst_deRham (Y : Prestack k) :
    ((fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _) ≫ Y.proj =
      (Prestack.deRham Y).proj ≫ animatedAlgebras.reducedPoints k :=
  (isPullback_fibreProduct _ _).w

theorem range_toDeRhamFibre_le (Y : Prestack k) (A : (animatedAlgebras k) _⦋0⦌) :
    Subcomplex.range
        (lift (fibre Y.proj ((animatedAlgebras.reducedPoints k).app _ A)).ι (SSet.const A)) ≤
      fibreProduct Y.proj (animatedAlgebras.reducedPoints k) := by
  rintro d _ ⟨x, rfl⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp Y.proj _) d) x).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.const_comp (X := (fibre Y.proj ((animatedAlgebras.reducedPoints k).app _ A) :
        SSet.{u + 1})) A (animatedAlgebras.reducedPoints k)) d) x).symm

/-- The space of points of `Y_dR` over `A` is that of `Y` over `(π₀ A)_red`. -/
def deRhamPointsIso (Y : Prestack k) (A : (animatedAlgebras k) _⦋0⦌) :
    (fibre (Prestack.deRham Y).proj A : SSet.{u + 1}) ≅
      fibre Y.proj ((animatedAlgebras.reducedPoints k).app _ A) where
  hom := Subcomplex.lift ((fibre (Prestack.deRham Y).proj A).ι ≫
      (fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _)
    (range_le_fibre _ _ _ (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (proj_fst_deRham Y)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (fibre_ι_comp _ _)).trans (SSet.const_comp _ _))))
  inv := Subcomplex.lift (Subcomplex.lift _ (range_toDeRhamFibre_le Y A))
    (range_le_fibre _ _ _ (by
      change Subcomplex.lift _ (range_toDeRhamFibre_le Y A) ≫ Subfunctor.ι _ ≫ snd _ _ = _
      rw [Subcomplex.lift_ι_assoc, lift_snd]))
  hom_inv_id := by
    ext d x
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibre_ι_comp (Prestack.deRham Y).proj A) d) x).symm
  inv_hom_id := by
    ext d x
    rfl

/-- The de Rham prestack of the point is the point. -/
theorem isIso_deRham_point : IsIso (Prestack.deRham (Prestack.point k)).proj := by
  refine ⟨Subcomplex.lift (lift (animatedAlgebras.reducedPoints k) (𝟙 _)) ?_, ?_, ?_⟩
  · rintro d _ ⟨x, rfl⟩
    rfl
  · ext d ⟨⟨p, a⟩, hx⟩
    exact Subtype.ext (Prod.ext hx.symm rfl)
  · ext d x
    rfl

/-- The map of de Rham prestacks of the identity is the identity. -/
theorem deRhamMap_id (Y : Prestack k) : Prestack.deRhamMap (𝟙 Y) = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  ext d x
  rfl

/-- The map of de Rham prestacks of a composite is the composite. -/
theorem deRhamMap_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Prestack.deRhamMap (f ≫ g) = Prestack.deRhamMap f ≫ Prestack.deRhamMap g := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  ext d x
  rfl

/-- A point of `Y_dR` keeps its algebra and is mapped by `f` as a point of `Y`. -/
theorem deRhamMap_apply {X Y : Prestack k} (f : X ⟶ Y) {d : SimplexCategoryᵒᵖ}
    (x : (Prestack.deRham X).points.obj d) :
    ((Prestack.Hom.points (Prestack.deRhamMap f)).app d x).1 =
      ((Prestack.Hom.points f).app d x.1.1, x.1.2) :=
  rfl

/-- `π₀` of the reduced points is reduced. -/
theorem isReduced_piZero_reducedPoints {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    (i : Fin (m.unop.len + 1)) :
    IsReduced (((animatedAlgebras.piZero k).app m ((animatedAlgebras.reducedPoints k).app m σ) :
      ComposableArrows (CommAlgCat.{u} k) m.unop.len).obj i) :=
  have := isReduced_reducedPiZero σ i
  isReduced_of_injective ((piZeroReducedPointsIso σ).app i).hom.hom
    (ConcreteCategory.bijective_of_isIso ((piZeroReducedPointsIso σ).app i).hom).1

/-- Over a nonzero ring reducing is not the identity: the dual numbers are not reduced. -/
theorem reducedPoints_ne_id [Nontrivial k] : animatedAlgebras.reducedPoints k ≠ 𝟙 _ := fun h => by
  let x : ComposableArrows (CommAlgCat.{u} k) 0 :=
    ComposableArrows.mk₀ (CommAlgCat.of k (DualNumber k))
  have hr := isReduced_piZero_reducedPoints (m := op ⦋0⦌) (discreteSimplex (m := op ⦋0⦌) x) 0
  rw [h] at hr
  have : IsReduced (x.obj 0 : Type u) :=
    haveI : IsReduced ((((animatedAlgebras.piZero k).app (op ⦋0⦌)
      (discreteSimplex (m := op ⦋0⦌) x)) :
        ComposableArrows (CommAlgCat.{u} k) 0).obj 0 : Type u) := hr
    isReduced_of_injective ((piZeroDiscreteIso (m := op ⦋0⦌) x).app 0).inv.hom
      (ConcreteCategory.bijective_of_isIso ((piZeroDiscreteIso (m := op ⦋0⦌) x).app 0).inv).1
  have : IsReduced (DualNumber k) := this
  exact zero_ne_one (α := k) (congrArg TrivSqZeroExt.snd
    (IsNilpotent.eq_zero ⟨2, (pow_two _).trans DualNumber.eps_mul_eps⟩ :
      (DualNumber.eps : DualNumber k) = 0)).symm

/-- The affine scheme of an ordinary algebra. -/
abbrev specOf (R : CommAlgCat.{u} k) : Prestack k :=
  Prestack.Spec (discreteSimplex (m := op ⦋0⦌) (ComposableArrows.mk₀ R))

/-- The reduced quotient of `π₀(A)`. -/
abbrev reducedAlgebra (A : (animatedAlgebras k) _⦋0⦌) : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ A : ComposableArrows (CommAlgCat.{u} k) 0).obj 0

/-- The points of `(Spec A)_dR` over `C` are the maps of algebras from `π₀(A)` to `(π₀ C)_red`: the
space of points is equivalent to the set of these. -/
theorem exists_isWeakEquivalence_deRham_spec (A C : (animatedAlgebras k) _⦋0⦌) :
    ∃ g : (fibre (Prestack.deRham (Prestack.Spec A)).proj C : SSet.{u + 1}) ⟶
        HigherCat.discrete.obj (ULift.{u + 1} (((animatedAlgebras.piZero k).app _ A :
          ComposableArrows (CommAlgCat.{u} k) 0).obj 0 ⟶ reducedAlgebra C)),
      HigherCat.IsWeakEquivalence g :=
  Prestack.exists_isWeakEquivalence_fibre_deRham_spec A C

/-- The de Rham prestack of affine space: its points over `C` are the tuples of elements of
`(π₀ C)_red`. -/
theorem exists_isWeakEquivalence_deRham_affineSpace (σ : Type u) (C : (animatedAlgebras k) _⦋0⦌) :
    ∃ g : (fibre (Prestack.deRham (specOf (CommAlgCat.of k (MvPolynomial σ k)))).proj C :
        SSet.{u + 1}) ⟶ HigherCat.discrete.obj (ULift.{u + 1} (σ → reducedAlgebra C)),
      HigherCat.IsWeakEquivalence g :=
  Prestack.exists_isWeakEquivalence_fibre_deRham_affineSpace σ C

variable (k) in
/-- The dual numbers over `k`. -/
abbrev dualNumbers : CommAlgCat.{u} k :=
  CommAlgCat.of k (DualNumber k)

/-- The dual numbers have one map to each reduced algebra. -/
theorem nonempty_unique_dualNumbers_hom (S : CommAlgCat.{u} k) (hS : IsReduced S) :
    Nonempty (Unique (dualNumbers k ⟶ S)) :=
  ⟨⟨CommAlgCat.ofHom ((Algebra.ofId k S).comp (TrivSqZeroExt.fstHom k k k))⟩, fun f =>
    CommAlgCat.hom_ext (DualNumber.algHom_ext (by
      have (g : dualNumbers k ⟶ S) : g.hom (DualNumber.eps : DualNumber k) = 0 :=
        IsNilpotent.eq_zero ⟨2, by rw [pow_two, ← map_mul, DualNumber.eps_mul_eps, map_zero]⟩
      exact (this f).trans (this _).symm))⟩

/-- The de Rham prestack of a point with a tangent vector is the point. -/
theorem trivialFibrations_deRham_dualNumbers :
    trivialFibrations (Prestack.deRham (specOf (dualNumbers k))).proj :=
  trivialFibrations_deRham_spec _ nonempty_unique_dualNumbers_hom

/-- So the de Rham prestack of a point with a tangent vector has one point over each algebra, up to
homotopy, which the prestack itself does not have. -/
theorem trivialFibrations_deRham_and_not [Nontrivial k] :
    trivialFibrations (Prestack.deRham (specOf (dualNumbers k))).proj ∧
      ¬ trivialFibrations (specOf (dualNumbers k)).proj := by
  refine ⟨trivialFibrations_deRham_dualNumbers, fun h => ?_⟩
  obtain ⟨σ, -, hσ, -⟩ := exists_comp_eq_of_trivialFibrations_spec _ h
    (CommAlgCat.ofHom ((Algebra.ofId k (DualNumber k)).comp (TrivSqZeroExt.fstHom k k k)))
    (𝟙 (dualNumbers k))
  have e := congrArg (fun f : dualNumbers k ⟶ dualNumbers k =>
    f.hom (DualNumber.eps : DualNumber k)) hσ
  have e' : (0 : DualNumber k) = DualNumber.eps := by
    refine Eq.trans ?_ e
    simp
  exact zero_ne_one (α := k) (congrArg TrivSqZeroExt.snd e')

/-- Maps of prestacks that agree on the points over reduced algebras have the same map of de Rham
prestacks. -/
theorem deRhamMap_eq_of_reduced {X Y : Prestack k} {f g : X ⟶ Y}
    (h : ∀ (m : SimplexCategoryᵒᵖ) (x : X.points.obj m)
      (c : ComposableArrows (CommAlgCat.{u} k) m.unop.len), (∀ i, IsReduced (c.obj i)) →
        X.proj.app m x = (animatedAlgebras.ofAlgebraFunctor k).app m c →
          (Prestack.Hom.points f).app m x = (Prestack.Hom.points g).app m x) :
    Prestack.deRhamMap f = Prestack.deRhamMap g := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  ext m ⟨⟨x, A⟩, hx⟩
  exact Subtype.ext (Prod.ext (h m x _ (isReduced_reducedPiZero A) hx) rfl)

/-- A tangent vector at the origin of the affine line is not the constant map to the origin, but
their maps of de Rham prestacks are equal. -/
theorem exists_ne_deRhamMap_eq [Nontrivial k] :
    ∃ f g : functorPrestack (coyoneda.obj (op (dualNumbers k))) ⟶
        functorPrestack (forget (CommAlgCat.{u} k)),
      f ≠ g ∧ Prestack.deRhamMap f = Prestack.deRhamMap g := by
  let F : CommAlgCat.{u} k ⥤ Type u := coyoneda.obj (op (dualNumbers k))
  let G : CommAlgCat.{u} k ⥤ Type u := forget (CommAlgCat.{u} k)
  let α : F ⟶ G :=
    { app R := ↾fun φ : dualNumbers k ⟶ R => φ.hom (DualNumber.eps : DualNumber k)
      naturality R S f := rfl }
  let β : F ⟶ G :=
    { app R := ↾fun _ => (0 : R)
      naturality R S f := by
        ext φ
        exact (map_zero f.hom).symm }
  refine ⟨functorPrestackMap α, functorPrestackMap β, fun h => ?_,
    deRhamMap_functorPrestackMap_eq fun R hR => ?_⟩
  · have h₁ := (elementsInclusion_functorPrestackMap α).symm.trans ((congrArg
      (fun m => elementsInclusion F ≫ Prestack.Hom.points m) h).trans
        (elementsInclusion_functorPrestackMap β))
    let x : (nerve F.Elements : SSet.{u + 1}) _⦋0⦌ :=
      ComposableArrows.mk₀ (F.elementsMk (dualNumbers k) (𝟙 _))
    have h₂ := congrArg (fun z : (functorPrestack G).points _⦋0⦌ =>
      (z.1.1 : ComposableArrows G.Elements 0).obj 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) x)
    let i := G.map ((discretePiZeroIso k).inv.app (dualNumbers k))
    have h₃ : i (DualNumber.eps : DualNumber k) = i (0 : DualNumber k) :=
      eq_of_heq (Sigma.mk.inj h₂).2
    have h₄ := ((isIso_iff_bijective i).1 inferInstance).1 h₃
    exact zero_ne_one (α := k) (congrArg TrivSqZeroExt.snd h₄).symm
  · ext φ
    exact IsNilpotent.eq_zero ⟨2, by
      rw [pow_two]
      exact (map_mul φ.hom _ _).symm.trans ((congrArg φ.hom DualNumber.eps_mul_eps).trans
        (map_zero φ.hom))⟩

/-- A closed subscheme given by nilpotent functions has the same de Rham prestack. -/
theorem isIso_deRhamMap_of_ker_le_nilradical {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (hs : Function.Surjective φ.hom) (hk : RingHom.ker φ.hom ≤ nilradical R) :
    IsIso (Prestack.deRhamMap (functorPrestackMap (coyoneda.map φ.op))) :=
  isIso_deRhamMap_functorPrestackMap _ fun _ _ =>
    Prestack.bijective_comp_of_surjective_of_ker_le_nilradical φ hs hk

/-- The natural map `A → (π₀ A)_red` exists. -/
theorem exists_isReductionTransformation :
    ∃ θ, animatedAlgebras.IsReductionTransformation k θ :=
  animatedAlgebras.exists_isReductionTransformation k

/-- It is neither the constant homotopy at the identity nor the one at the reduced points. -/
theorem not_isReductionTransformation_constant [Nontrivial k] :
    ¬ animatedAlgebras.IsReductionTransformation k (fst _ _) ∧
      ¬ animatedAlgebras.IsReductionTransformation k
        (fst _ _ ≫ animatedAlgebras.reducedPoints k) :=
  ⟨fun h => reducedPoints_ne_id (h.2.1.symm.trans (ι₁_fst _)),
    fun h => reducedPoints_ne_id
      ((ι₀_fst_assoc _ (animatedAlgebras.reducedPoints k)).symm.trans h.1)⟩

/-- On an animated algebra with reduced `π₀` it is bijective on `π₀`. -/
theorem bijective_piZero_of_isReduced {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
    (h : animatedAlgebras.IsReductionTransformation k θ) (A : (animatedAlgebras k) _⦋0⦌)
    [IsReduced (((animatedAlgebras.piZero k).app _
      (SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ θ)) :
        ComposableArrows (CommAlgCat.{u} k) 1).obj 0)] :
    Function.Bijective (animatedAlgebras.piZeroOfHomotopy k θ A).hom :=
  ⟨(RingHom.injective_iff_ker_eq_bot _).2 ((h.2.2 A).2.trans
    (@nilradical_eq_zero _ _ ‹_›)), (h.2.2 A).1⟩

/-- It is unique on `π₀`: all such transformations induce the same map there. -/
theorem piZero_eq_of_isReductionTransformation
    {θ θ' : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
    (h : animatedAlgebras.IsReductionTransformation k θ)
    (h' : animatedAlgebras.IsReductionTransformation k θ') (A : (animatedAlgebras k) _⦋0⦌) :
    (animatedAlgebras.piZero k).app _ (SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ θ)) =
      (animatedAlgebras.piZero k).app _
        (SSet.yonedaEquiv (lift (SSet.const A) (𝟙 Δ[1]) ≫ θ')) :=
  congrArg Edge.edge (nerve.homEquiv.injective (animatedAlgebras.reductionClass_unique h h' A))

/-- Every prestack has a natural map to its de Rham prestack. -/
theorem exists_isToDeRham (Y : Prestack k) :
    ∃ η : Y ⟶ Prestack.deRham Y, Prestack.IsToDeRham η :=
  Prestack.exists_isToDeRham Y

/-- The natural map sends a point over `A` to the end of an edge over a map `A → (π₀ A)_red`
that is on `π₀` the quotient by the nilradical. -/
theorem exists_edge_of_isToDeRham {Y : Prestack k} {η : Y ⟶ Prestack.deRham Y}
    (hη : Prestack.IsToDeRham η) (x : Y.points _⦋0⦌) :
    ∃ e : Edge x ((Prestack.Hom.points η).app _ x).1.1,
      let σ := (animatedAlgebras.piZero k).app _ (Y.proj.app _ e.edge)
      Function.Surjective σ.hom.hom ∧ RingHom.ker σ.hom.hom = nilradical σ.left := by
  obtain ⟨θ, hθ, H, hH, h₀, h₁⟩ := hη
  have hk : Y.proj.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) =
      SSet.yonedaEquiv (lift (SSet.const (Y.proj.app _ x)) (𝟙 Δ[1]) ≫ θ) := by
    refine (InfinityCat.component_comp H Y.proj x).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [hH, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
  refine ⟨MapEdge.component H h₀ h₁ x, ?_⟩
  change Function.Surjective ((animatedAlgebras.piZero k).app _
      (Y.proj.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))).hom.hom ∧
    RingHom.ker ((animatedAlgebras.piZero k).app _
      (Y.proj.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))).hom.hom = nilradical _
  rw [hk]
  exact hθ.2.2 _

/-- The natural map is unique on points: two such maps send a point to points joined by an edge
over the identity. -/
theorem exists_edge_of_isToDeRham_of_isToDeRham {Y : Prestack k} {η η' : Y ⟶ Prestack.deRham Y}
    (hη : Prestack.IsToDeRham η) (hη' : Prestack.IsToDeRham η') (x : Y.points _⦋0⦌) :
    ∃ e : Edge ((Prestack.Hom.points η).app _ x) ((Prestack.Hom.points η').app _ x),
      (Prestack.deRham Y).proj.app _ e.edge = (animatedAlgebras k).σ 0 (Y.proj.app _ x) :=
  hη.exists_edge hη' x

/-- Two points, as a discrete simplicial set. -/
abbrev twoPoints : SSet.{u + 1} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u + 1} Bool)

variable (k) in
/-- Two copies of the point. -/
abbrev twoCopies : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) twoPoints),
    have := kanComplex_const (ULift.{u + 1} Bool)
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.flip (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (tensorProductIsBinaryProduct (animatedAlgebras k) twoPoints) stdSimplex.isTerminalObj₀))
      (InfinityFoundations.leftFibrations_toPoint twoPoints)⟩

/-- The point over `a` in the copy `b`. -/
abbrev point (a : (animatedAlgebras k) _⦋0⦌) (b : ULift.{u + 1} Bool) :
    (twoCopies k).points _⦋0⦌ :=
  show (animatedAlgebras k ⊗ twoPoints.{u}) _⦋0⦌ from (a, b)

variable (k) in
/-- The exchange of the two copies. -/
def exchange : twoCopies k ⟶ twoCopies k :=
  ObjectProperty.homMk (Over.homMk
    (animatedAlgebras k ◁ (Functor.const SimplexCategoryᵒᵖ).map
      (↾fun b : ULift.{u + 1} Bool => ULift.up.{u + 1} (!b.down))) (whiskerLeft_fst _ _))

/-- A natural map to the de Rham prestack keeps the summand of a point. -/
theorem snd_of_isToDeRham {η : twoCopies k ⟶ Prestack.deRham (twoCopies k)}
    (h : Prestack.IsToDeRham η) (a : (animatedAlgebras k) _⦋0⦌) (b : ULift.{u + 1} Bool) :
    ((Prestack.Hom.points η).app (op ⦋0⦌) (point a b)).1.1.2 = b := by
  obtain ⟨θ, -, H, -, h₀, h₁⟩ := h
  let p : (twoCopies k).points _⦋0⦌ := point a b
  let z : ((twoCopies k).points ⊗ Δ[1]) _⦋1⦌ :=
    ((twoCopies k).points.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op p,
      SSet.yonedaEquiv (𝟙 Δ[1]))
  have hv : ∀ i : Fin 2, (H ≫ snd _ twoPoints).app (op ⦋0⦌)
      (((twoCopies k).points ⊗ Δ[1]).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op z) =
        (H ≫ snd _ twoPoints).app (op ⦋1⦌) z := fun i =>
    NatTrans.naturality_apply (H ≫ snd _ twoPoints) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op z
  have e := (hv 1).trans (hv 0).symm
  have e₀ := congrArg (fun φ => φ ≫ snd _ twoPoints) h₀
  have e₁ := congrArg (fun φ => φ ≫ snd _ twoPoints) h₁
  have p₀ := ConcreteCategory.congr_hom (NatTrans.congr_app e₀ (op ⦋0⦌)) p
  have p₁ := ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋0⦌)) p
  have hp : ∀ i : Fin 2, (twoCopies k).points.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
      ((twoCopies k).points.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op p) = p := fun i => by
    have e : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
        𝟙 (op ⦋0⦌) := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    rw [← Functor.map_comp_apply, e, Functor.map_id_apply]
  refine Eq.trans ?_ p₀
  refine p₁.symm.trans (Eq.trans ?_ (e.trans ?_))
  · refine congrArg ((H ≫ snd _ twoPoints).app (op ⦋0⦌)) (Prod.ext (hp 1).symm ?_)
    exact SSet.stdSimplex.ext _ _ fun j => rfl
  · refine congrArg ((H ≫ snd _ twoPoints).app (op ⦋0⦌)) (Prod.ext (hp 0) ?_)
    exact SSet.stdSimplex.ext _ _ fun j => rfl

/-- The composite of a natural map with the exchange is not natural. -/
theorem not_isToDeRham_exchange {η : twoCopies k ⟶ Prestack.deRham (twoCopies k)}
    (h : Prestack.IsToDeRham η) :
    ¬ Prestack.IsToDeRham (η ≫ Prestack.deRhamMap (exchange k)) := fun h' => by
  let a : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra (k := k) k
  have h₁ := snd_of_isToDeRham h a (ULift.up true)
  have h₂ := snd_of_isToDeRham h' a (ULift.up true)
  change ULift.up.{u + 1}
      (!((Prestack.Hom.points η).app (op ⦋0⦌) (point a (ULift.up true))).1.1.2.down) =
    ULift.up true at h₂
  rw [h₁] at h₂
  exact Bool.false_ne_true (congrArg ULift.down h₂)

variable [Algebra ℚ k]

/-- The value of a tuple of D-modules at a dg point of `Y_dR` is a tuple of modules over the
algebra `R` of the point, of the same length, and the point is a point of `Y` over the reduced
quotient of `π₀(R)`. -/
theorem dmod_evaluation_vertex (Y : Prestack k)
    (x : (Prestack.DModTensor Y : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints (Prestack.deRham Y) : SSet.{u + 1}) _⦋0⦌) :
    (moduleFamilyToAlgebra k).app _
        ((Prestack.evaluation (Prestack.deRham Y) y).app _ x).1 =
      (Prestack.dgPoints.algebra (Prestack.deRham Y)).app _ y ∧
    (moduleFamilyToNFin k).app _ ((Prestack.evaluation (Prestack.deRham Y) y).app _ x).1 =
      (Prestack.dmodProj Y).app _ x ∧
    Y.proj.app _ y.1.1.1.1 = (animatedAlgebras.reducedPoints k).app _
      ((toAnimated k).app _ ((Prestack.dgPoints.algebra (Prestack.deRham Y)).app _ y)) :=
  ⟨(QCohSanity.evaluation_vertex _ x y).2.1, (QCohSanity.evaluation_vertex _ x y).2.2,
    (y.1.1.2 : Y.proj.app _ y.1.1.1.1 = _).trans
      (congrArg ((animatedAlgebras.reducedPoints k).app _) (QCohSanity.proj_dgPoint _ y))⟩

/-- On a prestack without points there is exactly one tuple of D-modules of each length. -/
theorem existsUnique_dmod_of_isEmpty (Y : Prestack k) (hY : ∀ n, IsEmpty (Y.points _⦋n⦌))
    (t : InfinityCat.NFin.{u + 1} _⦋0⦌) :
    ∃! x : (Prestack.DModTensor Y : SSet.{u + 1}) _⦋0⦌, (Prestack.dmodProj Y).app _ x = t :=
  QCohSanity.existsUnique_vertex_of_isEmpty _ (fun n => ⟨fun x => (hY n).false
    (show (fibreProduct Y.proj (animatedAlgebras.reducedPoints k) : SSet.{u + 1}) _⦋n⦌
      from x).1.1⟩) t

/-- D-modules on a point with a tangent vector are the complexes over the ground ring, with all
tuples and tensor products. -/
theorem exists_trivialFibration_dmod_dualNumbers :
    ∃ e : (Prestack.DModTensor (specOf (dualNumbers k)) : SSet.{u + 1}) ⟶ Vect k,
      trivialFibrations e ∧ e ≫ vectProj k = Prestack.dmodProj _ := by
  let Y := Prestack.deRham (specOf (dualNumbers k))
  have hY : trivialFibrations Y.proj := trivialFibrations_deRham_dualNumbers
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialFibrations hY
  let a := algebraVertex (groundSemifree k)
  let y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨(σ.app _ ((toAnimated k).app _ a), a),
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) _⟩
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := ⟨fun n i σ h0 hn => by
    obtain ⟨l₁, h₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst _ _)
    obtain ⟨l₂, h₂⟩ := Quasicategory.hornFilling h0 hn (σ ≫ snd _ _)
    exact ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
      (by simpa using h₂)⟩⟩
  exact ⟨Prestack.evaluation Y y, Prestack.rlp_evaluation_of_isStronglyInitial
    (isCoCartesianFibration_moduleFamilyProj k) Y ((Prestack.isStronglyInitial_dgPoint_iff Y hY y).1
      (isStronglyInitial_groundSemifree k)), Prestack.evaluation_proj Y y⟩

/-- Quasi-coherent sheaves on a point with a tangent vector are not the complexes over the ground
field, as D-modules on it are: the unit object has a nilpotent endomorphism. -/
theorem exists_trivialFibration_dmod_and_not_qcoh {K : Type u} [Field K] [Algebra ℚ K] :
    (∃ e : (Prestack.DModTensor (specOf (dualNumbers K)) : SSet.{u + 1}) ⟶ Vect K,
      trivialFibrations e ∧ e ≫ vectProj K = Prestack.dmodProj _) ∧
    ¬ ∃ e : (Prestack.QCohTensor (specOf (dualNumbers K)) : SSet.{u + 1}) ⟶ Vect K,
      trivialFibrations e ∧ e ≫ vectProj K = Prestack.qcohProj _ := by
  refine ⟨exists_trivialFibration_dmod_dualNumbers, fun ⟨e, he, hp⟩ => ?_⟩
  obtain ⟨φ⟩ := nonempty_piZero_mulEquiv he hp
  let i := CommAlgCat.algEquivOfIso ((piZeroDiscreteIso (m := op ⦋0⦌)
    (ComposableArrows.mk₀ (dualNumbers K))).app 0)
  let ψ : DualNumber K ≃* CommDGAlgCat.zeroHomology (groundAlgebra K) :=
    i.symm.toMulEquiv.trans φ
  obtain ⟨c, hc⟩ := bijective_algebraMap_zeroHomology_groundAlgebra.2 (ψ DualNumber.eps)
  have hε : (DualNumber.eps : DualNumber K) ≠ 0 := fun h =>
    zero_ne_one (congrArg TrivSqZeroExt.snd h).symm
  obtain rfl | h₀ := eq_or_ne c 0
  · exact hε (ψ.injective (hc.symm.trans ((map_zero _).trans (map_zero ψ).symm)))
  · have hu : IsUnit (DualNumber.eps : DualNumber K) := (MulEquiv.isUnit_map ψ).1
      (hc ▸ (isUnit_iff_ne_zero.2 h₀).map (algebraMap K _))
    exact hε (hu.mul_left_eq_zero.1 DualNumber.eps_mul_eps)

/-- Not every family of modules over the points of a de Rham prestack is a D-module: on the point
over `ℚ` there is one that does not respect base change. -/
theorem exists_family_not_mem_dmodTensor :
    ∃ s : (Prestack.dgPoints (Prestack.deRham (Prestack.point ℚ)) : SSet.{1}) ⟶ moduleFamily ℚ,
      s ≫ moduleFamilyToAlgebra ℚ = Prestack.dgPoints.algebra _ ∧
        s ≫ moduleFamilyToNFin ℚ = SSet.const (NFin.pt.{1} 1) ∧
        (homVertexEquiv _ _ s, NFin.pt.{1} 1) ∉
          (Prestack.DModTensor (Prestack.point ℚ)).obj (op ⦋0⦌) := by
  obtain ⟨s, hs, hs', e, he⟩ := FurtherTheory.exists_section_not_isCoCartesianEdge
  refine ⟨Prestack.dgPoints.algebra _ ≫ s, by rw [Category.assoc, hs, Category.comp_id],
    by rw [Category.assoc, hs', SSet.comp_const], fun h => he ?_⟩
  let a := (toAnimated ℚ).app _ e
  exact ((QCohSanity.vertex_mem_iff _ _ _).1 h).2.2
    ⟨(⟨((animatedAlgebras.reducedPoints ℚ).app _ a, a), rfl⟩, e), rfl⟩

/-- D-modules on the point are the quasi-coherent sheaves on the point: the modules over `k`. -/
theorem isIso_pullback_point :
    ∃ f : Prestack.deRham (Prestack.point k) ⟶ Prestack.point k,
      IsIso (Prestack.pullback f) := by
  obtain ⟨q, hq₁, hq₂⟩ := isIso_deRham_point (k := k)
  let g : Prestack.point k ⟶ Prestack.deRham (Prestack.point k) :=
    ObjectProperty.homMk (Over.homMk q hq₂)
  let f : Prestack.deRham (Prestack.point k) ⟶ Prestack.point k := Prestack.toPoint _
  have hfg : f ≫ g = 𝟙 _ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hq₁)
  have hgf : g ≫ f = 𝟙 _ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hq₂)
  exact ⟨f, Prestack.pullback g,
    by rw [← QCohSanity.pullback_comp, hgf, QCohSanity.pullback_id],
    by rw [← QCohSanity.pullback_comp, hfg, QCohSanity.pullback_id]⟩

end

/-! ### The de Rham prestack differs from the prestack -/

noncomputable section Integers

/-- A map to a nerve sends an edge to a morphism between the objects of its ends. -/
theorem nonempty_hom_of_edge {C : Type 1} [Category.{0} C] {X : SSet.{1}} (F : X ⟶ nerve C)
    {x y : X _⦋0⦌} (e : Edge x y) :
    Nonempty ((F.app _ x : ComposableArrows C 0).obj 0 ⟶
      (F.app _ y : ComposableArrows C 0).obj 0) := by
  have h := (e.map F).src_eq
  have h' := (e.map F).tgt_eq
  let c : ComposableArrows C 1 := (e.map F).edge
  have h₀ : (F.app _ x : ComposableArrows C 0).obj 0 = c.obj 0 :=
    congrArg (fun z : ComposableArrows C 0 => z.obj 0) h.symm
  have h₁ : c.obj 1 = (F.app _ y : ComposableArrows C 0).obj 0 :=
    congrArg (fun z : ComposableArrows C 0 => z.obj 0) h'
  exact ⟨eqToHom h₀ ≫ c.map' 0 1 ≫ eqToHom h₁⟩

/-- The algebra `ℤ/2`. -/
abbrev two : CommAlgCat.{0} ℤ :=
  CommAlgCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})

/-- The algebras that receive a map from `ℤ/2` on `π₀`. -/
def underTwo : Set ((animatedAlgebras ℤ) _⦋0⦌) :=
  {A | Nonempty (two ⟶ ((animatedAlgebras.piZero ℤ).app _ A : ComposableArrows _ 0).obj 0)}

theorem underTwo_upward (A B : (animatedAlgebras ℤ) _⦋0⦌) (e : Edge A B) (h : A ∈ underTwo) :
    B ∈ underTwo := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := nonempty_hom_of_edge (animatedAlgebras.piZero ℤ) e
  exact ⟨f ≫ g⟩

/-- The prestack of the algebras under `ℤ/2`. -/
def underTwoPrestack : Prestack ℤ :=
  ⟨Over.mk (InfinityCat.fullSubcomplex (animatedAlgebras ℤ) underTwo).ι,
    leftFibrations_fullSubcomplex_ι _ underTwo_upward⟩

/-- There is no point over `ℤ/4`, and there is one of the de Rham prestack. -/
theorem exists_isEmpty_nonempty_deRham :
    ∃ (Y : Prestack ℤ) (A : (animatedAlgebras ℤ) _⦋0⦌),
      IsEmpty ((fibre Y.proj A : SSet.{1}) _⦋0⦌) ∧
        Nonempty ((fibre (Prestack.deRham Y).proj A : SSet.{1}) _⦋0⦌) := by
  let x : ComposableArrows (CommAlgCat.{0} ℤ) 0 := ComposableArrows.mk₀ (CommAlgCat.of ℤ (ZMod 4))
  refine ⟨underTwoPrestack, discreteSimplex (m := op ⦋0⦌) x, ⟨fun y => ?_⟩, ?_⟩
  · let p : (InfinityCat.fullSubcomplex (animatedAlgebras ℤ) underTwo : SSet.{1}) _⦋0⦌ := y.1
    have hy : p.1 = discreteSimplex (m := op ⦋0⦌) x := (vertex_mem_fibre_iff _ _ y.1).1 y.2
    obtain ⟨f⟩ := show p.1 ∈ underTwo by
      have h := p.2 (𝟙 _)
      rwa [op_id, Functor.map_id_apply] at h
    obtain ⟨g⟩ : Nonempty (two ⟶ CommAlgCat.of ℤ (ZMod 4)) := by
      refine ⟨f ≫ eqToHom ?_ ≫ ((piZeroDiscreteIso (m := op ⦋0⦌) x).app 0).hom⟩
      exact congrArg (fun z => ((animatedAlgebras.piZero ℤ).app _ z :
        ComposableArrows (CommAlgCat.{0} ℤ) 0).obj 0) hy
    have h2 : g.hom (2 : two) = 0 := by
      rw [show (2 : two) = 0 from Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_span_singleton_self (2 : ℤ)), map_zero]
    rw [map_ofNat] at h2
    exact absurd h2 (by decide : ¬ (2 : ZMod 4) = 0)
  · let r := (animatedAlgebras.reducedPoints ℤ).app (op ⦋0⦌) (discreteSimplex (m := op ⦋0⦌) x)
    let R : CommAlgCat.{0} ℤ := (CommAlgCat.nilradicalReduction ℤ).obj (CommAlgCat.of ℤ (ZMod 4))
    have h2 : (2 : R) = 0 := by
      have := (CommAlgCat.ReducedQuotientSanity.toReduction_eq_zero_iff ℤ
        (CommAlgCat.of ℤ (ZMod 4)) (2 : ZMod 4)).2 ⟨2, by decide⟩
      exact (map_ofNat ((CommAlgCat.toReduction ℤ).app (CommAlgCat.of ℤ (ZMod 4))).hom 2).symm.trans
        this
    have hr : r ∈ underTwo :=
      ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ (Algebra.ofId ℤ R) (fun a ha => by
          obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
          rw [map_mul, map_ofNat, h2, mul_zero])) ≫
        ((reducedPiZeroDiscreteIso (m := op ⦋0⦌) x).app 0).inv ≫
          ((piZeroReducedPointsIso (m := op ⦋0⦌) (discreteSimplex x)).app 0).inv⟩
    let q : (InfinityCat.fullSubcomplex (animatedAlgebras ℤ) underTwo : SSet.{1}) _⦋0⦌ :=
      ⟨r, fun v => by rw [Subsingleton.elim v (𝟙 _), op_id, Functor.map_id_apply]; exact hr⟩
    exact ⟨(deRhamPointsIso underTwoPrestack _).inv.app _
      ⟨q, (vertex_mem_fibre_iff underTwoPrestack.proj r q).2 rfl⟩⟩

end Integers

end DerivedGeometry.DeRhamSanity
