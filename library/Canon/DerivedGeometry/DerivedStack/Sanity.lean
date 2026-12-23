import Canon.DerivedGeometry.Etale.Sanity
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SchemePointsSheaf
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwoPoints
import Canon.Lemmas.DerivedGeometry.EmptyStack
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.FurtherTheory.AlgebraLocus.Stack
import Canon.Lemmas.FurtherTheory.AlgebraLocus.ZeroDifferential
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.DerivedGeometry.InvertingLocusStack
import Canon.Lemmas.InfinityCat.ConstantCechNerve
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Etale.Field

/-!
# Tests for derived stacks

* In the nerve of a category a product diagram is a product cone of objects.
* A diagram on no objects is a product diagram exactly when its value is final, so the bottom of
  the arrow `0 ≤ 1` is not the product of nothing; every power of a final object is final.
* The point is a derived stack, and so is the open affine `Spec k[1/c]`, whose points are the
  algebras in which `c` is a unit.  The prestack without points has étale descent but does not
  preserve the empty product, so it is no derived stack.
* The empty derived stack: one point over each zero algebra and, over a nonzero ground ring,
  none over it.
* The closed affine `Spec (k ⧸ c)` is a derived stack, as are the points of any scheme on the
  components of animated algebras; over a `ℚ`-algebra on which dg algebras model animated algebras
  so is every affine prestack `Spec A`.
* Products of algebras are product diagrams.  The locus where `2` is zero or a unit has the points
  of the empty product and fails on `ℤ/2 × ℤ/3`, so it does not preserve binary products.
* Taking finite products to products says that every family of points over the factors extends
  over the product, in one way up to edges.  The constant prestack with two points has two
  unjoined extensions of the empty family, so it does not preserve the empty product.
* The locus over `ℝ` where `-1` is a square is a prestack that takes every finite product to a
  product.  It has a point over `ℂ` and none over `ℝ`, so it has no étale descent and is no derived
  stack, though both of the other conditions hold.
* The locus where an element of the ground ring has zero differential is a derived stack, but over
  `𝔽₂[t]` it has no descent along the faithfully flat map that adjoins a square root of `t`.
* The algebras over `ℤ` that are zero or in which `2` is not zero take finite products to products
  and have étale descent, but their points do not map on, so they form no derived stack.
* The constant family with fibre the arrow `0 ≤ 1` has no étale descent: along the identity of
  the ground ring, whose Čech conerve is constant, two extensions of one family of points differ.
-/

namespace DerivedGeometry.DerivedStackSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat Limits

noncomputable section

/-- In the nerve of a category a product diagram on `n` objects is exactly a functor whose value
at the added object is, by its maps, the product of the values at the others. -/
theorem isProductDiagram_nerveMap_iff {D : Type (u + 1)} [SmallCategory D] {n : ℕ}
    (G : (ProductShape.{u} n)ᵒᵖ ⥤ D) :
    IsProductDiagram (nerveMap G) ↔
      Nonempty (IsLimit (Fan.mk (G.obj (op WithTerminal.star))
        fun i : ULift.{u + 1} (Fin n) ↦ G.map
          (WithTerminal.starTerminal.from (WithTerminal.incl.obj (Discrete.mk i))).op)) := by
  have hc : nerveCocone (productShapeCofan.{u} n) ≫ nerveReverse _ ≫
      opFunctor.map (nerveMap G) =
        nerveCocone (G.rightOp.mapCocone (productShapeCofan n)) ≫ (nerveOppositeIso D).hom := by
    rw [← nerveCocone_comp_nerveMap, Category.assoc]
    rfl
  have hx : (nerveOppositeIso D).hom.app (op ⦋0⦌)
      (nerveEquiv.symm (G.rightOp.mapCocone (productShapeCofan n)).pt) =
      opObjEquiv.symm ((nerveMap G).app (op ⦋0⦌)
        (nerveEquiv.symm (op (WithTerminal.star : ProductShape n)))) := by
    refine opObjEquiv.injective (nerveEquiv.injective ?_)
    rfl
  rw [IsProductDiagram, hc, ← hx]
  refine (isColimitCocone_comp_iso_iff (nerveOppositeIso D).hom _ _).trans
    ((isColimitCocone_nerveCocone_iff _).trans ?_)
  constructor
  · rintro ⟨h⟩
    refine ⟨Fan.IsLimit.mk _ (fun s ↦ (h.desc ⟨op s.pt, Discrete.natTrans fun j ↦
      (s.proj j.as).op⟩).unop) (fun s i ↦ ?_) fun s m hm ↦ ?_⟩
    · exact Quiver.Hom.op_inj (h.fac ⟨op s.pt, Discrete.natTrans fun j ↦ (s.proj j.as).op⟩ ⟨i⟩)
    · exact Quiver.Hom.op_inj (h.uniq ⟨op s.pt, Discrete.natTrans fun j ↦ (s.proj j.as).op⟩
        m.op fun j ↦ Quiver.Hom.unop_inj (hm j.as))
  · rintro ⟨h⟩
    let β (s : Cocone (Discrete.functor (fun i : ULift.{u + 1} (Fin n) ↦
        (WithTerminal.incl.obj (Discrete.mk i) : ProductShape n)) ⋙ G.rightOp))
        (i : ULift.{u + 1} (Fin n)) :
        unop s.pt ⟶ G.obj (op (WithTerminal.incl.obj (Discrete.mk i))) :=
      (s.ι.app ⟨i⟩).unop
    refine ⟨{ desc := fun s ↦ (Fan.IsLimit.lift h (β s)).op
              fac := fun s j ↦ ?_
              uniq := fun s m hm ↦ ?_ }⟩
    · obtain ⟨i⟩ := j
      exact Quiver.Hom.unop_inj (Fan.IsLimit.fac h (β s) i)
    · exact Quiver.Hom.unop_inj (Fan.IsLimit.hom_ext h _ _ fun i ↦
        (congrArg Quiver.Hom.unop (hm ⟨i⟩)).trans (Fan.IsLimit.fac h (β s) i).symm)

/-- A diagram on no objects exhibits its value as their product exactly when it is final. -/
theorem isProductDiagram_zero_iff {B : SSet.{u + 1}} [Quasicategory B]
    (F : nerve (ProductShape.{u} 0)ᵒᵖ ⟶ B) :
    IsProductDiagram F ↔
      IsStronglyFinal
        (F.app _ (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} 0)))) := by
  have : Quasicategory B.op := SSet.JoyalHorn.quasicategory_op
  rw [IsProductDiagram, isColimitCocone_iff_isStronglyInitial_of_isEmpty]
  exact (isStronglyFinal_iff_isStronglyInitial_op _).symm

/-- The bottom of the arrow `0 ≤ 1` is no product of no objects. -/
theorem not_isProductDiagram_zero_bottom :
    ¬ IsProductDiagram (SSet.const (nerveEquiv.symm (ULift.up 0 : ULift.{u + 1} (Fin 2))) :
      nerve (ProductShape.{u} 0)ᵒᵖ ⟶ nerve (ULift.{u + 1} (Fin 2))) := fun h => by
  obtain ⟨e⟩ := ((isProductDiagram_zero_iff _).1 h).nonempty_edge
    (nerveEquiv.symm (ULift.up 1 : ULift.{u + 1} (Fin 2)))
  have h' := leOfHom (nerve.homEquiv e)
  exact absurd (h' : (1 : Fin 2) ≤ 0) (by decide)

/-- The powers of a final object are final. -/
theorem isProductDiagram_const {B : SSet.{u + 1}} [Quasicategory B] {z : B _⦋0⦌}
    (hz : IsStronglyFinal z) (n : ℕ) :
    IsProductDiagram (SSet.const z : nerve (ProductShape.{u} n)ᵒᵖ ⟶ B) := by
  have : Quasicategory B.op := SSet.JoyalHorn.quasicategory_op
  have h₁ : nerveCocone (productShapeCofan.{u} n) ≫ nerveReverse _ ≫
      opFunctor.map (SSet.const z : nerve (ProductShape.{u} n)ᵒᵖ ⟶ B) =
      SSet.const (opObjEquiv.symm z) := by
    ext i x
    rfl
  have h₂ : (SSet.const z : nerve (ProductShape.{u} n)ᵒᵖ ⟶ B).app (op ⦋0⦌)
      (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))) = z :=
    SSet.const_app_vertex _ _
  rw [IsProductDiagram, h₁]
  exact h₂.symm ▸ isColimitCocone_const_of_isHomInitial
    ((isStronglyFinal_iff_isStronglyInitial_op z).1 hz).isHomInitial _

variable {k : Type u} [CommRing k]

/-- Restriction of maps to the base over the base is an equivalence along every map. -/
theorem isLocalAlong_base {B : SSet.{u}} {T T' : Over B} (g : T ⟶ T') :
    IsLocalAlong g (Over.mk (𝟙 B)) := by
  have hs : ∀ (S : Over B) (n : SimplexCategoryᵒᵖ),
      Subsingleton ((overSHom S (Over.mk (𝟙 B))).obj n) := fun S n => ⟨fun a b =>
    Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f =>
      ((Category.comp_id _).symm.trans (a.2 m f)).trans
        ((Category.comp_id _).symm.trans (b.2 m f)).symm))⟩
  have hne : ∀ (S : Over B) (n : SimplexCategoryᵒᵖ),
      Nonempty ((overSHom S (Over.mk (𝟙 B))).obj n) := fun S n =>
    ⟨⟨{ app := fun m _ => S.hom.app m
        naturality := fun θ _ => S.hom.naturality θ }, fun _ _ => Category.comp_id _⟩⟩
  have : KanComplex (overSHom T' (Over.mk (𝟙 B))) :=
    kanComplex_overSHom _ _ (MorphismProperty.rlp_of_isIso _ (𝟙 B))
  have : KanComplex (overSHom T (Over.mk (𝟙 B))) :=
    kanComplex_overSHom _ _ (MorphismProperty.rlp_of_isIso _ (𝟙 B))
  have : ∀ n, IsIso ((overSHomPrecomp g (Over.mk (𝟙 B))).app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨fun a b _ => (hs T' n).elim a b,
      fun _ => ⟨(hne T' n).some, (hs T n).elim _ _⟩⟩
  have : IsIso (overSHomPrecomp g (Over.mk (𝟙 B))) := NatIso.isIso_of_isIso_app _
  exact InfinityCat.isEquivalence_of_isIso _

/-- The point takes finite products to products. -/
theorem preservesFiniteProductsOfPoints_point :
    PreservesFiniteProductsOfPoints (Prestack.point k).obj :=
  fun _ _ _ => isLocalAlong_base _

/-- The point has étale descent. -/
theorem hasEtaleDescent_point : HasEtaleDescent (Prestack.point k).obj :=
  fun _ _ _ _ _ _ _ => isLocalAlong_base _

/-- The point is a derived stack. -/
theorem isDerivedStack_point : IsDerivedStack (Prestack.point k).obj :=
  ⟨(Prestack.point k).property, preservesFiniteProductsOfPoints_point, hasEtaleDescent_point⟩

/-- The simplicial set without points, over animated algebras. -/
abbrev noPoints : Over (animatedAlgebras k) :=
  Over.mk ((⊥ : (animatedAlgebras k).Subcomplex).ι)

/-- The simplicial set without points is a prestack. -/
theorem leftFibrations_noPoints : leftFibrations (noPoints (k := k)).hom := by
  rintro _ _ _ ⟨i, -⟩
  refine ⟨fun {t _} _ => ((t.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, fun h => ?_⟩).2).elim⟩
  obtain ⟨j, hj⟩ := exists_ne i
  rcases (h.symm ▸ Set.mem_univ j : j ∈ Set.range _ ∪ {i}) with ⟨y, hy⟩ | h'
  · exact hj hy.symm
  · exact hj h'

/-- The prestack without points has étale descent. -/
theorem hasEtaleDescent_noPoints : HasEtaleDescent (noPoints (k := k)) := by
  intro A B f _ _ X _
  have he : ∀ (T : Over (animatedAlgebras k)) (v : T.left _⦋0⦌) (n : SimplexCategoryᵒᵖ),
      IsEmpty ((overSHom T (noPoints (k := k))).obj n) := fun T v n => ⟨fun a =>
    (a.1.app (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ n.unop 0).op v).2⟩
  let s : (nerve (AsSmall.{u + 1} SimplexCategory) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)
  have h₁ := he (Over.mk (cosimplicialInclusion ≫ X)) s
  have h₂ := he (Over.mk X) (cosimplicialInclusion.app _ s)
  have : KanComplex (overSHom (Over.mk (cosimplicialInclusion ≫ X)) (noPoints (k := k))) :=
    kanComplex_overSHom _ _ leftFibrations_noPoints
  have : KanComplex (overSHom (Over.mk X) (noPoints (k := k))) :=
    kanComplex_overSHom _ _ leftFibrations_noPoints
  have : ∀ n, IsIso ((overSHomPrecomp
      (Over.homMk cosimplicialInclusion rfl : Over.mk (cosimplicialInclusion ≫ X) ⟶ Over.mk X)
        (noPoints (k := k))).app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨fun a => ((h₂ n).false a).elim, fun a => ((h₁ n).false a).elim⟩
  have : IsIso (overSHomPrecomp
      (Over.homMk cosimplicialInclusion rfl : Over.mk (cosimplicialInclusion ≫ X) ⟶ Over.mk X)
        (noPoints (k := k))) := NatIso.isIso_of_isIso_app _
  exact InfinityCat.isEquivalence_of_isIso _

/-- The prestack without points does not take the empty product to the point. -/
theorem not_preservesFiniteProductsOfPoints_noPoints :
    ¬ PreservesFiniteProductsOfPoints (noPoints (k := k)) := fun h => by
  obtain ⟨Z, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
  obtain ⟨y, -⟩ := IsDerivedStack.exists_point_over
    ⟨leftFibrations_noPoints, h, hasEtaleDescent_noPoints⟩ hZ
  exact y.2

/-- The prestack without points is no derived stack. -/
theorem not_isDerivedStack_noPoints : ¬ IsDerivedStack (noPoints (k := k)) :=
  fun h => not_preservesFiniteProductsOfPoints_noPoints h.2.1

variable (k) in
/-- The discrete ground ring. -/
abbrev ground : (animatedAlgebras k) _⦋0⦌ :=
  (animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₀ (CommAlgCat.of k k))

/-- A map out of a nerve takes identities to degenerate edges. -/
theorem app_mk₁_id {C : Type (u + 1)} [Category.{u} C] {Y : SSet.{u + 1}} (φ : nerve C ⟶ Y)
    (x : C) : Y.σ 0 (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ x)) =
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 x)) := by
  refine (NatTrans.naturality_apply φ (SimplexCategory.σ (0 : Fin 1)).op _).symm.trans
    (congrArg (φ.app (op ⦋1⦌)) ?_)
  exact ComposableArrows.ext₁ rfl rfl ((((ComposableArrows.mk₀ x).map_id 0)).trans
    ((Category.id_comp (𝟙 x ≫ 𝟙 x)).trans (Category.id_comp (𝟙 x))).symm)

/-- The identity of the ground ring is an étale cover. -/
theorem isEtale_id_ground :
    animatedAlgebras.IsEtale (Edge.id (ground k)).edge ∧
      animatedAlgebras.IsFaithfullyFlat (Edge.id (ground k)).edge := by
  have h : (Edge.id (ground k)).edge = DiscreteValues.discreteEdge (𝟙 (CommAlgCat.of k k)) := by
    rw [Edge.id_edge]
    exact app_mk₁_id (animatedAlgebras.ofAlgebraFunctor k) (CommAlgCat.of k k)
  rw [h]
  exact ⟨EtaleSanity.isEtale_id _,
    (EtaleSanity.isFaithfullyFlat_discreteEdge _).2 (RingHom.FaithfullyFlat.of_bijective
      Function.bijective_id)⟩

variable (k) in
/-- The constant family with fibre `0 ≤ 1` over the ground ring. -/
abbrev constantArrow : Over (animatedAlgebras k) :=
  Over.mk (SSet.const (ground k) : nerve (ULift.{u + 1} (Fin 2)) ⟶ animatedAlgebras k)

/-- The extensions of the constant family at the top of `0 ≤ 1` to the augmentation. -/
def extension (a : ULift.{u + 1} (Fin 2)) :
    AsSmall.{u + 1} AugmentedSimplexCategory ⥤ ULift.{u + 1} (Fin 2) :=
  AsSmall.down ⋙ WithInitial.lift ((Functor.const SimplexCategory).obj (ULift.up 1))
    (Z := a) (fun _ => homOfLE (Fin.le_last a.down)) (fun _ _ _ => Subsingleton.elim _ _)

/-- The constant family with fibre `0 ≤ 1` has no étale descent. -/
theorem not_hasEtaleDescent_constantArrow : ¬ HasEtaleDescent (constantArrow k) := fun h => by
  have := animatedAlgebras.quasicategory k
  let X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k :=
    SSet.const (ground k)
  obtain ⟨-, -, G, ⟨η, η₀, η₁, hη⟩, -⟩ := h (ground k) (ground k) (Edge.id _)
    isEtale_id_ground.1 isEtale_id_ground.2 X (isAugmentedCechConerve_const _)
  let P := overSHom (Over.mk X) (constantArrow k)
  let s : ULift.{u + 1} (Fin 2) → P _⦋0⦌ := fun a =>
    overSHomOfMap (fst _ _ ≫ nerveMap (extension a))
      (by rw [Category.assoc]; exact congrArg (fst _ _ ≫ ·) (comp_const _ _))
  let r := overSHomPrecomp (Over.homMk cosimplicialInclusion rfl :
    Over.mk (cosimplicialInclusion ≫ X) ⟶ Over.mk X) (constantArrow k)
  have hr : r.app _ (s (ULift.up 0)) = r.app _ (s (ULift.up 1)) :=
    Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f =>
      ConcreteCategory.hom_ext _ _ fun x => Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl))
  let e : ∀ a, Edge (s a) ((r ≫ G).app _ (s a)) := fun a =>
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const (s a)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ η))
      ((δ_one_component η (s a)).trans (by rw [η₀]; rfl))
      ((δ_zero_component η (s a)).trans (by rw [η₁]))
  have he : IsInvertibleEdge (e (ULift.up 0)) := by
    refine isInvertibleEdge_of_edge_eq ?_ (hη (s (ULift.up 0)))
    rfl
  obtain ⟨b, -, ⟨c⟩, -⟩ := he
  let e₁ : Edge (s (ULift.up 1)) ((r ≫ G).app _ (s (ULift.up 0))) :=
    (e (ULift.up 1)).ofEq rfl (congrArg (G.app _) hr.symm)
  let st : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj WithInitial.star)
  have le_of_edge : ∀ {a a' : P _⦋0⦌}, Edge a a' →
      nerveEquiv (a.1.app (op ⦋0⦌) (𝟙 _) st) ≤
        (nerveEquiv (a'.1.app (op ⦋0⦌) (𝟙 _) st) : ULift.{u + 1} (Fin 2)) := by
    intro a a' c
    let Y := (constantArrow k).left
    let z : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}) _⦋1⦌ :=
      (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}).map
        (SimplexCategory.σ (0 : Fin 1)).op st
    let d : (nerve (ULift.{u + 1} (Fin 2)) : SSet.{u + 1}) _⦋1⦌ := c.edge.1.app (op ⦋1⦌) (𝟙 _) z
    have hv : ∀ (i : Fin 2) (v : P _⦋0⦌), P.δ i c.edge = v →
        (nerve (ULift.{u + 1} (Fin 2)) : SSet.{u + 1}).δ i d =
          v.1.app (op ⦋0⦌) (𝟙 _) st := by
      rintro i v rfl
      refine ((ConcreteCategory.congr_hom
        (c.edge.1.naturality (SimplexCategory.δ i).op (𝟙 (op ⦋1⦌))) z).symm.trans ?_)
      have hz : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}).map
          (SimplexCategory.δ i).op z = st := by
        rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
          Functor.map_id_apply]
      exact congrArg (c.edge.1.app (op ⦋0⦌) _) hz
    exact leOfHom (nerve.homEquiv (Edge.mk (X := nerve (ULift.{u + 1} (Fin 2))) d
      (hv 1 a c.src_eq) (hv 0 a' c.tgt_eq)))
  have h₀ := (le_of_edge e₁).trans (le_of_edge b)
  exact absurd (show (1 : Fin 2) ≤ 0 from h₀) (by decide)

/-- The left fibration of the animated algebras with zero components is a derived stack. -/
theorem isDerivedStack_empty : IsDerivedStack (zeroLocus k) :=
  isDerivedStack_zeroLocus

/-- The empty derived stack has no point over a nonzero ground ring. -/
theorem isEmpty_points_empty_ground [Nontrivial k] :
    IsEmpty (Over.mk (SSet.const (ground k) : Δ[0] ⟶ animatedAlgebras k) ⟶ zeroLocus k) :=
  ⟨fun φ => by
    obtain ⟨e⟩ := nonempty_piZero_ofAlgebraFunctor_equiv (CommAlgCat.of k k)
    have h := subsingleton_piZero_of_hom φ (stdSimplex.obj₀Equiv.symm 0)
    have h₀ : (Over.mk (SSet.const (ground k) : Δ[0] ⟶ animatedAlgebras k)).hom.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = ground k :=
      SSet.const_app_vertex (ground k) _
    have h' : Subsingleton ((animatedAlgebras.piZeroChain (ground k)).obj (0 : Fin 1)) := h₀ ▸ h
    exact not_subsingleton k (e.subsingleton_congr.1 h')⟩

/-- The open affine `Spec k[1/c]` of `Spec k` is a derived stack. -/
theorem isDerivedStack_basicOpen (c : k) : IsDerivedStack (invertingLocus c).obj :=
  isDerivedStack_invertingLocus c

/-- It has a point over an algebra exactly when `c` is a unit there, as `Spec k[1/c]` has. -/
theorem nonempty_points_basicOpen_iff (c : k) (R : CommAlgCat.{u} k) :
    Nonempty (Over.mk (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (algebraNerveVertex R)) : Δ[0] ⟶ animatedAlgebras k) ⟶ (invertingLocus c).obj) ↔
      IsUnit (algebraMap k R c) :=
  nonempty_hom_invertingLocus_iff c R

/-- Every affine prestack is a derived stack, over a `ℚ`-algebra where semifree dg algebras model
animated algebras. -/
theorem isDerivedStack_affine [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) : IsDerivedStack (Prestack.Spec A).1 :=
  Prestack.isDerivedStack_spec hT A

/-- The points of a scheme over `k` on the components of animated algebras form a derived stack. -/
theorem isDerivedStack_schemePoints
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) :
    IsDerivedStack (nerveElements (animatedAlgebras.piZero k) (largeSchemePoints X)) :=
  isDerivedStack_nerveElements_schemePoints X (areNaturallyEquivalent_refl _)

/-- The closed affine `Spec (k ⧸ c)` of `Spec k`, whose points are the algebras in which `c` is
zero, is a derived stack. -/
theorem isDerivedStack_closedAffine (c : k) : IsDerivedStack (vanishingLocus c).obj :=
  ⟨(vanishingLocus c).property,
    FurtherTheory.AlgebraLocus.preservesFiniteProductsOfPoints fun n R S g hg h =>
      hg.1 (funext fun i => by simp only [AlgHom.commutes, h i, map_zero]),
    FurtherTheory.AlgebraLocus.hasEtaleDescent fun R S f _ hf h =>
      RingHom.FaithfullyFlat.injective hf (by
        simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, map_zero] using h)⟩

/-- The product of a finite family of algebras, with its projections, is a product diagram of
animated algebras. -/
theorem isProductDiagram_algebras {n : ℕ} (B : Fin n → CommAlgCat.{u} k) :
    IsProductDiagram
      (FurtherTheory.AlgebraLocus.algebraProduct B ≫ animatedAlgebras.ofAlgebraFunctor k) :=
  FurtherTheory.AlgebraLocus.isProductDiagram_algebraProduct B

/-- The prestack of the algebras in which `2` is zero or a unit. -/
abbrev twoZeroOrUnit : Prestack ℤ :=
  algebraLocus (fun R => algebraMap ℤ R 2 = 0 ∨ IsUnit (algebraMap ℤ R 2)) fun R S g h => by
    rw [← g.hom.commutes]
    exact h.imp (fun h => by rw [h, map_zero]) fun h => h.map g.hom

/-- It does not take binary products to products: it has a point over `ℤ/2` and over `ℤ/3` and
none over their product. -/
theorem not_preservesFiniteProductsOfPoints_twoZeroOrUnit :
    ¬ PreservesFiniteProductsOfPoints twoZeroOrUnit.obj := fun h => by
  let B : Fin 2 → CommAlgCat.{0} ℤ := ![CommAlgCat.of ℤ (ZMod 2), CommAlgCat.of ℤ (ZMod 3)]
  have hB : ∀ i, algebraMap ℤ (B i) 2 = 0 ∨ IsUnit (algebraMap ℤ (B i) 2) := by
    intro i
    fin_cases i
    · exact Or.inl (by decide : ((2 : ℤ) : ZMod 2) = 0)
    · exact Or.inr (IsUnit.of_mul_eq_one (2 : ZMod 3) (by decide : ((2 : ℤ) : ZMod 3) * 2 = 1))
  rcases FurtherTheory.AlgebraLocus.property_pi_of_preservesFiniteProductsOfPoints h B hB with
    h₀ | h₁
  · exact absurd (congrFun h₀ 1) (by decide : ((2 : ℤ) : ZMod 3) ≠ 0)
  · have h₂ : IsUnit ((2 : ℤ) : ZMod 2) := h₁.map (Pi.evalRingHom (fun i => B i) 0)
    exact absurd h₂ (by decide)

/-- It is no derived stack. -/
theorem not_isDerivedStack_twoZeroOrUnit : ¬ IsDerivedStack twoZeroOrUnit.obj :=
  fun h => not_preservesFiniteProductsOfPoints_twoZeroOrUnit h.2.1

/-- Restriction of the points over a product cone to the points over the factors. -/
abbrev restrictToFactors {n : ℕ} (F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k)
    (Y : Over (animatedAlgebras k)) :=
  overSHomPrecomp (Over.homMk (nerveMap WithTerminal.incl.op) rfl :
    Over.mk (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op ≫ F) ⟶
      Over.mk F) Y

/-- If finite products are preserved, every family of points over the factors is, up to an edge,
the restriction of a point over the product. -/
theorem exists_extension_of_preservesFiniteProductsOfPoints {Y : Over (animatedAlgebras k)}
    (h : PreservesFiniteProductsOfPoints Y) {n : ℕ}
    {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k} (hF : IsProductDiagram F)
    (σ : (overSHom (Over.mk (nerveMap
      (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op ≫ F)) Y) _⦋0⦌) :
    ∃ a, Nonempty (Edge ((restrictToFactors F Y).app _ a) σ) := by
  obtain ⟨-, -, G, -, η, η₀, η₁, -⟩ := h n F hF
  exact ⟨G.app _ σ, ⟨Edge.mk (SSet.yonedaEquiv (lift (SSet.const σ) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ η))
    ((δ_one_component η σ).trans (by rw [η₀]; rfl))
    ((δ_zero_component η σ).trans (by rw [η₁]; rfl))⟩⟩

/-- If finite products are preserved, two points over a product with the same restrictions to the
factors have edges to a common point. -/
theorem exists_edges_of_restrict_eq {Y : Over (animatedAlgebras k)}
    (h : PreservesFiniteProductsOfPoints Y) {n : ℕ}
    {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k} (hF : IsProductDiagram F)
    (a b : (overSHom (Over.mk F) Y) _⦋0⦌)
    (hab : (restrictToFactors F Y).app _ a = (restrictToFactors F Y).app _ b) :
    ∃ c, Nonempty (Edge a c) ∧ Nonempty (Edge b c) := by
  obtain ⟨-, -, G, ⟨η, η₀, η₁, -⟩, -⟩ := h n F hF
  have e : ∀ x, Nonempty (Edge x ((restrictToFactors F Y ≫ G).app _ x)) := fun x =>
    ⟨Edge.mk (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ η))
      ((δ_one_component η x).trans (by rw [η₀]; rfl))
      ((δ_zero_component η x).trans (by rw [η₁]))⟩
  refine ⟨(restrictToFactors F Y ≫ G).app _ a, e a, ?_⟩
  obtain ⟨d⟩ := e b
  exact ⟨d.ofEq rfl (congrArg (G.app _) hab.symm)⟩

/-- The constant prestack with two points does not preserve the empty product: over the final
algebra its two points restrict to the same empty family and are joined to no common point. -/
theorem not_preservesFiniteProductsOfPoints_twoPoint :
    ¬ PreservesFiniteProductsOfPoints (twoPointPrestack k).obj := fun h => by
  obtain ⟨Z, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
  let T : Over (animatedAlgebras k) :=
    Over.mk (SSet.const Z : nerve (ProductShape.{u} 0)ᵒᵖ ⟶ animatedAlgebras k)
  let P := overSHom T (twoPointPrestack k).obj
  let s : Bool → P _⦋0⦌ := fun b =>
    overSHomOfMap (fst _ _ ≫ lift (SSet.const Z)
        (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up b)))))
      ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) (lift_fst _ _)))
  obtain ⟨c, ⟨e₀⟩, ⟨e₁⟩⟩ := exists_edges_of_restrict_eq h (isProductDiagram_zero hZ)
    (s false) (s true) (Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f =>
      ConcreteCategory.hom_ext _ _ fun x => isEmptyElim ((x.obj 0).unop.as.down))))
  let st : (nerve (ProductShape.{u} 0)ᵒᵖ : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} 0))
  let label : P _⦋0⦌ → Bool := fun a =>
    (nerveEquiv (a.1.app (op ⦋0⦌) (𝟙 _) st).2 : Discrete (ULift.{u + 1} Bool)).as.down
  have hlabel : ∀ {a a' : P _⦋0⦌}, Edge a a' → label a = label a' := by
    intro a a' e
    let z := (nerve (ProductShape.{u} 0)ᵒᵖ : SSet.{u + 1}).map
      (SimplexCategory.σ (0 : Fin 1)).op st
    let d : (twoPointPrestack k).obj.left _⦋1⦌ := e.edge.1.app (op ⦋1⦌) (𝟙 _) z
    have hv : ∀ (i : Fin 2) (v : P _⦋0⦌), P.δ i e.edge = v →
        (nerve (Discrete (ULift.{u + 1} Bool)) : SSet.{u + 1}).δ i d.2 =
          (v.1.app (op ⦋0⦌) (𝟙 _) st).2 := by
      rintro i v rfl
      have hz : (nerve (ProductShape.{u} 0)ᵒᵖ : SSet.{u + 1}).map
          (SimplexCategory.δ i).op z = st := by
        rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
          Functor.map_id_apply]
      refine congrArg Prod.snd ((ConcreteCategory.congr_hom
        (e.edge.1.naturality (SimplexCategory.δ i).op (𝟙 (op ⦋1⦌))) z).symm.trans ?_)
      exact congrArg (e.edge.1.app (op ⦋0⦌) _) hz
    exact congrArg ULift.down (Discrete.eq_of_hom (nerve.homEquiv
      (Edge.mk (X := nerve (Discrete (ULift.{u + 1} Bool))) d.2
        (hv 1 a e.src_eq) (hv 0 a' e.tgt_eq))))
  have h₀ : label (s false) = false := rfl
  have h₁ : label (s true) = true := rfl
  exact Bool.false_ne_true (h₀ ▸ h₁ ▸ (hlabel e₀).trans (hlabel e₁).symm)

/-- The constant prestack with two points is no derived stack. -/
theorem not_isDerivedStack_twoPoint : ¬ IsDerivedStack (twoPointPrestack k).obj :=
  fun h => not_preservesFiniteProductsOfPoints_twoPoint h.2.1

/-- The prestack of the real algebras in which `-1` is a square. -/
abbrev negOneSquare : Prestack ℝ :=
  algebraLocus (fun R => ∃ x : R, x * x = -1) fun R S g ⟨x, hx⟩ =>
    ⟨g.hom x, by rw [← map_mul, hx, map_neg, map_one]⟩

/-- It takes finite products to products, the empty one included. -/
theorem preservesFiniteProductsOfPoints_negOneSquare :
    PreservesFiniteProductsOfPoints negOneSquare.obj :=
  FurtherTheory.AlgebraLocus.preservesFiniteProductsOfPoints fun n R S g hg h => by
    choose x hx using h
    obtain ⟨r, hr⟩ := hg.2 x
    exact ⟨r, hg.1 (funext fun i => by
      simp only [map_mul, map_neg, map_one, show (g i).hom r = x i from congrFun hr i, hx i])⟩

/-- It has a point over `ℂ` and none over `ℝ`, and `ℝ ⟶ ℂ` is an étale faithfully flat covering,
so it has no étale descent. -/
theorem not_hasEtaleDescent_negOneSquare : ¬ HasEtaleDescent negOneSquare.obj := fun h => by
  have : Algebra.FormallyEtale ℝ ℂ := (Algebra.FormallyEtale.iff_isSeparable ℝ ℂ).2 inferInstance
  have : Algebra.FinitePresentation ℝ ℂ :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.Etale ℝ ℂ := {}
  obtain ⟨x, hx⟩ := FurtherTheory.AlgebraLocus.property_of_hasEtaleDescent
    h (S := CommAlgCat.of ℝ ℂ) (CommAlgCat.ofHom (Algebra.ofId ℝ ℂ))
    (RingHom.etale_algebraMap.2 this)
    (RingHom.faithfullyFlat_algebraMap_iff.2 (inferInstanceAs (Module.FaithfullyFlat ℝ ℂ)))
    ⟨Complex.I, Complex.I_mul_I⟩
  exact absurd (hx.symm ▸ mul_self_nonneg (x : ℝ) : (0 : ℝ) ≤ -1) (by norm_num)

/-- It is no derived stack, though it is a prestack that takes finite products to products. -/
theorem not_isDerivedStack_negOneSquare : ¬ IsDerivedStack negOneSquare.obj :=
  fun h => not_hasEtaleDescent_negOneSquare h.2.2

/-- The prestack of the algebras in which the element `c` of the ground ring has zero absolute
differential. -/
abbrev zeroDifferential (c : k) : Prestack k :=
  algebraLocus (fun R => KaehlerDifferential.D ℤ R (algebraMap k R c) = 0) fun R S g h => by
    rw [← g.hom.commutes]
    exact FurtherTheory.ZeroDifferential.map_eq_zero g.hom.toRingHom h

/-- It is a derived stack. -/
theorem isDerivedStack_zeroDifferential (c : k) : IsDerivedStack (zeroDifferential c).obj :=
  ⟨(zeroDifferential c).property,
    FurtherTheory.AlgebraLocus.preservesFiniteProductsOfPoints fun _ _ _ g hg h =>
      FurtherTheory.ZeroDifferential.eq_zero_of_bijective (fun i => (g i).hom.toRingHom) hg
        fun i => (congrArg _ ((g i).hom.commutes c)).trans (h i),
    FurtherTheory.AlgebraLocus.hasEtaleDescent fun _ _ f he hf h =>
      FurtherTheory.ZeroDifferential.eq_zero_of_etale he hf
        ((congrArg _ (f.hom.commutes c)).trans h)⟩

/-- A derived stack need not have descent along faithfully flat maps that are not étale: for the
element `t` of `𝔽₂[t]`, the differential of `t` becomes zero when a square root is adjoined. -/
theorem exists_isDerivedStack_without_flat_descent :
    ∃ Y : Prestack (Polynomial (ZMod 2)), IsDerivedStack Y.obj ∧
      ∃ (A B : (animatedAlgebras (Polynomial (ZMod 2))) _⦋0⦌) (f : Edge A B)
        (X : nerve (AsSmall.{1} AugmentedSimplexCategory) ⟶ animatedAlgebras (Polynomial (ZMod 2))),
        animatedAlgebras.IsFaithfullyFlat f.edge ∧ IsAugmentedCechConerve f X ∧
          ¬ IsLocalAlong (Over.homMk cosimplicialInclusion rfl :
            Over.mk (cosimplicialInclusion ≫ X) ⟶ Over.mk X) Y.obj := by
  let f : CommAlgCat.of (Polynomial (ZMod 2)) (Polynomial (ZMod 2)) ⟶
      CommAlgCat.of _ FurtherTheory.ZeroDifferential.SquareRoot :=
    CommAlgCat.ofHom (Algebra.ofId _ _)
  obtain ⟨X, hX⟩ := FurtherTheory.AlgebraLocus.exists_isAugmentedCechConerve f
  refine ⟨zeroDifferential Polynomial.X, isDerivedStack_zeroDifferential _, _, _, discreteEdge f, X,
    isFaithfullyFlat_ofAlgebra f (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance), hX,
    fun h => ?_⟩
  exact FurtherTheory.ZeroDifferential.X_ne_zero
    (FurtherTheory.AlgebraLocus.property_of_isLocalAlong hX h
      FurtherTheory.ZeroDifferential.squareRoot_eq_zero)

/-- A simplicial subset of the base, be it a left fibration or not, is local along a map as soon as
the maps into it extend. -/
theorem isLocalAlong_of_extends {B : SSet.{u}} {T T' W : Over B} [Mono W.hom] (g : T ⟶ T')
    (h : (T ⟶ W) → Nonempty (T' ⟶ W)) : IsLocalAlong g W := by
  have hs (S : Over B) (n : SimplexCategoryᵒᵖ) : Subsingleton ((overSHom S W).obj n) :=
    subsingleton_overSHom_of_mono n
  have : ∀ n, IsIso ((overSHomPrecomp g W).app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨fun a b _ => (hs T' n).elim a b, fun σ => by
      obtain ⟨ψ⟩ := h (overHomOfSimplex σ)
      exact ⟨⟨⟨fun m _ => ψ.left.app m, fun φ _ => ψ.left.naturality φ⟩,
        fun m _ => congr_app (Over.w ψ) m⟩, (hs T n).elim _ _⟩⟩
  have : IsIso (overSHomPrecomp g W) := NatIso.isIso_of_isIso_app _
  have : Quasicategory (overSHom T' W) := ⟨fun n i σ₀ _ _ =>
    ⟨yonedaEquiv.symm (σ₀.app _ (horn.const n i 0 (op ⦋n + 2⦌))),
      NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun _ => (hs T' m).elim _ _)⟩⟩
  exact InfinityCat.isEquivalence_of_isIso _

/-- The animated `ℤ`-algebras that are zero or in which `2` is not zero, with all simplices
between them. -/
abbrev twoNonzero : Over (animatedAlgebras ℤ) :=
  Over.mk (InfinityCat.fullSubcomplex (animatedAlgebras ℤ)
    (algebraLocusSet fun R => algebraMap ℤ R 2 = 0 → Subsingleton R)).ι

/-- They are local along a map along which the zero algebras are, if every new vertex of its
target has edges to all the old ones. -/
theorem isLocalAlong_twoNonzero {T T' : Over (animatedAlgebras ℤ)} (g : T ⟶ T')
    (hg : IsLocalAlong g (zeroLocus ℤ))
    (hv : ∀ v : T'.left _⦋0⦌, (∃ w, g.left.app _ w = v) ∨ ∀ w, Nonempty (Edge v (g.left.app _ w))) :
    IsLocalAlong g twoNonzero := by
  have : Mono twoNonzero.hom := inferInstanceAs (Mono (Subfunctor.ι _))
  refine isLocalAlong_of_extends g fun φ => ⟨Over.homMk (Subcomplex.lift T'.hom ?_)
    (Subcomplex.lift_ι _ _)⟩
  have hφ (w : T.left _⦋0⦌) : algebraMap ℤ (piZeroObj (T'.hom.app _ (g.left.app _ w))) 2 = 0 →
      Subsingleton (piZeroObj (T'.hom.app _ (g.left.app _ w))) := by
    have e : T'.hom.app _ (g.left.app _ w) = twoNonzero.hom.app _ (φ.left.app _ w) :=
      congrArg (fun ψ : T.left ⟶ animatedAlgebras ℤ => ψ.app _ w) ((Over.w g).trans (Over.w φ).symm)
    rw [e]
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (φ.left.app (op ⦋0⦌) w).2
  rintro d _ ⟨x, rfl⟩ v
  rw [← NatTrans.naturality_apply]
  rcases hv (T'.left.map v.op x) with ⟨w, hw⟩ | hw
  · rw [← hw]
    exact hφ w
  intro h2
  have hT : Nonempty (T ⟶ zeroLocus ℤ) := nonempty_hom_zeroLocus fun w => by
    rw [← Over.w g]
    obtain ⟨e⟩ := hw w
    obtain ⟨f⟩ := nonempty_hom_piZero (e.map T'.hom)
    refine hφ w ?_
    rw [← f.hom.commutes]
    exact (congrArg f.hom h2).trans (map_zero f.hom)
  obtain ⟨ψ⟩ := hT
  obtain ⟨-, -, G, -⟩ := hg
  exact subsingleton_piZero_of_hom (overHomOfSimplex (G.app (op ⦋0⦌)
    (overSHomOfMap (fst _ _ ≫ ψ.left) (by rw [Category.assoc, Over.w])))) _

/-- **A derived stack is a prestack**: the algebras that are zero or in which `2` is not zero satisfy
both conditions on points, but a point over `ℤ` does not map on to `ℤ/2`. -/
theorem not_isDerivedStack_twoNonzero :
    PreservesFiniteProductsOfPoints twoNonzero ∧ HasEtaleDescent twoNonzero ∧
      ¬ IsDerivedStack twoNonzero := by
  refine ⟨fun n F hF => isLocalAlong_twoNonzero _ (isDerivedStack_zeroLocus.2.1 n F hF) fun v => ?_,
    fun A B f he hf X hX => isLocalAlong_twoNonzero _ (isDerivedStack_zeroLocus.2.2 A B f he hf X hX)
      fun v => ?_, fun h => ?_⟩
  · obtain ⟨⟨a⟩, rfl⟩ := nerveEquiv.symm.surjective v
    obtain i | _ := a
    · exact Or.inl ⟨nerveEquiv.symm (op i), ComposableArrows.ext₀ rfl⟩
    · refine Or.inr fun w => ?_
      obtain ⟨⟨i⟩, rfl⟩ := nerveEquiv.symm.surjective w
      exact ⟨(nerve.edgeMk (WithTerminal.starTerminal.from (WithTerminal.incl.obj i)).op).ofEq rfl
        (ComposableArrows.ext₀ rfl)⟩
  · obtain ⟨⟨a⟩, rfl⟩ := nerveEquiv.symm.surjective v
    obtain n | _ := a
    · exact Or.inl ⟨nerveEquiv.symm (AsSmall.up.obj n), ComposableArrows.ext₀ rfl⟩
    · refine Or.inr fun w => ?_
      obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective w
      exact ⟨(nerve.edgeMk (AsSmall.up.map
        (WithInitial.starInitial.to (WithInitial.of n)))).ofEq rfl (ComposableArrows.ext₀ rfl)⟩
  · have key : ∀ {R S : CommAlgCat.{0} ℤ}, (R ≅ S) → (algebraMap ℤ R 2 = 0 → Subsingleton R) →
        algebraMap ℤ S 2 = 0 → Subsingleton S := fun {R S} e h h2 => by
      have := h (by rw [← e.inv.hom.commutes, h2, map_zero])
      exact subsingleton_of_zero_eq_one (by
        rw [← map_zero e.hom.hom, ← map_one e.hom.hom, Subsingleton.elim (0 : R) 1])
    let x : twoNonzero.left _⦋0⦌ := ⟨ground ℤ, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
      (key (piZeroOfAlgebraIso _).symm fun h => absurd h (by decide : (2 : ℤ) ≠ 0))⟩
    obtain ⟨y, -, hy, -⟩ := h.1.exists_edge_lift x
      (discreteEdge (CommAlgCat.ofHom (Algebra.ofId ℤ (ZMod 2))))
    have hy' := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.2
    have hy₂ : y.1 = _ := hy
    rw [hy₂] at hy'
    exact not_subsingleton (ZMod 2) (key (piZeroOfAlgebraIso _) hy' (by decide : (2 : ZMod 2) = 0))

end

end DerivedGeometry.DerivedStackSanity
