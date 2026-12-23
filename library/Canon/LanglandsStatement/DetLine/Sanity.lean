import Canon.ClassicalLanglands.BorelTorus.Nilradical.Sanity
import Canon.LanglandsStatement.DetLine
import Canon.Lemmas.LanglandsTheory.DetRatio.DetCohomologyLine
import Canon.Lemmas.LanglandsStatement.DetLine.Automorphism
import Canon.Lemmas.LanglandsStatement.DetLine.CurvePoint
import Canon.Lemmas.LanglandsStatement.DetLine.Existence
import Canon.Lemmas.LanglandsStatement.DetLine.GLTwo
import Canon.Lemmas.LanglandsStatement.DetLine.Point
import Canon.Lemmas.LanglandsStatement.DetLine.Trivial
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Tests for the determinant line

* A line isomorphic to the determinant line is one, and two determinant lines are isomorphic.
* On the projective line, as on every smooth projective curve, there is one, for every group.
* Over the empty curve the trivial line is the determinant line, for every group.
* An automorphism of a bundle acts on the determinant line by its determinant on `H⁰` of the adjoint
  bundle divided by that on `H¹`.
* For a reductive group it is `D(n_F) ⊗ D(n⁻_F)` at the bundle that a bundle `F` of a maximal torus
  induces, a square given a square root of the canonical bundle, and trivial on `Bun_{N,F}`.
* At multiples of a point of the curve, of any genus, it is a power of the tangent line at the
  point, and the roots give the exponent.
* The determinant line of `GL₂` on the projective line has the expected values, and is not trivial.
* Scaling by two halves the determinant line of the affine motions over the point, so it is not
  trivial.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands

namespace LanglandsStatement.DetLineTests

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))}
  {L L' : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}

/-- A line isomorphic to the determinant line is the determinant line. -/
theorem isDetLine_of_iso (i : StackLine.Iso L L') (h : IsDetLine L) : IsDetLine L' := by
  obtain ⟨τ, hτ, hsmul, hmap⟩ := h
  refine ⟨fun a => (τ a).comp (i.app a).symm.toLinearMap.toAddMonoidHom,
    fun a => (hτ a).comp (i.app a).symm.bijective, fun a r x => ?_, fun {a b} φ x => ?_⟩
  · exact (congrArg (τ a) ((i.app a).symm.map_smul r x)).trans (hsmul a r _)
  · have e : (i.app b).symm (L'.map φ x) = L.map φ ((i.app a).symm x) := by
      refine (i.app b).injective (((i.app b).apply_symm_apply _).trans ?_)
      exact ((i.naturality φ _).trans (congrArg (L'.map φ) ((i.app a).apply_symm_apply x))).symm
    exact (congrArg (τ b) e).trans (hmap φ _)

/-- The determinant line is unique up to isomorphism. -/
theorem nonempty_iso_of_isDetLine (h : IsDetLine L) (h' : IsDetLine L') :
    Nonempty (StackLine.Iso L L') := by
  obtain ⟨τ, hτ, hsmul, hmap⟩ := h
  obtain ⟨τ', hτ', hsmul', hmap'⟩ := h'
  choose e he using fun a x => (hτ' a).2 (τ a x)
  let f (a) : L.module a →ₗ[_] L'.module a :=
    { toFun := e a
      map_add' := fun x y => (hτ' a).1 ((he a _).trans (((τ a).map_add x y).trans
        ((congrArg₂ (· + ·) (he a x).symm (he a y).symm).trans ((τ' a).map_add _ _).symm)))
      map_smul' := fun r x => (hτ' a).1
        ((he a _).trans ((hsmul a r x).trans
          ((congrArg (_ • ·) (he a x).symm).trans (hsmul' a r (e a x)).symm))) }
  have hf : ∀ a, Function.Bijective (f a) := fun a =>
    ⟨fun x y hxy => (hτ a).1 ((he a x).symm.trans ((congrArg (τ' a) hxy).trans (he a y))),
      fun y => by
        obtain ⟨x, hx⟩ := (hτ a).2 (τ' a y)
        exact ⟨x, (hτ' a).1 ((he a x).trans hx)⟩⟩
  refine ⟨{ app := fun a => LinearEquiv.ofBijective (f a) (hf a), naturality := ?_ }⟩
  intro a b φ x
  refine (hτ' b).1 ?_
  show τ' b (e b (L.map φ x)) = τ' b (L'.map φ (e a x))
  exact (he b _).trans ((hmap φ x).trans
    ((congrArg (fun z => ((Bun.detAdjoint H C).map (bunFamilyMap φ)).app ⊤
      (Scheme.Modules.pullbackSec _ ((Bun.detAdjoint H C).obj (bunFamily a)) ⊤ z))
        (he a x).symm).trans (hmap' φ (e a x)).symm))

/-- On every smooth projective curve there is a determinant line, for every group. -/
theorem exists_isDetLine_curve [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom] :
    ∃ L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))),
      IsDetLine L :=
  exists_isDetLine H C

/-- On a curve the determinant line is the line of the sections of `P ↦ D(g_P)`. -/
theorem nonempty_iso_detCohomologyLine [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom]
    (h : IsDetLine L) :
    Nonempty (StackLine.Iso L (LanglandsTheory.DetRatioTransfer.detCohomologyLine H C)) :=
  LanglandsTheory.DetRatioTransfer.nonempty_iso_detCohomologyLine h

/-- For a commutative group on a curve it is the trivial line. -/
theorem isDetLine_trivial_of_isCocomm [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom]
    [Coalgebra.IsCocomm k H] :
    IsDetLine (StackLine.trivial
      (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) :=
  LanglandsStatement.isDetLine_trivial_of_isCocomm

/-- Over a scheme that is neither a curve nor a point it is the trivial line. -/
theorem isDetLine_trivial_of_not_isCurveOrPoint (hC : ¬ DetCohomology.IsCurveOrPoint C.hom) :
    IsDetLine (StackLine.trivial
      (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) :=
  LanglandsStatement.isDetLine_trivial_of_not_isCurveOrPoint hC

/-- On a curve an automorphism of a bundle acts on the determinant line by its determinant on `H⁰`
of the adjoint bundle divided by that on `H¹`. -/
theorem adjointDet_smul_map_eq [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom] (h : IsDetLine L)
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (C ⊗ (algSpec (CommRingCat.of k)).obj (op (.of k k)))} (φ : bundlePoint P ⟶ bundlePoint P)
    (x : L.module (bundlePoint P)) :
    (show (bunStack C _).p.obj (bundlePoint P) from (adjointDet φ 1 : k)) • L.map φ x =
      (show (bunStack C _).p.obj (bundlePoint P) from (adjointDet φ 0 : k)) • x :=
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  LanglandsStatement.adjointDet_smul_map_eq h φ x

/-- The class of the module of a line at a point. -/
def moduleClass {X : DerivedGeometry.ClassicalPrestack k} (M : StackLine X) (a : X.obj) :
    CommRing.Pic (X.p.obj a) :=
  CommRing.Pic.mk _ (M.module a)

section Torus

open LanglandsTheory.BunPicard

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

section Reductive

open HopfAlgebra Scheme.Modules

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ)

/-- The inverse image of a line to the bundles of a maximal torus: at a bundle `F` of the torus it
is the line at the bundle that `F` induces. -/
def onTorusBundles (M : StackLine (bunStack C P.ambientGroup)) :
    StackLine (bunStack C P.torusGroup) :=
  M.pullback (bunStackMap C (algHomEquivSpec (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)))

variable [IsSmoothProjectiveCurve C.hom]

/-- The line `F ↦ D(V_F ⊗ M) ⊗ D(V ⊗ M)⁻¹` of a representation `V` of a maximal torus, twisted by a
vector bundle `M` on the curve. -/
def cohomologyLine (V : FDComod.{u, u} k (AddMonoidAlgebra k Λ)) (M : C.left.Modules)
    (hM : M.IsVectorBundle) : StackLine (bunStack C P.torusGroup) :=
  sectionsLine (Bun.isLineBundle_normalisedDet V hM)

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- For a reductive group the determinant line is the product of the lines of `n` and `n⁻` at the
bundles that bundles of a maximal torus induce, `n` and `n⁻` the Lie algebras of opposite unipotent
radicals. -/
theorem moduleClass_torus (hL : IsDetLine L) (F : (bunStack C P.torusGroup).obj) :
    moduleClass (onTorusBundles P L) F =
      moduleClass (cohomologyLine P P.radicalComodule _ (isInvertible_unit _).isVectorBundle) F *
        moduleClass (cohomologyLine P (FDComod.dual P.radicalComodule) _
          (isInvertible_unit _).isVectorBundle) F :=
  (mk_module_pullback _ L F).trans ((hL.mk_module_eq_mul hH P (toInducedAlong_proj _ _)
    (act_toInducedAlong _ _)).trans (congrArg₂ (· * ·) (mk_module_sectionsLine _ F).symm
      (mk_module_sectionsLine _ F).symm))

/-- It is the square of the line of `n` twisted by a square root `θ` of the canonical bundle. -/
theorem moduleClass_torus_eq_sq (hL : IsDetLine L) {θ : C.left.Modules}
    (hθ : IsLocallyFreeOfRank 1 θ) (hω : Nonempty (θ.tensorObj θ ≅ Scheme.canonicalBundle C.hom))
    (F : (bunStack C P.torusGroup).obj) : moduleClass (onTorusBundles P L) F =
      moduleClass (cohomologyLine P P.radicalComodule θ hθ.isVectorBundle) F ^ 2 :=
  (mk_module_pullback _ L F).trans ((hL.mk_module_eq_sq hH P (toInducedAlong_proj _ _)
    (act_toInducedAlong _ _) hθ hω).trans (congrArg (· ^ 2) (mk_module_sectionsLine _ F).symm))

/-- For a reductive group the determinant line is trivial at the bundles of `Bun_{N,F}`. -/
theorem moduleClass_eq_one {R : CommAlgCat.{u} k}
    {E : SchemeTorsor P.ambientGroup (C ⊗ (algSpec (CommRingCat.of k)).obj (op R))}
    {F : SchemeTorsor P.torusGroup C} {y : BorelTorus.BunFibreInduced P F}
    (hy : (BorelTorus.BunFibreInduced.toBunGroup P F).obj y = ⟨(algSpec (.of k)).obj (op R), E⟩)
    (hL : IsDetLine L) : moduleClass L ⟨R, E⟩ = 1 :=
  hL.mk_module_eq_one hH P hy

section Points

variable {R : CommAlgCat.{u} k} (x : (algSpec (CommRingCat.of k)).obj (op R) ⟶ C)

/-- The class of the tangent line at a point `x` of the curve over `R`. -/
def tangentClass : CommRing.Pic R :=
  (Scheme.LineClass.picEquiv (R := .of R) (Scheme.LineClass.along x
    (Scheme.LineClass.mk (Scheme.canonicalBundle C.hom) (isInvertible_canonicalBundle C.hom))))⁻¹

/-- The class of the line bundle `O(x)`, the dual of the ideal of the graph of `x`. -/
def pointClass : (C ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left.LineClass :=
  (Scheme.LineClass.mk _ (DetCohomology.isInvertible_idealModule_section (f := C.hom)
    (i := (lift x (𝟙 _)).left) (congrArg CommaMorphism.left (lift_snd x (𝟙 _)))))⁻¹

/-- `F` is the torus bundle `O(x)^l`: its line bundle of each character `χ` is `O(l(χ) x)`. -/
def IsMultiple (l : Λ →+ ℤ)
    (F : SchemeTorsor P.torusGroup (C ⊗ (algSpec (CommRingCat.of k)).obj (op R))) : Prop :=
  ∀ χ : Λ, ∃ hM, Scheme.LineClass.mk (F.associatedBundle (FDComod.character k χ)) hM =
    pointClass x ^ l χ

/-- For a reductive group on a curve of any genus, at the bundle that the torus bundle `O(x)^l`
induces, the determinant line is the power of the tangent line at `x` with exponent the sum of the
squares `l(α)²` for the positive roots `α`.  There is such a torus bundle. -/
theorem moduleClass_multiple (hL : IsDetLine L) (l : Λ →+ ℤ) :
    (∃ F, IsMultiple P x l F) ∧ ∀ F, IsMultiple P x l F →
      moduleClass (onTorusBundles P L) ⟨R, F⟩ =
        tangentClass x ^ ∑ᶠ α ∈ P.positiveRoots, l α ^ 2 := by
  refine ⟨exists_torusBundle (pointClass x) l, fun F hF ↦ ?_⟩
  obtain ⟨b, hb⟩ := RadicalComoduleSanity.exists_basis_radicalComodule P hH
  have := P.finite_positiveRoots.fintype
  have hx := congrArg CommaMorphism.left (lift_snd x (𝟙 _))
  have h := torusDet_mul_dual (V := P.radicalComodule) (w := ((↑) : P.positiveRoots → Λ)) hx
    (fun χ ↦ (hF χ).imp fun _ e ↦ e.trans (inv_zpow' _ _)) b hb
  refine (moduleClass_torus P hH hL ⟨R, F⟩).trans ((congrArg₂ (· * ·) (mk_module_sectionsLine _ _)
    (mk_module_sectionsLine _ _)).trans ((map_mul Scheme.LineClass.picEquiv _ _).symm.trans
      ((congrArg Scheme.LineClass.picEquiv h).trans ?_)))
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  refine (map_zpow _ _ _).trans ((inv_zpow' _ _).symm.trans (congrArg (·⁻¹ ^ _) ?_))
  exact congrArg Scheme.LineClass.picEquiv ((pullback_idealModule hx).trans (congrArg
    (Scheme.LineClass.pullback · _) (congrArg CommaMorphism.left (lift_fst x (𝟙 _)))))

end Points

end Reductive

section GLTwo

open HopfAlgebra.GLTwoBorelTorus Limits Scheme

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom

variable {k : Type} [Field k] [IsAlgClosed k]

/-- The root line bundle of a torus bundle of `GL₂` on the projective line is `N ⊠ O(n)`, where
`O(-1)` is the ideal of a point. -/
def HasRootLine {y : Spec (.of k) ⟶ (projectiveLine k).left}
    (hy : y ≫ (projectiveLine k).hom = 𝟙 _) {R : CommAlgCat.{0} k}
    (F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k ⊗ (algSpec (.of k)).obj (.op R)))
    (N : CommRing.Pic R) (n : ℤ) : Prop :=
  ∃ hM, LineClass.mk (F.associatedBundle (glTwo k).radicalComodule) hM =
    LineClass.pullback (pullback.snd _ _) ((LineClass.picEquiv (R := .of R)).symm N) *
      LineClass.pullback (pullback.fst _ _)
        (LineClass.mk _ (DetCohomology.isInvertible_idealModule_point hy)) ^ (-n)

variable [CharZero k]

/-- For `GL₂` on the projective line the determinant line is `N²ⁿ` at every torus bundle whose root
line bundle is `N ⊠ O(n)`, and there is such a torus bundle. -/
theorem moduleClass_glTwo {y : Spec (.of k) ⟶ (projectiveLine k).left}
    (hy : y ≫ (projectiveLine k).hom = 𝟙 _) {R : CommAlgCat.{0} k} (N : CommRing.Pic R) (n : ℤ)
    {L : StackLine (bunStack (projectiveLine k) (glTwo k).ambientGroup)}
    (hL : IsDetLine (H := G k) L) :
    (∃ F, HasRootLine hy F N n) ∧ ∀ F, HasRootLine hy F N n →
      moduleClass (onTorusBundles (glTwo k) L) ⟨R, F⟩ = N ^ (2 * n) :=
  ⟨FurtherNotions.exists_rootLine _ n, fun F hF => (mk_module_pullback _ L ⟨R, F⟩).trans
    (hL.mk_module_glTwo hy hF (toInducedAlong_proj _ F) (act_toInducedAlong _ F))⟩

/-- For `GL₂` on the projective line the trivial line is not the determinant line. -/
theorem not_isDetLine_trivial_glTwo : ¬ IsDetLine (H := G k)
    (StackLine.trivial (bunStack (projectiveLine k) (glTwo k).ambientGroup)) :=
  LanglandsStatement.not_isDetLine_trivial_glTwo k

end GLTwo

end Torus

/-- Pulling back along the scaling `x ↦ 2 x`, whose adjoint action has determinant two, halves the
determinant line of the affine motions over the point. -/
theorem map_scalingAut_add {k : Type} [Field k] [CharZero k]
    {L : StackLine (bunStack (Bun.pointCurve k) (Bun.motions k))}
    (h : IsDetLine (H := HopfAlgebra.AffineMotions.CoordRing k) L)
    (x : L.module (Bun.pointBunPoint k)) :
    L.map (Bun.scalingAut k) x + L.map (Bun.scalingAut k) x = x := by
  obtain ⟨τ, hτ, -, hmap⟩ := h
  have h₁ (s) : Bun.detValue (H := HopfAlgebra.AffineMotions.CoordRing k)
      (bunFamilyMap (Bun.scalingAut k)) s + Bun.detValue (bunFamilyMap (Bun.scalingAut k)) s =
        Bun.detValue (bunFamilyMap (𝟙 _)) s := by
    have h := Bun.detValue_translate_add k s
    rwa [← Bun.scalingFamilyMap_eq, ← Bun.idFamilyMap_eq] at h
  have h₂ (φ : Bun.pointBunPoint k ⟶ Bun.pointBunPoint k) : τ _ (L.map φ x) =
      Bun.detValue (H := HopfAlgebra.AffineMotions.CoordRing k) (bunFamilyMap φ) (τ _ x) := hmap φ x
  refine (hτ _).1 ((map_add _ _ _).trans ?_)
  rw [h₂, h₁, ← h₂]
  exact congrArg _ (L.map_id _ x)

/-- For the affine motions over the point the trivial line is not the determinant line. -/
theorem not_isDetLine_trivial_affineMotions (k : Type) [Field k] [CharZero k] :
    ¬ IsDetLine (H := HopfAlgebra.AffineMotions.CoordRing k)
      (StackLine.trivial (bunStack (Bun.pointCurve k) (Bun.motions k))) := fun h =>
  one_ne_zero (α := k) (add_eq_left.1 (map_scalingAut_add h (1 : k)))

end LanglandsStatement.DetLineTests

end
