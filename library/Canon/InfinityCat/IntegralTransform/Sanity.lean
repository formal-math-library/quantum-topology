import Canon.InfinityCat.IntegralTransform
import Canon.InfinityCat.IntegralTransform.Witnesses.Values
import Canon.InfinityCat.LinearFunctors.Sanity
import Canon.Lemmas.FurtherTheory.IntegralTransform.ChainModel
import Canon.Lemmas.FurtherTheory.IntegralTransform.Existence
import Canon.Lemmas.FurtherTheory.IntegralTransform.Invariance
import Canon.Lemmas.FurtherTheory.IntegralTransform.OrderedPushPull
import Canon.Lemmas.FurtherTheory.IntegralTransform.TensorExistence
import Canon.Lemmas.FurtherTheory.InfinityCat.OrderedUnit
import Canon.Lemmas.FoundationalLemmas.GoodDelta.OrdinalProduct
import Canon.Lemmas.InfinityCat.Monadicity.Precomposition
import Canon.Lemmas.InfinityCat.RightAdjointValueExists
import Canon.Lemmas.InfinityCat.RightAdjointValueRetract
import Canon.Lemmas.LanglandsStatement.PointSheaves
import Canon.Models.FurtherTheory.QCAffine.Spectra
import Canon.Models.FurtherTheory.SimplicialModules.Pushforward
import Mathlib.Algebra.Order.PUnit

/-!
# Tests of integral transforms

Between monoidal infinity-categories there is a square for every object `b` of `B` and every kernel
`K`, and a transform is `(b, K) ↦ R (hB b ⊗ K)`, with `R` right adjoint to `hC`: pull back, multiply
by the kernel and push forward.  The transforms are the maps naturally equivalent to any one of
them, and there is one if `hC` has a right adjoint among linear functors.  So there is one between
the sheaves on the affine derived schemes of every correspondence.

A value of a right adjoint with its edge is a terminal object of the category of objects over
that value, so it is a value in the sense of `IsRightAdjointValueAt`.  Values are unique up to
isomorphism and invariant, all exist exactly when there is a right adjoint, and for a monotone map
they are the greatest elements below, which fixes the direction; the map of a nontrivial monoid
to the point has none.

In a monoid a square with object `x` and kernel `k` ends at `x * k`, so a transform multiplies by
the kernel from the right and a family that forgets the kernel is none.  To the point a nontrivial
monoid has no transform, for want of the right adjoint.  A map that does not keep a product
coCartesian is none of the four maps of a transform.

For monotone homomorphisms `f`, `g`, `hB` and `hC` of ordered monoids a transform sends `b` with the
kernel `k` to the greatest `c` with `hC c ≤ hB b * k`.  There is one for four different maps of
the integers, and none to the natural numbers, where `hC` has a left adjoint only.
-/

namespace InfinityCat.IntegralTransformSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

open MonoidNerve FurtherTheory.ModuleAlong leftModuleOfFunctor

open FurtherTheory.IntegralTransform (underlyingFunctor underlyingFunctor_ι)

/-! ### Between monoidal infinity-categories -/

section Monoidal

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E} {h : hC ≫ qE = qC}

variable (p qB qC qE f g) in
/-- Families of colimit-preserving functors from `B` to `C` that are linear over `A`, one for
every kernel, an object of `E`. -/
abbrev Families : Type _ :=
  (deltaUnderlying 1 qE : SSet.{u}) ⟶
    cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)

/-- The values in `C` of a family of functors at the objects of `B`, as tensored over `A`, and the
kernels. -/
noncomputable abbrev values (hg : g ≫ qC = p) (Φ : Families.{w} p qB qC qE f g) :
    (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qC : SSet.{u}) :=
  underlyingFunctor Φ ≫ fibreSource hg 0

/-- The values are the underlying objects of the functors applied. -/
theorem values_ι (hg : g ≫ qC = p) (Φ : Families.{w} p qB qC qE f g) :
    values hg Φ ≫ (deltaUnderlying 1 qC).ι = (tensoredUnderlying p _).ι ▷ _ ≫
      MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _) ≫ source qC g :=
  (Category.assoc _ _ _).trans ((congrArg (underlyingFunctor Φ ≫ ·) (fibreSource_ι hg 0)).trans
    ((reassoc_of% underlyingFunctor_ι Φ) (source qC g)))

/-- The images in `E` of the objects of `B`, as tensored over `A`. -/
noncomputable abbrev image (hf : f ≫ qB = p) (hhB : hB ≫ qE = qB) :
    (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⟶ (deltaUnderlying 1 qE : SSet.{u}) :=
  fibreSource hf 0 ≫ fibreMap hB hhB (NDelta.corolla 1)

/-- **A square for every object and kernel.**  If `E` is monoidal and `hB` a monoidal functor, the
data of a transform are trivially fibred over the pairs of an object of `B`, as tensored over `A`,
and a kernel. -/
theorem trivialFibrations_transformData_fst (hE : IsDeltaMonoidal 1 qE)
    (hhB : IsMonoidalFunctor qB qE hB) :
    trivialFibrations (pullback.fst _ _ : transformData qB f hB qE ⟶
      leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u})) :=
  FurtherTheory.IntegralTransform.trivialFibrations_transformData hE hhB

/-- The object and the kernel of the data of a transform. -/
noncomputable abbrev pairOf : transformData qB f hB qE ⟶
    leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) := pullback.fst _ _

/-- The vertex that the square of the data of a transform lies over. -/
noncomputable abbrev baseOf : transformData qB f hB qE ⟶ NDelta.{u} 1 :=
  pullback.snd _ _ ≫ transformSquares.output qE ≫ selfTensored.toBase qE

/-- **The push-forward is asked for everywhere.**  For every object and kernel there is a square
over `[0]`, where a transform has to give a value of the right adjoint. -/
theorem exists_transformData (hE : IsDeltaMonoidal 1 qE) (hf : f ≫ qB = p)
    (hhB : IsMonoidalFunctor qB qE hB)
    (b : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌)
    (K : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌) :
    ∃ z : transformData qB f hB qE _⦋0⦌,
      pairOf.app _ z = (b.1, K) ∧ baseOf.app _ z = NDelta.pt (fun _ => ⦋0⦌) := by
  obtain ⟨d, hd⟩ := FurtherTheory.IntegralTransform.exists_lift_transformData (f := f) hE hhB
    (SSet.yonedaEquiv.symm (b.1, K))
  have hz : pairOf.app _ (SSet.yonedaEquiv d) = (b.1, K) := by
    rw [← SSet.yonedaEquiv_comp, pairOf, hd]
    exact Equiv.apply_symm_apply _ _
  refine ⟨SSet.yonedaEquiv d, hz, ?_⟩
  have h := congrArg (fun φ => φ.app _ (SSet.yonedaEquiv d))
    (FurtherTheory.IntegralTransform.output_toBase (f := f) hf hhB.1)
  refine h.trans ?_
  rw [NatTrans.comp_app_apply, hz]
  exact (vertex_mem_fibre_iff _ _ _).1 b.2

/-- **The source's formula.**  For a monoidal product `T` of `E` and a right adjoint `R` of the
underlying functor of `hC`, a transform is `(b, K) ↦ R (hB b ⊗ K)`, naturally in `b` and `K`. -/
theorem areNaturallyEquivalent_pull_tensor_push [InnerFibration qC] [InnerFibration qE]
    {Φ : Families.{w} p qB qC qE f g} (hΦ : IsIntegralTransform p qB f g hB hC h Φ)
    {T : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})} (hT : IsMonoidalProduct qE T)
    {R : (⟨(deltaUnderlying 1 qE : SSet.{u}), quasicategory_fibre _ _⟩ : SSet.QCat.{u}) ⟶
      ⟨(deltaUnderlying 1 qC : SSet.{u}), quasicategory_fibre _ _⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap hC h (NDelta.corolla 1))) R) :
    AreNaturallyEquivalent (values hΦ.2.1.1 Φ) (image hΦ.1.1 hΦ.2.2.1.1 ▷ _ ≫ T ≫ R.hom) := by
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 qC : SSet.{u}) := quasicategory_fibre _ _
  exact FurtherTheory.IntegralTransform.areNaturallyEquivalent_formula hΦ hT
    (fibreSource_ι hΦ.1.1 0) (fibreSource_ι hΦ.2.1.1 0) adj

/-- **Values of the right adjoint.**  Every value of a transform, at an object and a kernel, is a
value of a right adjoint of `hC`, with some edge. -/
theorem exists_isRightAdjointValue_values (hE : IsDeltaMonoidal 1 qE)
    {Φ : Families.{w} p qB qC qE f g} (hΦ : IsIntegralTransform p qB f g hB hC h Φ)
    (b : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌)
    (K : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌) :
    ∃ e, IsRightAdjointValue hC h ((values hΦ.2.1.1 Φ).app _ (b, K)).1 e := by
  obtain ⟨hf, hg, hhB, -, -, ε, -, -, -, hv⟩ := id hΦ
  obtain ⟨z, hz, hz'⟩ := exists_transformData (f := f) hE hf.1 hhB b K
  have h₁ := hv z hz'
  rw [hz] at h₁
  have h₂ := congrArg (fun φ => φ.app (op ⦋0⦌) (b, K)) (values_ι hg.1 Φ)
  exact ⟨_, (congrArg (IsRightAdjointValue hC h · _) h₂).mpr h₁⟩

/-- **Uniqueness and invariance.**  Given one transform, the others are the maps to the linear
functors that are naturally equivalent to it. -/
theorem isIntegralTransform_iff_areNaturallyEquivalent (hA : IsDeltaMonoidal 1 p)
    (hB' : IsDeltaMonoidal 1 qB) (hC' : IsDeltaMonoidal 1 qC) (hE : IsDeltaMonoidal 1 qE)
    {Φ Φ' : Families.{w} p qB qC qE f g} (hΦ : IsIntegralTransform p qB f g hB hC h Φ) :
    IsIntegralTransform p qB f g hB hC h Φ' ↔ AreNaturallyEquivalent Φ' Φ :=
  FurtherTheory.IntegralTransform.isIntegralTransform_iff_areNaturallyEquivalent hA
    hB'.isCoCartesianFibration hC' hE hΦ

/-- The functor that `hC` induces between infinity-categories tensored over `A` has a right adjoint
among linear functors, as the projection formula provides, that preserves small colimits. -/
def HasLinearRightAdjoint (p : A ⟶ NDelta.{u} 1) (qC : C ⟶ NDelta.{u} 1) (qE : E ⟶ NDelta.{u} 1)
    (g : A ⟶ C) (hC : C ⟶ E) : Prop :=
  ∃ (hM : Quasicategory (leftModuleOfFunctor qC g))
    (hN : Quasicategory (leftModuleOfFunctor qE (g ≫ hC)))
    (φ : (⟨_, hM⟩ : SSet.QCat.{u}) ⟶ ⟨_, hN⟩) (R : (⟨_, hN⟩ : SSet.QCat.{u}) ⟶ ⟨_, hM⟩)
    (adj : InfinityCat.Adjunction φ R)
    (hadj : IsLinearAdjunction p (toAlgebra qC g) (toAlgebra qE (g ≫ hC)) adj),
    φ.hom ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC ∧
      SSet.PreservesSmallColimits.{w} hadj.2.1.underlying

/-- Every functor `b ↦ hB b ⊗ K` preserves small colimits. -/
def TensorPreservesColimits (hhB : hB ≫ qE = qB) : Prop :=
  ∀ T, IsMonoidalProduct qE T → ∀ K, SSet.PreservesSmallColimits.{w}
    (fibreMap hB hhB (NDelta.corolla 1) ≫ lift (𝟙 _) (SSet.const K) ≫ T)

/-- **Existence.**  For monoidal functors `f`, `g`, `hB` and `hC` with `f ≫ hB = g ≫ hC` there is a
transform if `hC` has a right adjoint among linear functors and colimits are preserved. -/
theorem exists_isIntegralTransform (hA : IsDeltaMonoidal 1 p) (hB' : IsDeltaMonoidal 1 qB)
    (hC' : IsDeltaMonoidal 1 qC) (hE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f)
    (hg : IsMonoidalFunctor p qC g) (hhB : IsMonoidalFunctor qB qE hB)
    (hhC : IsMonoidalFunctor qC qE hC) (hfg : f ≫ hB = g ≫ hC)
    (hR : HasLinearRightAdjoint.{w} p qC qE g hC) (hT : TensorPreservesColimits.{w} hhB.1) :
    ∃ Φ, IsIntegralTransform.{w} p qB f g hB hC hhC.1 Φ := by
  obtain ⟨hM, hN, φ, R, adj, hadj, hφ, hR⟩ := hR
  exact FurtherTheory.IntegralTransform.exists_isIntegralTransform hA hB' hC' hE hf hg hhB hhC hfg
    hφ hadj hR hT

/-- **Existence along the identity.**  If tensoring with kernels preserves small colimits, pulling
back along `hB` and multiplying by the kernel is a transform. -/
theorem exists_isIntegralTransform_id (hA : IsDeltaMonoidal 1 p) (hB' : IsDeltaMonoidal 1 qB)
    (hE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f) (hhB : IsMonoidalFunctor qB qE hB)
    (hT : TensorPreservesColimits.{w} hhB.1) :
    ∃ Φ, IsIntegralTransform.{w} p qB f (f ≫ hB) hB (𝟙 E) (Category.id_comp qE) Φ :=
  FurtherTheory.IntegralTransform.exists_isIntegralTransform_id hA hB' hE hf hhB rfl rfl _ hT

end Monoidal

/-! ### Sheaves on affine schemes -/

section Sheaves

open DerivedGeometry DerivedGeometry.Prestack
open FurtherTheory.QCAffine (specOf)

/-- **Correspondences of affine schemes.**  Let `p : W ⟶ X` and `q : W ⟶ U` be maps of affine
derived schemes over the affine derived scheme `V`.  Between their sheaves there is a transform,
`K ↦ (F ↦ q_* (p^* F ⊗ K))`. -/
theorem exists_isIntegralTransform_specOf {k : Type u} [CommRing k]
    {A B C D : SimplicialObject (CommAlgCat.{u} k)} {f : specOf B ⟶ specOf A}
    {g : specOf C ⟶ specOf A} {p : specOf D ⟶ specOf B} {q : specOf D ⟶ specOf C}
    (h : p ≫ f = q ≫ g) :
    ∃ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcProj (specOf A)))
      (associativeMonoidal (qcProj (specOf B))) (qcMonoidalPullback f) (qcMonoidalPullback g)
      (qcMonoidalPullback p) (qcMonoidalPullback q) (qcMonoidalPullback_proj q) Φ :=
  have key := fun R => FurtherTheory.QCAffine.compactlyGenerated_qc
    (FurtherTheory.QCAffine.isEquivalence_qcEvaluation_spec (k := k) R)
  FurtherTheory.SimplicialModules.exists_isIntegralTransform (key A) (key C) (key D) h

end Sheaves

/-! ### Values of right adjoints -/

section Values

variable {C E : SSet.{u}} {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {hC : C ⟶ E}
  {h : hC ≫ qE = qC}

/-- A value of a right adjoint with its edge is a terminal object over the end of the edge, with
its counit. -/
theorem isRightAdjointValue_iff (c : C _⦋0⦌) (e : E _⦋1⦌) :
    IsRightAdjointValue hC h c e ↔ ∃ (y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌)
      (v : (overObjects (fibreMap hC h (NDelta.corolla 1)) y) _⦋0⦌), SSet.IsHomTerminal _ v ∧
        ((overObjects.base _ y).app _ v).1 = c ∧
        SSet.yonedaEquiv (counit v ≫ (deltaUnderlying 1 qE).ι) = e :=
  FurtherTheory.IntegralTransform.isRightAdjointValue_iff c e

/-- **The edge of a value.**  It is an edge of the underlying infinity-category that starts at
the image of the value. -/
theorem edge_of_isRightAdjointValue {c : C _⦋0⦌} {e : E _⦋1⦌}
    (hv : IsRightAdjointValue hC h c e) :
    qC.app _ c = NDelta.corolla 1 ∧ E.δ 1 e = hC.app _ c ∧
      qE.app _ e = (NDelta.{u} 1).σ 0 (NDelta.corolla 1) := by
  obtain ⟨y, v, -, rfl, rfl⟩ := (isRightAdjointValue_iff _ _).1 hv
  refine ⟨(vertex_mem_fibre_iff _ _ _).1 ((overObjects.base _ y).app _ v).2,
    (counit_ends v).1, ?_⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc, fibre_ι_comp, comp_const]
  exact yonedaEquiv_const_one _

/-- **The value forgets to a value at one object.**  A value of a right adjoint with its edge is
the value at the end of that edge, and each value at an object is one with some edge into it. -/
theorem isRightAdjointValueAt_iff (y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌)
    (c : (fibre qC (NDelta.corolla 1) : SSet.{u}) _⦋0⦌) :
    IsRightAdjointValueAt (fibreMap hC h (NDelta.corolla 1)) y c ↔
      ∃ e : E _⦋1⦌, E.δ 0 e = y.1 ∧ IsRightAdjointValue hC h c.1 e := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, (counit_ends v).2, (isRightAdjointValue_iff _ _).2 ⟨y, v, hv, rfl, rfl⟩⟩
  · rintro ⟨e, he, hv⟩
    obtain ⟨y', v, hv', hc, rfl⟩ := (isRightAdjointValue_iff _ _).1 hv
    obtain rfl : y' = y := Subtype.ext ((counit_ends v).2.symm.trans he)
    exact ⟨v, hv', Subtype.ext hc⟩

/-- **Uniqueness.**  Two values at one object are isomorphic in the homotopy category
(Cisinski, 6.1.9). -/
theorem nonempty_iso_of_isRightAdjointValue [InnerFibration qE] [InnerFibration qC]
    {y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌}
    {c c' : (fibre qC (NDelta.corolla 1) : SSet.{u}) _⦋0⦌} {e e' : E _⦋1⦌} (he : E.δ 0 e = y.1)
    (he' : E.δ 0 e' = y.1) (hv : IsRightAdjointValue hC h c.1 e)
    (hv' : IsRightAdjointValue hC h c'.1 e') : Nonempty (hoObj c ≅ hoObj c') := by
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨a⟩ := ((isRightAdjointValueAt_iff y c).2 ⟨e, he, hv⟩).nonempty_representableBy
  obtain ⟨b⟩ := ((isRightAdjointValueAt_iff y c').2 ⟨e', he', hv'⟩).nonempty_representableBy
  exact ⟨a.uniqueUpToIso b⟩

/-- The square `S` of the infinity-category underlying `E` lies over the edge `d` of that of `C`,
from the edge `e₀` to the edge `e₁`, and is constant at their common end `y`. -/
structure IsSquareOver (hC : C ⟶ E) (qC : C ⟶ NDelta.{u} 1) (qE : E ⟶ NDelta.{u} 1) (d : Δ[1] ⟶ C)
    (e₀ e₁ : E _⦋1⦌) (S : Δ[1] ⊗ Δ[1] ⟶ E) (y : E _⦋0⦌) : Prop where
  edge_base : d ≫ qC = SSet.const (NDelta.corolla 1)
  square_base : S ≫ qE = SSet.const (NDelta.corolla 1)
  image : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S = d ≫ hC
  constant : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S = SSet.const y
  first : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S = SSet.yonedaEquiv.symm e₀
  last : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S = SSet.yonedaEquiv.symm e₁

/-- **Invariance.**  For a square from an edge `e₀` to the edge of a value, `e₀` gives a value at
the start of the edge below exactly if that edge is invertible (Cisinski, 6.1.7). -/
theorem isRightAdjointValue_iff_isInvertibleEdge [InnerFibration qE] [InnerFibration qC]
    {d : Δ[1] ⟶ C} {e₀ e₁ : E _⦋1⦌} {S : Δ[1] ⊗ Δ[1] ⟶ E} {y : E _⦋0⦌}
    (hS : IsSquareOver hC qC qE d e₀ e₁ S y)
    (hv₁ : IsRightAdjointValue hC h (d.app _ (stdSimplex.obj₀Equiv.symm 1)) e₁) :
    IsRightAdjointValue hC h (d.app _ (stdSimplex.obj₀Equiv.symm 0)) e₀ ↔
      IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv d)) :=
  ⟨fun hv₀ => isInvertibleEdge_of_isRightAdjointValue hv₀ hv₁ d S y hS.edge_base hS.square_base
    hS.image hS.constant rfl rfl hS.first hS.last,
    FurtherTheory.IntegralTransform.isRightAdjointValue_of_square hv₁ d S y hS.edge_base
      hS.square_base hS.image hS.constant rfl rfl hS.first hS.last⟩

/-- **Values at all objects are a right adjoint.**  The map of underlying infinity-categories has
a right adjoint if and only if there is a value at every object (Cisinski, 6.1.11). -/
theorem exists_adjunction_iff [InnerFibration qE] [InnerFibration qC] :
    (∃ G : (⟨(deltaUnderlying 1 qE : SSet.{u}), quasicategory_fibre _ _⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre qC (NDelta.corolla 1) : SSet.{u}), quasicategory_fibre _ _⟩,
      Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (fibreMap hC h (NDelta.corolla 1))) G)) ↔
      ∀ y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌,
        ∃ (c : C _⦋0⦌) (e : E _⦋1⦌), E.δ 0 e = y.1 ∧ IsRightAdjointValue hC h c e := by
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre _ _
  have hq : ∀ y, Quasicategory (overObjects (fibreMap hC h (NDelta.corolla 1)) y) :=
    fun y => quasicategory_overObjects _ y
  refine ⟨fun ⟨G, ⟨adj⟩⟩ y => ?_, fun hall => exists_adjunction_of_overObjects _ fun y => ?_⟩
  · have := hq y
    exact ⟨_, _, (counit_ends (adj.counitObject y)).2, (isRightAdjointValue_iff _ _).2
      ⟨y, _, (isStronglyFinal_iff_isHomTerminal _).1 (adj.isStronglyFinal_counitObject y),
        rfl, rfl⟩⟩
  · have := hq y
    obtain ⟨c, e, he, hv⟩ := hall y
    obtain ⟨y', v, hv', -, rfl⟩ := (isRightAdjointValue_iff _ _).1 hv
    obtain rfl : y' = y := Subtype.ext ((counit_ends v).2.symm.trans he)
    exact ⟨v, (isStronglyFinal_iff_isHomTerminal v).2 hv'⟩

/-- **Existence.**  A functor of presentable infinity-categories that preserves small colimits
has values at all objects. -/
theorem exists_isRightAdjointValue [InnerFibration qE] [InnerFibration qC]
    (hP : IsPresentable.{w} (fibre qC (NDelta.corolla 1) : SSet.{u}))
    (hD : HasSmallFillers.{w} (deltaUnderlying 1 qE : SSet.{u}))
    (hF : PreservesSmallColimits.{w} (fibreMap hC h (NDelta.corolla 1)))
    (y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌) :
    ∃ (c : C _⦋0⦌) (e : E _⦋1⦌), E.δ 0 e = y.1 ∧ IsRightAdjointValue hC h c e := by
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨c, hc⟩ := exists_isRightAdjointValueAt hP hD hF y
  exact ⟨c.1, (isRightAdjointValueAt_iff y c).1 hc⟩

/-- **A value of the identity.**  An object with its degenerate edge is a value of a right
adjoint of the identity. -/
theorem isRightAdjointValue_id [InnerFibration qE]
    (y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌) :
    IsRightAdjointValue (qE := qE) (𝟙 E) (Category.id_comp qE) y.1 (E.σ 0 y.1) := by
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have hid : fibreMap (𝟙 E) (Category.id_comp qE) (NDelta.corolla 1) = 𝟙 _ := by
    rw [← cancel_mono (fibre qE (NDelta.corolla 1)).ι, fibreMap, Subcomplex.lift_ι,
      Category.comp_id, Category.id_comp]
  refine (isRightAdjointValue_iff _ _).2 ⟨y, ?_⟩
  rw [hid]
  refine ⟨_, overObjects.isHomTerminal_edgeOver_id y,
    congrArg Subtype.val (overObjects.base_edgeOver (Edge.id y)), ?_⟩
  rw [counit, overObjects.edgeOver, Equiv.symm_apply_apply, overObjects.homotopy_mk,
    lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

end Values

/-! ### A monotone map of chains -/

section Chains

open FurtherTheory.ChainModel (model Carries monotoneMap monotoneMap_comp exists_carries)

/-- The map of a monotone map of join-semilattices has as values the greatest elements below the
given one. -/
theorem isRightAdjointValue_monotoneMap_iff {L L' : Type} [SemilatticeSup L] [SemilatticeSup L']
    (φ : L →o L') {y : (deltaUnderlying 1 (model L') : SSet.{0}) _⦋0⦌} {b : L'} (hy : Carries y b)
    {c : (fibre (model L) (NDelta.corolla 1) : SSet.{0}) _⦋0⦌} {a : L} (hc : Carries c a) :
    (∃ e, (associativeMonoidalTotal (JoinFam.proj L')).δ 0 e = y.1 ∧
        IsRightAdjointValue (monotoneMap φ) (monotoneMap_comp φ) c.1 e) ↔
      IsGreatest {x | φ x ≤ b} a :=
  (isRightAdjointValueAt_iff y c).symm.trans
    (FurtherTheory.ChainModel.isRightAdjointValueAt_iff φ hy hc)

/-- **The direction.**  The inclusion of `0 < 1` into `0 < 1 < 2` has at `2` the value `1` and no
other, although it has no value of a left adjoint there: nothing is least among the `x` over
`2`. -/
theorem isRightAdjointValue_chainInclusion
    {y : (deltaUnderlying 1 (model (Fin 3)) : SSet.{0}) _⦋0⦌} (hy : Carries y 2)
    {c : (fibre (model (Fin 2)) (NDelta.corolla 1) : SSet.{0}) _⦋0⦌} {a : Fin 2}
    (hc : Carries c a) :
    let φ := (Fin.castSuccOrderEmb (n := 2)).toOrderHom
    ((∃ e, (associativeMonoidalTotal (JoinFam.proj (Fin 3))).δ 0 e = y.1 ∧
        IsRightAdjointValue (monotoneMap φ) (monotoneMap_comp φ) c.1 e) ↔ a = 1) ∧
      ¬ IsLeast {x | (2 : Fin 3) ≤ φ x} a := by
  intro φ
  refine ⟨(isRightAdjointValue_monotoneMap_iff φ hy hc).trans ?_, fun h => ?_⟩
  · have h₁ : IsGreatest {x | φ x ≤ (2 : Fin 3)} 1 := ⟨Fin.le_last _, fun x _ => Fin.le_last x⟩
    exact ⟨fun ha => ha.unique h₁, fun ha => ha ▸ h₁⟩
  · exact absurd h.1 (not_le.2 a.castSucc_lt_last)

/-- At `2` the value exists. -/
theorem exists_isRightAdjointValue_chainInclusion :
    let φ := (Fin.castSuccOrderEmb (n := 2)).toOrderHom
    ∃ (y : (deltaUnderlying 1 (model (Fin 3)) : SSet.{0}) _⦋0⦌)
      (c : (fibre (model (Fin 2)) (NDelta.corolla 1) : SSet.{0}) _⦋0⦌),
      Carries y 2 ∧ Carries c 1 ∧
      ∃ e, (associativeMonoidalTotal (JoinFam.proj (Fin 3))).δ 0 e = y.1 ∧
        IsRightAdjointValue (monotoneMap φ) (monotoneMap_comp φ) c.1 e := by
  obtain ⟨y, hy⟩ := exists_carries (L := Fin 3) 2
  obtain ⟨c, hc⟩ := exists_carries (L := Fin 2) 1
  exact ⟨y, c, hy, hc, (isRightAdjointValue_chainInclusion hy hc).1.2 rfl⟩

end Chains

/-! ### Monoids -/

section Monoids

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {N M : Type u} [Monoid N] [Monoid M]

/-- The vertices over `[n + 1]` come from the vertices over `[n]` only. -/
theorem eq_pt_zero {t : (NDelta.{u} 1) _⦋0⦌}
    (h : (NDelta.addMarked.{u}).app _ t = NDelta.pt (fun _ => ⦋1⦌)) :
    t = NDelta.pt (fun _ => ⦋0⦌) := by
  obtain ⟨⟨⟨I⟩⟩, rfl⟩ := nerveEquiv.symm.surjective t
  have h₁ : DeltaN.addMarked.op.obj (op (ULift.up I)) = op (DeltaN.of fun _ => ⦋1⦌) :=
    nerveEquiv.symm.injective ((nerveMap_app_mk₀ DeltaN.addMarked.{u}.op _).symm.trans h)
  refine congrArg (fun J => nerveEquiv.symm (op (DeltaN.of J))) (funext fun k => ?_)
  exact SimplexCategory.ext (Nat.succ.inj
    (congrArg (fun Z : (DeltaN.{u} 1)ᵒᵖ => (Z.unop.shape k).len) h₁))

/-- Every element of a monoid is the object of one tensored over `A`. -/
theorem exists_fibreSource_eq (hA : IsDeltaMonoidal 1 p) {f : A ⟶ nerve (barFunctor.{u} M).Elements}
    (hf : f ≫ proj M = p) (x : M) : ∃ b, (fibreSource hf 0).app (op ⦋0⦌) b = object M x := by
  obtain ⟨G, -, hG⟩ := (isEquivalence_fibreSource_zero hA (isDeltaMonoidal_proj M) hf).2.2
  exact ⟨G.app _ (object M x), Subtype.ext (app_eq_of_areNaturallyEquivalent M
    (hG.comp_right (deltaUnderlying 1 (proj M)).ι) (object M x))⟩

/-- **Values in monoids.**  Along a homomorphism `φ` of monoids and the identity a transform sends
the object `b` and the kernel `k` to `φ b * k`: the kernel multiplies from the right. -/
theorem element_of_isIntegralTransform (φ : N →* M) {f : A ⟶ nerve (barFunctor.{u} N).Elements}
    {g : A ⟶ nerve (barFunctor.{u} M).Elements} {Φ : Families.{w} p (proj N) (proj M) (proj M) f g}
    (hΦ : IsIntegralTransform p (proj N) f g (homMap φ) (𝟙 _) (Category.id_comp (proj M)) Φ)
    (b : (tensoredUnderlying p (toAlgebra (proj N) f) : SSet.{u}) _⦋0⦌) (k : M) :
    element M ((values hΦ.2.1.1 Φ).app _ (b, object M k)) =
      φ (element N ((fibreSource hΦ.1.1 0).app _ b)) * k := by
  have : InnerFibration (proj M) := innerFibration_nerveMap _
  have hid : fibreMap (𝟙 _) (Category.id_comp (proj M)) (NDelta.corolla 1) = 𝟙 _ := by
    rw [← cancel_mono (fibre (proj M) (NDelta.corolla 1)).ι, fibreMap, Subcomplex.lift_ι,
      Category.comp_id, Category.id_comp]
  have h := areNaturallyEquivalent_pull_tensor_push hΦ (isMonoidalProduct_mulMap M) (R := 𝟙 _) (by
    rw [hid]
    exact InfinityCat.Adjunction.identity _)
  refine (congrArg (element M) (Subtype.ext (app_eq_of_areNaturallyEquivalent M
    (h.comp_right (deltaUnderlying 1 (proj M)).ι) (b, object M k)))).trans ?_
  refine (element_mulMap M _ _).trans (congrArg₂ (· * ·) ?_ (element_object M k))
  obtain ⟨a, ha⟩ : ∃ a, (fibreSource hΦ.1.1 0).app _ b = object N a :=
    ⟨_, (object_element N _).symm⟩
  rw [ha, element_object]
  refine (congrArg (fun x => element M ((fibreMap (homMap φ) rfl (NDelta.corolla 1)).app _ x))
    ha).trans ?_
  exact (congrArg (element M) (fibreMap_homMap_object φ a)).trans (element_object M _)

/-- A square of a monoid with an object of the underlying infinity-category lies over `[0]`. -/
theorem output_toBase_app {x : M} {s : transformSquares (proj M) _⦋0⦌}
    (hx : (arrowEnd _ 0).app _ ((transformSquares.inputs (proj M)).app _ s).1 = (object M x).1) :
    (transformSquares.output (proj M) ≫ selfTensored.toBase (proj M)).app _ s =
      NDelta.pt (fun _ => ⦋0⦌) := by
  have hb : transformSquares.output (proj M) ≫ selfTensored.toBase (proj M) =
      pullback.snd _ _ ≫ selfTensored.toBase (selfTensored.toBase (proj M)) := by
    rw [transformSquares.output, Category.assoc]
    rfl
  refine eq_pt_zero ?_
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) s) (inputs_comp (proj M) =≫ arrowEnd _ 0)
  simp only [Category.assoc, map_arrowEnd, NDelta.markedArrow_arrowEnd_zero,
    NatTrans.comp_app_apply] at h
  rw [hb, NatTrans.comp_app_apply, ← h]
  refine (congrArg ((proj M).app _) hx).trans ?_
  exact (congrArg ((proj M).app _) (MonoidNerve.vertex_one M fun _ => x).symm).trans
    (proj_vertex M _)

/-- **Squares multiply by the kernel from the right.**  In a monoid a square with object `x` and
kernel `k` ends at `x * k`. -/
theorem end_of_square_monoid {x k : M} {s : transformSquares (proj M) _⦋0⦌}
    (hx : (arrowEnd _ 0).app _ ((transformSquares.inputs (proj M)).app _ s).1 = (object M x).1)
    (hk : ((transformSquares.inputs (proj M)).app _ s).2 = (object M k).1) :
    (selfTensored.source (proj M)).app _ ((transformSquares.output (proj M)).app _ s) =
      (object M (x * k)).1 := by
  obtain ⟨d, hds⟩ : ∃ d : Δ[0] ⟶ transformSquares (proj M), d = SSet.const s := ⟨_, rfl⟩
  have hd : d ≫ transformSquares.output (proj M) ≫ selfTensored.toBase (proj M) =
      SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    rw [hds, SSet.const_comp, output_toBase_app hx]
  have ht : (d ≫ transformSquares.output (proj M) ≫ selfTensored.source (proj M)) ≫ proj M =
      SSet.const (NDelta.corolla 1) := by
    simp only [Category.assoc, selfTensored.source_comp]
    rw [reassoc_of% hd, SSet.const_comp]
    exact congrArg SSet.const (nerveMap_app_mk₀ _ _)
  have h := FurtherTheory.IntegralTransform.areNaturallyEquivalent_output
    (isMonoidalProduct_mulMap M) d hd (b := SSet.const (object M x))
    (k := SSet.const (object M k)) (t := Subcomplex.lift _ (range_le_fibre _ _ _ ht))
    (by
      rw [hds, SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const hx.symm)
    (by
      rw [hds, SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const hk.symm)
    (Subcomplex.lift_ι _ _)
  have h' := app_eq_of_areNaturallyEquivalent M (h.comp_right (deltaUnderlying 1 (proj M)).ι)
    (stdSimplex.obj₀Equiv.symm 0)
  rw [Subcomplex.lift_ι, hds, SSet.const_comp, InfinityCat.const_app_vertex] at h'
  refine h'.symm.trans ?_
  have e : (mulMap M).app _ (object M x, object M k) = object M (x * k) := by
    refine (object_element M _).symm.trans (congrArg (object M) ?_)
    exact (element_mulMap M _ _).trans (congrArg₂ (· * ·) (element_object M x) (element_object M k))
  exact congrArg Subtype.val e

/-- In a monoid there is a square for every object `x` and kernel `k`. -/
theorem exists_square_monoid (x k : M) :
    ∃ s : transformSquares (proj M) _⦋0⦌,
      (arrowEnd _ 0).app _ ((transformSquares.inputs (proj M)).app _ s).1 = (object M x).1 ∧
      ((transformSquares.inputs (proj M)).app _ s).2 = (object M k).1 := by
  have hM := isDeltaMonoidal_proj M
  have hid : IsMonoidalFunctor (proj M) (proj M) (𝟙 _) := ⟨Category.id_comp _, fun _ he => he⟩
  obtain ⟨b, hb⟩ := exists_fibreSource_eq hM (Category.id_comp (proj M)) x
  obtain ⟨z, hz, -⟩ := exists_transformData hM (Category.id_comp (proj M)) hid b (object M k)
  have hc := congrArg (fun φ => φ.app (op ⦋0⦌) z) (pullback.condition :
    (pullback.fst _ _ : transformData (proj M) (𝟙 _) (𝟙 _) (proj M) ⟶ _) ≫ _ =
      pullback.snd _ _ ≫ _)
  simp only [NatTrans.comp_app_apply] at hc
  rw [hz] at hc
  refine ⟨(pullback.snd _ _ : transformData (proj M) (𝟙 _) (𝟙 _) (proj M) ⟶ _).app _ z, ?_,
    (congrArg Prod.snd hc).symm⟩
  rw [← hc]
  refine Eq.trans ?_ (congrArg Subtype.val hb)
  change (arrowEnd _ 0).app _ (((ihom (Δ[1] : SSet.{u})).map (𝟙 _)).app _
    ((arrow (proj M) (𝟙 _)).app _ b.1)) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- **A family that forgets the kernel.**  Over the point, where all maps are monoidal functors,
no constant family is a transform of a nontrivial monoid with itself. -/
theorem not_isIntegralTransform_const [Nontrivial M]
    (F : (cocontinuousLinearFunctors.{w} (𝟙 (NDelta.{u} 1)) (toAlgebra (proj M) (unitMap M))
      (toAlgebra (proj M) (unitMap M)) : SSet.{u}) _⦋0⦌) :
    ¬ IsIntegralTransform.{w} (𝟙 _) (proj M) (unitMap M) (unitMap M) (𝟙 _) (𝟙 _)
      (Category.id_comp (proj M)) (SSet.const F) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : M)
  obtain ⟨b, hb⟩ := exists_fibreSource_eq (isDeltaMonoidal_of_isIso (𝟙 _)) h.1.1 (1 : M)
  have key := element_of_isIntegralTransform (MonoidHom.id M) h b
  have e : (values h.2.1.1 (SSet.const F)).app _ (b, object M x) =
      (values h.2.1.1 (SSet.const F)).app _ (b, object M 1) := rfl
  have := (key x).symm.trans ((congrArg (element M) e).trans (key 1))
  rw [mul_one, hb, element_object] at this
  exact hx ((one_mul x).symm.trans this)

end Monoids

section NoTransform

variable (M : Type u) [Monoid M]

/-- **No value.**  The map of a nontrivial monoid to the point has no value of a right adjoint,
as its underlying set has no terminal object. -/
theorem not_isRightAdjointValue_proj [Nontrivial M] (c : (nerve (barFunctor.{u} M).Elements) _⦋0⦌)
    (e : (NDelta.{u} 1) _⦋1⦌) :
    ¬ IsRightAdjointValue (qC := proj M) (qE := 𝟙 _) (proj M) (Category.comp_id _) c e := by
  intro hv
  obtain ⟨y, v, hv, -, -⟩ := (isRightAdjointValue_iff _ _).1 hv
  let F := fibreMap (proj M) (Category.comp_id _ : proj M ≫ 𝟙 _ = proj M) (NDelta.corolla 1)
  have key : ∀ a : M, a = element M ((overObjects.base F y).app _ v) := by
    intro a
    let p := overObjects.mk (F := F) (d := y) (SSet.const (X := Δ[0]) (object M a))
      (SSet.const y) (isTerminalUnderlyingPoint.hom_ext _ _) (comp_const _ _)
    obtain ⟨l⟩ := nonempty_hom_of_trivialFibrations_toUnit (hv (SSet.yonedaEquiv p))
    obtain ⟨ε⟩ := nonempty_edge_of_homSpace _ _ _ l
    have hp : (overObjects.base F y).app _ (SSet.yonedaEquiv p) = object M a := by
      rw [← SSet.yonedaEquiv_comp, overObjects.mk_base, ← SSet.yonedaEquiv_symm_zero,
        Equiv.apply_symm_apply]
    let η := ε.map (overObjects.base F y)
    have hη : ∀ i, element M ((deltaUnderlying 1 (proj M) : SSet.{u}).δ i η.edge) =
        (show Fin 1 → M from
          fibreElementsEquiv (barFunctor M) (op (DeltaN.corolla 1)) _ η.edge) 0 := fun i =>
      congrArg (fun z : Fin 1 → M => z 0) (fibreElementsEquiv_map (barFunctor M)
        (op (DeltaN.corolla 1)) (SimplexCategory.δ i).op η.edge)
    have h₁ := hη 1
    have h₀ := hη 0
    have e₁ := (congrArg (element M) (η.src_eq.trans hp)).trans (element_object M a)
    exact (e₁.symm.trans h₁).trans (h₀.symm.trans (congrArg (element M) η.tgt_eq))
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  exact hab ((key a).trans (key b).symm)

/-- **No right adjoint.**  To the point a nontrivial monoid has a constant family of
colimit-preserving linear functors and all maps are monoidal functors, but no map is an
integral transform. -/
theorem not_isIntegralTransform_proj [Nontrivial M]
    (Φ : (deltaUnderlying 1 (𝟙 (NDelta.{u} 1)) : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} (𝟙 (NDelta.{u} 1))
        (leftModuleOfFunctor.toAlgebra (proj M) (unitMap M))
        (leftModuleOfFunctor.toAlgebra (proj M) (unitMap M))) :
    ¬ IsIntegralTransform.{w} (𝟙 _) (proj M) (unitMap M) (unitMap M) (proj M) (proj M)
      (Category.comp_id (proj M)) Φ := by
  intro h
  have hA := isDeltaMonoidal_of_isIso (𝟙 (NDelta.{u} 1))
  obtain ⟨b, -⟩ := exists_fibreSource_eq hA h.1.1 (1 : M)
  obtain ⟨e, he⟩ := exists_isRightAdjointValue_values hA h b
    ⟨NDelta.corolla 1, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  exact not_isRightAdjointValue_proj M _ _ he

/-- **Not monoidal.**  A map out of the base that is not over it has no integral transform, even
to the point. -/
theorem not_isIntegralTransform_addMarked
    (Φ : (deltaUnderlying 1 (𝟙 (NDelta.{u} 1)) : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} (𝟙 (NDelta.{u} 1))
        (leftModuleOfFunctor.toAlgebra (𝟙 _) NDelta.addMarked)
        (leftModuleOfFunctor.toAlgebra (𝟙 _) NDelta.addMarked)) :
    ¬ IsIntegralTransform.{w} (𝟙 _) (𝟙 _) NDelta.addMarked NDelta.addMarked (𝟙 _) (𝟙 _)
      (Category.id_comp (𝟙 (NDelta.{u} 1))) Φ :=
  fun h => MonoidalFunctorModuleSanity.not_isMonoidalFunctor_addMarked.2 h.1

/-- The product of three factors, as a morphism of `Δ`. -/
def product : DeltaN.of.{0} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ => ⦋3⦌ :=
  fun _ => SimplexCategory.mkHom ⟨![0, 3], by decide⟩

/-- A triangle over the base: the product of three factors, followed by an identity. -/
abbrev triangle : nerve (Fin 3) ⟶ NDelta.{0} 1 :=
  nerveMap (ComposableArrows.mk₂ product.op (𝟙 _))

/-- The long edge of the triangle. -/
abbrev longEdge : nerve (Fin 2) ⟶ nerve (Fin 3) :=
  nerveMap (Fin.strictMono_succAbove 1).monotone.functor

/-- The long edge is coCartesian by itself and not in the triangle. -/
theorem not_isMonoidalFunctor_longEdge :
    ¬ IsMonoidalFunctor (longEdge ≫ triangle) triangle longEdge := fun h => by
  let e : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have he := h.2 (ComposableArrows.mk₁ e)
    ((isCoCartesianEdge_nerveMap_mk₁_iff ((Fin.strictMono_succAbove 1).monotone.functor ⋙
      ComposableArrows.mk₂ product.op (𝟙 _)) e).2 fun z g w hw => by
      fin_cases z
      · have h₁ : ∀ i : Fin 2, product 0 i ≠ (1 : Fin 4) := by decide
        exact (h₁ _ (congrArg (fun φ => (φ.unop 0).toOrderHom (1 : Fin 4)) hw)).elim
      · have h₁ : ∀ i j : Fin 2, product 0 i = product 0 j → i = j := by decide
        refine ⟨𝟙 _, ⟨Quiver.Hom.unop_inj (funext fun k => ?_), Subsingleton.elim _ _⟩,
          fun _ _ => Subsingleton.elim _ _⟩
        exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
          (h₁ _ _ (congrArg (fun φ => (φ.unop k).toOrderHom i) hw)).symm)))
  rw [nerveMap_app_mk₁] at he
  obtain ⟨k, -⟩ := ((isCoCartesianEdge_nerveMap_mk₁_iff _ _).1 he (z := 1)
    (homOfLE (by decide)) (𝟙 _) rfl).exists
  exact absurd (leOfHom k) (by decide)

/-- **All four maps are monoidal functors.**  So none of them is the long edge of the triangle. -/
theorem not_isIntegralTransform_longEdge {X Y : SSet.{0}} {x : X ⟶ NDelta.{0} 1}
    {y : Y ⟶ NDelta.{0} 1} :
    (∀ (g : _ ⟶ X) (hB : _ ⟶ Y) (hC : X ⟶ Y) (h : hC ≫ y = x) Φ,
      ¬ IsIntegralTransform.{w} (longEdge ≫ triangle) triangle longEdge g hB hC h Φ) ∧
    (∀ (f : _ ⟶ X) (hB : X ⟶ Y) (hC : _ ⟶ Y) (h : hC ≫ y = triangle) Φ,
      ¬ IsIntegralTransform.{w} (longEdge ≫ triangle) x f longEdge hB hC h Φ) ∧
    (∀ (f : X ⟶ _) (g : X ⟶ Y) (hC : Y ⟶ _) (h : hC ≫ triangle = y) Φ,
      ¬ IsIntegralTransform.{w} x (longEdge ≫ triangle) f g longEdge hC h Φ) ∧
    ∀ (f : X ⟶ Y) (g : X ⟶ _) (hB : Y ⟶ _) Φ,
      ¬ IsIntegralTransform.{w} x y f g hB longEdge (rfl : _ ≫ triangle = _) Φ :=
  ⟨fun _ _ _ _ _ h => not_isMonoidalFunctor_longEdge h.1,
    fun _ _ _ _ _ h => not_isMonoidalFunctor_longEdge h.2.1,
    fun _ _ _ _ _ h => not_isMonoidalFunctor_longEdge h.2.2.1,
    fun _ _ _ _ h => not_isMonoidalFunctor_longEdge h.2.2.2.1⟩

end NoTransform

/-! ### Ordered monoids -/

section Ordered

open MonoidBar FurtherTheory.IntegralTransform.Ordered

variable {A B C E : Type} [Monoid A] [PartialOrder A] [MulLeftMono A] [MulRightMono A]
  [Monoid B] [PartialOrder B] [MulLeftMono B] [MulRightMono B]
  [Monoid C] [PartialOrder C] [MulLeftMono C] [MulRightMono C]
  [Monoid E] [PartialOrder E] [MulLeftMono E] [MulRightMono E]

variable (E) in
/-- The families of linear functors over `A` from `B` to `C`, indexed by the kernels in `E`. -/
abbrev Transforms (f : A →*o B) (g : A →*o C) : Type _ :=
  Families.{w} (orderedBarProj A) (orderedBarProj B) (orderedBarProj C) (orderedBarProj E)
    (monoidalMap f) (monoidalMap g)

variable {f : A →*o B} {g : A →*o C} {hB : B →*o E} {hC : C →*o E}

/-- The functor of the kernel `k` sends `b` to `c`. -/
def Sends (Φ : Transforms.{w} E f g) (k : E) (b : B) (c : C) : Prop :=
  ∀ l : (Tensored f) _⦋0⦌,
    (leftModuleOfFunctor.source (orderedBarProj B) (monoidalMap f)).app _ l =
        (OrderedAction.scalar B b).1 →
      (leftModuleOfFunctor.source (orderedBarProj C) (monoidalMap g)).app _
          ((MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _)).app _ (l, OrderedAction.scalar E k)) =
        (OrderedAction.scalar C c).1

/-- On underlying infinity-categories the monoidal functor of a monotone homomorphism is the
homomorphism. -/
theorem nerveMap_fibreMap_monoidalMap (φ : C →*o E) :
    nerveMap φ.monotone'.functor ≫ (OrderedAction.scalarIso E).hom =
      (OrderedAction.scalarIso C).hom ≫ fibreMap (monoidalMap φ) (homMap_proj _ _) _ := by
  refine InfinityCat.nerve_hom_ext_of_iso_thin (OrderedAction.scalarIso E).symm fun v => ?_
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
  refine Subtype.ext ?_
  exact ComposableArrows.ext₀ rfl

/-- The values of a right adjoint of a monotone homomorphism are the greatest elements below. -/
theorem isRightAdjointValueAt_monoidalMap_iff (φ : C →*o E) (c : C) (e : E) :
    IsRightAdjointValueAt (fibreMap (monoidalMap φ) (homMap_proj _ _) (NDelta.corolla 1))
        (OrderedAction.scalar E e) (OrderedAction.scalar C c) ↔ IsGreatest {x | φ x ≤ e} c := by
  have h := isRightAdjointValueAt_iff_of_iso (OrderedAction.scalarIso C)
    (OrderedAction.scalarIso E) (nerveMap_fibreMap_monoidalMap φ) (nerveEquiv.symm e)
      (nerveEquiv.symm c)
  rw [OrderedAction.scalarIso_hom_app, OrderedAction.scalarIso_hom_app] at h
  exact h.symm.trans (isRightAdjointValueAt_nerveMap_iff_isGreatest φ.monotone' e c)

/-- The monoidal functor of a monotone homomorphism on objects. -/
theorem fibreMap_monoidalMap_scalar (φ : C →*o E) (c : C) :
    (fibreMap (monoidalMap φ) (homMap_proj _ _) (NDelta.corolla 1)).app _
      (OrderedAction.scalar C c) = OrderedAction.scalar E (φ c) := by
  refine Subtype.ext ?_
  change (monoidalMap φ).app _ (OrderedAction.scalar C c).1 = (OrderedAction.scalar E (φ c)).1
  rw [scalar_val, scalar_val]
  exact ComposableArrows.ext₀ rfl

/-- The monoidal product of an ordered monoid multiplies. -/
theorem tensor_scalar {T : (deltaUnderlying 1 (orderedBarProj E) : SSet.{0}) ⊗
      (deltaUnderlying 1 (orderedBarProj E) : SSet.{0}) ⟶ deltaUnderlying 1 (orderedBarProj E)}
    (hT : IsMonoidalProduct (orderedBarProj E) T) (x y : E) :
    T.app (op ⦋0⦌) (OrderedAction.scalar E x, OrderedAction.scalar E y) =
      OrderedAction.scalar E (x * y) := by
  have hv : ∀ z : E, FoundationalLemmas.GoodDelta.elementVal (OrderedAction.scalar E z) = z :=
    fun z => (FoundationalLemmas.GoodDelta.elementVal_eq _).trans
      (congrFun (OrderedAction.fibreVal_fibrePt (F := orderedBarFunctor E)
        (b := op (DeltaN.corolla 1)) fun _ => z) (0 : Fin 1))
  obtain ⟨z, hz⟩ := OrderedAction.exists_scalar E
    (T.app (op ⦋0⦌) (OrderedAction.scalar E x, OrderedAction.scalar E y))
  have h := FoundationalLemmas.GoodDelta.elementVal_tensor_app hT
    (OrderedAction.scalar E x, OrderedAction.scalar E y)
  rw [← hz, hv, hv, hv] at h
  rw [← hz, h]

/-- The objects tensored over `A` with an underlying object. -/
theorem exists_mem_tensoredUnderlying (f : A →*o B) (b : B) {l : (Tensored f) _⦋0⦌}
    (hl : (leftModuleOfFunctor.source (orderedBarProj B) (monoidalMap f)).app _ l =
      (OrderedAction.scalar B b).1) :
    ∃ l' : (tensoredUnderlying (orderedBarProj A) (toAlgebra (orderedBarProj B) (monoidalMap f)) :
      SSet.{0}) _⦋0⦌, l'.1 = l ∧
        (fibreSource (homMap_proj _ _) 0).app _ l' = OrderedAction.scalar B b := by
  refine ⟨⟨l, (vertex_mem_fibre_iff _ _ _).2 (eq_pt_zero ?_)⟩, rfl, Subtype.ext hl⟩
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) l)
    (FurtherTheory.ModuleAlong.source_comp (f := monoidalMap f) (homMap_proj _ _))
  refine h.symm.trans ((congrArg ((orderedBarProj B).app _) hl).trans ?_)
  exact (vertex_mem_fibre_iff _ _ _).1 (OrderedAction.scalar B b).2

/-- **Values in ordered monoids.**  A transform sends the object `b` with the kernel `k` to the
greatest `c` with `hC c ≤ hB b * k`. -/
theorem isGreatest_of_isIntegralTransform {Φ : Transforms.{w} E f g}
    (hΦ : IsIntegralTransform (orderedBarProj A) (orderedBarProj B) (monoidalMap f)
      (monoidalMap g) (monoidalMap hB) (monoidalMap hC) (homMap_proj _ _) Φ) (b : B) (k : E) :
    ∃ c, Sends Φ k b c ∧ IsGreatest {x | hC x ≤ hB b * k} c := by
  obtain ⟨T, hT⟩ := (isDeltaMonoidal_orderedBarProj E).exists_isMonoidalProduct
  obtain ⟨t, ht, ε, -, -, hv⟩ := FurtherTheory.IntegralTransform.exists_isRightAdjointOn hΦ hT
    (fibreSource_ι hΦ.1.1 0) (fibreSource_ι hΦ.2.1.1 0)
  -- the value at an object over `b`
  have key : ∀ l' : (tensoredUnderlying (orderedBarProj A)
      (toAlgebra (orderedBarProj B) (monoidalMap f)) : SSet.{0}) _⦋0⦌,
      (fibreSource (homMap_proj _ _) 0).app _ l' = OrderedAction.scalar B b →
      ∃ c, (values hΦ.2.1.1 Φ).app _ (l', OrderedAction.scalar E k) = OrderedAction.scalar C c ∧
        IsGreatest {x | hC x ≤ hB b * k} c := by
    intro l' hl'
    obtain ⟨c, hc⟩ := OrderedAction.exists_scalar C
      ((values hΦ.2.1.1 Φ).app _ (l', OrderedAction.scalar E k))
    refine ⟨c, hc.symm, (isRightAdjointValueAt_monoidalMap_iff hC c (hB b * k)).1 ?_⟩
    have e : t.app _ (l', OrderedAction.scalar E k) = OrderedAction.scalar E (hB b * k) := by
      refine (Subtype.ext (FurtherTheory.OrderedUnit.app_eq_of_areNaturallyEquivalent
        (ht.comp_right (deltaUnderlying 1 (orderedBarProj E)).ι)
          (l', OrderedAction.scalar E k))).symm.trans ?_
      refine Eq.trans (congrArg (fun y => T.app (op ⦋0⦌) (y, OrderedAction.scalar E k)) ?_)
        (tensor_scalar hT (hB b) k)
      exact (congrArg _ hl').trans (fibreMap_monoidalMap_scalar hB b)
    obtain ⟨v, hv₁, hv₂, -⟩ := hv (l', OrderedAction.scalar E k)
    rw [hc, ← e]
    exact ⟨v, hv₁, hv₂⟩
  have hA := isDeltaMonoidal_orderedBarProj A
  obtain ⟨G, -, hG⟩ := (isEquivalence_fibreSource_zero hA (isDeltaMonoidal_orderedBarProj B)
    hΦ.1.1).2.2
  obtain ⟨c, -, hc⟩ := key (G.app _ (OrderedAction.scalar B b))
    (Subtype.ext (FurtherTheory.OrderedUnit.app_eq_of_areNaturallyEquivalent
      (hG.comp_right (deltaUnderlying 1 (orderedBarProj B)).ι) (OrderedAction.scalar B b)))
  refine ⟨c, fun l hl => ?_, hc⟩
  obtain ⟨l', rfl, hl'⟩ := exists_mem_tensoredUnderlying f b hl
  obtain ⟨c', h', hc'⟩ := key l' hl'
  obtain rfl := hc.unique hc'
  exact (congrArg (fun φ => φ.app (op ⦋0⦌) (l', OrderedAction.scalar E k))
    (values_ι hΦ.2.1.1 Φ)).symm.trans (congrArg Subtype.val h')

/-- A greatest element below, with the edge of the inequality, is a value of a right adjoint. -/
theorem isRightAdjointValue_monoidalMap {φ : C →*o E} {c : C} {x : E}
    (h : IsGreatest {y | φ y ≤ x} c) {e : (Total E) _⦋1⦌}
    (h₀ : (Total E).δ 0 e = (OrderedAction.scalar E x).1)
    (h₁ : (Total E).δ 1 e = (monoidalMap φ).app _ (OrderedAction.scalar C c).1)
    (hq : (orderedBarProj E).app _ e = (NDelta.{0} 1).σ 0 (NDelta.corolla 1)) :
    IsRightAdjointValue (monoidalMap φ) (homMap_proj _ _) (OrderedAction.scalar C c).1 e := by
  obtain ⟨e', he', hv'⟩ := (isRightAdjointValueAt_iff _ _).1
    ((isRightAdjointValueAt_monoidalMap_iff φ c x).2 h)
  obtain ⟨-, hs, hq'⟩ := edge_of_isRightAdjointValue hv'
  have hobj : ∀ i : Fin 2, (Total E).δ i e = (Total E).δ i e' := fun i => by
    fin_cases i
    · exact h₀.trans he'.symm
    · exact h₁.trans hs.symm
  obtain rfl : e = e' :=
    OrderedElements.functor_ext _ (hq.trans hq'.symm) fun i => by
      fin_cases i
      · exact congrArg (fun v : (Total E) _⦋0⦌ => v.obj 0) (hobj 1)
      · exact congrArg (fun v : (Total E) _⦋0⦌ => v.obj 0) (hobj 0)
  exact hv'

/-- **Pull, multiply and push.**  Let `f`, `g`, `hB` and `hC` be monotone homomorphisms of ordered
monoids with `hB ∘ f = hC ∘ g`, the target `G` of `g` a group.  Let `R` be right adjoint to `hC` and
let `b ↦ R (hB b * k)` have a right adjoint for every `k`.  Then it is the transform of `k`. -/
theorem exists_isIntegralTransform_pushPull {G : Type} [Group G] [PartialOrder G] [MulLeftMono G]
    [MulRightMono G] (f : A →*o B) (g : A →*o G) (hB : B →*o E) (hC : G →*o E) {R : E → G}
    (hR : GaloisConnection hC R) (comm : ∀ a, hB (f a) = hC (g a))
    (hu : ∀ k, ∃ u : G → B, GaloisConnection (fun b => R (hB b * k)) u) :
    ∃ Φ : Transforms.{w} E f g, (∀ k b, Sends Φ k b (R (hB b * k))) ∧
      IsIntegralTransform.{w} (orderedBarProj A) (orderedBarProj B) (monoidalMap f)
        (monoidalMap g) (monoidalMap hB) (monoidalMap hC) (homMap_proj _ _) Φ := by
  have hΦ := uncurry_pushes.{w} f g hB hC hR comm hu
  refine ⟨pushes.{w} f g hB hC hR comm hu, fun k b l hl => ?_, isMonoidalFunctor_homMap _ _,
    isMonoidalFunctor_homMap _ _, isMonoidalFunctor_homMap _ _, isMonoidalFunctor_homMap _ _, ?_,
    pushTransformation f g hB hC hR comm, ?_, ι₁_pushTransformation f g hB hC hR comm,
    pushTransformation_toOperad f g hB hC hR comm, fun z hz => ?_⟩
  · rw [hΦ]
    exact pushPull_app f g hB hC hR comm hl k
  · have h : barHom f.toMonoidHom f.monotone' ≫ barHom hB.toMonoidHom hB.monotone' =
        barHom g.toMonoidHom g.monotone' ≫ barHom hC.toMonoidHom hC.monotone' := by
      ext X x
      exact funext fun i => comm (x i)
    exact congrArg (fun α => nerveMap (OrderedElements.mapFunctor α)) h
  · rw [hΦ]
    exact ι₀_pushTransformation f g hB hC hR comm
  · obtain ⟨b, k, hc, e, he, h₀, h₁, hq⟩ := exists_component f g hB hC hR comm hz
    rw [hΦ, hc, he]
    exact isRightAdjointValue_monoidalMap ⟨hR.l_u_le _, fun x hx => hR.le_u hx⟩ h₀ h₁ hq

/-- The integers. -/
abbrev Integers : Type := Multiplicative ℤ

/-- Multiplication of the integers by `n`. -/
def times (n : ℕ) : Integers →*o Integers :=
  { powMonoidHom n with monotone' := fun _ _ h => pow_le_pow_left' h n }

/-- Halving, rounded down, is the right adjoint of doubling. -/
theorem galoisConnection_times_two :
    GaloisConnection (times 2) fun k => Multiplicative.ofAdd (k.toAdd / 2) := fun a k => by
  change (2 : ℕ) • a.toAdd ≤ k.toAdd ↔ a.toAdd ≤ k.toAdd / 2
  rw [Int.le_ediv_iff_mul_le (by norm_num), nsmul_eq_mul, mul_comm]
  norm_num

/-- **Four different maps.**  For the integers with `f` and `hC` doubling and `g` and `hB`
tripling the transform of the kernel `k` sends `b` to `(3 * b + k) / 2`, rounded down. -/
theorem exists_isIntegralTransform_integers :
    ∃ Φ : Transforms.{w} Integers (times 2) (times 3),
      (∀ k b : ℤ, Sends Φ (.ofAdd k) (.ofAdd b) (.ofAdd ((3 * b + k) / 2))) ∧
        IsIntegralTransform.{w} (orderedBarProj Integers) (orderedBarProj Integers)
          (monoidalMap (times 2)) (monoidalMap (times 3)) (monoidalMap (times 3))
          (monoidalMap (times 2)) (homMap_proj _ _) Φ := by
  obtain ⟨Φ, hv, hΦ⟩ := exists_isIntegralTransform_pushPull.{w} (times 2) (times 3) (times 3)
    (times 2) galoisConnection_times_two (fun a => pow_right_comm a 2 3) fun k =>
      ⟨fun c : Integers => (Multiplicative.ofAdd ((2 * c.toAdd + 1 - k.toAdd) / 3 : ℤ) : Integers),
        fun (b c : Integers) => by
          change ((3 : ℕ) • (b.toAdd : ℤ) + k.toAdd) / 2 ≤ c.toAdd ↔
            b.toAdd ≤ (2 * (c.toAdd : ℤ) + 1 - k.toAdd) / 3
          rw [nsmul_eq_mul]
          push_cast
          omega⟩
  refine ⟨Φ, fun k b l hl => (hv _ _ l hl).trans ?_, hΦ⟩
  refine congrArg (fun c => (OrderedAction.scalar Integers (Multiplicative.ofAdd c)).1) ?_
  change ((3 : ℕ) • b + k) / 2 = (3 * b + k) / 2
  rw [nsmul_eq_mul]
  rfl

/-- The natural numbers with addition, as an ordered monoid. -/
abbrev Naturals : Type := Multiplicative ℕ

/-- The trivial monoid. -/
abbrev Point : Type := Multiplicative PUnit.{1}

/-- The zero of the natural numbers, from the trivial monoid. -/
def zero : Point →*o Naturals := 1

/-- The map of the natural numbers to the trivial monoid. -/
def toPoint : Naturals →*o Point := 1

/-- **A left adjoint is no substitute.**  The map of the natural numbers to the point has a left
adjoint, the zero, but no transform pushes forward along it, for want of a greatest number. -/
theorem not_isIntegralTransform_naturals (Φ : Transforms.{w} Point (.id Point) zero) :
    GaloisConnection zero toPoint ∧
      ¬ IsIntegralTransform.{w} (orderedBarProj Point) (orderedBarProj Point)
        (monoidalMap (.id Point)) (monoidalMap zero) (monoidalMap (.id Point))
        (monoidalMap toPoint) (homMap_proj _ _) Φ := by
  refine ⟨fun _ n => ⟨fun _ => trivial, fun _ => Nat.zero_le n.toAdd⟩, fun h => ?_⟩
  obtain ⟨n, -, hn⟩ := isGreatest_of_isIntegralTransform h 1 1
  exact Nat.not_succ_le_self n.toAdd
    (hn.2 (show Multiplicative.ofAdd (n.toAdd + 1) ∈ {_x | _} from trivial))

end Ordered

end InfinityCat.IntegralTransformSanity
