import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.Geometry.Manifold.Bordism.SmoothCob.Symmetric
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Canon.Geometry.Manifold.Bordism.CobordismCategory
import Canon.Geometry.Manifold.Bordism.TwoCob

/-!
# Unitary topological modular functors and unitary TQFTs

A unitary topological modular functor gives a finite-dimensional Hilbert space for every compact
oriented surface whose boundary circles carry a base point, a sign and a simple object of a fusion
category, and it represents the mapping classes by unitary maps up to phases. A unitary
(2+1)-dimensional TQFT is such a functor together with a partition functor on the bordisms of closed
surfaces.

## Main definitions

* `ColoredSurface`: the coloured surfaces; their morphisms are the mapping classes.
* `ColoredSurface.UnitaryModularFunctor`, `ColoredSurface.UnitaryTQFT`.

## See more

* Rowell and Wang, Mathematics of topological quantum computing, section 2.
-/

open Set Topology CategoryTheory Module Manifold MonoidalCategory
open scoped Manifold ContDiff TensorProduct InnerProductSpace

noncomputable section

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

/-- A finite-dimensional Hilbert space. The morphisms of `FdHilb` are the linear maps. -/
structure FdHilb where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [finiteDimensional : FiniteDimensional ℂ carrier]

attribute [instance] FdHilb.normedAddCommGroup FdHilb.innerProductSpace FdHilb.finiteDimensional

namespace FdHilb

instance : CoeSort FdHilb Type := ⟨carrier⟩

instance : Category FdHilb where
  Hom V W := V →ₗ[ℂ] W
  id _ := LinearMap.id
  comp f g := g ∘ₗ f

instance (V W : FdHilb) : FunLike (V ⟶ W) V W := inferInstanceAs (FunLike (V →ₗ[ℂ] W) V W)

instance (V W : FdHilb) : LinearMapClass (V ⟶ W) ℂ V W :=
  inferInstanceAs (LinearMapClass (V →ₗ[ℂ] W) ℂ V W)

instance : Preadditive FdHilb where
  homGroup V W := inferInstanceAs (AddCommGroup (V →ₗ[ℂ] W))
  add_comp _ _ _ _ _ _ := LinearMap.comp_add _ _ _
  comp_add _ _ _ _ _ _ := LinearMap.add_comp _ _ _

instance : Linear ℂ FdHilb where
  homModule V W := inferInstanceAs (Module ℂ (V →ₗ[ℂ] W))
  smul_comp _ _ _ _ _ _ := LinearMap.comp_smul _ _ _
  comp_smul _ _ _ _ _ _ := LinearMap.smul_comp _ _ _

end FdHilb

/-- A finite-dimensional Hilbert space, as an object of the category whose morphisms are the unitary
maps up to phases. -/
structure ProjFdHilb where
  of ::
  toFdHilb : FdHilb

/-- Two unitary maps differ by a phase. -/
def ProjFdHilb.PhaseRel {V W : FdHilb} (u v : V ≃ₗᵢ[ℂ] W) : Prop :=
  ∃ ξ : Circle, ∀ x, v x = (ξ : ℂ) • u x

instance : Category ProjFdHilb where
  Hom V W := Quot (ProjFdHilb.PhaseRel (V := V.toFdHilb) (W := W.toFdHilb))
  id _ := Quot.mk _ (LinearIsometryEquiv.refl ℂ _)
  comp := Quot.map₂ (fun u v => u.trans v) (fun u _ _ ⟨ξ, h⟩ => ⟨ξ, fun x => h (u x)⟩)
    fun _ _ v ⟨ξ, h⟩ => ⟨ξ, fun x => by
      simp only [LinearIsometryEquiv.trans_apply, h, LinearIsometryEquiv.map_smul]⟩
  id_comp f := by
    induction f using Quot.ind
    exact congrArg (Quot.mk _) (LinearIsometryEquiv.refl_trans _)
  comp_id f := by
    induction f using Quot.ind
    exact congrArg (Quot.mk _) (LinearIsometryEquiv.trans_refl _)
  assoc f g h := by
    induction f using Quot.ind; induction g using Quot.ind; induction h using Quot.ind
    exact congrArg (Quot.mk _) (LinearIsometryEquiv.trans_assoc _ _ _)

/-- A projective functor to a `ℂ`-linear category: it preserves identities, and compositions up to
phases. -/
structure CategoryTheory.ProjectiveFunctor (C : Type*) [Category C] (D : Type*) [Category D]
    [Preadditive D] [Linear ℂ D] extends Prefunctor C D where
  map_id : ∀ X, map (𝟙 X) = 𝟙 (obj X)
  exists_map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    ∃ ξ : Circle, map (f ≫ g) = (ξ : ℂ) • (map f ≫ map g)

/-- In the union of the image of `S` under an open and closed embedding `j` and a set off the image
of `j`, the components of the points of `S` are the images of those in `S`. -/
theorem RefinedNotions.connectedComponentIn_image_union {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {j : X → Z} (hc : IsClosedEmbedding j) (ho : IsOpenEmbedding j) {S : Set X}
    {T : Set Z} (hT : Disjoint T (range j)) {x : X} (hx : x ∈ S) :
    connectedComponentIn (j '' S ∪ T) (j x) = j '' connectedComponentIn S x := by
  refine subset_antisymm ?_ ?_
  · have hK : connectedComponentIn (j '' S ∪ T) (j x) ⊆ range j :=
      isPreconnected_connectedComponentIn.subset_isClopen ⟨hc.isClosed_range, ho.isOpen_range⟩
        ⟨j x, mem_connectedComponentIn (.inl ⟨x, hx, rfl⟩), x, rfl⟩
    rw [← image_preimage_eq_of_subset hK]
    refine image_mono (IsPreconnected.subset_connectedComponentIn ?_ ?_ fun y hy => ?_)
    · rw [← hc.isInducing.isPreconnected_image, image_preimage_eq_of_subset hK]
      exact isPreconnected_connectedComponentIn
    · exact mem_connectedComponentIn (.inl ⟨x, hx, rfl⟩)
    · obtain ⟨z, hz, hzy⟩ | h := connectedComponentIn_subset _ _ hy
      · exact hc.injective hzy ▸ hz
      · exact absurd ⟨y, rfl⟩ (disjoint_left.1 hT h)
  · exact (isPreconnected_connectedComponentIn.image j hc.continuous.continuousOn
      ).subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩
      (subset_union_of_subset_left (image_mono (connectedComponentIn_subset _ _)) _)

variable (C : Type*) [Category C] [Limits.HasZeroMorphisms C]

/-- A compact oriented surface whose boundary circles carry a base point, a sign, which says whether
the orientation chosen on the circle is the induced one, and the class of a simple object of `C`. -/
structure ColoredSurface where
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) carrier]
  [isManifold : IsManifold (𝓑 1) ∞ carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  orientation : TangentOrientation (𝓑 1) carrier 2
  circle : Type
  basepoint : circle → carrier
  basepoint_mem : ∀ c, basepoint c ∈ (𝓑 1).boundary carrier
  existsUnique_basepoint : ∀ y ∈ (𝓑 1).boundary carrier,
    ∃! c, basepoint c ∈ connectedComponentIn ((𝓑 1).boundary carrier) y
  sign : circle → ℤˣ
  color : circle → SimpleClass C

attribute [instance] ColoredSurface.topologicalSpace ColoredSurface.chartedSpace
  ColoredSurface.isManifold ColoredSurface.compactSpace ColoredSurface.t2Space

namespace ColoredSurface

variable {C}

/-- The diffeomorphisms that preserve the orientation and take the base points, signs and colours of
the boundary circles to each other. -/
abbrev DataDiffeo (Y Y' : ColoredSurface C) : Type :=
  {f : Diffeomorph (𝓑 1) (𝓑 1) Y.carrier Y'.carrier ∞ //
    Y.orientation.IsPreservedBy Y'.orientation f ∧ ∀ c, ∃ c',
      f (Y.basepoint c) = Y'.basepoint c' ∧ Y'.sign c' = Y.sign c ∧ Y'.color c' = Y.color c}

/-- The identity of a coloured surface. -/
def DataDiffeo.id (Y : ColoredSurface C) : DataDiffeo Y Y :=
  ⟨Diffeomorph.refl _ _ _, fun x b b' hb => by
    obtain rfl : b' = b := Basis.eq_of_apply_eq fun i => by
      rw [hb, Diffeomorph.coe_refl, mfderiv_id]; rfl
    exact Iff.rfl, fun c => ⟨c, rfl, rfl, rfl⟩⟩

/-- The composite of two data-preserving diffeomorphisms. -/
def DataDiffeo.comp {Y₁ Y₂ Y₃ : ColoredSurface C} (f : DataDiffeo Y₁ Y₂)
    (g : DataDiffeo Y₂ Y₃) : DataDiffeo Y₁ Y₃ :=
  ⟨f.1.trans g.1, fun x b b'' hb'' => by
    have h0 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
      simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
    have hf := f.1.mdifferentiable h0
    have hg := g.1.mdifferentiable h0
    have hs := f.1.symm.mdifferentiable h0
    have k₁ : ∀ w,
        mfderiv (𝓑 1) (𝓑 1) f.1.symm (f.1 x) (mfderiv (𝓑 1) (𝓑 1) f.1 x w) = w :=
      fun w => by
        rw [← mfderiv_comp_apply x (hs _) (hf x), show ⇑f.1.symm ∘ ⇑f.1 = _root_.id from
          funext f.1.symm_apply_apply, mfderiv_id]; rfl
    have k₂ : ∀ w,
        mfderiv (𝓑 1) (𝓑 1) f.1 x (mfderiv (𝓑 1) (𝓑 1) f.1.symm (f.1 x) w) = w :=
      fun w => by
        rw [← mfderiv_comp_apply_of_eq (f.1 x) (hf x) (hs _) (f.1.symm_apply_apply x), show
          ⇑f.1 ∘ ⇑f.1.symm = _root_.id from funext f.1.apply_symm_apply, mfderiv_id]; rfl
    let e : TangentSpace (𝓑 1) x ≃ₗ[ℝ] TangentSpace (𝓑 1) (f.1 x) :=
      { (mfderiv (𝓑 1) (𝓑 1) f.1 x).toLinearMap with
        invFun := mfderiv (𝓑 1) (𝓑 1) f.1.symm (f.1 x), left_inv := k₁, right_inv := k₂ }
    exact (f.2.1 x b (b.map e) fun i => rfl).trans (g.2.1 (f.1 x) (b.map e) b'' fun i => by
      have h := hb'' i
      rw [Diffeomorph.coe_trans, mfderiv_comp_apply x (hg _) (hf x)] at h
      exact h),
   fun c => by
    obtain ⟨c', h₁, h₂, h₃⟩ := f.2.2 c
    obtain ⟨c'', h₁', h₂', h₃'⟩ := g.2.2 c'
    exact ⟨c'', by rw [Diffeomorph.coe_trans, Function.comp_apply, h₁, h₁'], h₂'.trans h₂,
      h₃'.trans h₃⟩⟩

/-- Two data-preserving diffeomorphisms are joined by an isotopy of such diffeomorphisms. -/
def DataIsotopic {Y Y' : ColoredSurface C} (f g : DataDiffeo Y Y') : Prop :=
  ∃ H : C(unitInterval × Y.carrier, Y'.carrier),
    (∀ t, ∃ φ : DataDiffeo Y Y', ∀ y, H (t, y) = φ.1 y) ∧
    (∀ y, H (0, y) = f.1 y) ∧ ∀ y, H (1, y) = g.1 y

instance : Category (ColoredSurface C) where
  Hom Y Y' := Quot (DataIsotopic (Y := Y) (Y' := Y'))
  id Y := Quot.mk _ (DataDiffeo.id Y)
  comp := Quot.map₂ DataDiffeo.comp
    (fun f _ _ ⟨H, hH, h₀, h₁⟩ => ⟨H.comp (ContinuousMap.prodMap (ContinuousMap.id _)
      ⟨f.1, f.1.continuous⟩),
      fun t => let ⟨φ, hφ⟩ := hH t; ⟨f.comp φ, fun y => hφ (f.1 y)⟩,
      fun y => h₀ (f.1 y), fun y => h₁ (f.1 y)⟩)
    fun _ _ g ⟨H, hH, h₀, h₁⟩ => ⟨(⟨g.1, g.1.continuous⟩ : C(_, _)).comp H,
      fun t => let ⟨φ, hφ⟩ := hH t; ⟨φ.comp g, fun y => by
        show g.1 (H (t, y)) = (φ.comp g).1 y; rw [hφ]; rfl⟩,
      fun y => by show g.1 (H (0, y)) = _; rw [h₀]; rfl,
      fun y => by show g.1 (H (1, y)) = _; rw [h₁]; rfl⟩
  id_comp f := by induction f using Quot.ind; rfl
  comp_id f := by induction f using Quot.ind; rfl
  assoc f g h := by
    induction f using Quot.ind; induction g using Quot.ind; induction h using Quot.ind; rfl

/-- The coloured surface `-Y` with the opposite orientation; the orientations chosen on the circles
and their colours stay, so the signs change. -/
def reverse (Y : ColoredSurface C) : ColoredSurface C :=
  { Y with orientation := Y.orientation.neg, sign := fun c => -Y.sign c }

/-- The surface is homeomorphic to the closed disc. -/
def IsDisk (Y : ColoredSurface C) : Prop :=
  Nonempty (Y.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- The surface is homeomorphic to the annulus, a circle times an interval. -/
def IsAnnulus (Y : ColoredSurface C) : Prop :=
  Nonempty (Y.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval)

open scoped Classical in
/-- The label of a boundary circle for the induced orientation: its colour if the sign is `1`, and
the dual of its colour otherwise. -/
def label [MonoidalCategory C] [RightRigidCategory C] (Y : ColoredSurface C) (c : Y.circle) :
    _root_.Quotient (isIsomorphicSetoid C) :=
  if Y.sign c = 1 then (Y.color c).1 else dualClass (Y.color c).1

/-- The disjoint union `Y₁ ⊔ Y₂` of two coloured surfaces. -/
def sum (Y₁ Y₂ : ColoredSurface C) : ColoredSurface C where
  carrier := Y₁.carrier ⊕ Y₂.carrier
  orientation := SmoothCob.SumOrientation.sum Y₁.orientation Y₂.orientation
  circle := Y₁.circle ⊕ Y₂.circle
  basepoint := Sum.map Y₁.basepoint Y₂.basepoint
  basepoint_mem := by
    rw [ModelWithCorners.boundary_disjointUnion]
    rintro (c | c)
    exacts [.inl ⟨_, Y₁.basepoint_mem c, rfl⟩, .inr ⟨_, Y₂.basepoint_mem c, rfl⟩]
  existsUnique_basepoint := by
    rw [ModelWithCorners.boundary_disjointUnion]
    have h₁ : Disjoint (Sum.inr '' (𝓑 1).boundary Y₂.carrier) (range (@Sum.inl Y₁.carrier _)) := by
      rw [disjoint_left]; rintro _ ⟨y, -, rfl⟩ ⟨x, h⟩; cases h
    have h₂ : Disjoint (Sum.inl '' (𝓑 1).boundary Y₁.carrier) (range (@Sum.inr _ Y₂.carrier)) := by
      rw [disjoint_left]; rintro _ ⟨y, -, rfl⟩ ⟨x, h⟩; cases h
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [RefinedNotions.connectedComponentIn_image_union .inl .inl h₁ hy]
      obtain ⟨c, hc, h⟩ := Y₁.existsUnique_basepoint y hy
      refine ⟨.inl c, ⟨_, hc, rfl⟩, ?_⟩
      rintro (c' | c') ⟨z, hz, hzc⟩
      · exact congrArg _ (h c' (by cases hzc; exact hz))
      · cases hzc
    · rw [union_comm, RefinedNotions.connectedComponentIn_image_union .inr .inr h₂ hy]
      obtain ⟨c, hc, h⟩ := Y₂.existsUnique_basepoint y hy
      refine ⟨.inr c, ⟨_, hc, rfl⟩, ?_⟩
      rintro (c' | c') ⟨z, hz, hzc⟩
      · cases hzc
      · exact congrArg _ (h c' (by cases hzc; exact hz))
  sign := Sum.elim Y₁.sign Y₂.sign
  color := Sum.elim Y₁.color Y₂.color

section Sum

open SmoothCob.SumOrientation

/-- The disjoint union of two data-preserving diffeomorphisms. -/
def DataDiffeo.sum {Y₁ Y₂ Y₁' Y₂' : ColoredSurface C} (f : DataDiffeo Y₁ Y₁')
    (g : DataDiffeo Y₂ Y₂') : DataDiffeo (Y₁.sum Y₂) (Y₁'.sum Y₂') :=
  ⟨f.1.sumCongr g.1, isPreservedBy_sumMap f.1.contMDiff g.1.contMDiff f.2.1 g.2.1, by
    rintro (c | c)
    · obtain ⟨c', h, h'⟩ := f.2.2 c
      exact ⟨.inl c', congrArg Sum.inl h, h'⟩
    · obtain ⟨c', h, h'⟩ := g.2.2 c
      exact ⟨.inr c', congrArg Sum.inr h, h'⟩⟩

/-- The exchange of the two parts, `Y₁ ⊔ Y₂ → Y₂ ⊔ Y₁`. -/
def sumComm (Y₁ Y₂ : ColoredSurface C) : DataDiffeo (Y₁.sum Y₂) (Y₂.sum Y₁) :=
  ⟨Diffeomorph.sumComm (𝓑 1) Y₁.carrier ∞ Y₂.carrier, isPreservedBy_swap _ _, by
    rintro (c | c)
    exacts [⟨.inr c, rfl, rfl, rfl⟩, ⟨.inl c, rfl, rfl, rfl⟩]⟩

/-- The change of brackets, `(Y₁ ⊔ Y₂) ⊔ Y₃ → Y₁ ⊔ (Y₂ ⊔ Y₃)`. -/
def sumAssoc (Y₁ Y₂ Y₃ : ColoredSurface C) :
    DataDiffeo ((Y₁.sum Y₂).sum Y₃) (Y₁.sum (Y₂.sum Y₃)) :=
  ⟨Diffeomorph.sumAssoc (𝓑 1) Y₁.carrier ∞ Y₂.carrier Y₃.carrier, isPreservedBy_sumAssoc _ _ _, by
    rintro ((c | c) | c)
    exacts [⟨.inl c, rfl, rfl, rfl⟩, ⟨.inr (.inl c), rfl, rfl, rfl⟩,
      ⟨.inr (.inr c), rfl, rfl, rfl⟩]⟩

/-- The diffeomorphism `Y ⊔ Y₀ → Y` for an empty surface `Y₀`. -/
def sumEmpty (Y Y₀ : ColoredSurface C) [IsEmpty Y₀.carrier] : DataDiffeo (Y.sum Y₀) Y :=
  ⟨Diffeomorph.sumEmpty (𝓑 1) Y.carrier ∞, by
    have h := isPreservedBy_sumElim (g := fun x : Y₀.carrier => isEmptyElim x) contMDiff_id
      (fun x => isEmptyElim x) (isPreservedBy_id Y.orientation)
      (isPreservedBy_of_isEmpty Y₀.orientation _ _)
    rw [show Sum.elim id (fun x : Y₀.carrier => isEmptyElim x) =
      Diffeomorph.sumEmpty (𝓑 1) Y.carrier ∞ from
        funext fun x => x.casesOn (fun _ => rfl) isEmptyElim] at h
    exact h, by
    rintro (c | c)
    exacts [⟨c, rfl, rfl, rfl⟩, isEmptyElim (Y₀.basepoint c)]⟩

/-- The identity, from the disjoint union of the reversed surfaces `-Y₁` and `-Y₂` to the reversed
disjoint union. -/
def reverseSum (Y₁ Y₂ : ColoredSurface C) :
    DataDiffeo (Y₁.reverse.sum Y₂.reverse) (Y₁.sum Y₂).reverse :=
  ⟨Diffeomorph.refl (𝓑 1) (Y₁.carrier ⊕ Y₂.carrier) ∞, by
    rintro (x | x) b b' hb
    all_goals
      obtain rfl : b' = b := Basis.eq_of_apply_eq fun i =>
        (hb i).trans (congrArg (fun L => L (b i)) (mfderiv_id (I := 𝓑 1)))
      exact Iff.rfl, by
    rintro (c | c)
    exacts [⟨.inl c, rfl, rfl, rfl⟩, ⟨.inr c, rfl, rfl, rfl⟩]⟩

end Sum

/-- `Z` is the coloured surface obtained from `Y` by gluing the boundary circles `c₀` and `c₁`, with
the quotient map `q`. -/
def IsGluing (Y : ColoredSurface C) (c₀ c₁ : Y.circle) (Z : ColoredSurface C)
    (q : Y.carrier → Z.carrier) : Prop :=
  let K := fun c => connectedComponentIn ((𝓑 1).boundary Y.carrier) (Y.basepoint c)
  c₀ ≠ c₁ ∧ ContMDiff (𝓑 1) (𝓑 1) ∞ q ∧
    (∀ x, Function.Injective (mfderiv (𝓑 1) (𝓑 1) q x)) ∧
    Y.orientation.IsPreservedBy Z.orientation q ∧ Function.Surjective q ∧
    (∀ y y', q y = q y' →
      y = y' ∨ (y ∈ K c₀ ∧ y' ∈ K c₁) ∨ (y ∈ K c₁ ∧ y' ∈ K c₀)) ∧
    q '' K c₀ = q '' K c₁ ∧ q (Y.basepoint c₀) = q (Y.basepoint c₁) ∧
    ∀ c, c ≠ c₀ → c ≠ c₁ →
      ∃ c', q (Y.basepoint c) = Z.basepoint c' ∧ Z.sign c' = Y.sign c ∧
        Z.color c' = Y.color c

open scoped Classical in
/-- The surface `Y` with the colour `a` and opposite signs on the circles `c₀` and `c₁`. -/
def glueColor (Y : ColoredSurface C) (c₀ c₁ : Y.circle) (a : SimpleClass C) :
    ColoredSurface C :=
  { Y with sign := fun c => if c = c₀ then 1 else if c = c₁ then -1 else Y.sign c
           color := fun c => if c = c₀ ∨ c = c₁ then a else Y.color c }

end ColoredSurface

open ColoredSurface

variable {C}

open scoped Classical in
/-- The space of a disc is a line if its colour is the unit, and zero otherwise. -/
def DiskAxiom [MonoidalCategory C] [Simple (𝟙_ C)] (V : ColoredSurface C → FdHilb) : Prop :=
  ∀ Y : ColoredSurface C, Y.IsDisk → ∀ c : Y.circle,
    finrank ℂ (V Y) = if Y.color c = SimpleClass.unit then 1 else 0

open scoped Classical in
/-- The space of an annulus is a line if its labels are dual to each other, and zero otherwise. -/
def AnnulusAxiom [MonoidalCategory C] [RightRigidCategory C] (V : ColoredSurface C → FdHilb) :
    Prop :=
  ∀ Y : ColoredSurface C, Y.IsAnnulus → ∀ c₀ c₁ : Y.circle, c₀ ≠ c₁ →
    finrank ℂ (V Y) = if Y.label c₀ = dualClass (Y.label c₁) then 1 else 0

/-- A unitary topological modular functor with the fusion category `C`: a projective functor `V`
from coloured surfaces, with their mapping classes, to finite-dimensional Hilbert spaces, with the
axioms for the empty surface, discs, annuli, disjoint unions, duality, gluing, unitarity and
algebraicity.

Mapping classes act by unitary maps up to phases, so `V` may have an anomaly. The isometries
`sumIso` of disjoint unions with tensor products are natural up to phases. Their symmetry,
associativity and unit laws hold exactly; these laws concern only the exchange of two parts, the
change of brackets and the removal of an empty part.

See more: Rowell and Wang, Mathematics of topological quantum computing, Definition 2.1, p. 10-12. -/
structure ColoredSurface.UnitaryModularFunctor (C : Type*) [Category C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [IsFusionCategory ℂ C] [Simple (𝟙_ C)]
    extends ProjectiveFunctor (ColoredSurface C) FdHilb where
  norm_map : ∀ {Y Y' : ColoredSurface C} (f : Y ⟶ Y') (x : obj Y), ‖map f x‖ = ‖x‖
  finrank_empty : ∀ Y : ColoredSurface C, IsEmpty Y.carrier → finrank ℂ (obj Y) = 1
  disk : DiskAxiom obj
  annulus : AnnulusAxiom obj
  sumIso : ∀ Y₁ Y₂ : ColoredSurface C, obj (Y₁.sum Y₂) ≃ₗᵢ[ℂ] obj Y₁ ⊗[ℂ] obj Y₂
  sumIso_map : ∀ {Y₁ Y₂ Y₁' Y₂' : ColoredSurface C} (f₁ : DataDiffeo Y₁ Y₁')
    (f₂ : DataDiffeo Y₂ Y₂'), ∃ ξ : Circle, ∀ x,
      sumIso Y₁' Y₂' (map (Quot.mk _ (f₁.sum f₂)) x) = (ξ : ℂ) •
        TensorProduct.map (map (Quot.mk _ f₁)) (map (Quot.mk _ f₂)) (sumIso Y₁ Y₂ x)
  sumIso_comm : ∀ (Y₁ Y₂ : ColoredSurface C) x,
    sumIso Y₂ Y₁ (map (Quot.mk _ (sumComm Y₁ Y₂)) x) =
      TensorProduct.commIsometry ℂ _ _ (sumIso Y₁ Y₂ x)
  sumIso_assoc : ∀ (Y₁ Y₂ Y₃ : ColoredSurface C) x,
    TensorProduct.assocIsometry ℂ _ _ _
        (TensorProduct.map (sumIso Y₁ Y₂).toLinearEquiv.toLinearMap LinearMap.id
          (sumIso (Y₁.sum Y₂) Y₃ x)) =
      TensorProduct.map LinearMap.id (sumIso Y₂ Y₃).toLinearEquiv.toLinearMap
        (sumIso Y₁ (Y₂.sum Y₃) (map (Quot.mk _ (sumAssoc Y₁ Y₂ Y₃)) x))
  sumIso_empty : ∀ (Y₀ : ColoredSurface C) [IsEmpty Y₀.carrier], ∃ v : obj Y₀,
    ∀ (Y : ColoredSurface C) x, sumIso Y Y₀ x = map (Quot.mk _ (sumEmpty Y Y₀)) x ⊗ₜ v
  pairing : ∀ Y : ColoredSurface C, obj Y →ₗ[ℂ] obj Y.reverse →ₗ[ℂ] ℂ
  pairing_bijective : ∀ Y, Function.Bijective (pairing Y)
  pairing_reverse : ∀ (Y : ColoredSurface C) (r : DataDiffeo Y.reverse.reverse Y),
    (∀ y, r.1 y = y) →
      ∃ ξ : Circle, ∀ x y, pairing Y (map (Quot.mk _ r) x) y = ξ * pairing Y.reverse y x
  pairing_map : ∀ {Y₁ Y₂ : ColoredSurface C} (f : DataDiffeo Y₁ Y₂)
    (f' : DataDiffeo Y₁.reverse Y₂.reverse), (∀ y, f'.1 y = f.1 y) →
    ∃ ξ : Circle, ∀ x y,
      pairing Y₂ (map (Quot.mk _ f) x) (map (Quot.mk _ f') y) = ξ * pairing Y₁ x y
  pairing_sum : ∀ (Y₁ Y₂ : ColoredSurface C) a₁ a₂ b₁ b₂,
    pairing (Y₁.sum Y₂) ((sumIso Y₁ Y₂).symm (a₁ ⊗ₜ a₂))
        (map (Quot.mk _ (reverseSum Y₁ Y₂))
          ((sumIso Y₁.reverse Y₂.reverse).symm (b₁ ⊗ₜ b₂))) =
      pairing Y₁ a₁ b₁ * pairing Y₂ a₂ b₂
  gluing : ∀ {Y Z : ColoredSurface C} {c₀ c₁ q}, Y.IsGluing c₀ c₁ Z q →
    obj Z ≃ₗ[ℂ] DirectSum (SimpleClass C) fun a => obj (Y.glueColor c₀ c₁ a)
  gluing_map : ∀ {Y Y' Z Z' : ColoredSurface C} {c₀ c₁ c₀' c₁' q q'}
    (h : Y.IsGluing c₀ c₁ Z q) (h' : Y'.IsGluing c₀' c₁' Z' q') (f : DataDiffeo Z Z')
    (a : SimpleClass C) (F : DataDiffeo (Y.glueColor c₀ c₁ a) (Y'.glueColor c₀' c₁' a)),
    (∀ y, f.1 (q y) = q' (F.1 y)) → ∃ ξ : Circle, ∀ x,
      gluing h' (map (Quot.mk _ f) x) a = (ξ : ℂ) • map (Quot.mk _ F) (gluing h x a)
  gluing_comm : ∀ {Y Z₁ Z₂ Z : ColoredSurface C} {c₀ c₁ d₀ d₁ : Y.circle}
    {d₀' d₁' : Z₁.circle} {c₀' c₁' : Z₂.circle} {q : Y.carrier → Z₁.carrier}
    {q' : Z₁.carrier → Z.carrier} {p : Y.carrier → Z₂.carrier}
    {p' : Z₂.carrier → Z.carrier}
    (hd' : Z₁.IsGluing d₀' d₁' Z q') (hc' : Z₂.IsGluing c₀' c₁' Z p')
    (hc : ∀ b, (Y.glueColor d₀ d₁ b).IsGluing c₀ c₁ (Z₁.glueColor d₀' d₁' b) q)
    (hd : ∀ a, (Y.glueColor c₀ c₁ a).IsGluing d₀ d₁ (Z₂.glueColor c₀' c₁' a) p)
    (F : ∀ a b, DataDiffeo ((Y.glueColor d₀ d₁ b).glueColor c₀ c₁ a)
      ((Y.glueColor c₀ c₁ a).glueColor d₀ d₁ b)),
    (∀ y, q' (q y) = p' (p y)) → (∀ a b y, (F a b).1 y = y) →
      ∃ ξ : SimpleClass C → SimpleClass C → Circle, ∀ x a b,
        gluing (hd a) (gluing hc' x a) b =
          (ξ a b : ℂ) • map (Quot.mk _ (F a b)) (gluing (hc b) (gluing hd' x b) a)
  pairing_gluing : ∃ s : SimpleClass C → ℝ, (∀ a, s a ≠ 0) ∧
    ∀ {Y Z : ColoredSurface C} {c₀ c₁ : Y.circle} {q : Y.carrier → Z.carrier}
      (h : Y.IsGluing c₀ c₁ Z q) (h' : Y.reverse.IsGluing c₁ c₀ Z.reverse q)
      (R : ∀ a, DataDiffeo (Y.reverse.glueColor c₁ c₀ a) (Y.glueColor c₀ c₁ a).reverse),
      (∀ a y, (R a).1 y = y) → ∃ ξ : SimpleClass C → Circle, ∀ x y,
        pairing Z x y = ∑ᶠ a, (s a : ℂ) * ξ a *
          pairing (Y.glueColor c₀ c₁ a) (gluing h x a) (map (Quot.mk _ (R a)) (gluing h' y a))
  inner_gluing : ∃ s : SimpleClass C → ℝ, (∀ a, 0 < s a) ∧
    ∀ {Y Z : ColoredSurface C} {c₀ c₁ q} (h : Y.IsGluing c₀ c₁ Z q) (x y : obj Z),
      ⟪x, y⟫_ℂ = ∑ᶠ a, (s a : ℂ) * ⟪gluing h x a, gluing h y a⟫_ℂ
  inner_pairing : ∀ (Y : ColoredSurface C) (x : obj Y) (z : obj Y.reverse),
    (∀ x', pairing Y x' z = ⟪x, x'⟫_ℂ) → ∀ y, ⟪z, y⟫_ℂ = pairing Y x y
  algebraic : ∀ Y : ColoredSurface C, ∃ b : Basis (Fin (finrank ℂ (obj Y))) ℂ (obj Y),
    ∀ f : Y ⟶ Y, ∃ ξ : Circle, ∀ i j,
      IsAlgebraic ℚ
        (LinearMap.toMatrix b b ((ξ : ℂ) • (map f : obj Y →ₗ[ℂ] obj Y)) i j)

/-- The coloured surface `Y` is closed, and `e` is a smooth homeomorphism onto `Y` from the closed
oriented surface `S` that preserves the orientation wherever its derivative is invertible. -/
def ColoredSurface.IsModelOf {C} [Category C] [Limits.HasZeroMorphisms C]
    (Y : ColoredSurface C) (S : ClosedOrientedManifold.{0} 2) (e : S ≃ₜ Y.carrier) : Prop :=
  IsEmpty Y.circle ∧ ContMDiff (𝓡 2) (𝓑 1) ∞ e ∧
    ∀ x (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x))
      (b' : Basis (Fin 2) ℝ (TangentSpace (𝓑 1) (e x))),
      (∀ i, b' i = mfderiv (𝓡 2) (𝓑 1) e x (b i)) →
        (b.orientation = S.orientation.toFun x ↔ b'.orientation = Y.orientation.toFun (e x))

/-- A unitary (2+1)-dimensional TQFT with the fusion category `C`: a pair `(Z, V)` of a unitary
symmetric monoidal projective functor `Z`, the partition functor, from the bordism category of
closed oriented surfaces to finite-dimensional Hilbert spaces, and a unitary topological modular
functor `V` with `C`. On closed surfaces and their mapping classes, which act on `Z` through the
mapping cylinders, `Z` and `V` are equivalent.

Both functors preserve composition up to phases, so the theory may have an anomaly. The isometries
`tensorIso` of disjoint unions with tensor products are natural up to phases. Their compatibility
with the symmetry, the associator and the unitor of the disjoint union is exact.

See more: Rowell and Wang, Mathematics of topological quantum computing, Definition 2.3, p. 14. -/
structure ColoredSurface.UnitaryTQFT (C : Type*) [Category C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [IsFusionCategory ℂ C] [Simple (𝟙_ C)] extends ColoredSurface.UnitaryModularFunctor C where
  partition : ProjectiveFunctor (SmoothCob.{0} 2) FdHilb
  inner_dual : ∀ {S₀ S₁ : SmoothCob.{0} 2} (W : S₀ ⟶ S₁), ∃ ξ : Circle, ∀ x y,
    ⟪partition.map (X := S₁) (Y := S₀) (ClosedOrientedManifold.CobordismClass.dual W) y, x⟫_ℂ =
      ξ * ⟪y, partition.map W x⟫_ℂ
  finrank_partition_empty : ∀ S : SmoothCob.{0} 2, IsEmpty S.toManifold.carrier →
    finrank ℂ (partition.obj S) = 1
  tensorIso : ∀ S T : SmoothCob.{0} 2,
    partition.obj (S ⊗ T) ≃ₗᵢ[ℂ] partition.obj S ⊗[ℂ] partition.obj T
  tensorIso_map : ∀ {S T S' T' : SmoothCob.{0} 2} (W : S ⟶ S') (X : T ⟶ T'), ∃ ξ : Circle, ∀ x,
    tensorIso S' T' (partition.map (W ⊗ₘ X) x) = (ξ : ℂ) •
      TensorProduct.map (partition.map W) (partition.map X) (tensorIso S T x)
  tensorIso_braiding : ∀ (S T : SmoothCob.{0} 2) x,
    tensorIso T S (partition.map (β_ S T).hom x) =
      TensorProduct.commIsometry ℂ _ _ (tensorIso S T x)
  tensorIso_associator : ∀ (S T U : SmoothCob.{0} 2) x,
    TensorProduct.assocIsometry ℂ _ _ _
        (TensorProduct.map (tensorIso S T).toLinearEquiv.toLinearMap LinearMap.id
          (tensorIso (S ⊗ T) U x)) =
      TensorProduct.map LinearMap.id (tensorIso T U).toLinearEquiv.toLinearMap
        (tensorIso S (T ⊗ U) (partition.map (α_ S T U).hom x))
  tensorIso_rightUnitor : ∃ v : partition.obj (𝟙_ (SmoothCob.{0} 2)), ∀ (S : SmoothCob.{0} 2) x,
    tensorIso S (𝟙_ _) x = partition.map (ρ_ S).hom x ⊗ₜ v
  compat : ∃ u : ∀ (S : SmoothCob.{0} 2) (Y : ColoredSurface C) (e : _ ≃ₜ Y.carrier),
      Y.IsModelOf S.toManifold e → partition.obj S ≃ₗᵢ[ℂ] obj Y,
    ∀ (S S' : SmoothCob.{0} 2) (Y Y' : ColoredSurface C) e e' (h : Y.IsModelOf S.toManifold e)
      (h' : Y'.IsModelOf S'.toManifold e') (f : DataDiffeo Y Y')
      (W : ClosedOrientedManifold.Cobordism S.toManifold S'.toManifold),
      W.IsMappingCylinderFun (⇑e'.symm ∘ ⇑f.1 ∘ ⇑e) →
      ∃ ξ : Circle, ∀ x, u S' Y' e' h' (partition.map (X := S) (Y := S') W.toClass x) =
        (ξ : ℂ) • map (Quot.mk _ f) (u S Y e h x)
