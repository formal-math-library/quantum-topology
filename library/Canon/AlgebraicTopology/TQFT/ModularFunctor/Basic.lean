import Canon.Topology.ThreeManifold.Lagrangian.Surface
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Topology.UnitInterval


open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct

noncomputable section

open ModularFunctor.LabelSet ExtendedSurface

variable {L : Type} [ModularFunctor.LabelSet L]

variable [Finite L]

namespace PreModularFunctor

variable (V : PreModularFunctor L)

structure DisjointUnionAxiom where
  iso : ∀ {Y₁ Y₂ Z : LabeledExtendedSurface L} (e : _ ≃ₜ _ ⊕ _),
    Y₁.IsDisjointUnionVia Y₂ Z e → V.space Z ≃ₗ[ℂ] V.space Y₁ ⊗[ℂ] V.space Y₂
  iso_naturality : ∀ {Y₁ Y₂ Z Y₁' Y₂' Z' : LabeledExtendedSurface L} (e : _ ≃ₜ _ ⊕ _)
    (he : Y₁.IsDisjointUnionVia Y₂ Z e) (e' : _ ≃ₜ _ ⊕ _) (he' : Y₁'.IsDisjointUnionVia Y₂' Z' e')
    (f₁ : Y₁.Hom Y₁') (f₂ : Y₂.Hom Y₂') (f : Z.Hom Z'),
    (∃ h₁ h₂ h, (Quot.mk _ h₁ : MappingClass _ _) = f₁.toExtendedMorphism.mappingClass ∧
      (Quot.mk _ h₂ : MappingClass _ _) = f₂.toExtendedMorphism.mappingClass ∧
      (Quot.mk _ h : MappingClass _ _) = f.toExtendedMorphism.mappingClass ∧
      ∀ z, e' (Homeo.toHomeomorph h z) = Sum.map h₁.toHomeomorph h₂.toHomeomorph (e z)) →
    f.toExtendedMorphism.framing = f₁.toExtendedMorphism.framing + f₂.toExtendedMorphism.framing →
    ∀ x, iso e' he' (V.map f x) = TensorProduct.map (V.map f₁).toLinearMap (V.map f₂).toLinearMap
      (iso e he x)
  iso_assoc : ∀ {Y₁ Y₂ Y₃ Y₁₂ Y₂₃ W : LabeledExtendedSurface L} (e₁₂ : _ ≃ₜ _ ⊕ _)
    (h₁₂ : Y₁.IsDisjointUnionVia Y₂ Y₁₂ e₁₂) (e₂₃ : _ ≃ₜ _ ⊕ _)
    (h₂₃ : Y₂.IsDisjointUnionVia Y₃ Y₂₃ e₂₃)
    (e : _ ≃ₜ _ ⊕ _) (h : Y₁₂.IsDisjointUnionVia Y₃ W e) (e' : _ ≃ₜ _ ⊕ _)
    (h' : Y₁.IsDisjointUnionVia Y₂₃ W e'),
    (∀ w, Equiv.sumAssoc _ _ _ (Sum.map e₁₂ id (e w)) = Sum.map id e₂₃ (e' w)) → ∀ x,
      TensorProduct.assoc ℂ _ _ _
          (TensorProduct.map (iso e₁₂ h₁₂).toLinearMap LinearMap.id (iso e h x)) =
        TensorProduct.map LinearMap.id (iso e₂₃ h₂₃).toLinearMap (iso e' h' x)

structure GluingAxiom where
  iso : ∀ {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex} {Z : LabeledExtendedSurface L}
    (e : _ ≃ₜ Y.GluedSpace τ), Y.IsGluingVia τ Z.toExtendedSurface e →
      V.space Z ≃ₗ[ℂ] DirectSum (Y.GluingLabelings τ Z e) fun m => V.space ⟨Y, m.1⟩
  iso_naturality : ∀ {Y Y' : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {τ' : Equiv.Perm Y'.boundaryIndex} {Z Z' : LabeledExtendedSurface L}
    (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (e' : _ ≃ₜ Y'.GluedSpace τ')
    (he' : Y'.IsGluingVia τ' Z'.toExtendedSurface e') (f : Z.Hom Z')
    (m : Y.GluingLabelings τ Z e) (m' : Y'.GluingLabelings τ' Z' e')
    (F : (⟨Y, m.1⟩ : LabeledExtendedSurface L).Hom ⟨Y', m'.1⟩),
    (∃ (h : Homeo Y Y') (hg : Homeo Z.toExtendedSurface Z'.toExtendedSurface),
      (Quot.mk _ h : MappingClass _ _) = F.toExtendedMorphism.mappingClass ∧
      (Quot.mk _ hg : MappingClass _ _) = f.toExtendedMorphism.mappingClass ∧
      ∀ y, e' (hg.toHomeomorph (e.symm (Y.gluingMap τ y))) =
        Y'.gluingMap τ' (h.toHomeomorph y)) →
    F.toExtendedMorphism.framing = f.toExtendedMorphism.framing →
    ∀ x, iso e' he' (V.map f x) m' = V.map F (iso e he x m)
  iso_assoc : ∀ {Y Z₁ : ExtendedSurface} {τ τ₁ : Equiv.Perm Y.boundaryIndex}
    {τ₂ : Equiv.Perm Z₁.boundaryIndex} {Z : LabeledExtendedSurface L}
    (e₁ : _ ≃ₜ Y.GluedSpace τ₁) (he₁ : Y.IsGluingVia τ₁ Z₁ e₁)
    (e₂ : _ ≃ₜ Z₁.GluedSpace τ₂) (he₂ : Z₁.IsGluingVia τ₂ Z.1 e₂)
    (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e),
    (∀ p, e₂ (e.symm (Y.gluingMap τ p)) =
      Z₁.gluingMap τ₂ (e₁.symm (Y.gluingMap τ₁ p))) →
    ∀ x (m₂ : Z₁.GluingLabelings τ₂ Z e₂) (m₁ : Y.GluingLabelings τ₁ ⟨Z₁, m₂.1⟩ e₁)
      (m : Y.GluingLabelings τ Z e) (hm : m₁.1 = m.1),
      hm ▸ iso (Z := ⟨Z₁, m₂.1⟩) e₁ he₁ (iso e₂ he₂ x m₂) m₁ = iso e he x m

omit [Finite L] in
def _root_.ExtendedSurface.GluingLabelings.reverse {Y : ExtendedSurface}
    {τ : Equiv.Perm Y.boundaryIndex} {Z : LabeledExtendedSurface L} {e : _ ≃ₜ Y.GluedSpace τ}
    (m : Y.GluingLabelings τ Z e) :
    Y.reverse.GluingLabelings τ Z.reverse (e.trans (Y.gluedSpaceReverse τ)) :=
  ⟨fun i => dual (m.1 i), fun i hi => congrArg dual (m.2.1 i hi),
    fun j i hi ht => congrArg dual (m.2.2 j i hi fun t => by
      have h := ht (stdPLCircle.reflect t)
      change Y.gluedSpaceReverse τ (e (Z.toExtendedSurface.param j
          (stdPLCircle.reflect (stdPLCircle.reflect t)))) = Y.gluedSpaceReverse τ
        (Y.gluingMap τ (Y.param i (stdPLCircle.reflect (stdPLCircle.reflect t)))) at h
      rw [stdPLCircle.reflect_reflect] at h
      exact (Y.gluedSpaceReverse τ).injective h)⟩

structure DualityAxiom (du : V.DisjointUnionAxiom) (gl : V.GluingAxiom) where
  S : L → ℂˣ
  pairing : ∀ Y, V.space Y →ₗ[ℂ] V.space Y.reverse →ₗ[ℂ] ℂ
  pairing_bijective : ∀ Y, Function.Bijective (pairing Y)
  pairing_reverse : ∀ (Y : LabeledExtendedSurface L) (r : Y.reverse.reverse.Hom Y),
    (∃ h, (Quot.mk _ h : MappingClass _ _) = r.toExtendedMorphism.mappingClass ∧
      ∀ z, Homeo.toHomeomorph h z = z) →
    r.toExtendedMorphism.framing = 0 →
      ∀ x y, pairing Y x y = pairing Y.reverse y ((V.map r).symm x)
  pairing_map : ∀ {Y₁ Y₂ : LabeledExtendedSurface L} (f : Y₁.Hom Y₂)
    (f' : Y₁.reverse.Hom Y₂.reverse),
    (∃ h h', (Quot.mk _ h : MappingClass _ _) = f.toExtendedMorphism.mappingClass ∧
      (Quot.mk _ h' : MappingClass _ _) = f'.toExtendedMorphism.mappingClass ∧
      ∀ z, Homeo.toHomeomorph h z = Homeo.toHomeomorph h' z) →
    f'.toExtendedMorphism.framing = -f.toExtendedMorphism.framing →
      ∀ x y, pairing Y₂ (V.map f x) (V.map f' y) = pairing Y₁ x y
  pairing_disjointUnion : ∀ {Y₁ Y₂ Z : LabeledExtendedSurface L} (e : _ ≃ₜ _ ⊕ _)
    (he : Y₁.IsDisjointUnionVia Y₂ Z e)
    (he' : Y₁.reverse.IsDisjointUnionVia Y₂.reverse Z.reverse e) α₁ α₂ β₁ β₂,
    pairing Z ((du.iso e he).symm (α₁ ⊗ₜ α₂))
        ((du.iso (Y₁ := Y₁.reverse) (Y₂ := Y₂.reverse) (Z := Z.reverse) e he').symm
          (β₁ ⊗ₜ β₂)) =
      pairing Y₁ α₁ β₁ * pairing Y₂ α₂ β₂
  pairing_gluing : ∀ {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : LabeledExtendedSurface L} (e : _ ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (he' : Y.reverse.IsGluingVia τ Z.reverse.toExtendedSurface (e.trans (Y.gluedSpaceReverse τ)))
    (C : Set Y.boundaryIndex),
    (∀ i, τ i ≠ i → (i ∈ C ↔ τ i ∉ C)) → (∀ i ∈ C, τ i ≠ i) → ∀ α β, pairing Z α β =
      ∑ᶠ m : Y.GluingLabelings τ Z e, (∏ᶠ i ∈ C, (S (m.1 i) : ℂ)) *
        pairing ⟨Y, m.1⟩ (gl.iso (Z := Z) e he α m)
          (gl.iso (Y := Y.reverse) (Z := Z.reverse) (e.trans (Y.gluedSpaceReverse τ)) he' β
            m.reverse)

def EmptySurfaceAxiom : Prop :=
  ∀ Y : LabeledExtendedSurface L, IsEmpty Y.toExtendedSurface.carrier →
    Module.finrank ℂ (V.space Y) = 1

def DiskAxiom : Prop :=
  ∀ Y : LabeledExtendedSurface L, Y.toExtendedSurface.IsDisk → ∀ i,
    (Y.label i = one → Module.finrank ℂ (V.space Y) = 1) ∧
      (Y.label i ≠ one → Module.finrank ℂ (V.space Y) = 0)

def AnnulusAxiom : Prop :=
  ∀ Y : LabeledExtendedSurface L, Y.toExtendedSurface.IsAnnulus → ∀ i j, i ≠ j →
    (Y.label i = dual (Y.label j) → Module.finrank ℂ (V.space Y) = 1) ∧
      (Y.label i ≠ dual (Y.label j) → Module.finrank ℂ (V.space Y) = 0)

/-- The space of a sphere without boundary circles is one-dimensional. -/
def SphereAxiom : Prop :=
  ∀ Y : LabeledExtendedSurface L,
    Nonempty (Y.toExtendedSurface.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      IsEmpty Y.toExtendedSurface.boundaryIndex → Module.finrank ℂ (V.space Y) = 1

/-- The isomorphisms of the disjoint union axiom are symmetric: with the two summands exchanged,
the isomorphism is composed with the flip of the tensor product. -/
def DisjointUnionAxiom.IsSymmetric {V : PreModularFunctor L} (du : V.DisjointUnionAxiom) : Prop :=
  ∀ {Y₁ Y₂ Z : LabeledExtendedSurface L} (e : _ ≃ₜ _ ⊕ _) (he : Y₁.IsDisjointUnionVia Y₂ Z e)
    (he' : Y₂.IsDisjointUnionVia Y₁ Z (e.trans (Homeomorph.sumComm _ _))) x,
    du.iso (e.trans (Homeomorph.sumComm _ _)) he' x = TensorProduct.comm ℂ _ _ (du.iso e he x)

/-- Gluing is compatible with disjoint unions.  Let `Y₁` be glued along `τ₁` to `Z₁` and `Y₂`
along `τ₂` to `Z₂`, let `Y` be the union of `Y₁` and `Y₂` glued along `τ`, which is `τ₁` on the
circles of `Y₁` and `τ₂` on those of `Y₂`, and let `Z` be the union of `Z₁` and `Z₂`, matching
the quotient maps.  Then the component of the gluing isomorphism of `Y` at a labelling made of
labellings `m₁` and `m₂`, split as a disjoint union, is the tensor product of the components at
`m₁` and at `m₂` of the gluing isomorphisms of `Y₁` and `Y₂`. -/
def GluingAxiom.IsCompatibleWith {V : PreModularFunctor L} (gl : V.GluingAxiom)
    (du : V.DisjointUnionAxiom) : Prop :=
  ∀ {Y Y₁ Y₂ : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {τ₁ : Equiv.Perm Y₁.boundaryIndex} {τ₂ : Equiv.Perm Y₂.boundaryIndex}
    {Z Z₁ Z₂ : LabeledExtendedSurface L}
    (e : _ ≃ₜ Y.GluedSpace τ) (he : Y.IsGluingVia τ Z.toExtendedSurface e)
    (e₁ : _ ≃ₜ Y₁.GluedSpace τ₁) (he₁ : Y₁.IsGluingVia τ₁ Z₁.toExtendedSurface e₁)
    (e₂ : _ ≃ₜ Y₂.GluedSpace τ₂) (he₂ : Y₂.IsGluingVia τ₂ Z₂.toExtendedSurface e₂)
    (eZ : _ ≃ₜ _ ⊕ _) (hZ : Z₁.IsDisjointUnionVia Z₂ Z eZ)
    (eY : Y.carrier ≃ₜ Y₁.carrier ⊕ Y₂.carrier) (m : Y.GluingLabelings τ Z e)
    (m₁ : Y₁.GluingLabelings τ₁ Z₁ e₁) (m₂ : Y₂.GluingLabelings τ₂ Z₂ e₂)
    (hY : LabeledExtendedSurface.IsDisjointUnionVia ⟨Y₁, m₁.1⟩ ⟨Y₂, m₂.1⟩ ⟨Y, m.1⟩ eY),
    (∀ j i, (∀ t, eY (Y.param j t) = .inl (Y₁.param i t)) →
      ∀ t, eY (Y.param (τ j) t) = .inl (Y₁.param (τ₁ i) t)) →
    (∀ j i, (∀ t, eY (Y.param j t) = .inr (Y₂.param i t)) →
      ∀ t, eY (Y.param (τ j) t) = .inr (Y₂.param (τ₂ i) t)) →
    (∀ y, eZ (e.symm (Y.gluingMap τ y)) = Sum.map (fun y₁ => e₁.symm (Y₁.gluingMap τ₁ y₁))
      (fun y₂ => e₂.symm (Y₂.gluingMap τ₂ y₂)) (eY y)) → ∀ x,
      du.iso (Y₁ := ⟨Y₁, m₁.1⟩) (Y₂ := ⟨Y₂, m₂.1⟩) (Z := ⟨Y, m.1⟩) eY hY (gl.iso e he x m) =
        TensorProduct.map
          ((DirectSum.component ℂ _ (fun m => V.space ⟨Y₁, m.1⟩) m₁).comp
            (gl.iso e₁ he₁).toLinearMap)
          ((DirectSum.component ℂ _ (fun m => V.space ⟨Y₂, m.1⟩) m₂).comp
            (gl.iso e₂ he₂).toLinearMap)
          (du.iso eZ hZ x)

end PreModularFunctor

/-- A **modular functor** with labels in the finite label set `L`: a functor from labelled
extended surfaces and extended morphisms, pairs of an isotopy class and a weight, to
finite-dimensional complex vector spaces and linear isomorphisms, with

* isomorphisms `V(Y₁ ⊔ Y₂) ≅ V(Y₁) ⊗ V(Y₂)`, natural, associative and symmetric, and
  `V(∅) ≅ ℂ`;
* gluing isomorphisms `V(Y_g, l) ≅ ⊕ₓ V(Y, (l, x, x̂))`, natural, independent of the order of
  gluing and compatible with disjoint unions;
* the normalisations: the sphere without circles and the disk labelled `1` carry a line, the
  annulus with dual labels carries a line, and other disks and annuli carry zero.

No duality pairing is part of the data; a modular functor with one is
`ModularFunctor.WithDuality`.

See more: andersen-ueno-rt-from-cft p.2
See more: bdsv-modular-categories-bordism p.3
Convention: the marked points with tangent vectors are Walker's parametrised boundary circles, so cutting along a curve and capping is inverse to gluing two circles, and the spheres with one and with two marked points are the disk and the annulus. -/
structure ModularFunctor (L : Type) [ModularFunctor.LabelSet L] [Finite L]
    extends PreModularFunctor L where
  /-- The isomorphisms for disjoint unions. -/
  disjointUnion : toPreModularFunctor.DisjointUnionAxiom
  /-- They commute with the flip of the two factors. -/
  disjointUnion_symm : disjointUnion.IsSymmetric
  /-- The isomorphisms for gluings. -/
  gluing : toPreModularFunctor.GluingAxiom
  /-- Gluing in each of two summands is gluing in their disjoint union. -/
  gluing_disjointUnion : gluing.IsCompatibleWith disjointUnion
  /-- The empty surface carries a line. -/
  emptySurface : toPreModularFunctor.EmptySurfaceAxiom
  /-- The sphere without circles carries a line. -/
  sphere : toPreModularFunctor.SphereAxiom
  /-- The values on labelled disks. -/
  disk : toPreModularFunctor.DiskAxiom
  /-- The values on labelled annuli. -/
  annulus : toPreModularFunctor.AnnulusAxiom

/-- A **modular functor with duality**: a modular functor together with scalars `S(a)` and
perfect pairings of `V(Y)` with `V(-Y)` that satisfy the duality axiom.

See more: standard notion (a modular functor with duality: orientation reversal goes to the dual space)
Convention: the pairings and the scalars are data added to a modular functor, not part of it. -/
structure ModularFunctor.WithDuality (L : Type) [ModularFunctor.LabelSet L] [Finite L]
    extends ModularFunctor L where
  /-- The pairings and the scalars `S`. -/
  duality : toPreModularFunctor.DualityAxiom disjointUnion gluing

/-- The pairing of a modular functor with duality rescaled by a square root `k` of `S`: on a
labelled surface it is multiplied by the product of `k` over the labels of the circles. -/
def ModularFunctor.renormalizedPairing (V : ModularFunctor.WithDuality L)
    (k : {k : L → ℂ // (∀ a, k a ^ 2 = V.duality.S a) ∧ ∀ a, k (dual a) = k a})
    (Y : LabeledExtendedSurface L) : V.space Y →ₗ[ℂ] V.space Y.reverse →ₗ[ℂ] ℂ :=
  (∏ᶠ i, k.1 (Y.label i)) • V.duality.pairing Y
