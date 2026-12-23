/-
Tests for the quantum representation of a field theory on decorated cobordisms.
-/
import Canon.DefectTQFT.RT.Theory.QuantumRepresentation
import Canon.DefectTQFT.RT.Theory.Sanity
import Canon.Lemmas.FurtherTheory.ColouringGraphFunctor
import Canon.Lemmas.FurtherTheory.MappingCylinderSum
import Canon.Lemmas.FurtherTheory.MappingTorusTrace
import Canon.Lemmas.Topology.MappingTorus.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for the quantum representation

* In the colouring theory with two colours the cyclic permutation of three spheres acts by
  permuting colourings: its class is neither trivial nor its own inverse.
* The trace formula: in every theory over the complex numbers the trace of the operator of `f` is
  the number of a closed cobordism which is the mapping torus of `f`.
* A diffeomorphism of surfaces carries one representation to the other, and on a disjoint union
  the representation is the tensor product of those of the parts.
* Its value at a mapping class is the class of the map of every mapping cylinder of every
  representative, so it does not depend on the cylinder chosen, and it is the only homomorphism
  with that value; in a Reshetikhin–Turaev theory this gives the source's representation back.
* Composites of operators are operators of composites up to a non-zero scalar, and two classes
  have one value exactly when their operators differ by a non-zero scalar.
* On the empty surface it is trivial, and in the colouring theory on every connected surface.
* In the colouring theory every closed cobordism which is the mapping torus of `f` has the trace
  of the operator of `f` as its number.
-/

noncomputable section

open CategoryTheory MonoidalCategory BordismB DGGPR
open scoped Manifold ContDiff

universe v u

namespace DefectTQFT.QuantumRepresentationTest

open QuantumRepresentation

section Colourings

open FurtherTheory

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The cyclic permutation as a member of the group. -/
def cycle : Surface.diffeoGroup (Components.three (C := C)).surface.orientation
    (∅ : Set (Components.three (C := C)).surface.carrier) :=
  ⟨Components.cycle.toHomeomorph, Components.cycle_mem⟩

/-- The colouring which is true on the first sphere only. -/
def first : LocallyConstant (Components.three (C := C)).surface.carrier Bool :=
  ⟨Sum.elim (Sum.elim (fun _ => true) fun _ => false) fun _ => false,
    (IsLocallyConstant.iff_continuous _).2 (continuous_sum_dom.2
      ⟨continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩, continuous_const⟩)⟩

omit [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A map which moves the colouring true on the first sphere only acts on functions on colourings
by no scalar. -/
theorem pushforward_ne_smul
    (g : C((Components.three (C := C)).surface.carrier, (Components.three (C := C)).surface.carrier))
    (h : (first (C := C)).comap g ≠ first) (a : ℂˣ) :
    Colouring.pushforward ℂ Bool g ≠ (a : ℂ) • LinearMap.id := by
  classical
  intro he
  have h1 := congrFun (LinearMap.congr_fun he
    (fun ψ => if ψ = first (C := C) then (1 : ℂ) else 0)) (first (C := C))
  rw [Colouring.pushforward_apply, if_neg h] at h1
  simp at h1
  exact a.ne_zero h1.symm

/-- **A value**: in the colouring theory with two colours the cyclic permutation of three spheres
acts by the class of its permutation of colourings. -/
theorem exists_value_cycle :
    ∃ e : ColouringGraphFunctor.obj ℂ Bool (Components.three (C := C)) ≃ₗ[ℂ]
        ColouringGraphFunctor.obj ℂ Bool (Components.three (C := C)),
      e.toLinearMap = Colouring.pushforward ℂ Bool
        ⟨Components.cycle (C := C), (Components.cycle (C := C)).continuous⟩ ∧
      quantumRepresentation (ColouringGraphFunctor.isGraphFunctor (C := C) ℂ Bool) Components.three
        Components.marks_three (QuotientGroup.mk cycle) = QuotientGroup.mk e :=
  ⟨cylinderAutomorphism (ColouringGraphFunctor.isGraphFunctor (C := C) ℂ Bool)
    Components.marks_three cycle, congrArg ModuleCat.Hom.hom
      (ColouringGraphFunctor.map_eq_pushforward ℂ Bool cycle.2.1.1.2.2
        (isMappingCylinder_mappingCylinder Components.marks_three cycle)), rfl⟩

/-- What fails: the class of the cyclic permutation is not trivial. -/
theorem value_cycle_ne_one :
    quantumRepresentation (ColouringGraphFunctor.isGraphFunctor (C := C) ℂ Bool) Components.three
      Components.marks_three
      (QuotientGroup.mk (⟨Components.cycle.toHomeomorph, Components.cycle_mem⟩ :
        Surface.diffeoGroup (Components.three (C := C)).surface.orientation
          (∅ : Set (Components.three (C := C)).surface.carrier))) ≠ 1 := by
  intro h1
  obtain ⟨e, he, h⟩ := exists_value_cycle (C := C)
  obtain ⟨a, ha⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1
    ((QuotientGroup.mk_one _).trans (h1.symm.trans h))
  refine pushforward_ne_smul
    ⟨Components.cycle (C := C), (Components.cycle (C := C)).continuous⟩ (fun hc => ?_) a ?_
  · exact Bool.false_ne_true (congrArg
      (fun ψ : LocallyConstant (Components.three (C := C)).surface.carrier Bool =>
        ψ (Sum.inl (Sum.inl Components.point))) hc)
  · rw [← he]
    exact LinearMap.ext ha

/-- What fails: the class of the cyclic permutation is not its own inverse. -/
theorem value_cycle_ne_inv :
    quantumRepresentation (ColouringGraphFunctor.isGraphFunctor (C := C) ℂ Bool) Components.three
      Components.marks_three (QuotientGroup.mk cycle) ≠
    (quantumRepresentation (ColouringGraphFunctor.isGraphFunctor (C := C) ℂ Bool) Components.three
      Components.marks_three (QuotientGroup.mk cycle))⁻¹ := by
  intro h1
  obtain ⟨e, he, h⟩ := exists_value_cycle (C := C)
  rw [h, eq_inv_iff_mul_eq_one, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_one] at h1
  obtain ⟨a, ha⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1 h1.symm
  refine pushforward_ne_smul
    ((⟨Components.cycle (C := C), (Components.cycle (C := C)).continuous⟩ :
      C((Components.three (C := C)).surface.carrier, _)).comp
      ⟨Components.cycle (C := C), (Components.cycle (C := C)).continuous⟩) (fun hc => ?_) a ?_
  · exact Bool.false_ne_true (congrArg
      (fun ψ : LocallyConstant (Components.three (C := C)).surface.carrier Bool =>
        ψ (Sum.inl (Sum.inl Components.point))) hc)
  · rw [Colouring.pushforward_comp, ← he]
    exact LinearMap.ext ha

end Colourings

section MappingTori

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

/-- **The trace formula**: the value at `f` is the class of an operator of `f` whose trace is the
number of a closed cobordism which is the mapping torus of `f`. -/
theorem exists_mappingTorus_eq_trace (hZ : IsGraphFunctor obj map μ ε) {S : DecoratedSurface C}
    (hS : S.marks = ∅)
    (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    ∃ (e : obj S ≃ₗ[ℂ] obj S)
      (N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty),
      quantumRepresentation hZ S hS (QuotientGroup.mk f) = QuotientGroup.mk e ∧
        IsCylinderOperator map (diffeomorphism f) (ModuleCat.ofHom e.toLinearMap) ∧
        Nonempty (N.toBordismB.carrier ≃ₜ MappingTorusB (diffeomorphism f).toHomeomorph) ∧
        closedValue map ε N = LinearMap.trace ℂ (obj S) e.toLinearMap := by
  have he : IsCylinderOperator map (diffeomorphism f)
      (ModuleCat.ofHom (cylinderAutomorphism hZ hS f).toLinearMap) :=
    ⟨_, isMappingCylinder_mappingCylinder hS f, rfl⟩
  obtain ⟨N, hN, h⟩ :=
    FurtherTheory.MappingTorusTrace.exists_closedValue_mappingTorus_eq_trace hZ hS _
      f.2.1.1.2.2 he
  exact ⟨_, N, rfl, he, hN, h⟩

end MappingTori

section Functors

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε) {S T : DecoratedSurface C} (hS : S.marks = ∅)
  (hT : T.marks = ∅)

/-- **Change of the surface**: a diffeomorphism `h` from `S` to `T` carries the representation on
`S` to that on `T` by its operator. -/
theorem apply_of_conj {h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hh : S.surface.orientation.Preserves T.surface.orientation h) {u : obj S ≃ₗ[k] obj T}
    (hu : IsCylinderOperator map h (ModuleCat.ofHom u.toLinearMap))
    (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
    (g : Surface.diffeoGroup T.surface.orientation (∅ : Set T.surface.carrier))
    (hfg : ∀ x, diffeomorphism g (h x) = h (diffeomorphism f x)) {e : obj S ≃ₗ[k] obj S}
    (he : quantumRepresentation hZ S hS (QuotientGroup.mk f) = QuotientGroup.mk e) :
    quantumRepresentation hZ T hT (QuotientGroup.mk g) =
      QuotientGroup.mk (u.symm ≪≫ₗ e ≪≫ₗ u) := by
  obtain ⟨H, hH, hHu⟩ := hu
  obtain ⟨Y, hY⟩ : ∃ Y : DecoratedCobordism S T, Y.IsMappingCylinder ((diffeomorphism f).trans h) :=
    ⟨_, FurtherTheory.RTMappingClasses.isMappingCylinder_plain hS hT _
      (Manifold.Orientation.Preserves.diffeomorph_trans f.2.1.1.2.2 hh)⟩
  obtain ⟨a, ha⟩ := FurtherTheory.RTMappingClasses.exists_smul_comp hZ hS hS hT f.2.1.1.2.2 hh
    (isMappingCylinder_mappingCylinder hS f) hH hY
  rw [show (diffeomorphism f).trans h = h.trans (diffeomorphism g) from
    Diffeomorph.ext fun x => (hfg x).symm] at hY
  obtain ⟨b, hb⟩ := FurtherTheory.RTMappingClasses.exists_smul_comp hZ hS hT hT hh g.2.1.1.2.2 hH
    (isMappingCylinder_mappingCylinder hT g) hY
  obtain ⟨c, hc⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1
    (show (QuotientGroup.mk (cylinderAutomorphism hZ hS f) :
      LinearEquiv.ProjGenLinGroup k (obj S)) = QuotientGroup.mk e from he)
  replace hHu : map H = ModuleCat.ofHom u.toLinearMap := hHu
  rw [hHu] at ha hb
  have ha' : ∀ x, u (cylinderAutomorphism hZ hS f x) = a • (map Y).hom x := fun x =>
    congrArg (fun q : obj S ⟶ obj T => q.hom x) ha
  have hb' : ∀ x, cylinderAutomorphism hZ hT g (u x) = b • (map Y).hom x := fun x =>
    congrArg (fun q : obj S ⟶ obj T => q.hom x) hb
  refine (LinearEquiv.mk_eq_mk_iff_exists_smul (f := cylinderAutomorphism hZ hT g)).2
    ⟨c * a * b⁻¹, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := u.surjective y
  rw [hb', smul_smul, inv_mul_cancel_right, mul_smul, ← ha', LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, u.symm_apply_apply, hc, Units.smul_def, Units.smul_def, map_smul]

/-- **Disjoint unions**: a mapping class which preserves the two parts of a disjoint union acts by
the tensor product of what it does on the parts. -/
theorem apply_sum (hST : (S.sum T).marks = ∅)
    (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
    (g : Surface.diffeoGroup T.surface.orientation (∅ : Set T.surface.carrier))
    (F : Surface.diffeoGroup (S.sum T).surface.orientation (∅ : Set (S.sum T).surface.carrier))
    (hF : ∀ z, diffeomorphism F z = Sum.map (diffeomorphism f) (diffeomorphism g) z)
    {e : obj S ≃ₗ[k] obj S} {e' : obj T ≃ₗ[k] obj T}
    (he : quantumRepresentation hZ S hS (QuotientGroup.mk f) = QuotientGroup.mk e)
    (he' : quantumRepresentation hZ T hT (QuotientGroup.mk g) = QuotientGroup.mk e') :
    quantumRepresentation hZ (S.sum T) hST (QuotientGroup.mk F) =
      QuotientGroup.mk ((μ S T).toLinearEquiv.symm ≪≫ₗ TensorProduct.congr e e' ≪≫ₗ
        (μ S T).toLinearEquiv) := by
  obtain ⟨c, hc⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1
    (show (QuotientGroup.mk (cylinderAutomorphism hZ hS f) :
      LinearEquiv.ProjGenLinGroup k (obj S)) = QuotientGroup.mk e from he)
  obtain ⟨c', hc'⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1
    (show (QuotientGroup.mk (cylinderAutomorphism hZ hT g) :
      LinearEquiv.ProjGenLinGroup k (obj T)) = QuotientGroup.mk e' from he')
  have hd : diffeomorphism F =
      ClosedOrientedManifold.sumCongr (diffeomorphism f) (diffeomorphism g) :=
    Diffeomorph.ext hF
  have hY := isMappingCylinder_mappingCylinder hST F
  rw [hd] at hY
  have h := FurtherTheory.RTMappingClasses.tensor_map_comp hZ hS hS hT hT f.2.1.1.2.2 g.2.1.1.2.2
    (isMappingCylinder_mappingCylinder hS f) (isMappingCylinder_mappingCylinder hT g) hY
  refine (LinearEquiv.mk_eq_mk_iff_exists_smul (f := cylinderAutomorphism hZ hST F)).2
    ⟨c * c', fun y => ?_⟩
  obtain ⟨t, rfl⟩ := (μ S T).toLinearEquiv.surjective y
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  have hF' : cylinderAutomorphism hZ hST F ((μ S T).toLinearEquiv t) = (μ S T).toLinearEquiv
      (TensorProduct.congr (cylinderAutomorphism hZ hS f) (cylinderAutomorphism hZ hT g) t) :=
    congrArg (fun q : obj S ⊗ obj T ⟶ obj (S.sum T) => q.hom t) h.symm
  rw [hF', Units.smul_def, ← map_smul, Units.val_mul]
  have key : (TensorProduct.congr e e').toLinearMap = ((c : k) * c') •
      (TensorProduct.congr (cylinderAutomorphism hZ hS f)
        (cylinderAutomorphism hZ hT g)).toLinearMap := by
    refine TensorProduct.ext' fun x y => ?_
    simp [hc, hc', Units.smul_def, TensorProduct.smul_tmul', smul_smul, mul_comm]
  exact congrArg _ (LinearMap.congr_fun key t)

/-- Every mapping class has an invertible operator, whose class is the value. -/
theorem exists_operator
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : f.toHomeomorph ∈ Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    ∃ e : obj S ≃ₗ[k] obj S, IsCylinderOperator map f (ModuleCat.ofHom e.toLinearMap) ∧
      quantumRepresentation hZ S hS (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩) =
        QuotientGroup.mk e := by
  let g : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier) :=
    ⟨f.toHomeomorph, hf⟩
  have hM := isMappingCylinder_mappingCylinder hS g
  rw [show diffeomorphism g = f from Diffeomorph.ext fun _ => rfl] at hM
  exact ⟨cylinderAutomorphism hZ hS g, ⟨_, hM, rfl⟩, rfl⟩

/-- The value at the class of `f` is the class of the map of any mapping cylinder of `f`. -/
theorem apply_of_isMappingCylinder
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : f.toHomeomorph ∈ Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
    {M : DecoratedCobordism S S} (hM : M.IsMappingCylinder f)
    {e : obj S ≃ₗ[k] obj S} (he : map M = ModuleCat.ofHom e.toLinearMap) :
    quantumRepresentation hZ S hS (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩) =
      QuotientGroup.mk e := by
  obtain ⟨e', he', h⟩ := exists_operator hZ hS f hf
  obtain rfl : e = e' := LinearEquiv.toLinearMap_injective (congrArg ModuleCat.Hom.hom
    (RTTheoryTest.isOperator_unique (fun M M' => hZ.map_congr M M') ⟨M, hM, he⟩ he'))
  exact h

/-- The only homomorphism whose value at every class is the class of an operator. -/
theorem isQuantumRepresentation_iff
    (ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      LinearEquiv.ProjGenLinGroup k (obj S)) :
    IsQuantumRepresentation map S hS ρ ↔ ρ = quantumRepresentation hZ S hS := by
  constructor
  · intro hρ
    refine MonoidHom.ext fun x => ?_
    induction x using QuotientGroup.induction_on with
    | _ f =>
      obtain ⟨e, ⟨M, hM, he⟩, h⟩ := hρ (diffeomorphism f) f.2
      exact h.trans (apply_of_isMappingCylinder hZ hS (diffeomorphism f) f.2 hM he).symm
  · rintro rfl f hf
    exact exists_operator hZ hS f hf

include hZ hS in
/-- The anomaly: the operator of `f` after that of `g` is that of `f ∘ g` times a non-zero
scalar. -/
theorem exists_anomaly
    (f g : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
    {φ χ ψ : obj S ⟶ obj S}
    (hφ : IsCylinderOperator map (diffeomorphism g) φ)
    (hχ : IsCylinderOperator map (diffeomorphism f) χ)
    (hψ : IsCylinderOperator map (diffeomorphism (f * g)) ψ) :
    ∃ c : kˣ, φ ≫ χ = (c : k) • ψ := by
  obtain ⟨A, hA, rfl⟩ := hφ
  obtain ⟨B, hB, rfl⟩ := hχ
  obtain ⟨Y, hY, rfl⟩ := hψ
  exact FurtherTheory.RTMappingClasses.exists_smul_comp hZ hS hS hS g.2.1.1.2.2 f.2.1.1.2.2
    hA hB (by convert hY using 1; exact Diffeomorph.ext fun x => rfl)

/-- **Projectivity**: two classes have one value exactly when their operators differ by a non-zero
scalar. -/
theorem apply_eq_apply_iff
    (f g : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
    {φ χ : obj S ⟶ obj S} (hφ : IsCylinderOperator map (diffeomorphism f) φ)
    (hχ : IsCylinderOperator map (diffeomorphism g) χ) :
    quantumRepresentation hZ S hS (QuotientGroup.mk f) =
        quantumRepresentation hZ S hS (QuotientGroup.mk g) ↔ ∃ c : kˣ, χ = (c : k) • φ := by
  obtain ⟨e, he, hef⟩ := exists_operator hZ hS (diffeomorphism f) f.2
  obtain ⟨e', he', heg⟩ := exists_operator hZ hS (diffeomorphism g) g.2
  obtain rfl := RTTheoryTest.isOperator_unique (fun M M' => hZ.map_congr M M') hφ he
  obtain rfl := RTTheoryTest.isOperator_unique (fun M M' => hZ.map_congr M M') hχ he'
  rw [show (⟨(diffeomorphism f).toHomeomorph, f.2⟩ :
      Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) = f from rfl] at hef
  rw [show (⟨(diffeomorphism g).toHomeomorph, g.2⟩ :
      Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) = g from rfl] at heg
  rw [hef, heg, LinearEquiv.mk_eq_mk_iff_exists_smul]
  exact exists_congr fun c => ⟨fun h => ModuleCat.hom_ext (LinearMap.ext h),
    fun h x => congrArg (fun q : obj S ⟶ obj S => q.hom x) h⟩

/-- On the empty surface every mapping class acts trivially. -/
theorem apply_empty :
    quantumRepresentation hZ (DecoratedSurface.empty : DecoratedSurface C) rfl = 1 := by
  refine ((isQuantumRepresentation_iff hZ rfl 1).1 fun f _ => ⟨LinearEquiv.refl k _, ?_, rfl⟩).symm
  obtain rfl : f = Diffeomorph.refl (𝓡 2) _ ∞ := Diffeomorph.ext fun x => isEmptyElim x
  obtain ⟨M, -, hM⟩ :=
    DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty : DecoratedSurface C)
  exact ⟨M, hM, hZ.map_id _ M hM⟩

end Functors

section Theory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The source's notion given back**: for a Reshetikhin–Turaev theory this is the one
homomorphism which sends the class of `f` to the class of the theory's value on `M_f`. -/
theorem existsUnique_of_theory (Z : RTTheory k θ D) (S : DecoratedSurface C) (hS : S.marks = ∅) :
    IsQuantumRepresentation Z.map S hS (quantumRepresentation Z.isGraphTQFT.1 S hS) ∧
      ∀ ρ, IsQuantumRepresentation Z.map S hS ρ →
        ρ = quantumRepresentation Z.isGraphTQFT.1 S hS :=
  ⟨(isQuantumRepresentation_iff _ hS _).2 rfl,
    fun ρ hρ => (isQuantumRepresentation_iff _ hS ρ).1 hρ⟩

end Theory

section ColouringTheory

open FurtherTheory

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- On functions on a finite set the trace of precomposition counts fixed points. -/
theorem trace_funLeft {B : Type} [Finite B] (g : B → B) :
    LinearMap.trace ℂ (B → ℂ) (LinearMap.funLeft ℂ ℂ g) = Nat.card {b // g b = b} := by
  classical
  let _ := Fintype.ofFinite B
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ B), Matrix.trace,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Pi.single_apply]

omit [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The colourings of a mapping torus are the colourings fixed by the monodromy. -/
theorem natCard_colourings_mappingTorus {X : Type} [TopologicalSpace X] (φ : X ≃ₜ X) (κ : Type) :
    Nat.card (LocallyConstant (MappingTorusB φ) κ) =
      Nat.card {ψ : LocallyConstant X κ // ψ.comap (φ : C(X, X)) = ψ} := by
  let fibre : C(X, MappingTorusB φ) :=
    ⟨fun x => MappingTorusB.mk φ (x, 0),
      (MappingTorusB.continuous_mk φ).comp (continuous_id.prodMk continuous_const)⟩
  have height : ∀ (c : LocallyConstant (MappingTorusB φ) κ) (x : X) (t : ℝ),
      c (MappingTorusB.mk φ (x, t)) = c (fibre x) := fun c x t =>
    (c.isLocallyConstant.comp_continuous ((MappingTorusB.continuous_mk φ).comp
      (continuous_const.prodMk continuous_id))).apply_eq_of_preconnectedSpace t 0
  refine Nat.card_congr
    { toFun := fun c => ⟨c.comap fibre, LocallyConstant.ext fun x => ?_⟩
      invFun := fun ψ => ⟨MappingTorusB.lift φ (fun a => ψ.1 a.1)
        (fun a => LocallyConstant.congr_fun ψ.2 a.1), ?_⟩
      left_inv := fun c => LocallyConstant.ext fun q => ?_
      right_inv := fun ψ => Subtype.ext (LocallyConstant.ext fun x => rfl) }
  · change c (fibre (φ x)) = c (fibre x)
    rw [← height c (φ x) (0 + 1), MappingTorusB.mk_apply_add_one]
    rfl
  · intro U
    rw [← (MappingTorusB.isQuotientMap_mk φ).isOpen_preimage]
    exact (ψ.1.isLocallyConstant U).preimage continuous_fst
  · induction q using MappingTorusB.ind with
    | h a => exact (height c a.1 a.2).symm

/-- In the colouring theory every mapping class of a connected surface acts trivially. -/
theorem apply_connected {S : DecoratedSurface C} (hS : S.marks = ∅)
    [PreconnectedSpace S.surface.carrier] :
    quantumRepresentation (ColouringGraphFunctor.isGraphFunctor (C := C) ℂ Bool) S hS = 1 := by
  refine ((isQuantumRepresentation_iff _ hS 1).1 fun f hf =>
    ⟨LinearEquiv.refl ℂ _, ?_, rfl⟩).symm
  obtain ⟨e, ⟨M, hM, he⟩, -⟩ :=
    exists_operator (ColouringGraphFunctor.isGraphFunctor (C := C) ℂ Bool) hS f hf
  refine ⟨M, hM, (ColouringGraphFunctor.map_eq_pushforward ℂ Bool hf.1.1.2.2 hM).trans ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun ψ => congrArg v ?_)
  exact LocallyConstant.ext fun x => ψ.apply_eq_of_preconnectedSpace _ _

/-- **Mapping tori**: in the colouring theory the number of a closed cobordism which is the
mapping torus of `f` is the trace of the operator of `f`. -/
theorem closedValue_mappingTorus {S : DecoratedSurface C}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : f.toHomeomorph ∈ Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
    (N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (h : N.toBordismB.carrier ≃ₜ MappingTorusB f.toHomeomorph)
    {φ : ColouringGraphFunctor.obj ℂ Bool S ⟶ ColouringGraphFunctor.obj ℂ Bool S}
    (hφ : IsCylinderOperator (ColouringGraphFunctor.map ℂ Bool) f φ) :
    closedValue (ColouringGraphFunctor.map ℂ Bool) (ColouringGraphFunctor.unit ℂ Bool) N =
      LinearMap.trace ℂ _ φ.hom := by
  classical
  obtain ⟨M, hM, rfl⟩ := hφ
  beta_reduce
  rw [ColouringGraphFunctor.map_eq_pushforward ℂ Bool hf.1.1.2.2 hM]
  refine Eq.trans ?_ (trace_funLeft (LocallyConstant.comap
    (⟨f, f.continuous⟩ : C(S.surface.carrier, S.surface.carrier)))).symm
  refine Eq.trans ?_ (congrArg Nat.cast ((Nat.card_congr (LocallyConstant.congrLeft h)).trans
    (natCard_colourings_mappingTorus f.toHomeomorph Bool)))
  let _ := Fintype.ofFinite (LocallyConstant N.toBordismB.carrier Bool)
  obtain ⟨c₀, hc₀⟩ := Colouring.exists_forall_eq_empty 2 Bool
  unfold closedValue fillingVector
  apply (ColouringGraphFunctor.unit (C := C) ℂ Bool).toLinearEquiv.injective
  refine ((ColouringGraphFunctor.unit (C := C) ℂ Bool).toLinearEquiv.apply_symm_apply _).trans ?_
  funext ψ
  rw [Nat.card_eq_fintype_card]
  change Colouring.colourMap ℂ Bool N.toBordismB (Colouring.unitMap ℂ Bool 2 1) ψ = _
  refine (LinearMap.spanMap_apply (k := ℂ) _ _ _ ψ).trans ?_
  refine (Finset.sum_congr rfl fun c _ => if_pos ((hc₀ _).trans (hc₀ ψ).symm)).trans ?_
  change ∑ _c : LocallyConstant N.toBordismB.carrier Bool, (1 : ℂ) =
    ((Fintype.card (LocallyConstant N.toBordismB.carrier Bool) : ℕ) : ℂ)
  simp

end ColouringTheory

end DefectTQFT.QuantumRepresentationTest

end
