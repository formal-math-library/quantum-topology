/-
Tests for Reshetikhin–Turaev theories, vectors, operators and quantum representations.
-/
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.CGP.SurgeryPresentation.Sanity
import Canon.DGGPR.CobordismOperations.Sanity
import Canon.DefectTQFT.FRS.Witnesses.OneFieldFilling.Filling
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.CGP.CylinderGluing
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.CylinderNecessary
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.DefectTQFT.FRS.ScalarTheory
import Canon.Lemmas.DefectTQFT.RT.Components
import Canon.Lemmas.DefectTQFT.RT.CylinderUnique
import Canon.Lemmas.DefectTQFT.RT.RoundSurgery
import Canon.Lemmas.DGGPR.EmptyTheory
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.ReshetikhinTuraev.GraphTQFT.Sanity

/-!
# Tests for Reshetikhin–Turaev theories

* A theory exists only for a modular category and a square root of its dimension; it gives a
  closed diagram of value `a` in the 3-sphere of weight `n` the number `(D/Δ)^n D⁻¹ a`, so the
  unknot coloured by `X` the multiple by `dim X`.
* A theory gives the 3-sphere of weight `n` the number `(D/Δ)^n D⁻¹`, the empty surface a line,
  composites the transported vectors; its vectors span; no data are a theory for two roots `D`.
* The cobordisms without points and the powers of two of the weights are no theories; on them
  vectors and numbers are computed.
* Every orientation-preserving diffeomorphism of surfaces without marked points has an operator,
  and the identity of the surface has the identity; an operator, with marked points or not, is
  unique in a theory and does not depend on the cylinder, and composites of diffeomorphisms
  carrying the Lagrangian subspaces go to composites.
* Every graph invariant of a manifold is the number of a closed cobordism in every theory; so
  surgery gives a manifold that is not simply connected, `S² × S¹`, the number `1`, where the
  3-sphere has `D⁻¹`; super vector spaces have no theory.
* A diffeomorphism with an operator preserves orientation.
* On the functions on components an operator is the permutation, and three spheres have a
  quantum representation in which the cyclic permutation is not its own inverse.
* The world sheet given by the disc with one boundary field has the unit ball with the drawn graph
  as connecting manifold: its vector is the correlator in every theory, and where the maps multiply
  the numbers on the coupons it is the field.
* A quantum representation of a theory is unique and exists on the empty surface and on the
  sphere; lines give the trivial one, zero maps none.
-/

noncomputable section

open CategoryTheory MonoidalCategory BordismB DGGPR TensorCat
open groupCohomology groupCohomology.mulAbelianCocycles₃
open scoped Manifold ContDiff

universe v u

namespace DefectTQFT.RTTheoryTest

/-- The semion category. -/
abbrev Semion := VecG ℂ (toCocycle VecG.semion)

section Examples

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Three times the identity of the line. -/
def triple : 𝟙_ (ModuleCat.{0} ℂ) ≅ 𝟙_ (ModuleCat.{0} ℂ) :=
  (LinearEquiv.smulOfUnit (R := ℂ) (M := ℂ) (Units.mk0 3 (by norm_num))).toModuleIso

/-- On lines, a cobordism acts by a power of two given by its weight. -/
def weightMap {S T : DecoratedSurface C} (M : DecoratedCobordism S T) :
    𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) :=
  (2 : ℂ) ^ M.weight • 𝟙 (𝟙_ (ModuleCat.{0} ℂ))

/-- The lines over the decorated surfaces. -/
abbrev lineObj (C : Type u) (_ : DecoratedSurface C) : ModuleCat.{0} ℂ := 𝟙_ (ModuleCat.{0} ℂ)

/-- On lines, every cobordism acts by zero. -/
def zeroMap {S T : DecoratedSurface C} (_ : DecoratedCobordism S T) :
    lineObj C S ⟶ lineObj C T := 0

/-- A value: a cobordism without points carries `1` to the constant `1`. -/
theorem vector_emptyTheory (S : DecoratedSurface C) [h : IsEmpty S.surface.carrier] (n : ℤ) :
    fillingVector EmptyTheory.map EmptyTheory.unit
        (DecoratedCobordism.ofIsEmpty DecoratedSurface.empty S n) = fun _ => (1 : ℂ) := by
  funext hS
  exact EmptyTheory.linMap_of_isEmpty (DecoratedCobordism.ofIsEmpty DecoratedSurface.empty S n)
    inferInstance _ ⟨inferInstance⟩ hS

/-- A value: in this theory a cobordism with a point has the vector zero. -/
theorem vector_emptyTheory_of_nonempty {S : DecoratedSurface C}
    (M : DecoratedCobordism DecoratedSurface.empty S) [Nonempty M.toBordismB.carrier] :
    fillingVector EmptyTheory.map EmptyTheory.unit M = 0 := by
  change (EmptyTheory.unit.hom ≫ EmptyTheory.map M).hom (1 : ℂ) = 0
  rw [EmptyTheory.map_eq_zero]
  rfl

/-- A value: with the unit scaled by three the vector is three times the power of two. -/
theorem vector_weightMap {S : DecoratedSurface C}
    (M : DecoratedCobordism DecoratedSurface.empty S) :
    Eq (α := ℂ) (fillingVector (obj := lineObj C) weightMap triple M) (3 * 2 ^ M.weight) := by
  change ((2 : ℂ) ^ M.weight * ((3 : ℂ) * 1) : ℂ) = (3 : ℂ) * 2 ^ M.weight
  rw [mul_one, mul_comm]

/-- A value: the number does not see the scale of the unit. -/
theorem value_weightMap
    (M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty) :
    closedValue (obj := lineObj C) weightMap triple M = (2 : ℂ) ^ M.weight := by
  change ((3 : ℂ))⁻¹ * ((2 : ℂ) ^ M.weight * ((3 : ℂ) * 1)) = _
  field_simp

/-- A value: the empty cobordism of weight `n` has the number `1` without points. -/
theorem value_emptyTheory (n : ℤ) :
    closedValue EmptyTheory.map EmptyTheory.unit (DecoratedCobordism.ofIsEmpty
      (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty n) = 1 := by
  change (EmptyTheory.unit (C := C)).inv.hom (fillingVector EmptyTheory.map EmptyTheory.unit _) = 1
  rw [vector_emptyTheory]
  rfl

/-- The operator of the identity of the empty surface is the identity, not the zero of a
cobordism of weight zero with points. -/
theorem isOperator_refl_emptyTheory
    {φ : EmptyTheory.obj DecoratedSurface.empty ⟶ EmptyTheory.obj DecoratedSurface.empty}
    (h : IsCylinderOperator EmptyTheory.map (Diffeomorph.refl (𝓡 2)
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ∞) φ) : φ = 𝟙 _ := by
  obtain ⟨M, hM, rfl⟩ := h
  exact EmptyTheory.isGraphFunctor.map_id _ M hM

/-- An operator comes from weight zero. -/
theorem isOperator_weightMap {S T : DecoratedSurface C}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {φ : lineObj C S ⟶ lineObj C T} (h : IsCylinderOperator (obj := lineObj C) weightMap f φ) :
    φ = 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) := by
  obtain ⟨M, ⟨ψ, -, -, hw⟩, rfl⟩ := h
  change (2 : ℂ) ^ M.weight • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) = _
  rw [hw, zpow_zero, one_smul]

/-- A value: on the functions on components the operator of a diffeomorphism is its
permutation. -/
theorem isOperator_components {S T : DecoratedSurface C}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {φ : Components.obj S ⟶ Components.obj T} (h : IsCylinderOperator Components.map f φ) :
    φ = ModuleCat.ofHom (Components.permute f.toHomeomorph).toLinearMap := by
  obtain ⟨M, hM, rfl⟩ := h
  exact Components.map_eq_of_isMappingCylinder hM

/-- Operators exist with marked points too: a sphere with two of them has one in all data, for
the identity. -/
theorem exists_isOperator_two_marks :
    ∃ S : DecoratedSurface (QuantumGroup.UnrolledSl2.WeightModuleB 2), S.marks.ncard = 2 ∧
      ∀ {obj : DecoratedSurface (QuantumGroup.UnrolledSl2.WeightModuleB 2) → ModuleCat.{0} ℂ}
        (map : ∀ {S T : DecoratedSurface (QuantumGroup.UnrolledSl2.WeightModuleB 2)},
          DecoratedCobordism S T → (obj S ⟶ obj T)),
        ∃ φ, IsCylinderOperator map (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) φ := by
  obtain ⟨S, M, hn, -, hM⟩ := CobordismOperationsTest.exists_isMappingCylinder_two_marks
  exact ⟨S, hn, fun map => ⟨map M, M, hM, rfl⟩⟩

/-- Real example: on the functions on components every closed surface without marked points has
a quantum representation, by the permutations of its components. -/
theorem exists_isQuantumRepresentation_components (S : DecoratedSurface C) (hS : S.marks = ∅) :
    ∃ ρ, IsQuantumRepresentation Components.map S hS ρ := by
  obtain ⟨ρ, hρ⟩ := Components.exists_representation S
  refine ⟨ρ, fun f hf => ?_⟩
  obtain ⟨M, hM, h⟩ := Components.exists_cylinder_map hS hS f hf.1.1.2.2
  exact ⟨_, ⟨M, hM, h⟩, hρ ⟨f.toHomeomorph, hf⟩⟩

/-- Real example: three spheres have a quantum representation in which the cyclic permutation
acts by the class of its permutation of components. -/
theorem exists_isQuantumRepresentation_three :
    ∃ ρ, IsQuantumRepresentation Components.map (Components.three : DecoratedSurface C)
      Components.marks_three ρ ∧
      ρ (QuotientGroup.mk ⟨Components.cycle.toHomeomorph, Components.cycle_mem⟩) =
        QuotientGroup.mk (Components.permute Components.cycle.toHomeomorph) := by
  obtain ⟨ρ, hρ⟩ := Components.exists_representation (Components.three : DecoratedSurface C)
  refine ⟨ρ, fun f hf => ?_, hρ _⟩
  obtain ⟨M, hM, h⟩ :=
    Components.exists_cylinder_map Components.marks_three Components.marks_three f hf.1.1.2.2
  exact ⟨_, ⟨M, hM, h⟩, hρ ⟨f.toHomeomorph, hf⟩⟩

/-- The example is not trivial: its class of the cyclic permutation is not its own inverse. -/
theorem isQuantumRepresentation_three_ne_inv :
    ∃ ρ, IsQuantumRepresentation Components.map (Components.three : DecoratedSurface C)
      Components.marks_three ρ ∧
      ρ (QuotientGroup.mk ⟨Components.cycle.toHomeomorph, Components.cycle_mem⟩) ≠
        (ρ (QuotientGroup.mk ⟨Components.cycle.toHomeomorph, Components.cycle_mem⟩))⁻¹ := by
  obtain ⟨ρ, h, hc⟩ := exists_isQuantumRepresentation_three (C := C)
  refine ⟨ρ, h, ?_⟩
  rw [hc]
  exact Components.mk_cycle_ne_mk_symm

end Examples

section Cylinders

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {S T : DecoratedSurface C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A surface without marked points has no vertical ribbon. -/
theorem verticalFigure_of_no_marks (hT : T.marks = ∅) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (j : ℝ → T.surface.carrier → X) :
    verticalFigure T j = (∅, ∅) := by
  refine Prod.ext (Set.eq_empty_of_forall_notMem ?_) rfl
  rintro z ⟨p, hp, -⟩
  rw [hT] at hp
  exact hp

/-- The mapping cylinder of a diffeomorphism of surfaces without marked points. -/
def plainCylinder (hS : S.marks = ∅) (hT : T.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) : DecoratedCobordism S T :=
  DecoratedCobordism.plain hS hT ((BordismB.cylinder T.surface).relabelIn f hf) 0

/-- It is a mapping cylinder. -/
theorem isMappingCylinder_plainCylinder (hS : S.marks = ∅) (hT : T.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    (plainCylinder hS hT f hf).IsMappingCylinder f :=
  ⟨BordismB.cylinderDiffeomorph T.surface, CGP.isCylinderMap_relabelIn_cylinder f hf,
    (CobordismGraph.figure_withoutRibbons hS hT _).trans (verticalFigure_of_no_marks hT _).symm,
    rfl⟩

/-- **Operators exist**: every orientation-preserving diffeomorphism of surfaces without marked
points has one in all data, whatever the Lagrangian subspaces are. -/
theorem exists_isOperator (hS : S.marks = ∅) (hT : T.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    ∃ φ, IsCylinderOperator map f φ :=
  ⟨_, _, isMappingCylinder_plainCylinder hS hT f hf, rfl⟩

/-- What fails: a diffeomorphism that does not preserve orientation has no operator. -/
theorem preserves_of_isOperator {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {φ : obj S ⟶ obj T} (h : IsCylinderOperator map f φ) :
    S.surface.orientation.Preserves T.surface.orientation f := by
  obtain ⟨M, ⟨ψ, hψ, -, -⟩, -⟩ := h
  exact hψ.preserves

/-- **Operators compose**: where the first diffeomorphism carries one Lagrangian subspace to the
other, the composite of the operators is an operator of the composite, with no scalar. -/
theorem isOperator_comp
    (hcongr : ∀ {R U : DecoratedSurface C} (M M' : DecoratedCobordism R U),
      M.IsDiffeomorphic M' → map M = map M')
    (hcomp : ∀ {R R' U : DecoratedSurface C} (M : DecoratedCobordism R R')
      (N : DecoratedCobordism R' U) (X : DecoratedCobordism R U),
      M.IsGluing N X → map X = map M ≫ map N)
    {U : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅) (hU : U.marks = ∅)
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier}
    (hL : S.lagrangian.comap (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1
      ⟨f, f.continuous⟩) = T.lagrangian)
    {φ : obj S ⟶ obj T} {χ : obj T ⟶ obj U} (hφ : IsCylinderOperator map f φ)
    (hχ : IsCylinderOperator map g χ) : IsCylinderOperator map (f.trans g) (φ ≫ χ) := by
  have hf := preserves_of_isOperator hφ
  have hg := preserves_of_isOperator hχ
  obtain ⟨A, hA, rfl⟩ := hφ
  obtain ⟨B, hB, rfl⟩ := hχ
  have hfg : S.surface.orientation.Preserves U.surface.orientation (f.trans g) :=
    Manifold.Orientation.Preserves.diffeomorph_trans hf hg
  obtain ⟨X, j₁, j₂, hj⟩ := BordismB.exists_isGluing ((BordismB.cylinder T.surface).relabelIn f hf)
    ((BordismB.cylinder U.surface).relabelIn g hg)
  have heq : X.Equiv ((BordismB.cylinder U.surface).relabelIn (f.trans g) hfg) := by
    refine Hom.mk_eq_mk_iff.1 ?_
    rw [← Hom.mk_comp_mk_eq_of_isGluing hj,
      ← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf),
      ← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder g hg),
      ← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder (f.trans g) hfg)]
    exact Hom.ofDiffeo_comp_ofDiffeo f hf g hg
  obtain ⟨β, hβ, hLag⟩ := T.isLagrangian
  have hnone := CobordismGraph.support_withoutRibbons hS hU X
  have hglue : (plainCylinder hS hT f hf).IsGluing (plainCylinder hT hU g hg)
      (DecoratedCobordism.plain hS hU X 0) := by
    refine ⟨j₁, j₂, hj, ?_, ?_, ?_, β, hβ, ?_⟩
    · exact CobordismOperationsTest.eq_union_image_of_empty hnone
        (CobordismGraph.support_withoutRibbons hS hT _)
        (CobordismGraph.support_withoutRibbons hT hU _) _ _
    · refine CobordismOperationsTest.eq_union_image_of_empty
        (Set.eq_empty_of_forall_notMem fun z hz => ?_)
        (congrArg Prod.fst (CobordismGraph.figure_withoutRibbons hS hT _))
        (congrArg Prod.fst (CobordismGraph.figure_withoutRibbons hT hU _)) _ _
      exact ((congrArg Prod.fst (CobordismGraph.figure_withoutRibbons hS hU X)).le hz.1 :
        z ∈ (∅ : Set _))
    · exact CobordismOperationsTest.eq_union_image_of_empty
        (congrArg Prod.snd (CobordismGraph.figure_withoutRibbons hS hU X))
        (congrArg Prod.snd (CobordismGraph.figure_withoutRibbons hS hT _))
        (congrArg Prod.snd (CobordismGraph.figure_withoutRibbons hT hU _)) _ _
    · change (0 : ℤ) = 0 + 0 - β.maslovIndexB
        (((BordismB.cylinder T.surface).relabelIn f hf).pushLagrangian S.lagrangian) _ _
      rw [BordismB.relabelIn_cylinder_pushLagrangian f hf, hL,
        LinearMap.BilinForm.maslovIndex_eq_zero_of_isotropic β hLag.1]
      rfl
  refine ⟨_, isMappingCylinder_plainCylinder hS hU (f.trans g) hfg, ?_⟩
  obtain ⟨ψ, hψ⟩ := heq
  show map _ = map A ≫ map B
  rw [hcongr A _ (RTCylinder.isDiffeomorphic hA (isMappingCylinder_plainCylinder hS hT f hf)),
    hcongr B _ (RTCylinder.isDiffeomorphic hB (isMappingCylinder_plainCylinder hT hU g hg)),
    ← hcomp _ _ _ hglue]
  refine (hcongr (DecoratedCobordism.plain hS hU X 0) (plainCylinder hS hU (f.trans g) hfg)
    ⟨ψ, hψ, ?_, rfl⟩).symm
  change (CobordismGraph.withoutRibbons hS hU X).figure.map ψ =
    (CobordismGraph.withoutRibbons hS hU _).figure
  rw [CobordismGraph.figure_withoutRibbons, CobordismGraph.figure_withoutRibbons]
  exact Prod.ext (Set.image_empty _) (Set.image_empty _)

/-- An operator is unique where the maps see cobordisms up to diffeomorphism, also with marked
points: every cylinder of the diffeomorphism gives it. -/
theorem isOperator_unique
    (hZ : ∀ M M' : DecoratedCobordism S T, M.IsDiffeomorphic M' → map M = map M')
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {φ φ' : obj S ⟶ obj T} (h : IsCylinderOperator map f φ) (h' : IsCylinderOperator map f φ') :
    φ = φ' := by
  obtain ⟨M, hM, rfl⟩ := h
  obtain ⟨M', hM', rfl⟩ := h'
  exact hZ M M' (RTCylinder.isDiffeomorphic hM hM')

/-- A member of the group of diffeomorphisms, as a diffeomorphism. -/
def diffeoOf
    (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier where
  toEquiv := (f : S.surface.carrier ≃ₜ S.surface.carrier).toEquiv
  contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup f.2
  contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup f.2

/-- The class of any invertible operator is the value of a quantum representation. -/
theorem representation_apply 
    (hZ : ∀ M M' : DecoratedCobordism S S, M.IsDiffeomorphic M' → map M = map M')
    {ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (obj S ≃ₗ[k] obj S) ⧸ Subgroup.center (obj S ≃ₗ[k] obj S)}
    {hS : S.marks = ∅} (hρ : IsQuantumRepresentation map S hS ρ)
    (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
    {e : obj S ≃ₗ[k] obj S}
    (he : IsCylinderOperator map (diffeoOf f) (ModuleCat.ofHom e.toLinearMap)) :
    ρ (QuotientGroup.mk f) = QuotientGroup.mk e := by
  obtain ⟨e', he', h⟩ := hρ (diffeoOf f) f.2
  obtain rfl : e = e' := LinearEquiv.toLinearMap_injective
    (congrArg ModuleCat.Hom.hom (isOperator_unique hZ he he'))
  exact h

end Cylinders

section Theory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (Z : RTTheory k θ D)

/-- A theory acts on the line of the empty surface by the number of the cobordism. -/
theorem map_eq_value (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) :
    Z.unit.hom ≫ Z.map X ≫ Z.unit.inv = closedValue Z.map Z.unit X • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change Z.unit.inv.hom ((Z.map X).hom (Z.unit.hom.hom (1 : k))) =
    closedValue Z.map Z.unit X * (1 : k)
  rw [mul_one]
  rfl

/-- A value: the 3-sphere of weight `n` has the number `(D/Δ)^n D⁻¹`. -/
theorem value_voidSphere (hθ : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) (n : ℤ) :
    closedValue Z.map Z.unit (ReshetikhinTuraev.GraphTQFTTest.voidSphere C n) =
      (D / gaussSum k θ (-1)) ^ n * D⁻¹ := by
  have h := (map_eq_value Z _).symm.trans
    (ReshetikhinTuraev.GraphTQFTTest.map_voidSphere hθ hS hD Z.isGraphTQFT n)
  have h1 := congrArg
    (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h
  simpa using h1

/-- Gluing: the vector of a composite is the image of the vector of its first piece. -/
theorem vector_of_isGluing {S T : DecoratedSurface C}
    {M : DecoratedCobordism DecoratedSurface.empty S} {N : DecoratedCobordism S T}
    {X : DecoratedCobordism DecoratedSurface.empty T} (h : M.IsGluing N X) :
    fillingVector Z.map Z.unit X = (Z.map N).hom (fillingVector Z.map Z.unit M) := by
  change (Z.unit.hom ≫ Z.map X).hom (1 : k) = _
  have hc : Z.map X = Z.map M ≫ Z.map N := Z.isGraphTQFT.1.map_comp M N X h
  rw [hc]
  rfl

/-- Diffeomorphic fillings have one vector. -/
theorem vector_congr {S : DecoratedSurface C}
    {M M' : DecoratedCobordism DecoratedSurface.empty S} (h : M.IsDiffeomorphic M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  change (Z.unit.hom ≫ Z.map M).hom (1 : k) = (Z.unit.hom ≫ Z.map M').hom (1 : k)
  have hc : Z.map M = Z.map M' := Z.isGraphTQFT.1.map_congr M M' h
  rw [hc]

/-- The vectors of fillings span every state space. -/
theorem span_vector (S : DecoratedSurface C) :
    Submodule.span k (Set.range fun M : DecoratedCobordism DecoratedSurface.empty S =>
      fillingVector Z.map Z.unit M) = ⊤ :=
  (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings Z.isGraphTQFT.2.1) S

/-- A vector that every cofilling kills is zero. -/
theorem eq_zero_of_cofillings (S : DecoratedSurface C) (x : Z.obj S)
    (h : ∀ N : DecoratedCobordism S DecoratedSurface.empty, (Z.map N).hom x = 0) : x = 0 :=
  SkeinStructure.GraphBasis.IsUniversalConstruction.separates Z.isGraphTQFT.2.1 x h

/-- The space of the empty surface is a line. -/
theorem finrank_obj_empty :
    Module.finrank k (Z.obj (DecoratedSurface.empty : DecoratedSurface C)) = 1 :=
  Z.unit.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self k)

/-- In a theory the operator of the identity is the identity. -/
theorem isOperator_refl_iff {S : DecoratedSurface C} (hS : S.marks = ∅)
    (φ : Z.obj S ⟶ Z.obj S) :
    IsCylinderOperator Z.map (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) φ ↔ φ = 𝟙 (Z.obj S) := by
  have hid : ∀ ψ, IsCylinderOperator Z.map (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ψ →
      ψ = 𝟙 (Z.obj S) := by
    rintro ψ ⟨M, hM, rfl⟩
    exact Z.isGraphTQFT.1.map_id S M hM
  refine ⟨hid φ, ?_⟩
  rintro rfl
  obtain ⟨ψ, hψ⟩ :=
    exists_isOperator (map := Z.map) hS hS (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
    S.surface.orientation.preserves_diffeomorph_refl
  exact hid ψ hψ ▸ hψ

/-- In a theory an operator is unique, whatever the marked points. -/
theorem operator_unique {S T : DecoratedSurface C}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} {φ φ' : Z.obj S ⟶ Z.obj T}
    (h : IsCylinderOperator Z.map f φ) (h' : IsCylinderOperator Z.map f φ') : φ = φ' :=
  isOperator_unique (fun M M' => Z.isGraphTQFT.1.map_congr M M') h h'

/-- In a theory the choice of the cylinder is harmless: the operator is the map of every one. -/
theorem isOperator_iff_forall {S T : DecoratedSurface C}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} {φ : Z.obj S ⟶ Z.obj T} :
    IsCylinderOperator Z.map f φ ↔ (∃ M : DecoratedCobordism S T, M.IsMappingCylinder f) ∧
      ∀ M : DecoratedCobordism S T, M.IsMappingCylinder f → Z.map M = φ :=
  ⟨fun h => ⟨let ⟨M, hM, _⟩ := h; ⟨M, hM⟩, fun M hM => operator_unique Z ⟨M, hM, rfl⟩ h⟩,
    fun ⟨⟨M, hM⟩, h⟩ => ⟨M, hM, h M hM⟩⟩

/-- In a theory an operator of the identity is the identity, with marked points too. -/
theorem eq_id_of_isOperator_refl {S : DecoratedSurface C} {φ : Z.obj S ⟶ Z.obj S}
    (h : IsCylinderOperator Z.map (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) φ) :
    φ = 𝟙 (Z.obj S) := by
  obtain ⟨M, hM, rfl⟩ := h
  exact Z.isGraphTQFT.1.map_id S M hM

/-- In a theory operators compose as their diffeomorphisms do, where the first carries one
Lagrangian subspace to the other. -/
theorem operator_comp {S T U : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
    (hU : U.marks = ∅) {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier}
    (hL : S.lagrangian.comap (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1
      ⟨f, f.continuous⟩) = T.lagrangian)
    {φ : Z.obj S ⟶ Z.obj T} {χ : Z.obj T ⟶ Z.obj U} (hφ : IsCylinderOperator Z.map f φ)
    (hχ : IsCylinderOperator Z.map g χ) : IsCylinderOperator Z.map (f.trans g) (φ ≫ χ) :=
  isOperator_comp (fun M M' => Z.isGraphTQFT.1.map_congr M M')
    (fun M N X => Z.isGraphTQFT.1.map_comp M N X) hS hT hU hL hφ hχ

/-- A quantum representation of a theory is unique. -/
theorem representation_unique {S : DecoratedSurface C}
    {ρ ρ' : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (Z.obj S ≃ₗ[k] Z.obj S) ⧸ Subgroup.center (Z.obj S ≃ₗ[k] Z.obj S)}
    {hS : S.marks = ∅} (h : IsQuantumRepresentation Z.map S hS ρ)
    (h' : IsQuantumRepresentation Z.map S hS ρ') : ρ = ρ' := by
  refine MonoidHom.ext fun x => ?_
  induction x using QuotientGroup.induction_on with
  | _ f =>
    obtain ⟨e, he, -⟩ := h (diffeoOf f) f.2
    exact (representation_apply (fun M M' => Z.isGraphTQFT.1.map_congr M M') h f he).trans
      (representation_apply (fun M M' => Z.isGraphTQFT.1.map_congr M M') h' f he).symm

omit [Preadditive C] [BraidedCategory C] in
/-- Without marked points a mapping cylinder of a diffeomorphism is one of its composite with the
end of an isotopy of the identity. -/
theorem isMappingCylinder_trans_isotopy {S T : DecoratedSurface C} (hT : T.marks = ∅)
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} {M : DecoratedCobordism S T}
    (hM : M.IsMappingCylinder f) (H : ℝ → T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × T.surface.carrier => H p.1 p.2)
    (h0 : ∀ x, H 0 x = x) : M.IsMappingCylinder (f.trans (H 1)) := by
  obtain ⟨ψ, ⟨ho, ε, hε, hin, hout⟩, hfig, hw⟩ := hM
  obtain ⟨Φ, hΦ, -, hΦo⟩ := CGP.exists_cylinderTrack T.surface H hH h0
  have hu : ∀ q : EuclideanHalfSpace 1, q.1 0 / (1 + 2 * q.1 0) ≤ q.1 0 := fun q =>
    div_le_self q.2 (le_add_of_nonneg_right (mul_nonneg zero_le_two q.2))
  refine ⟨ψ.trans Φ, ⟨Manifold.Orientation.Preserves.diffeomorph_trans ho hΦo,
    min ε (1 / 3), lt_min hε (by norm_num), fun p hp => ?_, fun p hp => ?_⟩, ?_, hw⟩
  · obtain ⟨h1, h2⟩ := hin p (hp.trans_le (min_le_left _ _))
    refine ⟨(congrArg (fun z => (z.1 : ℝ)) (hΦ _)).trans h1, ?_⟩
    refine (congrArg Prod.snd (hΦ _)).trans (congrArg₂ (fun t x => H t x)
      (CGP.isotopyTime_of_le ?_) h2)
    exact h1.le.trans ((hu p.1).trans (hp.le.trans (min_le_right _ _)))
  · obtain ⟨h1, h2⟩ := hout p (hp.trans_le (min_le_left _ _))
    refine ⟨(congrArg (fun z => (z.1 : ℝ)) (hΦ _)).trans h1, ?_⟩
    refine (congrArg Prod.snd (hΦ _)).trans ((congrArg₂ (fun t x => H t x)
      (CGP.isotopyTime_of_ge ?_) h2).trans (h0 _))
    refine le_trans ?_ h1.ge
    linarith [hu p.1, hp.le.trans (min_le_right ε (1 / 3))]
  · exact hfig.trans ((verticalFigure_of_no_marks hT _).trans
      (verticalFigure_of_no_marks hT _).symm)

/-- Real example: in every theory the state space of the sphere carries exactly one quantum
representation. -/
theorem existsUnique_isQuantumRepresentation_sphere :
    ∃! ρ, IsQuantumRepresentation Z.map (Components.sphere : DecoratedSurface C) rfl ρ := by
  let S : DecoratedSurface C := Components.sphere
  have hS : S.marks = ∅ := rfl
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  let G := Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)
  choose op hop using fun f : G => exists_isOperator (map := Z.map) hS hS (diffeoOf f) f.2.1.1.2.2
  let L : G →* Module.End k (Z.obj S) :=
    { toFun := fun f => (op f).hom
      map_one' := by
        have h := hop 1
        rw [show diffeoOf (1 : G) = Diffeomorph.refl (𝓡 2) S.surface.carrier ∞ from
          Diffeomorph.ext fun _ => rfl] at h
        exact congrArg ModuleCat.Hom.hom (eq_id_of_isOperator_refl Z h)
      map_mul' := fun f g => by
        have h := operator_comp Z hS hS hS (Subsingleton.elim _ _) (hop g) (hop f)
        rw [show (diffeoOf g).trans (diffeoOf f) = diffeoOf (f * g) from
          Diffeomorph.ext fun _ => rfl] at h
        exact congrArg ModuleCat.Hom.hom (operator_unique Z (hop (f * g)) h) }
  let E : G →* (Z.obj S ≃ₗ[k] Z.obj S) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k (Z.obj S)).toMonoidHom.comp L.toHomUnits
  have hker : Surface.smoothIsotopicToOne S.surface.orientation (∅ : Set S.surface.carrier) ≤
      ((QuotientGroup.mk' (Subgroup.center (Z.obj S ≃ₗ[k] Z.obj S))).comp E).ker := by
    intro f hf
    obtain ⟨F, hF, hFs, hF0, hF1⟩ := (Surface.mem_smoothIsotopicToOne.1 hf).symm
    let H : ℝ → (S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) :=
      fun t => diffeoOf ⟨F t, hF t⟩
    obtain ⟨φ, M, hM, rfl⟩ :=
      exists_isOperator (map := Z.map) hS hS (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
        S.surface.orientation.preserves_diffeomorph_refl
    have hM' := isMappingCylinder_trans_isotopy hS hM H hFs fun x =>
      congrArg (fun e : S.surface.carrier ≃ₜ S.surface.carrier => e x) hF0
    rw [show (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).trans (H 1) = diffeoOf f from
      Diffeomorph.ext fun x =>
        congrArg (fun e : S.surface.carrier ≃ₜ S.surface.carrier => e x) hF1] at hM'
    have hf1 : op f = 𝟙 (Z.obj S) :=
      (operator_unique Z (hop f) ⟨M, hM', rfl⟩).trans (Z.isGraphTQFT.1.map_id S M hM)
    have : E f = 1 := LinearEquiv.toLinearMap_injective (congrArg ModuleCat.Hom.hom hf1)
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, this, map_one]
  refine ⟨QuotientGroup.lift _ _ hker, (fun f hf => ⟨E ⟨f.toHomeomorph, hf⟩, ?_, rfl⟩),
    fun ρ hρ => representation_unique Z hρ (fun f hf => ⟨E ⟨f.toHomeomorph, hf⟩, ?_, rfl⟩)⟩
  all_goals
    have h := hop ⟨f.toHomeomorph, hf⟩
    rw [show diffeoOf (⟨f.toHomeomorph, hf⟩ : G) = f from Diffeomorph.ext fun _ => rfl] at h
    exact h

include Z in
/-- A theory exists only for a modular category with simple objects of scalar endomorphisms and
a square root of its dimension. -/
theorem isModular_of_theory :
    (IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧ D ^ 2 = premodularDim k θ := by
  obtain ⟨T, -, ⟨z, hz⟩, -⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT (ReshetikhinTuraev.GraphTQFTTest.voidSphere C 0)
    DecoratedCobordismTest.connectedSpace_sphereThree
  exact ⟨hz.1, hz.2.1⟩

omit [BraidedCategory C] [Preadditive C] [Linear k C] in
/-- A closed diagram of the cube, drawn in the 3-sphere of weight `n`. -/
def drawnSphere (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty where
  toBordismB := DecoratedCobordismTest.sphereThree
  graph :=
    { bottom := RibbonGraphB.Boundary.empty
      top := RibbonGraphB.Boundary.empty
      diagram := Λ
      nhd := Set.univ
      chart := fun _ => (CGP.halfSpaceSphereDrawing Λ).chart
      isOpen_nhd := isOpen_univ
      support_subset_nhd := Set.subset_univ _
      contMDiffOn_chart := fun _ => (CGP.halfSpaceSphereDrawing Λ).2.2.2.1
      injOn_chart := fun _ => (CGP.halfSpaceSphereDrawing Λ).2.2.2.2.1
      preservesAt_chart := fun _ => (CGP.halfSpaceSphereDrawing Λ).2.2.2.2.2
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => (Set.notMem_empty p hp).elim }
  weight := n

/-- A value: a closed diagram presented by an expression of value `a` gives the 3-sphere of
weight `n` the number `(D/Δ)^n D⁻¹ a`: the theory evaluates graphs. -/
theorem value_drawnSphere
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty)
    (G : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hG : Λ.IsPresentedBy G) (a : k) (ha : RibbonDiagramB.eval θ G = a • 𝟙 (𝟙_ C)) (n : ℤ) :
    closedValue Z.map Z.unit (drawnSphere Λ n) =
      (D / gaussSum k θ (-1)) ^ n * (D⁻¹ * a) := by
  obtain ⟨⟨hθ, hS⟩, hD⟩ := isModular_of_theory Z
  obtain ⟨T, hT, -, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT (drawnSphere Λ n)
    DecoratedCobordismTest.connectedSpace_sphereThree
  have hcube : ∀ z ∈ Λ.figure.1, z.1 ∈ RibbonGraphB.openCube := by
    rintro _ ⟨r, s, hs, -, -, -, -, -, rfl⟩
    refine Λ.strand_mem_openCube r s hs fun e he => ?_
    obtain ⟨top, p, hp, -⟩ := Λ.free_end (r, e) he
    cases top <;> exact absurd hp (Set.notMem_empty p)
  have hfig : (drawnSphere Λ n).graph.figure = (CGP.halfSpaceSphereGraph Λ).figure := by
    rw [CGP.halfSpaceSphereGraph, RibbonGraphB.InManifold.Drawing.figure_graph]
    change ⨆ _ : (Set.univ : Set (ℝ × ℝ × ℝ)).Nonempty, RibbonGraphB.Figure.image (𝓡∂ (2 + 1))
      (CGP.halfSpaceSphereDrawing Λ).chart
        ({z ∈ Λ.figure.1 | z.1 ∈ RibbonGraphB.openCube}, Λ.figure.2) = _
    rw [iSup_pos Set.univ_nonempty, Set.sep_eq_self_iff_mem_true.2 hcube]
    rfl
  have hTe : T = CGP.halfSpaceSphereGraph Λ :=
    RibbonGraphB.InManifold.ext_figure (Eq.trans hT hfig)
  have hz : ReshetikhinTuraev.IsGraphInvariant k θ D T 0 (D⁻¹ * a) :=
    hTe ▸ ReshetikhinTuraev.GraphTQFTTest.isGraphInvariant_of_emptyTube hθ hS hD
      (CGP.isSurgeryPresentation_halfSpaceSphereGraph Λ fun i => i.elim0) G hG a ha
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
    ((map_eq_value Z (drawnSphere Λ n)).symm.trans (hval _ hz))
  simp [ReshetikhinTuraev.anomalyFactor] at h1
  exact h1

/-- A value: the round unknot coloured by `X` multiplies the number of the 3-sphere by the
dimension of `X`. -/
theorem value_unknot (X : C) (d : k) (hd : ribbonDim θ X = d • 𝟙 (𝟙_ C)) (n : ℤ) :
    closedValue Z.map Z.unit (drawnSphere (RibbonGraphB.Diagram.roundAnnulus X true) n) =
      (D / gaussSum k θ (-1)) ^ n * (D⁻¹ * d) := by
  obtain ⟨D', hD', hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus X
  refine value_drawnSphere Z _ _ ⟨D', hD',
    hiso.isDeformableTo RibbonGraphB.Boundary.isCentred_empty
      RibbonGraphB.Boundary.isCentred_empty⟩ d (Eq.trans ?_ hd) n
  rw [RibbonDiagramB.eval_closure, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation]
  rfl

/-- The number of a connected closed cobordism is the anomaly times the invariant of its
graph. -/
theorem value_of_isGraphInvariant
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    [hX : ConnectedSpace X.toBordismB.carrier]
    {T : RibbonGraphB.InManifold C X.toBordismB.orientation} (hT : X.HasClosedGraph T) {z : k}
    (hz : ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z) :
    closedValue Z.map Z.unit X = ReshetikhinTuraev.anomalyFactor k θ D X.weight * z := by
  obtain ⟨T', hT', -, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X hX
  obtain rfl : T' = T := RibbonGraphB.InManifold.ext_figure (hT'.trans hT.symm)
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
    ((map_eq_value Z X).symm.trans (hval z hz))
  simpa using h1

omit Z in
/-- A manifold with a graph invariant is that of a connected closed cobordism of weight `0`, whose
number in every theory is the invariant. -/
theorem exists_cobordism_value {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {T : RibbonGraphB.InManifold C o} {z : k}
    (hz : ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z) :
    ∃ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
      (T' : RibbonGraphB.InManifold C X.toBordismB.orientation),
      ConnectedSpace X.toBordismB.carrier ∧ X.weight = 0 ∧ X.HasClosedGraph T' ∧
        (T.support = ∅ → T'.support = ∅) ∧ Nonempty (M ≃ₜ X.toBordismB.carrier) ∧
        ∀ Z : RTTheory k θ D, closedValue Z.map Z.unit X = z := by
  obtain ⟨hθ, hD, i, m, L, Tb, φ, Λ, κ, F, hP, hF, hval⟩ := hz
  have : T2Space M := hP.1.1
  have : CompactSpace M := hP.compactSpace
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace M :=
    ((Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2
      ⟨φ, hP.1⟩).pathConnectedSpace
  let W : BordismB (DecoratedSurface.empty (C := C)).surface
      (DecoratedSurface.empty (C := C)).surface :=
    BordismB.ofClosed (Manifold.OverHalfSpace (2 + 1) M)
      (Manifold.OverHalfSpace.orientation (2 + 1) o)
  let ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ W.carrier := Manifold.OverHalfSpace.diffeomorph (2 + 1) M ∞
  have hψ : o.Preserves W.orientation ψ := Manifold.ModelChange.preserves_equiv _ _ _
  obtain ⟨G, hG⟩ := DecoratedCobordismTest.exists_hasClosedGraph
    (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) rfl rfl
    (T.mapDiffeomorph ψ hψ) (0 : ℤ)
  have hc : ConnectedSpace W.carrier :=
    connectedSpace_iff_univ.2 (by
      rw [← ψ.surjective.range_eq]
      exact isConnected_range ψ.continuous)
  have hz' : ReshetikhinTuraev.IsGraphInvariant k θ D (T.mapDiffeomorph ψ hψ) 0 z :=
    ⟨hθ, hD, i, m, L, Tb, _, Λ, κ, F, hP.comp_diffeomorph ψ hψ, hF, hval⟩
  refine ⟨⟨W, G, 0⟩, T.mapDiffeomorph ψ hψ, hc, rfl, hG, fun h => ?_, ⟨ψ.toHomeomorph⟩,
    fun Z => ?_⟩
  · rw [RibbonGraphB.InManifold.mapDiffeomorph_support, h, Set.image_empty]
  · rw [value_of_isGraphInvariant Z ⟨W, G, 0⟩ hG hz', ReshetikhinTuraev.anomalyFactor,
      zpow_zero, one_mul]

/-- A value by surgery in any modular category: the closed manifold of the surgery on the unknot
with framing `0`, that is `S² × S¹`, has the number `1` without graph; it is connected and not
simply connected, so it is not the 3-sphere, whose number is `D⁻¹`. -/
theorem exists_value_one (Z : RTTheory k θ D) (hD0 : D ≠ 0) :
    ∃ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
      (T : RibbonGraphB.InManifold C X.toBordismB.orientation),
      ConnectedSpace X.toBordismB.carrier ∧ ¬ SimplyConnectedSpace X.toBordismB.carrier ∧
        X.HasClosedGraph T ∧ T.support = ∅ ∧
        X.weight = 0 ∧ closedValue Z.map Z.unit X = 1 := by
  obtain ⟨⟨hθ, hS⟩, hD⟩ := isModular_of_theory Z
  obtain ⟨M, _, _, _, o, φ, T, hT, hP⟩ := CGP.exists_isSurgeryPresentation_roundLinkTube (𝟙_ C)
  obtain ⟨X, T', hc, hw, hX, hT', ⟨e⟩, hval⟩ :=
    exists_cobordism_value (isGraphInvariant_of_roundLinkTube hθ hS hD hD0 hP)
  exact ⟨X, T', hc, fun _ => hP.not_simplyConnectedSpace_of_roundLinkTube
    e.toHomotopyEquiv.simplyConnectedSpace, hX, hT' hT, hw, hval Z⟩

/-- Real example: in every theory the empty surface has a quantum representation. -/
theorem exists_isQuantumRepresentation_empty :
    ∃ ρ, IsQuantumRepresentation Z.map (DecoratedSurface.empty : DecoratedSurface C) rfl ρ := by
  refine ⟨1, fun f _ => ⟨LinearEquiv.refl k _, ?_, rfl⟩⟩
  obtain rfl : f = Diffeomorph.refl (𝓡 2) _ ∞ := Diffeomorph.ext fun x => isEmptyElim x
  exact (isOperator_refl_iff Z rfl _).2 rfl

/-- The link with the library: the data of a theory are exactly the data of a graph field
theory. -/
theorem exists_theory_iff (obj : DecoratedSurface C → ModuleCat.{v} k)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
    (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty) :
    (∃ Z : RTTheory k θ D, Z.obj = obj ∧ HEq (@Z.map) (@map) ∧ HEq Z.μ μ ∧ HEq Z.unit u) ↔
      ReshetikhinTuraev.IsGraphTQFT k θ D obj map μ u := by
  refine ⟨?_, fun h => ⟨⟨obj, map, μ, u, h⟩, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩⟩
  rintro ⟨⟨obj', map', μ', u', h⟩, hobj, hmap, hμ, hu⟩
  subst hobj
  obtain rfl := eq_of_heq hmap
  obtain rfl := eq_of_heq hμ
  obtain rfl := eq_of_heq hu
  exact h

end Theory

section Failures

variable {D : ℂ}

/-- Non-example: the cobordisms without points are the maps of no theory of the semion category. -/
theorem not_theory_emptyTheory (hD : D ^ 2 = 2) (Z : RTTheory ℂ (VecG.twist VecG.semion) D) :
    ¬ (Z.obj = EmptyTheory.obj ∧ HEq (@Z.map) (@EmptyTheory.map Semion _ _ _)) := by
  obtain ⟨obj, map, μ, unit, hZ⟩ := Z
  rintro ⟨h, h'⟩
  subst h
  obtain rfl := eq_of_heq h'
  have hv := ReshetikhinTuraev.GraphTQFTTest.map_voidSphere_semion hD hZ
  have : Nonempty (ReshetikhinTuraev.GraphTQFTTest.voidSphere Semion 2).toBordismB.carrier :=
    DecoratedCobordismTest.connectedSpace_sphereThree.toNonempty
  rw [EmptyTheory.map_eq_zero, Limits.zero_comp, Limits.comp_zero] at hv
  have hD0 : D ≠ 0 := by rintro rfl; norm_num at hD
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => f.hom (1 : ℂ)) hv
  simp at h1
  exact mul_ne_zero Complex.I_ne_zero (inv_ne_zero hD0) h1.symm

/-- A value: the semion theory gives the 3-sphere of weight `2` the number `i D⁻¹`. -/
theorem value_voidSphere_semion (hD : D ^ 2 = 2) (Z : RTTheory ℂ (VecG.twist VecG.semion) D) :
    closedValue Z.map Z.unit (ReshetikhinTuraev.GraphTQFTTest.voidSphere Semion 2) =
      Complex.I * D⁻¹ := by
  have h := (map_eq_value Z _).symm.trans
    (ReshetikhinTuraev.GraphTQFTTest.map_voidSphere_semion hD Z.isGraphTQFT)
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => f.hom (1 : ℂ)) h
  simpa using h1

/-- A value by surgery: in every semion theory some connected closed manifold without graph has
the number `1`, which is not that of the 3-sphere. -/
theorem exists_value_one_semion (hD : D ^ 2 = 2) :
    ∃ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface Semion)
        DecoratedSurface.empty) (T : RibbonGraphB.InManifold Semion X.toBordismB.orientation),
      ConnectedSpace X.toBordismB.carrier ∧ X.HasClosedGraph T ∧ T.support = ∅ ∧ X.weight = 0 ∧
        ∀ Z : RTTheory ℂ (VecG.twist VecG.semion) D, closedValue Z.map Z.unit X = 1 ∧
          closedValue Z.map Z.unit (ReshetikhinTuraev.GraphTQFTTest.voidSphere Semion 0) ≠
            closedValue Z.map Z.unit X := by
  obtain ⟨M, _, _, _, o, T, hT, hz⟩ :=
    ReshetikhinTuraev.GraphTQFTTest.exists_isGraphInvariant_roundLink_semion hD
  obtain ⟨X, T', hc, hw, hX, hT', -, hval⟩ := exists_cobordism_value hz
  refine ⟨X, T', hc, hX, hT' hT, hw, fun Z => ⟨hval Z, ?_⟩⟩
  obtain ⟨⟨hθ, hS⟩, hdim⟩ := isModular_of_theory Z
  rw [hval Z, value_voidSphere Z hθ hS hdim, zpow_zero, one_mul, inv_ne_one]
  rintro rfl
  norm_num at hD

/-- Non-example: super vector spaces, whose category is not modular, have no theory. -/
theorem isEmpty_theory_fermion :
    IsEmpty (RTTheory ℂ (VecG.twist VecG.fermion) D) :=
  ⟨fun Z => VecG.not_isModular_fermion (isModular_of_theory Z).1.1⟩

/-- Non-example: a theory is not given by the powers of two of the weights. -/
theorem not_theory_weightMap (hD : D ^ 2 = 2) (Z : RTTheory ℂ (VecG.twist VecG.semion) D) :
    closedValue Z.map Z.unit (ReshetikhinTuraev.GraphTQFTTest.voidSphere Semion 2) ≠
      closedValue (obj := lineObj Semion) weightMap triple
        (ReshetikhinTuraev.GraphTQFTTest.voidSphere Semion 2) := by
  intro hv
  rw [value_voidSphere_semion hD Z, value_weightMap] at hv
  have hD0 : D ≠ 0 := by rintro rfl; norm_num at hD
  have h4 : (4 : ℂ) * D = Complex.I := by
    have h2 : (ReshetikhinTuraev.GraphTQFTTest.voidSphere Semion 2).weight = 2 := rfl
    rw [h2, zpow_two] at hv
    field_simp at hv
    linear_combination -hv
  have h5 := congrArg (· ^ 2) h4
  simp only [mul_pow, hD, Complex.I_sq] at h5
  norm_num at h5

/-- The root matters: theories for `D` and `-D` give a sphere different numbers. -/
theorem theory_root_unique (hD : D ^ 2 = 2) (Z : RTTheory ℂ (VecG.twist VecG.semion) D)
    (Z' : RTTheory ℂ (VecG.twist VecG.semion) (-D)) :
    closedValue Z.map Z.unit (ReshetikhinTuraev.GraphTQFTTest.voidSphere Semion 2) ≠
      closedValue Z'.map Z'.unit (ReshetikhinTuraev.GraphTQFTTest.voidSphere Semion 2) := by
  intro h1
  rw [value_voidSphere_semion hD Z, value_voidSphere_semion ((neg_sq D).trans hD) Z'] at h1
  have hD0 : D ≠ 0 := by rintro rfl; norm_num at hD
  rw [inv_neg, mul_neg] at h1
  have hz : Complex.I * D⁻¹ = 0 := by linear_combination (1 / 2 : ℂ) * h1
  exact mul_ne_zero Complex.I_ne_zero (inv_ne_zero hD0) hz

/-- Real example on lines: the trivial representation of the mapping class group. -/
theorem isQuantumRepresentation_weightMap {S : DecoratedSurface Semion} (hS : S.marks = ∅) :
    IsQuantumRepresentation (obj := lineObj Semion) weightMap S hS 1 := by
  refine fun f hf => ⟨LinearEquiv.refl ℂ ℂ, ?_, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_isOperator (obj := lineObj Semion) (map := weightMap) hS hS f hf.1.1.2.2
  cases isOperator_weightMap hφ
  exact hφ

/-- Non-example: zero maps have no quantum representation. -/
theorem not_isQuantumRepresentation_zeroMap
    (ρ : Surface.Mod (DecoratedSurface.empty : DecoratedSurface Semion).surface.orientation
        (∅ : Set (DecoratedSurface.empty : DecoratedSurface Semion).surface.carrier) →*
      (lineObj Semion DecoratedSurface.empty ≃ₗ[ℂ]
          lineObj Semion DecoratedSurface.empty) ⧸
        Subgroup.center (lineObj Semion DecoratedSurface.empty ≃ₗ[ℂ]
          lineObj Semion DecoratedSurface.empty)) :
    ¬ IsQuantumRepresentation (obj := lineObj Semion) zeroMap DecoratedSurface.empty rfl ρ := by
  intro h
  obtain ⟨e, ⟨M, -, hM⟩, -⟩ := h (Diffeomorph.refl (𝓡 2) _ ∞)
    (one_mem (Surface.diffeoGroup
      (DecoratedSurface.empty : DecoratedSurface Semion).surface.orientation
      (∅ : Set (DecoratedSurface.empty : DecoratedSurface Semion).surface.carrier)))
  have h0 : e.toLinearMap = 0 := (congrArg ModuleCat.Hom.hom hM).symm
  have h1 : e (1 : ℂ) = 0 := congrArg (fun L => L (1 : ℂ)) h0
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (e.injective (h1.trans (map_zero e).symm))

end Failures

section WorldSheets

open DefectTQFT.FRS TensorCat.ScalarPoint MonObj

/-- The source's notion given back: the disc with one boundary field has a connecting manifold
`M_X`, the unit ball with the drawn graph, and its vector in a theory is a correlator of the
disc. -/
theorem exists_connectingManifold_vector {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] {A : C} [FrobeniusObj A] (M : Mod C A) (U : C)
    (ψ : boundaryFields k M M U) :
    ∃ (X : Double (SpiralDisc.sheet M U ψ))
      (N : DecoratedCobordism DecoratedSurface.empty X.surface),
      IsFRSCobordism X N ∧ X.surface.marks.Nonempty ∧
        ∀ {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d),
          IsCorrelator Z X (fillingVector Z.map Z.unit N) := by
  obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
  have h := SpiralFilling.isFRSCobordism_filling M U ψ B
  exact ⟨_, _, h, Set.singleton_nonempty _, fun _ => ⟨_, h, rfl⟩⟩

/-- A value of a world-sheet correlator: on lines, with the maps that multiply the numbers on the
coupons, the vector of the connecting manifold of the disc with one boundary field is that field,
so `1` for the field `1`. -/
theorem connectingManifold_vector_scalar {q : Type} [Field q] {a : ScalarPoint q}
    (M : Mod (ScalarPoint q) a) (U : ScalarPoint q) (ψ : boundaryFields q M M U)
    {X : Double (SpiralDisc.sheet M U ψ)}
    {N : DecoratedCobordism DecoratedSurface.empty X.surface} (h : IsFRSCobordism X N) :
    fillingVector ScalarTheory.map ScalarTheory.unit N = scalar ψ.1 := by
  rw [ScalarTheory.fillingVector_eq, ScalarTheory.couponNumber_eq_prod h]
  simp [SpiralDisc.sheet]

/-- So some world sheet has a correlator vector `1`: the disc with the multiplication of the
algebra as boundary field. -/
theorem exists_connectingManifold_vector_one {q : Type} [Field q] (a : ScalarPoint q) :
    ∃ (ψ : boundaryFields q (Mod.regular a) (Mod.regular a) a)
      (X : Double (SpiralDisc.sheet (Mod.regular a) a ψ))
      (N : DecoratedCobordism DecoratedSurface.empty X.surface),
      IsFRSCobordism X N ∧
        Eq (α := q) (fillingVector ScalarTheory.map ScalarTheory.unit N) 1 := by
  refine ⟨⟨μ[a], ?_⟩, ?_⟩
  · change CategoryStruct.comp (a ◁ μ[a]) μ[a] =
      CategoryStruct.comp (α_ a a a).inv (CategoryStruct.comp (μ[a] ▷ a) μ[a])
    rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
  · obtain ⟨X, N, h, -⟩ := exists_connectingManifold_vector (k := q) (Mod.regular a) a ⟨μ[a], _⟩
    exact ⟨X, N, h, (connectingManifold_vector_scalar _ _ _ h).trans rfl⟩

end WorldSheets

end DefectTQFT.RTTheoryTest

end
