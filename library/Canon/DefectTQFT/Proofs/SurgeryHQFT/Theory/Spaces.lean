/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.AnomalyFree
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Marks
import Canon.Lemmas.Bordism.ExtendedMorphismLaws
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.ExtendedKernel

/-!
# Transport of the spaces of marks

A diffeomorphism of decorated surfaces that carries orientations and marked points acts on the
spaces of a graph functor by its mapping cylinder, if it respects the Lagrangian subspaces or if
weights do not matter.  In particular isomorphisms of marks act on the spaces of the decorated
surfaces of the marks.

## Main definitions

* `DefectTQFT.SurgeryHQFT.IgnoresWeights`: the maps do not depend on the weights.
* `DefectTQFT.SurgeryHQFT.diffeoTransport`: the action of a diffeomorphism.
* `DefectTQFT.SurgeryHQFT.markTransport`: the transport along an isomorphism of marks.

## Main results

* `DefectTQFT.SurgeryHQFT.diffeoTransport_trans`, `DefectTQFT.SurgeryHQFT.diffeoTransport_sum`.
* `DefectTQFT.SurgeryHQFT.markTransport_refl`, `DefectTQFT.SurgeryHQFT.markTransport_trans`.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR BordismB
open scoped Manifold ContDiff

universe w w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

section Diffeo

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- The maps of a graph functor do not depend on the weights. -/
def IgnoresWeights
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)) : Prop :=
  ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (n : ℤ),
    map (MappingCylinder.reweight M n) = map M

/-- A diffeomorphism pulls the Lagrangian subspace of its source back to that of its target. -/
def KeepsLagrangian (S T : DecoratedSurface C)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) : Prop :=
  S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = T.lagrangian

omit [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- The identity keeps the Lagrangian subspace. -/
theorem keepsLagrangian_refl (S : DecoratedSurface C) :
    KeepsLagrangian S S (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
  (SurfaceIso.refl S).comap_lagrangian

variable (hZ : IsGraphFunctor obj map μ ε) {R S T S' T' : DecoratedSurface C}

open Classical in
/-- The action of a diffeomorphism that carries orientations and marked points, and keeps the
Lagrangian subspaces or meets a functor that ignores weights. -/
def diffeoTransport (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks)
    (h : IgnoresWeights map ∨ KeepsLagrangian S T f) : obj S ≅ obj T :=
  if hw : IgnoresWeights map then MappingCylinder.freeOperator hZ hw f hf hm
  else MappingCylinder.operator hZ ⟨f, hf, hm, h.resolve_left hw⟩

/-- A diffeomorphism equal to the identity acts trivially. -/
theorem diffeoTransport_refl {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (he : ∀ a, f a = a) (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = S.marks)
    (h : IgnoresWeights map ∨ KeepsLagrangian S S f) :
    diffeoTransport hZ f hf hm h = Iso.refl (obj S) := by
  obtain rfl : f = Diffeomorph.refl (𝓡 2) S.surface.carrier ∞ := Diffeomorph.ext he
  unfold diffeoTransport
  split_ifs with hw
  · exact MappingCylinder.freeOperator_refl hZ hw hm hf
  · exact MappingCylinder.operator_refl hZ S

/-- Composites act by composites. -/
theorem diffeoTransport_trans {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {e : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} (he : ∀ a, e a = g (f a))
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hmf : MarkedPoint.map f '' R.marks = S.marks)
    (hg : S.surface.orientation.Preserves T.surface.orientation g)
    (hmg : MarkedPoint.map g '' S.marks = T.marks)
    (he' : R.surface.orientation.Preserves T.surface.orientation e)
    (hme : MarkedPoint.map e '' R.marks = T.marks)
    (hLf : IgnoresWeights map ∨ KeepsLagrangian R S f)
    (hLg : IgnoresWeights map ∨ KeepsLagrangian S T g)
    (hLe : IgnoresWeights map ∨ KeepsLagrangian R T e) :
    diffeoTransport hZ e he' hme hLe =
      diffeoTransport hZ f hf hmf hLf ≪≫ diffeoTransport hZ g hg hmg hLg := by
  obtain rfl : e = f.trans g := Diffeomorph.ext he
  unfold diffeoTransport
  split_ifs with hw
  · exact MappingCylinder.freeOperator_trans hZ hw hf hg hmf hmg he' hme
  · exact MappingCylinder.operator_trans hZ ⟨f, hf, hmf, hLf.resolve_left hw⟩
      ⟨g, hg, hmg, hLg.resolve_left hw⟩

omit [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- Composites keep the Lagrangian subspaces. -/
theorem KeepsLagrangian.trans {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} (hf : KeepsLagrangian R S f)
    (hg : KeepsLagrangian S T g) : KeepsLagrangian R T (f.trans g) := by
  rw [KeepsLagrangian, ← hg, ← hf, ← Submodule.comap_comp]
  exact congrArg (Submodule.comap · R.lagrangian)
    (singularCohomologyB.map_comp ℝ ℝ 1 ⟨_, g.continuous⟩ ⟨_, f.continuous⟩)

/-- Diffeomorphisms with the same values act alike. -/
theorem diffeoTransport_congr {f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (e : ∀ a, f a = g a) (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hmf : MarkedPoint.map f '' S.marks = T.marks)
    (hg : S.surface.orientation.Preserves T.surface.orientation g)
    (hmg : MarkedPoint.map g '' S.marks = T.marks)
    (hLf : IgnoresWeights map ∨ KeepsLagrangian S T f)
    (hLg : IgnoresWeights map ∨ KeepsLagrangian S T g) :
    diffeoTransport hZ f hf hmf hLf = diffeoTransport hZ g hg hmg hLg := by
  obtain rfl : f = g := Diffeomorph.ext e
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- Composites carry marked points onto marked points. -/
theorem image_map_trans {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : MarkedPoint.map f '' R.marks = S.marks) (hg : MarkedPoint.map g '' S.marks = T.marks) :
    MarkedPoint.map (f.trans g) '' R.marks = T.marks := by
  rw [Set.image_congr fun p _ => MarkedPoint.map_trans f g p, ← hg, ← hf, Set.image_image]

omit [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- Composites preserve orientations. -/
theorem preserves_trans {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hg : S.surface.orientation.Preserves T.surface.orientation g) :
    R.surface.orientation.Preserves T.surface.orientation (f.trans g) :=
  hg.comp hf (g.mdifferentiable (by simp)) (f.mdifferentiable (by simp))

omit [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- Composites are admissible. -/
theorem keepsLagrangian_or_trans {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} {P : Prop}
    (hf : P ∨ KeepsLagrangian R S f) (hg : P ∨ KeepsLagrangian S T g) :
    P ∨ KeepsLagrangian R T (f.trans g) :=
  hf.elim Or.inl fun h => hg.imp_right fun h' => h.trans h'

/-- Two composites with the same values act alike. -/
theorem diffeoTransport_square {f₁ : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {g₁ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {f₂ : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {g₂ : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (e : ∀ a, g₁ (f₁ a) = g₂ (f₂ a))
    (hf₁ : R.surface.orientation.Preserves S.surface.orientation f₁)
    (hmf₁ : MarkedPoint.map f₁ '' R.marks = S.marks)
    (hg₁ : S.surface.orientation.Preserves T.surface.orientation g₁)
    (hmg₁ : MarkedPoint.map g₁ '' S.marks = T.marks)
    (hf₂ : R.surface.orientation.Preserves S'.surface.orientation f₂)
    (hmf₂ : MarkedPoint.map f₂ '' R.marks = S'.marks)
    (hg₂ : S'.surface.orientation.Preserves T.surface.orientation g₂)
    (hmg₂ : MarkedPoint.map g₂ '' S'.marks = T.marks)
    (hLf₁ : IgnoresWeights map ∨ KeepsLagrangian R S f₁)
    (hLg₁ : IgnoresWeights map ∨ KeepsLagrangian S T g₁)
    (hLf₂ : IgnoresWeights map ∨ KeepsLagrangian R S' f₂)
    (hLg₂ : IgnoresWeights map ∨ KeepsLagrangian S' T g₂) :
    (diffeoTransport hZ f₁ hf₁ hmf₁ hLf₁).hom ≫ (diffeoTransport hZ g₁ hg₁ hmg₁ hLg₁).hom =
      (diffeoTransport hZ f₂ hf₂ hmf₂ hLf₂).hom ≫ (diffeoTransport hZ g₂ hg₂ hmg₂ hLg₂).hom := by
  have hp := preserves_trans hf₁ hg₁
  have hm := image_map_trans hmf₁ hmg₁
  have hL := keepsLagrangian_or_trans hLf₁ hLg₁
  exact (congrArg Iso.hom (diffeoTransport_trans hZ (fun _ => rfl) hf₁ hmf₁ hg₁ hmg₁ hp hm
    hLf₁ hLg₁ hL)).symm.trans (congrArg Iso.hom
      (diffeoTransport_trans hZ (e := f₁.trans g₁) e hf₂ hmf₂ hg₂ hmg₂ hp hm hLf₂ hLg₂ hL))

/-- A mapping cylinder has the map of the transport. -/
theorem map_eq_diffeoTransport {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks)
    (h : IgnoresWeights map ∨ KeepsLagrangian S T f) {A : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder f) : map A = (diffeoTransport hZ f hf hm h).hom := by
  unfold diffeoTransport
  split_ifs with hw
  · exact MappingCylinder.map_eq_freeOperator hZ hw hf hm hA
  · exact MappingCylinder.map_eq_operator hZ (g := ⟨f, hf, hm, h.resolve_left hw⟩) hA

/-- The isomorphism of surfaces acts by the transport of its diffeomorphism. -/
theorem exists_cylinder_diffeoTransport (g : SurfaceIso S T) :
    ∃ A : DecoratedCobordism S T, A.IsMappingCylinder g.toDiffeomorph ∧
      map A = (diffeoTransport hZ g.toDiffeomorph g.preserves g.image_marks
        (Or.inr g.comap_lagrangian)).hom := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder g
  exact ⟨A, hA, map_eq_diffeoTransport hZ _ _ _ hA⟩

/-- Exchanging the pieces of a disjoint union acts by the symmetry. -/
theorem diffeoTransport_sumComm (S T : DecoratedSurface C) :
    (μ S T).hom ≫ (diffeoTransport hZ (SurfaceIso.sumComm (S := S) (T := T)).toDiffeomorph
        (SurfaceIso.sumComm (S := S) (T := T)).preserves (SurfaceIso.sumComm (S := S) (T := T)).image_marks
        (Or.inr (SurfaceIso.sumComm (S := S) (T := T)).comap_lagrangian)).hom =
      (β_ (obj S) (obj T)).hom ≫ (μ T S).hom := by
  obtain ⟨A, hA, e⟩ := exists_cylinder_diffeoTransport hZ (SurfaceIso.sumComm (S := S) (T := T))
  rw [← e]
  exact hZ.braided S T A hA

/-- Regrouping the pieces of a disjoint union acts by the associator. -/
theorem diffeoTransport_sumAssoc (S T U : DecoratedSurface C) :
    ((μ S T).hom ▷ obj U) ≫ (μ (S.sum T) U).hom ≫
        (diffeoTransport hZ (SurfaceIso.sumAssoc (S := S) (T := T) (U := U)).toDiffeomorph
          (SurfaceIso.sumAssoc (S := S) (T := T) (U := U)).preserves (SurfaceIso.sumAssoc (S := S) (T := T) (U := U)).image_marks
          (Or.inr (SurfaceIso.sumAssoc (S := S) (T := T) (U := U)).comap_lagrangian)).hom =
      (α_ (obj S) (obj T) (obj U)).hom ≫ (obj S ◁ (μ T U).hom) ≫ (μ S (T.sum U)).hom := by
  obtain ⟨A, hA, e⟩ :=
    exists_cylinder_diffeoTransport hZ (SurfaceIso.sumAssoc (S := S) (T := T) (U := U))
  rw [← e]
  exact hZ.associativity S T U A hA

/-- Adding the empty surface acts by the unit. -/
theorem diffeoTransport_sumEmpty (S : DecoratedSurface C) :
    (obj S ◁ ε.hom) ≫ (μ S DecoratedSurface.empty).hom ≫
        (diffeoTransport hZ (SurfaceIso.sumEmpty (S := S)).toDiffeomorph
          (SurfaceIso.sumEmpty (S := S)).preserves (SurfaceIso.sumEmpty (S := S)).image_marks
          (Or.inr (SurfaceIso.sumEmpty (S := S)).comap_lagrangian)).hom =
      (ρ_ (obj S)).hom := by
  obtain ⟨A, hA, e⟩ := exists_cylinder_diffeoTransport hZ (SurfaceIso.sumEmpty (S := S))
  rw [← e]
  exact (hZ.right_unitality S A hA).symm

/-- The transports of two diffeomorphisms make that of the composite. -/
theorem diffeoTransport_comp {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hmf : MarkedPoint.map f '' R.marks = S.marks)
    (hg : S.surface.orientation.Preserves T.surface.orientation g)
    (hmg : MarkedPoint.map g '' S.marks = T.marks)
    (hLf : IgnoresWeights map ∨ KeepsLagrangian R S f)
    (hLg : IgnoresWeights map ∨ KeepsLagrangian S T g) :
    (diffeoTransport hZ f hf hmf hLf).hom ≫ (diffeoTransport hZ g hg hmg hLg).hom =
      (diffeoTransport hZ (f.trans g) (preserves_trans hf hg) (image_map_trans hmf hmg)
        (keepsLagrangian_or_trans hLf hLg)).hom :=
  (congrArg Iso.hom
    (diffeoTransport_trans hZ (fun _ => rfl) hf hmf hg hmg _ _ hLf hLg _)).symm

omit [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- Disjoint unions of diffeomorphisms are admissible. -/
theorem keepsLagrangian_or_sum {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier} {P : Prop}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hmf : MarkedPoint.map f '' S.marks = T.marks)
    (hg : S'.surface.orientation.Preserves T'.surface.orientation g)
    (hmg : MarkedPoint.map g '' S'.marks = T'.marks)
    (hLf : P ∨ KeepsLagrangian S T f) (hLg : P ∨ KeepsLagrangian S' T' g) :
    P ∨ KeepsLagrangian (S.sum S') (T.sum T') (ClosedOrientedManifold.sumCongr f g) :=
  hLf.elim Or.inl fun h => hLg.imp_right fun h' =>
    (SurfaceIso.sumCongr ⟨f, hf, hmf, h⟩ ⟨g, hg, hmg, h'⟩).comap_lagrangian

/-- On a disjoint union diffeomorphisms act by tensor products. -/
theorem diffeoTransport_sum {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hmf : MarkedPoint.map f '' S.marks = T.marks)
    (hg : S'.surface.orientation.Preserves T'.surface.orientation g)
    (hmg : MarkedPoint.map g '' S'.marks = T'.marks)
    (hfg : (S.sum S').surface.orientation.Preserves (T.sum T').surface.orientation
      (ClosedOrientedManifold.sumCongr f g))
    (hmm : MarkedPoint.map (S' := (T.sum T').surface) (ClosedOrientedManifold.sumCongr f g) ''
      (S.sum S').marks = (T.sum T').marks)
    (hLf : IgnoresWeights map ∨ KeepsLagrangian S T f)
    (hLg : IgnoresWeights map ∨ KeepsLagrangian S' T' g)
    (hLfg : IgnoresWeights map ∨
      KeepsLagrangian (S.sum S') (T.sum T') (ClosedOrientedManifold.sumCongr f g)) :
    ((diffeoTransport hZ f hf hmf hLf).hom ⊗ₘ (diffeoTransport hZ g hg hmg hLg).hom) ≫
        (μ T T').hom =
      (μ S S').hom ≫ (diffeoTransport hZ (S := S.sum S') (T := T.sum T')
        (ClosedOrientedManifold.sumCongr f g) hfg hmm hLfg).hom := by
  unfold diffeoTransport
  split_ifs with hw
  · exact MappingCylinder.freeOperator_sum hZ hw hf hmf hg hmg hfg hmm
  · exact MappingCylinder.operator_sumCongr hZ ⟨f, hf, hmf, hLf.resolve_left hw⟩
      ⟨g, hg, hmg, hLg.resolve_left hw⟩

end Diffeo

section Mark

variable {k : Type w} [Field k] {G : Type w'} [Group G] {A : Type u} [Category.{v} A]
  [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A] [RightRigidCategory A]
  {γ : Grading G A} [RightRigidCategory (γ.component 1).FullSubcategory]
  {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  (c : ∀ g, (γ.component g).FullSubcategory)
  {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)
  {M N L : ExtendedXSurface X x} {f : M.toXManifold.XHomeomorph N.toXManifold}
  {g : N.toXManifold.XHomeomorph L.toXManifold}
  {m : Mark x M.toXManifold} {m' : Mark x N.toXManifold} {m'' : Mark x L.toXManifold}

omit [RightRigidCategory (γ.component 1).FullSubcategory] in
/-- An X-homeomorphism preserves the orientations of the surfaces. -/
theorem preserves_markSurface (f : M.toXManifold.XHomeomorph N.toXManifold)
    (m : Mark x M.toXManifold) (m' : Mark x N.toXManifold) :
    (markSurface φ c M m).surface.orientation.Preserves (markSurface φ c N m').surface.orientation
      f.toDiffeomorph :=
  (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 f.isPreserving

omit [RightRigidCategory (γ.component 1).FullSubcategory] in
/-- An X-homeomorphism respecting the Lagrangian subspaces keeps them on decorated surfaces. -/
theorem keepsLagrangian_markSurface (h : RespectsLagrangian M N f)
    (m : Mark x M.toXManifold) (m' : Mark x N.toXManifold) :
    KeepsLagrangian (markSurface φ c M m) (markSurface φ c N m') f.toDiffeomorph := by
  have hb := BordismB.ClosedOrientedManifold.OrientedDiffeo.map_bijective
    (M := toClosedSurface M.toXManifold) (N := toClosedSurface N.toXManifold)
    ⟨f.toDiffeomorph, preserves_markSurface φ c f m m'⟩
  show M.lagrangian.comap _ = N.lagrangian
  rw [← h]
  exact Submodule.comap_map_eq_of_injective hb.1 _

/-- The transport along an isomorphism of marks. -/
def markTransport (i : Mark.Iso f m m') (h : IgnoresWeights map ∨ RespectsLagrangian M N f) :
    obj (markSurface φ c M m) ≃ₗ[k] obj (markSurface φ c N m') :=
  (diffeoTransport hZ (S := markSurface φ c M m) (T := markSurface φ c N m') f.toDiffeomorph (preserves_markSurface φ c f m m')
    (image_markPoints_of_iso φ c i)
    (h.imp_right fun h => keepsLagrangian_markSurface φ c h m m')).toLinearEquiv

/-- The identity acts trivially. -/
theorem markTransport_refl (i : Mark.Iso (XManifold.XHomeomorph.refl M.toXManifold) m m)
    (h : IgnoresWeights map ∨
      RespectsLagrangian M M (XManifold.XHomeomorph.refl M.toXManifold)) :
    markTransport φ c hZ i h = LinearEquiv.refl k (obj (markSurface φ c M m)) :=
  congrArg Iso.toLinearEquiv (diffeoTransport_refl hZ (S := markSurface φ c M m) (fun _ => rfl) _ _ _)

/-- Composites act by composites. -/
theorem markTransport_trans {e : M.toXManifold.XHomeomorph L.toXManifold}
    (he : ∀ a, e.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a))
    (i : Mark.Iso f m m') (j : Mark.Iso g m' m'') (l : Mark.Iso e m m'')
    (hf : IgnoresWeights map ∨ RespectsLagrangian M N f)
    (hg : IgnoresWeights map ∨ RespectsLagrangian N L g)
    (hh : IgnoresWeights map ∨ RespectsLagrangian M L e) :
    markTransport φ c hZ l hh =
      (markTransport φ c hZ i hf).trans (markTransport φ c hZ j hg) :=
  congrArg Iso.toLinearEquiv (diffeoTransport_trans hZ (R := markSurface φ c M m)
    (S := markSurface φ c N m') (T := markSurface φ c L m'') he _ _ _ _ _ _ _ _ _)

end Mark

end DefectTQFT.SurgeryHQFT

end
