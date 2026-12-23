/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Operator
import Canon.DefectTQFT.HQFT.ExtendedHQFT
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.Manifold.SumElimDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.HQFT.OrientationPreserving
import Canon.Lemmas.Bordism.ComponentRestriction

/-!
# The spaces of a graph functor on extended X-surfaces

Forgetting base points and maps, an extended X-surface is a decorated surface without marked
points, so a graph functor gives it a space, on which isomorphisms act by mapping cylinders and
which turns disjoint unions into tensor products.

## Main definitions

* `ShortProofs.SurgeryHQFT.rtSurface`, `rtIso`, `rtUnion`, `rtEmpty`: the surfaces and their
  isomorphisms.
* `ShortProofs.SurgeryHQFT.rtTensor`, `rtUnit`: the identifications of the spaces.

## Main results

* `ShortProofs.SurgeryHQFT.rtTensor_natural`, `rtTensor_swap`, `rtTensor_assoc`,
  `rtTensor_unit_right`, `rtTensor_unit_left`.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB HQFT DefectTQFT AlgebraicTopology
open DefectTQFT.MappingCylinder
open scoped ContDiff

universe w v u v'

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {C : Type u}

/-- An extended X-surface as a decorated surface without marked points. -/
def rtSurface (M : ExtendedXSurface X x) : DecoratedSurface C :=
  DecoratedSurface.ofExtended ⟨toClosedSurface M.toXManifold, M.lagrangian, M.isLagrangian⟩

/-- An isomorphism of extended X-surfaces as one of decorated surfaces. -/
def rtIso {M N : ExtendedXSurface X x} (f : M.Iso N) :
    SurfaceIso (rtSurface (C := C) M) (rtSurface N) where
  toDiffeomorph := f.toXHomeomorph.toDiffeomorph
  preserves := (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 f.toXHomeomorph.isPreserving
  image_marks := Set.image_empty _
  comap_lagrangian := by
    let φ := f.toXHomeomorph.toDiffeomorph
    show M.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨φ, φ.continuous⟩) = N.lagrangian
    rw [← f.map_lagrangian, Submodule.comap_map_eq_of_injective]
    refine Function.LeftInverse.injective
      (g := singularCohomologyB.map ℝ ℝ 1 ⟨φ.symm, φ.symm.continuous⟩) fun a => ?_
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    have hi : (⟨φ, φ.continuous⟩ : C(M.toXManifold.M, N.toXManifold.M)).comp
        ⟨φ.symm, φ.symm.continuous⟩ = ContinuousMap.id _ := ContinuousMap.ext φ.apply_symm_apply
    rw [hi, singularCohomologyB.map_id, LinearMap.id_apply]

@[simp] theorem rtIso_apply {M N : ExtendedXSurface X x} (f : M.Iso N) (m : M.toXManifold.M) :
    (rtIso (C := C) f).toDiffeomorph m = f.toXHomeomorph.toDiffeomorph m := rfl

/-- Pulling back in two steps is pulling back along the composite. -/
theorem comap_comap_map_of_comp {S T U : Type} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace U] {f : C(T, U)} {i : C(S, T)} {j : C(S, U)} (h : ∀ p, f (i p) = j p)
    (V : Submodule ℝ (singularCohomologyB ℝ S ℝ 1)) :
    (V.comap (singularCohomologyB.map ℝ ℝ 1 i)).comap (singularCohomologyB.map ℝ ℝ 1 f) =
      V.comap (singularCohomologyB.map ℝ ℝ 1 j) := by
  obtain rfl : f.comp i = j := ContinuousMap.ext h
  rw [← Submodule.comap_comp, ← singularCohomologyB.map_comp]

open scoped Manifold in
/-- The pieces of a disjoint union, as one diffeomorphism. -/
def rtUnionMap {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L) :
    ((toClosedSurface M.toXManifold).sum (toClosedSurface N.toXManifold)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (toClosedSurface L.toXManifold).carrier :=
  (Manifold.exists_diffeomorph_eq_sumElim_iff.2
    ⟨D.toDisjointUnion.isLocalDiffeomorph_i, D.toDisjointUnion.isLocalDiffeomorph_j,
      D.toDisjointUnion.injective_i, D.toDisjointUnion.injective_j,
      D.toDisjointUnion.isCompl_range⟩).choose

theorem coe_rtUnionMap {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L) :
    ⇑(rtUnionMap D) = Sum.elim D.toDisjointUnion.i D.toDisjointUnion.j :=
  (Manifold.exists_diffeomorph_eq_sumElim_iff.2
    ⟨D.toDisjointUnion.isLocalDiffeomorph_i, D.toDisjointUnion.isLocalDiffeomorph_j,
      D.toDisjointUnion.injective_i, D.toDisjointUnion.injective_j,
      D.toDisjointUnion.isCompl_range⟩).choose_spec

open scoped Manifold in
theorem preserves_rtUnionMap {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L) :
    ((toClosedSurface M.toXManifold).sum (toClosedSurface N.toXManifold)).orientation.Preserves
      (toClosedSurface L.toXManifold).orientation (rtUnionMap D) := by
  rw [coe_rtUnionMap]
  exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨(ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 D.toDisjointUnion.isPreserving_i,
      (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 D.toDisjointUnion.isPreserving_j⟩

open scoped Manifold in
/-- A disjoint union of extended X-surfaces as one of decorated surfaces. -/
def rtUnion {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L) :
    SurfaceIso ((rtSurface (C := C) M).sum (rtSurface N)) (rtSurface L) where
  toDiffeomorph := rtUnionMap D
  preserves := preserves_rtUnionMap D
  image_marks := (congrArg (MarkedPoint.map _ '' ·) ((congrArg₂ (· ∪ ·) (Set.image_empty _)
    (Set.image_empty _)).trans (Set.empty_union _))).trans (Set.image_empty _)
  comap_lagrangian := by
    show (sumLagrangian (M := toClosedSurface M.toXManifold) (M' := toClosedSurface N.toXManifold)
      M.lagrangian N.lagrangian).comap _ = L.lagrangian
    rw [D.lagrangian_eq]
    exact (Submodule.comap_inf _ _ _).trans (congrArg₂ (· ⊓ ·)
      (comap_comap_map_of_comp (fun p => congrFun (coe_rtUnionMap D) (Sum.inl p)) M.lagrangian)
      (comap_comap_map_of_comp (fun p => congrFun (coe_rtUnionMap D) (Sum.inr p)) N.lagrangian))

theorem rtUnion_inl {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (m : M.toXManifold.M) :
    (rtUnion (C := C) D).toDiffeomorph (Sum.inl m) = D.toDisjointUnion.i m :=
  congrFun (coe_rtUnionMap D) (Sum.inl m)

theorem rtUnion_inr {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (m : N.toXManifold.M) :
    (rtUnion (C := C) D).toDiffeomorph (Sum.inr m) = D.toDisjointUnion.j m :=
  congrFun (coe_rtUnionMap D) (Sum.inr m)

open scoped Manifold in
/-- An empty extended X-surface is the empty decorated surface. -/
def rtEmpty (M : ExtendedXSurface X x) (hM : IsEmpty M.toXManifold.M) :
    SurfaceIso (DecoratedSurface.empty (C := C)) (rtSurface M) where
  toDiffeomorph :=
    { toEquiv := @Equiv.equivOfIsEmpty _ _ _ hM
      contMDiff_toFun := fun p => isEmptyElim p
      contMDiff_invFun := fun p => (hM.false p).elim }
  preserves p := isEmptyElim p
  image_marks := Set.image_empty _
  comap_lagrangian := by
    have : IsEmpty M.toXManifold.M := hM
    have h0 : ∀ z : singularCohomologyB ℝ (toClosedSurface M.toXManifold).carrier ℝ 1, z = 0 :=
      fun z => @Subsingleton.elim _ (singularCohomologyB.subsingleton_of_isEmpty
        (X := M.toXManifold.M) ℝ ℝ 1) z 0
    refine Submodule.ext fun z => ?_
    obtain rfl : z = 0 := h0 z
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)

variable {k : Type w} [Field k] [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε) {S T U S' T' U' : DecoratedSurface C}

/-- Operators of composites with the same values agree. -/
theorem operator_square (g : SurfaceIso S T) (h : SurfaceIso T U) (g' : SurfaceIso S T')
    (h' : SurfaceIso T' U)
    (e : ∀ a, h.toDiffeomorph (g.toDiffeomorph a) = h'.toDiffeomorph (g'.toDiffeomorph a)) :
    (operator hZ g).hom ≫ (operator hZ h).hom = (operator hZ g').hom ≫ (operator hZ h').hom := by
  rw [← Iso.trans_hom, ← operator_trans, ← Iso.trans_hom, ← operator_trans,
    SurfaceIso.ext_apply (g := g.trans h) (h := g'.trans h') e]

/-- The space of a disjoint union is the tensor product. -/
def rtTensor {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L) :
    obj (rtSurface M) ⊗ obj (rtSurface N) ≅ obj (rtSurface L) :=
  μ _ _ ≪≫ operator hZ (rtUnion D)

/-- The space of an empty surface is the line. -/
def rtUnit (M : ExtendedXSurface X x) (hM : IsEmpty M.toXManifold.M) :
    𝟙_ (ModuleCat.{w} k) ≅ obj (rtSurface M) :=
  ε ≪≫ operator hZ (rtEmpty M hM)

/-- The tensor decomposition is natural. -/
theorem rtTensor_natural {M N L M' N' L' : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (D' : M'.DisjointUnion N' L') (f : M.Iso M') (g : N.Iso N') (h : L.Iso L')
    (hi : ∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.i m) =
      D'.toDisjointUnion.i (f.toXHomeomorph.toDiffeomorph m))
    (hj : ∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.j m) =
      D'.toDisjointUnion.j (g.toXHomeomorph.toDiffeomorph m)) :
    (rtTensor hZ D).hom ≫ (operator hZ (rtIso h)).hom =
      ((operator hZ (rtIso f)).hom ⊗ₘ (operator hZ (rtIso g)).hom) ≫ (rtTensor hZ D').hom := by
  simp only [rtTensor, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% (operator_sumCongr hZ (rtIso (C := C) f) (rtIso g))]
  refine congrArg (_ ≫ ·) (operator_square hZ _ _ _ _ ?_)
  rintro (m | m)
  · exact (congrArg _ (rtUnion_inl D m)).trans ((hi m).trans (rtUnion_inl D' _).symm)
  · exact (congrArg _ (rtUnion_inr D m)).trans ((hj m).trans (rtUnion_inr D' _).symm)

/-- The tensor decomposition is symmetric. -/
theorem rtTensor_swap {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (D' : N.DisjointUnion M L) (hi : ∀ m, D'.toDisjointUnion.i m = D.toDisjointUnion.j m)
    (hj : ∀ m, D'.toDisjointUnion.j m = D.toDisjointUnion.i m) :
    (β_ (obj (rtSurface M)) (obj (rtSurface N))).hom ≫ (rtTensor hZ D').hom =
      (rtTensor hZ D).hom := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder
    (SurfaceIso.sumComm (S := rtSurface (C := C) M) (T := rtSurface N))
  have hb := hZ.braided _ _ A hA
  rw [map_eq_operator hZ hA] at hb
  simp only [rtTensor, Iso.trans_hom]
  rw [← reassoc_of% hb, ← Iso.trans_hom (operator hZ _), ← operator_trans]
  refine congrArg (fun e => _ ≫ (operator hZ e).hom) (SurfaceIso.ext_apply ?_)
  rintro (m | m)
  · exact (rtUnion_inr D' m).trans ((hj m).trans (rtUnion_inl D m).symm)
  · exact (rtUnion_inl D' m).trans ((hi m).trans (rtUnion_inr D m).symm)

/-- The tensor decomposition is associative. -/
theorem rtTensor_assoc {M N P MN NP L : ExtendedXSurface X x} (D₁ : M.DisjointUnion N MN)
    (D₂ : MN.DisjointUnion P L) (E₁ : N.DisjointUnion P NP) (E₂ : M.DisjointUnion NP L)
    (h₁ : ∀ m, D₂.toDisjointUnion.i (D₁.toDisjointUnion.i m) = E₂.toDisjointUnion.i m)
    (h₂ : ∀ m, D₂.toDisjointUnion.i (D₁.toDisjointUnion.j m) =
      E₂.toDisjointUnion.j (E₁.toDisjointUnion.i m))
    (h₃ : ∀ m, D₂.toDisjointUnion.j m = E₂.toDisjointUnion.j (E₁.toDisjointUnion.j m)) :
    (rtTensor hZ D₁).hom ▷ obj (rtSurface P) ≫ (rtTensor hZ D₂).hom =
      (α_ _ _ _).hom ≫ obj (rtSurface M) ◁ (rtTensor hZ E₁).hom ≫ (rtTensor hZ E₂).hom := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder
    (SurfaceIso.sumAssoc (S := rtSurface (C := C) M) (T := rtSurface N) (U := rtSurface P))
  have ha := hZ.associativity _ _ _ A hA
  rw [map_eq_operator hZ hA] at ha
  have hl := operator_sumCongr hZ (rtUnion (C := C) D₁) (SurfaceIso.refl (rtSurface P))
  have hr := operator_sumCongr hZ (SurfaceIso.refl (rtSurface M)) (rtUnion (C := C) E₁)
  rw [operator_refl, Iso.refl_hom, tensorHom_id] at hl
  rw [operator_refl, Iso.refl_hom, id_tensorHom] at hr
  simp only [rtTensor, Iso.trans_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  erw [reassoc_of% hl, reassoc_of% hr, ← reassoc_of% ha]
  refine congrArg (fun e => _ ≫ _ ≫ e) ?_
  simp only [← Iso.trans_hom, ← operator_trans]
  refine congrArg (fun e => (operator hZ e).hom) (SurfaceIso.ext_apply ?_)
  rintro ((p | p) | p)
  · exact (congrArg _ (congrArg Sum.inl (rtUnion_inl D₁ p))).trans
      (((rtUnion_inl D₂ _).trans (h₁ p)).trans (rtUnion_inl E₂ p).symm)
  · exact (congrArg _ (congrArg Sum.inl (rtUnion_inr D₁ p))).trans
      (((rtUnion_inl D₂ _).trans (h₂ p)).trans
        ((congrArg _ (congrArg Sum.inr (rtUnion_inl E₁ p))).trans (rtUnion_inr E₂ _)).symm)
  · exact ((rtUnion_inr D₂ p).trans (h₃ p)).trans
      ((congrArg _ (congrArg Sum.inr (rtUnion_inr E₁ p))).trans (rtUnion_inr E₂ _)).symm

/-- An empty summand on the right is a unit. -/
theorem rtTensor_unit_right {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (hN : IsEmpty N.toXManifold.M) (e : M.Iso L)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = D.toDisjointUnion.i m) :
    obj (rtSurface M) ◁ (rtUnit hZ N hN).hom ≫ (rtTensor hZ D).hom =
      (ρ_ _).hom ≫ (operator hZ (rtIso e)).hom := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder
    (SurfaceIso.sumEmpty (S := rtSurface (C := C) M))
  have hu := hZ.right_unitality _ A hA
  rw [map_eq_operator hZ hA] at hu
  have hr := operator_sumCongr hZ (SurfaceIso.refl (rtSurface M)) (rtEmpty (C := C) N hN)
  rw [operator_refl, Iso.refl_hom, id_tensorHom] at hr
  rw [hu]
  simp only [rtTensor, rtUnit, Iso.trans_hom, whiskerLeft_comp, Category.assoc]
  erw [reassoc_of% hr]
  refine congrArg (fun e => _ ≫ _ ≫ e) (operator_square hZ _ _ _ _ ?_)
  rintro (m | m)
  · exact (rtUnion_inl D m).trans (he m).symm
  · exact isEmptyElim m

/-- An empty summand on the left is a unit. -/
theorem rtTensor_unit_left {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (hM : IsEmpty M.toXManifold.M) (e : N.Iso L)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = D.toDisjointUnion.j m) :
    (rtUnit hZ M hM).hom ▷ obj (rtSurface N) ≫ (rtTensor hZ D).hom =
      (λ_ _).hom ≫ (operator hZ (rtIso e)).hom := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder
    (SurfaceIso.emptySum (S := rtSurface (C := C) N))
  have hu := hZ.left_unitality _ A hA
  rw [map_eq_operator hZ hA] at hu
  have hl := operator_sumCongr hZ (rtEmpty (C := C) M hM) (SurfaceIso.refl (rtSurface N))
  rw [operator_refl, Iso.refl_hom, tensorHom_id] at hl
  rw [hu]
  simp only [rtTensor, rtUnit, Iso.trans_hom, comp_whiskerRight, Category.assoc]
  erw [reassoc_of% hl]
  refine congrArg (fun e => _ ≫ _ ≫ e) (operator_square hZ _ _ _ _ ?_)
  rintro (m | m)
  · exact isEmptyElim m
  · exact (rtUnion_inr D m).trans (he m).symm

end ShortProofs.SurgeryHQFT

end
