/-
The linear maps of mapping cylinders in a graph functor.
-/
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.Isotopy
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.WeightShift

/-!
# The representation by mapping cylinders

In a symmetric monoidal functor on decorated cobordisms the mapping cylinders of isomorphisms of
decorated surfaces, which keep the Lagrangian subspaces, act by linear isomorphisms that compose
with no scalar; those of all diffeomorphisms carrying the marked points act up to the scalar of
a Maslov index.  Isotopic diffeomorphisms act alike.

## Main definitions

* `DefectTQFT.MappingCylinder.operator hZ g`: the isomorphism of spaces of an isomorphism `g`.

## Main results

* `DefectTQFT.MappingCylinder.operator_trans`, `operator_refl`: no anomaly.
* `DefectTQFT.MappingCylinder.map_relabelOut`, `map_relabelIn`: ends read through isomorphisms.
* `DefectTQFT.MappingCylinder.operator_sumCongr`: disjoint unions.
* `DefectTQFT.MappingCylinder.map_comp_cylinders`: the anomaly is a power of the weight unit, with
  exponent minus a Maslov index; `exists_smul_eq_comp`, `isIso_map`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe w v u

namespace DefectTQFT.MappingCylinder

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε) {R S T U S' T' : DecoratedSurface C}

include hZ

/-- Cylinders of one diffeomorphism have one map. -/
theorem map_eq_of_isMappingCylinder {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {A B : DecoratedCobordism S T} (hA : A.IsMappingCylinder f) (hB : B.IsMappingCylinder f) :
    map A = map B :=
  hZ.map_congr A B (hA.isDiffeomorphic hB)

/-- The cylinders of isomorphisms compose. -/
theorem map_comp_of_isMappingCylinder {g : SurfaceIso R S} {h : SurfaceIso S T}
    {A : DecoratedCobordism R S} {B : DecoratedCobordism S T} {Y : DecoratedCobordism R T}
    (hA : A.IsMappingCylinder g.toDiffeomorph) (hB : B.IsMappingCylinder h.toDiffeomorph)
    (hY : Y.IsMappingCylinder (g.trans h).toDiffeomorph) : map A ≫ map B = map Y := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing A B
  rw [← hZ.map_comp A B X hX]
  exact hZ.map_congr X Y (hA.isDiffeomorphic_gluing hB hX hY)

/-- The isomorphism of spaces of an isomorphism of decorated surfaces: the map of a mapping
cylinder of it. -/
def operator (g : SurfaceIso S T) : obj S ≅ obj T where
  hom := map (DecoratedCobordism.exists_isMappingCylinder g).choose
  inv := map (DecoratedCobordism.exists_isMappingCylinder g.symm).choose
  hom_inv_id := by
    obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.refl S)
    rw [map_comp_of_isMappingCylinder hZ
      (DecoratedCobordism.exists_isMappingCylinder g).choose_spec.2
      (DecoratedCobordism.exists_isMappingCylinder g.symm).choose_spec.2 (g.trans_symm ▸ hI)]
    exact hZ.map_id S I hI
  inv_hom_id := by
    obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.refl T)
    rw [map_comp_of_isMappingCylinder hZ
      (DecoratedCobordism.exists_isMappingCylinder g.symm).choose_spec.2
      (DecoratedCobordism.exists_isMappingCylinder g).choose_spec.2 (g.symm_trans ▸ hI)]
    exact hZ.map_id T I hI

/-- Every mapping cylinder has the map of the operator. -/
theorem map_eq_operator {g : SurfaceIso S T} {A : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder g.toDiffeomorph) : map A = (operator hZ g).hom :=
  map_eq_of_isMappingCylinder hZ hA
    (DecoratedCobordism.exists_isMappingCylinder g).choose_spec.2

/-- The identity acts trivially. -/
theorem operator_refl (S : DecoratedSurface C) :
    operator hZ (SurfaceIso.refl S) = Iso.refl (obj S) := by
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder (SurfaceIso.refl S)
  exact Iso.ext ((map_eq_operator hZ hI).symm.trans (hZ.map_id S I hI))

/-- **No anomaly**: isomorphisms act as a representation. -/
theorem operator_trans (g : SurfaceIso R S) (h : SurfaceIso S T) :
    operator hZ (g.trans h) = operator hZ g ≪≫ operator hZ h :=
  Iso.ext (map_comp_of_isMappingCylinder hZ
    (DecoratedCobordism.exists_isMappingCylinder g).choose_spec.2
    (DecoratedCobordism.exists_isMappingCylinder h).choose_spec.2
    (DecoratedCobordism.exists_isMappingCylinder (g.trans h)).choose_spec.2).symm

/-- Reading the outgoing end through an isomorphism composes with its operator. -/
theorem map_relabelOut (M : DecoratedCobordism S T) (g : SurfaceIso T U) :
    map (M.relabelOut g) = map M ≫ (operator hZ g).hom := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder g
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M A
  rw [← map_eq_operator hZ hA, ← hZ.map_comp M A X hX]
  exact (hZ.map_congr X _ (hA.gluing_right hX)).symm

/-- Reading the incoming end through an isomorphism precomposes with its operator. -/
theorem map_relabelIn (M : DecoratedCobordism S T) (g : SurfaceIso R S) :
    map (M.relabelIn g) = (operator hZ g).hom ≫ map M := by
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder g
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing A M
  rw [← map_eq_operator hZ hA, ← hZ.map_comp A M X hX]
  exact (hZ.map_congr X _ (hA.gluing_left hX)).symm

/-- The operator of a disjoint union is the tensor product of the operators. -/
theorem operator_sumCongr (g : SurfaceIso S T) (h : SurfaceIso S' T') :
    ((operator hZ g).hom ⊗ₘ (operator hZ h).hom) ≫ (μ T T').hom =
      (μ S S').hom ≫ (operator hZ (g.sumCongr h)).hom := by
  obtain ⟨A, hAa, hA⟩ := DecoratedCobordism.exists_isMappingCylinder g
  obtain ⟨B, hBa, hB⟩ := DecoratedCobordism.exists_isMappingCylinder h
  obtain ⟨V, -, hV⟩ := (cobordismLaws C).exists_union A B hAa hBa
  obtain ⟨Y, -, hY⟩ := DecoratedCobordism.exists_isMappingCylinder (g.sumCongr h)
  rw [← map_eq_operator hZ hA, ← map_eq_operator hZ hB, hZ.μ_natural A B V hV,
    hZ.map_congr V Y ((cobordismLaws C).cylinder_union g h A B V Y hA hB hV hY),
    map_eq_operator hZ hY]

/-- **The anomaly**: for the unit `c` of the weight the composite of the cylinders of two
diffeomorphisms carrying the marked points is the cylinder of the composite times `c` to the power
minus the Maslov index `μ(f_* L, L', h^* L'')`. -/
theorem map_comp_cylinders {c : kˣ} (hc : ∀ {S T : DecoratedSurface C}
      (M : DecoratedCobordism S T) (n : ℤ),
      map (reweight M n) = ((c ^ (n - M.weight) : kˣ) : k) • map M)
    {A : DecoratedCobordism R S} {B : DecoratedCobordism S T} {Y : DecoratedCobordism R T}
    {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hh : S.surface.orientation.Preserves T.surface.orientation h)
    (hmf : MarkedPoint.map f '' R.marks = S.marks) (hmh : MarkedPoint.map h '' S.marks = T.marks)
    (hA : A.IsMappingCylinder f) (hB : B.IsMappingCylinder h)
    (hY : Y.IsMappingCylinder (f.trans h)) :
    map A ≫ map B = ((c ^ (-S.toExtendedSurface.intersectionForm.maslovIndexB
      (R.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) S.lagrangian
      (T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨h, h.continuous⟩))) : kˣ) : k) • map Y := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing A B
  obtain ⟨-, -, -, hw⟩ := id hY
  rw [← hZ.map_comp A B X hX, hZ.map_congr X _ (gluing_cylinder hf hh hmf hmh hA hB hX hY), hc, hw,
    sub_zero, cylinder_gluing_weight hA hB hX]

/-- **Composites up to the anomaly**: the cylinders of diffeomorphisms carrying the marked points
compose up to a non-zero scalar. -/
theorem exists_smul_eq_comp {A : DecoratedCobordism R S} {B : DecoratedCobordism S T}
    {Y : DecoratedCobordism R T}
    {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hh : S.surface.orientation.Preserves T.surface.orientation h)
    (hmf : MarkedPoint.map f '' R.marks = S.marks) (hmh : MarkedPoint.map h '' S.marks = T.marks)
    (hA : A.IsMappingCylinder f) (hB : B.IsMappingCylinder h)
    (hY : Y.IsMappingCylinder (f.trans h)) : ∃ a : kˣ, map A ≫ map B = (a : k) • map Y := by
  obtain ⟨c, hc⟩ := exists_weightFactor hZ
  exact ⟨_, map_comp_cylinders hZ hc hf hh hmf hmh hA hB hY⟩

/-- The map of a mapping cylinder is an isomorphism. -/
theorem isIso_map {A : DecoratedCobordism S T}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) (hA : A.IsMappingCylinder f) :
    IsIso (map A) := by
  let g := pushIso f hf hm
  have hf' : T.surface.orientation.Preserves S.surface.orientation f.symm := g.symm.preserves
  have hm' : MarkedPoint.map f.symm '' T.marks = S.marks := g.symm.image_marks
  obtain ⟨B, hB⟩ := exists_cylinder f.symm hf' hm'
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
  obtain ⟨J, -, hJ⟩ := DecoratedCobordism.exists_isMappingCylinder_refl T
  obtain ⟨a, ha⟩ := exists_smul_eq_comp hZ hf hf' hm hm' hA hB (f.self_trans_symm ▸ hI)
  obtain ⟨b, hb⟩ := exists_smul_eq_comp hZ hf' hf hm' hm hB hA (f.symm_trans_self ▸ hJ)
  rw [hZ.map_id S I hI] at ha
  rw [hZ.map_id T J hJ] at hb
  have hl : map A ≫ (((a⁻¹ : kˣ) : k) • map B) = 𝟙 _ := by
    rw [Linear.comp_smul, ha, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hr : (((b⁻¹ : kˣ) : k) • map B) ≫ map A = 𝟙 _ := by
    rw [Linear.smul_comp, hb, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  refine ⟨⟨_, hl, ?_⟩⟩
  have key : ((a⁻¹ : kˣ) : k) • map B = ((b⁻¹ : kˣ) : k) • map B := by
    calc ((a⁻¹ : kˣ) : k) • map B
        = ((((b⁻¹ : kˣ) : k) • map B) ≫ map A) ≫ (((a⁻¹ : kˣ) : k) • map B) := by
          rw [hr, Category.id_comp]
      _ = ((b⁻¹ : kˣ) : k) • (map B ≫ map A ≫ (((a⁻¹ : kˣ) : k) • map B)) := by
          simp only [Linear.smul_comp, Category.assoc]
      _ = ((b⁻¹ : kˣ) : k) • map B := by rw [hl, Category.comp_id]
  rw [key]
  exact hr

end DefectTQFT.MappingCylinder

end
