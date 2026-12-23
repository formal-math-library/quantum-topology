/-
The isomorphisms of decorated surfaces in the category of decorated cobordisms.
-/
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.RelabelEmpty
import Canon.Lemmas.CGP.UnionCongr
import Canon.Lemmas.Checks.DecoratedCobordismCat.Category
import Canon.Lemmas.Checks.DecoratedCobordismCat.SurfaceIso

/-!
# Mapping cylinders in the category of decorated cobordisms

The mapping cylinders of an isomorphism of decorated surfaces form one class.  Composing with it
reads an end of a decorated cobordism through the isomorphism, so the construction is functorial,
and a decorated cobordism read through isomorphisms at both ends gives a commutative square.

## Main definitions and results

* `Checks.Cob.cyl`, `Checks.Cob.isoMk`: the class of the mapping cylinders, an isomorphism.
* `Checks.Cob.hom_eq_cyl_iff`, `Checks.Cob.cyl_comp_cyl`: the decorated cobordisms of this class
  are the mapping cylinders, and the class is functorial.
* `Checks.Cob.reading`, `Checks.Cob.hom_reading_comp_cyl`: the square of a decorated cobordism
  read at both ends.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory CGP Set

noncomputable section

namespace Checks.Cob

variable {r : ℕ} [NeZero r] {S T U S' T' : DecoratedSurface r}

/-- The mapping cylinders of a diffeomorphism form a whole diffeomorphism class. -/
theorem isMappingCylinder_of_isDiffeomorphic
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} {A B : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder f) (h : B.IsDiffeomorphic A) : B.IsMappingCylinder f := by
  have hA₂ := hA.figure_snd
  obtain ⟨ψ, ⟨ho, ε, hε, hin, hout⟩, hfig, hc, hw⟩ := hA
  obtain ⟨θ, ⟨hp, ⟨δ, hδ, hi⟩, δ', hδ', hj⟩, hs, hcθ, hwθ⟩ := h
  have hB₂ : B.graph.figure.2 = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨w', hw', -⟩ := hs.2.1 _ ⟨w, hw, rfl⟩
    exact notMem_empty _ (hA₂ ▸ hw')
  have e : A.graph.figure.map θ.symm = B.graph.figure := by
    rw [← DecoratedCobordism.map_figure_eq_of_isSame hs hB₂, ManifoldFigure.map_map _ _ _
      (fun z _ => θ.mdifferentiable (by simp) _) fun z _ => θ.symm.mdifferentiable (by simp) _]
    have h1 : θ.symm ∘ θ = id := funext θ.symm_apply_apply
    rw [h1, ManifoldFigure.map_id]
  refine ⟨θ.trans ψ, ⟨hp.diffeomorph_trans ho, min ε (min δ δ'), lt_min hε (lt_min hδ hδ'),
    fun p hp => ?_, fun p hp => ?_⟩, ?_, hcθ.trans hc, hwθ.trans hw⟩
  · rw [lt_min_iff, lt_min_iff] at hp
    have h1 := hin p hp.1
    rwa [← hi p hp.2.1] at h1
  · rw [lt_min_iff, lt_min_iff] at hp
    have h1 := hout p hp.1
    rwa [← hj p hp.2.2] at h1
  · have hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
        (fun p : ℝ × T.surface.carrier => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one p.1, p.2))
        (t, x) := fun t ht x =>
      ψ.symm.contMDiff.contMDiffAt.comp _ (contMDiffAt_projIcc_prodMk ht x)
    rw [← e, hfig, verticalFigure_map _ _ _ (fun p _ t _ => θ.symm.mdifferentiable (by simp) _)]
    · rfl
    · exact fun p _ t ht => ((hd t ht p.pt).comp t
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    · exact fun p _ t ht => ((hd t ht p.pt).comp p.pt
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)

/-- An isomorphism of decorated surfaces has a mapping cylinder, and gluing it to a decorated
cobordism reads the outgoing end through the isomorphism. -/
theorem exists_mappingCylinder (g : SurfaceIso S T) :
    ∃ A : DecoratedCobordism S T, A.IsMappingCylinder g.toDiffeomorph ∧
      ∀ (R : DecoratedSurface r) (M : DecoratedCobordism R S),
        M.IsGluing A (M.relabelOut g.symm.toDiffeomorph g.symm.preserves g.symm.image_marks
          g.symm.base_mem_range g.symm.isPullbackOn) := by
  obtain ⟨A, hA, h⟩ := DecoratedCobordism.exists_isGluing_isMappingCylinder g.toDiffeomorph
    g.preserves g.image_marks g.base_mem_range g.isPullbackOn
  exact ⟨A, hA, fun R M => (h R M).2 g.map_lagrangian⟩

/-- The class of the mapping cylinders of an isomorphism of decorated surfaces. -/
def cyl (g : SurfaceIso S T) : of S ⟶ of T :=
  hom (exists_mappingCylinder g).choose

/-- **The decorated cobordisms of this class are the mapping cylinders.** -/
theorem hom_eq_cyl_iff {g : SurfaceIso S T} {A : DecoratedCobordism S T} :
    hom A = cyl g ↔ A.IsMappingCylinder g.toDiffeomorph :=
  mk_eq_mk_iff.trans
    ⟨isMappingCylinder_of_isDiffeomorphic (exists_mappingCylinder g).choose_spec.1,
      fun h => h.isDiffeomorphic (exists_mappingCylinder g).choose_spec.1⟩

/-- The class of the identity. -/
theorem cyl_refl (S : DecoratedSurface r) : cyl (SurfaceIso.refl S) = 𝟙 (of S) :=
  hom_eq_id (exists_mappingCylinder (SurfaceIso.refl S)).choose_spec.1

/-- Composing with the class reads the outgoing end through the isomorphism. -/
theorem hom_comp_cyl (M : DecoratedCobordism S T) (g : SurfaceIso T U) :
    hom M ≫ cyl g = hom (M.relabelOut g.symm.toDiffeomorph g.symm.preserves g.symm.image_marks
      g.symm.base_mem_range g.symm.isPullbackOn) :=
  comp_mk ((exists_mappingCylinder g).choose_spec.2 S M)

/-- Composing with the class reads the incoming end through the isomorphism. -/
theorem cyl_comp_hom (g : SurfaceIso S T) (M : DecoratedCobordism T U) :
    cyl g ≫ hom M = hom (M.relabelIn g.toDiffeomorph g.preserves g.image_marks
      g.base_mem_range g.isPullbackOn) := by
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
  have h1 : cyl g = hom (I.relabelOut g.symm.toDiffeomorph g.symm.preserves g.symm.image_marks
      g.symm.base_mem_range g.symm.isPullbackOn) := by
    rw [← hom_comp_cyl, hom_eq_id hI, Category.id_comp]
  set N := M.relabelIn g.toDiffeomorph g.preserves g.image_marks g.base_mem_range g.isPullbackOn
  obtain ⟨X, hX⟩ := I.exists_isGluing N
  obtain ⟨w, hw, hwX⟩ := hX.relabel_middle g.symm.toDiffeomorph g.symm.preserves
    g.symm.image_marks g.symm.base_mem_range g.symm.isPullbackOn
  obtain rfl := hwX g.symm.map_lagrangian
  have h2 := M.relabelIn_relabelIn_symm g.preserves g.image_marks g.base_mem_range g.isPullbackOn
  rw [h1]
  refine Eq.trans (congrArg (hom _ ≫ hom ·) h2.symm) ((comp_mk hw).trans ?_)
  exact Quot.sound (refl_gluing hI hX)

/-- The classes compose as the isomorphisms do. -/
theorem cyl_comp_cyl (g : SurfaceIso S T) (h : SurfaceIso T U) :
    cyl g ≫ cyl h = cyl (g.trans h) := by
  obtain ⟨A, hA, -⟩ := exists_mappingCylinder h
  rw [← hom_eq_cyl_iff.2 hA, cyl_comp_hom]
  exact hom_eq_cyl_iff.2 (hA.relabelIn g.toDiffeomorph g.preserves g.image_marks g.base_mem_range
    g.isPullbackOn)

/-- An isomorphism of decorated surfaces, as an isomorphism of the category. -/
@[simps]
def isoMk (g : SurfaceIso S T) : of S ≅ of T where
  hom := cyl g
  inv := cyl g.symm
  hom_inv_id := by
    rw [cyl_comp_cyl, ← cyl_refl]
    exact congrArg cyl (SurfaceIso.ext_apply g.toDiffeomorph.symm_apply_apply)
  inv_hom_id := by
    rw [cyl_comp_cyl, ← cyl_refl]
    exact congrArg cyl (SurfaceIso.ext_apply g.toDiffeomorph.apply_symm_apply)

/-- A decorated cobordism read at both ends through isomorphisms of decorated surfaces. -/
def reading (g : SurfaceIso S S') (h : SurfaceIso T T') (M : DecoratedCobordism S' T') :
    DecoratedCobordism S T :=
  (M.relabelIn g.toDiffeomorph g.preserves g.image_marks g.base_mem_range
    g.isPullbackOn).relabelOut h.toDiffeomorph h.preserves h.image_marks h.base_mem_range
      h.isPullbackOn

/-- The class of a decorated cobordism pulls back to the class of its reading. -/
theorem isPullbackOn_id_reading (g : SurfaceIso S S') (h : SurfaceIso T T')
    (M : DecoratedCobordism S' T') :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      M.cohomologyClass (reading g h M).cohomologyClass := by
  have h1 := M.isPullbackOn_id_relabelIn g.toDiffeomorph g.preserves g.image_marks
    g.base_mem_range g.isPullbackOn
  have h2 := (M.relabelIn g.toDiffeomorph g.preserves g.image_marks g.base_mem_range
    g.isPullbackOn).isPullbackOn_id_relabelOut h.toDiffeomorph h.preserves h.image_marks
      h.base_mem_range h.isPullbackOn
  exact h1.trans h2

/-- **A reading is a commutative square.** -/
theorem hom_reading_comp_cyl (g : SurfaceIso S S') (h : SurfaceIso T T')
    (M : DecoratedCobordism S' T') : hom (reading g h M) ≫ cyl h = cyl g ≫ hom M := by
  rw [cyl_comp_hom, ← isoMk_hom, ← Iso.eq_comp_inv, isoMk_inv, hom_comp_cyl]
  rfl

end Checks.Cob
