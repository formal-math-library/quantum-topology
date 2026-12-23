/-
The directions in a mapping cylinder of decorated surfaces.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.CGP.CylinderEndFigure
import Canon.Lemmas.CGP.CylinderPoint
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing

/-!
# Directions in mapping cylinders

In a mapping cylinder of `f` the incoming end at `x` lies in the component of the outgoing end at
`f x`, so the exchange of two copies of a surface has no identity cylinder.  Over a negative mark
the vertical ribbon runs downwards and keeps the framing of the mark.

* `DGGPR.DecoratedCobordism.IsMappingCylinder.connected_ends`: **the two ends are joined by `f`**.
* `DGGPR.DecoratedCobordism.not_isMappingCylinder_refl_of_sumComm`: an exchange is no identity.
* `DGGPR.exists_eq_of_mem_verticalFigure`: the vectors of a vertical ribbon over a mark.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory Set CGP

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C}

namespace DecoratedCobordism

/-- **The two ends are joined by `f`** in a mapping cylinder of `f`. -/
theorem IsMappingCylinder.connected_ends {M : DecoratedCobordism S S'}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (h : M.IsMappingCylinder f)
    (x : S.surface.carrier) :
    M.toBordismB.outEnd (f x) ∈ connectedComponent (M.toBordismB.inEnd x) := by
  obtain ⟨ψ, ⟨-, ε, hε, hin, hout⟩, -⟩ := h
  have h0 : (Manifold.halfLineMk 0).1 0 < ε := by simpa [Manifold.halfLineMk] using hε
  let j : Icc (0 : ℝ) 1 → M.toBordismB.carrier := fun t => ψ.symm (t, f x)
  have hj : IsPreconnected (range j) :=
    isPreconnected_range (ψ.symm.continuous.comp (continuous_id.prodMk continuous_const))
  refine hj.subset_connectedComponent ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, ψ.injective ?_⟩
    ⟨⟨1, right_mem_Icc.2 zero_le_one⟩, ψ.injective ?_⟩
  · obtain ⟨h1, h2⟩ := hin (Manifold.halfLineMk 0, x) h0
    refine (ψ.apply_symm_apply _).trans (Prod.ext (Subtype.ext (h1.trans ?_).symm) h2.symm)
    simp [Manifold.halfLineMk]
  · obtain ⟨h1, h2⟩ := hout (Manifold.halfLineMk 0, f x) h0
    refine (ψ.apply_symm_apply _).trans (Prod.ext (Subtype.ext (h1.trans ?_).symm) h2.symm)
    simp [Manifold.halfLineMk]

/-- Two maps with one mapping cylinder send each point into one component. -/
theorem IsMappingCylinder.connectedComponent_apply_eq {M : DecoratedCobordism S S'}
    {f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (hf : M.IsMappingCylinder f)
    (hg : M.IsMappingCylinder g) (x : S.surface.carrier) :
    connectedComponent (f x) = connectedComponent (g x) := by
  have h : M.toBordismB.outEnd (f x) ∈ connectedComponent (M.toBordismB.outEnd (g x)) :=
    connectedComponent_eq (hg.connected_ends x) ▸ hf.connected_ends x
  obtain ⟨ψ, ⟨-, ε, hε, -, hout⟩, -⟩ := hf
  have h0 : (Manifold.halfLineMk 0).1 0 < ε := by simpa [Manifold.halfLineMk] using hε
  have hp : ∀ y, (ψ (M.toBordismB.outEnd y)).2 = y := fun y =>
    (hout (Manifold.halfLineMk 0, y) h0).2
  have h' := (continuous_snd.comp ψ.continuous).image_connectedComponent_subset
    (M.toBordismB.outEnd (g x)) (mem_image_of_mem _ h)
  simp only [Function.comp_apply, hp] at h'
  exact (connectedComponent_eq h').symm

/-- The exchange of two copies of a decorated surface has a mapping cylinder, and it is no
identity cylinder. -/
theorem not_isMappingCylinder_refl_of_sumComm [Nonempty S.surface.carrier] :
    ∃ M : DecoratedCobordism (S.sum S) (S.sum S),
      M.IsMappingCylinder (SurfaceIso.sumComm S S).toDiffeomorph ∧
        ¬ M.IsMappingCylinder (Diffeomorph.refl _ _ _) := by
  obtain ⟨M, -, hM⟩ := exists_isMappingCylinder (SurfaceIso.sumComm S S)
  refine ⟨M, hM, fun h => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty S.surface.carrier›
  have h1 := hM.connectedComponent_apply_eq h (Sum.inl x)
  have h2 : (SurfaceIso.sumComm S S).toDiffeomorph (Sum.inl x) ∈
      range (Sum.inl : S.surface.carrier → (S.surface.sum S.surface).carrier) :=
    (IsClopen.connectedComponent_subset (isClopen_range_inl) (mem_range_self x))
      (h1 ▸ mem_connectedComponent)
  obtain ⟨y, hy⟩ := h2
  exact Sum.inl_ne_inr hy

end DecoratedCobordism

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vectors of a vertical ribbon over a mark: the first is a multiple of the upward
velocity, which is not zero, by a factor of the sign of the mark; the framing projects to a
positive multiple of that of the mark. -/
theorem exists_eq_of_mem_verticalFigure {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1)
    {v w : TangentSpace (𝓡∂ (2 + 1)) (cylinderPoint S.surface t p.pt)} {c : C}
    (h : (⟨cylinderPoint S.surface t p.pt, v, w, c⟩ :
        Σ z : (BordismB.cylinder S.surface).carrier,
          TangentSpace (𝓡∂ (2 + 1)) z × TangentSpace (𝓡∂ (2 + 1)) z × C) ∈
      (verticalFigure S (cylinderPoint S.surface)).1) :
    c = p.colour ∧
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S.surface s p.pt) t 1 ≠ 0) ∧
      (∃ a : ℝ, (if p.positive then 0 < a else a < 0) ∧
        v = a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S.surface s p.pt) t 1) ∧
      ∃ b > (0 : ℝ), mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (CGP.cylinderProj S.surface)
        (cylinderPoint S.surface t p.pt) w = (b • p.vec : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨q, hq, t', ht', a, ha, b, hb, e, hz⟩ := h
  obtain ⟨hz1, hz2⟩ := Sigma.mk.inj_iff.1 hz
  obtain ⟨rfl, hpt⟩ := cylinderPoint_inj S.surface (Ioo_subset_Icc_self ht)
    (Ioo_subset_Icc_self ht') hz1
  obtain rfl : p = q := S.injOn_pt hp hq hpt
  simp only [heq_eq_eq, Prod.mk.injEq] at hz2
  obtain ⟨rfl, rfl, rfl⟩ := hz2
  refine ⟨rfl, fun h0 => ?_, ⟨_, ?_, rfl⟩, b, hb, ?_⟩
  · have h1 := mfderiv_cylinderHeight_vertical S.surface ht p.pt
    erw [h0, map_zero] at h1
    exact zero_ne_one (α := ℝ) h1
  · cases p.positive <;> simp [ha]
  · have h1 := mfderiv_cylinderProj_vertical S.surface ht p.pt
    have h2 := mfderiv_cylinderProj_horizontal S.surface ht p.pt p.vec
    erw [map_add, map_smul, map_smul, h1, h2]
    exact (fun u : EuclideanSpace ℝ (Fin 2) =>
      (by simp : b • u + e • (0 : EuclideanSpace ℝ (Fin 2)) = b • u)) p.vec

end DGGPR

end
