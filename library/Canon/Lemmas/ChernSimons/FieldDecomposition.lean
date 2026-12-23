/-
Disjoint unions and cuts of fields as diffeomorphisms of the underlying manifolds.
-/
import Canon.ChernSimons.Classical.Field
import Canon.Lemmas.Manifold.UnionDiffeomorph

/-!
# Decompositions of fields

A disjoint union of fields gives orientation-preserving diffeomorphisms from the disjoint union
of the manifolds of the parts, and the boundary of a cut is, by its three maps, the disjoint union
of the old boundary and of two copies of the surface with opposite orientations.

## Main results

* `ChernSimons.SurfaceField.IsUnion.exists_diffeomorph`
* `ChernSimons.ThreeManifoldField.IsUnion.exists_diffeomorph`
* `ChernSimons.ThreeManifoldField.Cut.exists_diffeomorph_boundary`
* `ChernSimons.ThreeManifoldField.Cut.exists_unique_preimage`
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- A disjoint union of surface fields is a diffeomorphism from the disjoint union of the
surfaces. -/
theorem SurfaceField.IsUnion.exists_diffeomorph {S₁ S₂ S : SurfaceField I G} {h₁ : S₁.Hom S}
    {h₂ : S₂.Hom S} (h : SurfaceField.IsUnion h₁ h₂) :
    ∃ Φ : (S₁.surface.carrier ⊕ S₂.surface.carrier) ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      ⇑Φ = Sum.elim h₁.base h₂.base ∧
        (S₁.surface.orientation.sum S₂.surface.orientation).Preserves S.surface.orientation Φ :=
  Orientation.exists_diffeomorph_sum h₁.contMDiff_base h₂.contMDiff_base h₁.injective_base
    h₂.injective_base h₁.preserves h₂.preserves h

namespace ThreeManifoldField

variable {W₁ W₂ W : ThreeManifoldField I G}

/-- A map of fields sends boundary points to boundary points. -/
theorem Hom.base_mem_boundary (h : W₁.Hom W) {x : W₁.carrier}
    (hx : x ∈ (𝓡∂ 3).boundary W₁.carrier) : h.base x ∈ (𝓡∂ 3).boundary W.carrier := by
  rw [← W₁.isBoundary.2.2.1] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [← W.isBoundary.2.2.1]
  exact ⟨h.boundary.base y, congrFun h.incl_boundary y⟩

/-- A disjoint union of fields on three-manifolds is a diffeomorphism from the disjoint union of
the manifolds. -/
theorem IsUnion.exists_diffeomorph {h₁ : W₁.Hom W} {h₂ : W₂.Hom W} (h : IsUnion h₁ h₂) :
    ∃ Φ : (W₁.carrier ⊕ W₂.carrier) ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ W.carrier,
      ⇑Φ = Sum.elim h₁.base h₂.base ∧
        (W₁.orientation.sum W₂.orientation).Preserves W.orientation Φ :=
  Orientation.exists_diffeomorph_sum_halfSpace h₁.contMDiff_base h₂.contMDiff_base
    h₁.injective_base h₂.injective_base h₁.preserves h₂.preserves
    (fun _ => h₁.base_mem_boundary) (fun _ => h₂.base_mem_boundary) h.1

variable {S : SurfaceField I G} (C : W.Cut S)

/-- The old boundary is not on the surface of the cut. -/
theorem Cut.incl_notMem_range (y : W.boundary.surface.carrier) :
    W.incl y ∉ range C.embedding := fun h =>
  Set.disjoint_left.1 ((𝓡∂ 3).disjoint_interior_boundary (M := W.carrier)) (C.isCutAlong.2.1.2.2.2 h)
    (W.isBoundary.2.2.1 ▸ mem_range_self y)

/-- The boundary of a cut is the disjoint union of the old boundary and of two copies of the
surface with opposite orientations. -/
theorem Cut.exists_diffeomorph_boundary :
    ∃ Φ : (W.boundary.surface.carrier ⊕ (S.surface.carrier ⊕ S.surface.carrier)) ≃ₘ⟮𝓡 2, 𝓡 2⟯
        C.cut.boundary.surface.carrier,
      ⇑Φ = Sum.elim C.old.base (Sum.elim C.plus.base C.minus.base) ∧
        (W.boundary.surface.orientation.sum (S.surface.orientation.sum
          (-S.surface.orientation))).Preserves C.cut.boundary.surface.orientation Φ := by
  obtain ⟨-, ⟨-, -, -, -⟩, -, -, hdisj, -, ⟨hp, hm, hpre, hinj⟩, hbd⟩ := C.isCutAlong
  have hincl : Function.Injective C.cut.incl := C.cut.isBoundary.2.1.injective
  have hold : ∀ y, C.glue (C.cut.incl (C.old.base y)) = W.incl y := congrFun C.glue_old
  have hop : ∀ y z, C.old.base y ≠ C.plus.base z := fun y z hyz =>
    C.incl_notMem_range y ⟨z, by rw [← hold y, hyz, ← hp]; rfl⟩
  have hom : ∀ y z, C.old.base y ≠ C.minus.base z := fun y z hyz =>
    C.incl_notMem_range y ⟨z, by rw [← hold y, hyz, ← hm]; rfl⟩
  have hpm : ∀ y z, C.plus.base y ≠ C.minus.base z := fun y z hyz =>
    Set.disjoint_left.1 hdisj ⟨y, rfl⟩ ⟨z, (congrArg C.cut.incl hyz).symm⟩
  refine Orientation.exists_diffeomorph_sum C.old.contMDiff_base
    (C.plus.contMDiff_base.sumElim C.minus.contMDiff_base) C.old.injective_base
    (C.plus.injective_base.sumElim C.minus.injective_base hpm) C.old.preserves
    ((Orientation.preserves_sum_iff _ _ _ _).2 ⟨C.plus.preserves, C.minus.preserves⟩) ?_
  rw [Set.Sum.elim_range]
  refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall fun b => ?_)⟩
  · rintro _ ⟨y, rfl⟩ (⟨z, hz⟩ | ⟨z, hz⟩)
    exacts [hop y z hz.symm, hom y z hz.symm]
  have hb : C.cut.incl b ∈ (𝓡∂ 3).boundary C.cut.carrier :=
    C.cut.isBoundary.2.2.1 ▸ mem_range_self b
  rw [hbd] at hb
  rcases hb with hb | ⟨z, hz⟩ | ⟨z, hz⟩
  · rw [mem_preimage, ← W.isBoundary.2.2.1] at hb
    obtain ⟨y, hy⟩ := hb
    refine .inl ⟨y, hincl (hinj (fun h => C.incl_notMem_range y ?_)
      (fun h => C.incl_notMem_range y ?_) ((hold y).trans hy))⟩
    · rw [← hold y]; exact h
    · rw [hy]; exact h
  exacts [.inr (.inl ⟨z, hincl hz⟩), .inr (.inr ⟨z, hincl hz⟩)]

/-- An interior point off the surface of a cut has one preimage, an interior point at which the
gluing map preserves orientation. -/
theorem Cut.exists_unique_preimage (p : W.carrier) (hp : (𝓡∂ 3).IsInteriorPoint p)
    (hpe : p ∉ range C.embedding) :
    ∃ x, C.glue x = p ∧ (𝓡∂ 3).IsInteriorPoint x ∧
      C.cut.orientation.PreservesAt W.orientation C.glue x ∧ ∀ x', C.glue x' = p → x' = x := by
  obtain ⟨-, -, -, -, -, ⟨-, -, hsurj, -⟩, ⟨-, -, hpre, hinj⟩, hbd⟩ := C.isCutAlong
  obtain ⟨x, rfl⟩ := hsurj p
  refine ⟨x, rfl, ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hx => ?_,
    C.preserves x, fun x' hx' => hinj (fun h => hpe ?_) hpe hx'⟩
  · have hx' : x ∈ (𝓡∂ 3).boundary C.cut.carrier := hx
    rw [hbd] at hx'
    rcases hx' with h | h
    · exact Set.disjoint_left.1 ((𝓡∂ 3).disjoint_interior_boundary (M := W.carrier)) hp h
    · exact hpe (hpre.ge h)
  · rw [← hx']; exact h

end ThreeManifoldField

end ChernSimons
