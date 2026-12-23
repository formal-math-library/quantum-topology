/-
Separatedness descends along affine limits.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.ClosedImmersion

/-!
# Separatedness descends

A quasi-compact, quasi-separated scheme over a stage of a cofiltered diagram with affine
transition maps whose base change to the limit is separated becomes separated at some stage: the
diagonal is an immersion, so `exists_stage_isClosedImmersion` applies.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace GLCoherent

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] (c : Cone D) (hc : IsLimit c)

set_option backward.isDefEq.respectTransparency false in
include hc in
/-- If the base change to the limit is separated, so is the base change to some stage. -/
theorem exists_stage_isSeparated {i : I} [QuasiSeparatedSpace (D.obj i)] {P X : Scheme.{u}}
    [CompactSpace P] [QuasiSeparatedSpace P] (p : P ⟶ D.obj i) [QuasiCompact p] [QuasiSeparated p]
    {f : X ⟶ c.pt} {ψ : X ⟶ P} (sq : IsPullback f ψ (c.π.app i) p) [IsSeparated f] :
    ∃ (j : I) (h : j ⟶ i), IsSeparated (pullback.fst (D.map h) p) := by
  let p₂ : pullback p p ⟶ D.obj i := pullback.fst p p ≫ p
  have : CompactSpace ↥(pullback p p) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst p p)
  have : QuasiSeparatedSpace ↥(pullback p p) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst p p)
  have hg : pullback.diagonal p ≫ p₂ = p := by simp [p₂]
  have hcl : IsClosed (pullback.snd (c.π.app i) p₂ ⁻¹' Set.range (pullback.diagonal p)) := by
    let g' : pullback (c.π.app i) p ⟶ pullback (c.π.app i) p₂ :=
      pullback.map _ _ _ _ (𝟙 _) (pullback.diagonal p) (𝟙 _) (by simp) (by simp [hg])
    have sg : IsPullback g' (pullback.snd (c.π.app i) p) (pullback.snd (c.π.app i) p₂)
        (pullback.diagonal p) :=
      IsPullback.of_right (by simpa [g', hg] using IsPullback.of_hasPullback (c.π.app i) p)
        (by simp [g']) (IsPullback.of_hasPullback (c.π.app i) p₂)
    let κ : pullback (c.π.app i) p₂ ⟶ pullback f f :=
      pullback.lift (sq.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst p p)
          (by rw [Category.assoc]; exact pullback.condition))
        (sq.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd p p)
          (by rw [Category.assoc, ← pullback.condition]; exact pullback.condition))
        (by rw [sq.lift_fst, sq.lift_fst])
    let ψ₂ : pullback f f ⟶ pullback p p :=
      pullback.map f f p p ψ ψ (c.π.app i) sq.w sq.w
    have hκ : κ ≫ ψ₂ = pullback.snd (c.π.app i) p₂ := by
      apply pullback.hom_ext <;> simp [κ, ψ₂]
    have hdiag : g' ≫ κ = sq.isoPullback.inv ≫ pullback.diagonal f := by
      apply pullback.hom_ext <;> apply sq.hom_ext <;> simp [g', κ]
    have : pullback.snd (c.π.app i) p₂ ⁻¹' Set.range (pullback.diagonal p) =
        κ ⁻¹' Set.range (pullback.diagonal f) := by
      ext x
      constructor
      · intro hx
        obtain ⟨z, rfl⟩ := (range_of_isPullback sg).ge hx
        exact ⟨sq.isoPullback.inv z, (congr($hdiag z)).symm⟩
      · rintro ⟨z, hz⟩
        refine ⟨ψ z, ?_⟩
        have h1 : pullback.diagonal f ≫ ψ₂ = ψ ≫ pullback.diagonal p := by
          apply pullback.hom_ext <;> simp [ψ₂]
        rw [← hκ, Scheme.Hom.comp_apply, ← hz]
        exact (congr($h1 z)).symm
    rw [this]
    exact (pullback.diagonal f).isClosedEmbedding.isClosed_range.preimage κ.continuous
  obtain ⟨j, h, hj⟩ := exists_stage_isClosedImmersion D c hc p p₂ (pullback.diagonal p) hg hcl
  refine ⟨j, h, ⟨?_⟩⟩
  let pj := pullback.fst (D.map h) p
  let k : pullback pj pj ⟶ pullback (D.map h) p₂ :=
    pullback.lift (pullback.fst _ _ ≫ pj)
      (pullback.lift (pullback.fst _ _ ≫ pullback.snd (D.map h) p)
        (pullback.snd _ _ ≫ pullback.snd (D.map h) p)
        (by simp [pj, ← pullback.condition, pullback.condition_assoc]))
      (by simp [p₂, pj, pullback.condition])
  let k' : pullback (D.map h) p₂ ⟶ pullback pj pj :=
    pullback.lift
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst p p)
        (by rw [Category.assoc]; exact pullback.condition))
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd p p)
        (by rw [Category.assoc, ← pullback.condition (f := p) (g := p)]; exact pullback.condition))
      (by simp [pj])
  have : IsIso k := by
    refine ⟨k', ?_, ?_⟩
    · apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp [k, k', pj, pullback.condition]
    · apply pullback.hom_ext <;> [skip; apply pullback.hom_ext] <;> simp [k, k', pj]
  change IsClosedImmersion (pullback.diagonal pj)
  have hk : pullback.diagonal pj ≫ k = pullback.map (D.map h) p (D.map h) p₂ (𝟙 _)
      (pullback.diagonal p) (𝟙 _) (by simp) (by simp [hg]) := by
    apply pullback.hom_ext <;> [skip; apply pullback.hom_ext] <;> simp [k, pj]
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ k, hk]
  exact hj

end GLCoherent
