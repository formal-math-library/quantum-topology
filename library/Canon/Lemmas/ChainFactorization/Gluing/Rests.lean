/-
The boundary of a glued manifold is glued from the rests.
-/
import Canon.BlobComplex.CollaredGluing

/-!
# The boundary of a manifold glued along a part of the boundary

If the boundary of `M ∪_Y M'` consists of the images of the two rests, it is glued from them
along the boundary of `Y`.  This is the decomposition along which a boundary value splits.
-/

open Set

noncomputable section

namespace BlobComplex.BoundaryPart

/-- The seam identification is the one inside the boundary of `M`. -/
theorem restIncl_seamHomeo_apply {k : ℕ} {M : Manifold (k + 1)} {Y : Manifold k}
    (p : BoundaryPart M Y) (y : Y.rim) : p.restIncl (p.seamHomeo y).1 = p.incl y.1 :=
  congrArg Subtype.val (p.isEmbedding_restIncl_rim.toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr p.range_incl_rim (p.isEmbedding_incl_rim.toHomeomorph y)))

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y} (W : p.GluedAlong p')

/-- The rests, mapped to the glued manifold. -/
def restsMap : C(p.rest.sum p'.rest, W.total) :=
  ⟨fun r => W.gluing.proj (Sum.map (fun a => (p.restIncl a).1) (fun a => (p'.restIncl a).1) r),
    W.gluing.proj.continuous.comp (Continuous.sumMap
      (continuous_subtype_val.comp p.restIncl.continuous)
      (continuous_subtype_val.comp p'.restIncl.continuous))⟩

/-- Two points of the rests have the same image exactly if they are equal or lie over the same
point of the boundary of `Y`. -/
theorem restsMap_eq_iff (r r' : p.rest.sum p'.rest) :
    restsMap W r = restsMap W r' ↔ r = r' ∨ ∃ y : Y.rim,
      (r = Sum.inl (p.seamHomeo y).1 ∧ r' = Sum.inr (p'.seamHomeo y).1) ∨
        (r = Sum.inr (p'.seamHomeo y).1 ∧ r' = Sum.inl (p.seamHomeo y).1) := by
  constructor
  · intro h
    have inl_eq : ∀ a (q : W.gluing.seam),
        (Sum.inl (p.restIncl a).1 : M.sum M') ≠ (W.gluing.snd q).1 := fun a q hq => by
      obtain ⟨y, rfl⟩ := W.seamEquiv.surjective q
      exact Sum.inl_ne_inr (hq.trans (W.snd_eq y))
    have inr_eq : ∀ a (q : W.gluing.seam),
        (Sum.inr (p'.restIncl a).1 : M.sum M') ≠ (W.gluing.fst q).1 := fun a q hq => by
      obtain ⟨y, rfl⟩ := W.seamEquiv.surjective q
      exact Sum.inr_ne_inl (hq.trans (W.fst_eq y))
    have mixed : ∀ a a' (q : W.gluing.seam), (Sum.inl (p.restIncl a).1 : M.sum M') =
        (W.gluing.fst q).1 → (Sum.inr (p'.restIncl a').1 : M.sum M') = (W.gluing.snd q).1 →
          ∃ y : Y.rim, a = (p.seamHomeo y).1 ∧ a' = (p'.seamHomeo y).1 := by
      intro a a' q h₁ h₂
      obtain ⟨y, rfl⟩ := W.seamEquiv.surjective q
      have e₁ : p.restIncl a = p.incl y := Subtype.ext (Sum.inl.inj (h₁.trans (W.fst_eq y)))
      have e₂ : p'.restIncl a' = p'.incl y := Subtype.ext (Sum.inr.inj (h₂.trans (W.snd_eq y)))
      refine ⟨⟨y, (p.incl_mem_range_restIncl_iff y).1 ⟨a, e₁⟩⟩, ?_, ?_⟩
      · exact p.restIncl_injective (e₁.trans (restIncl_seamHomeo_apply p ⟨y, _⟩).symm)
      · exact p'.restIncl_injective (e₂.trans (restIncl_seamHomeo_apply p' ⟨y, _⟩).symm)
    rcases r with a | a <;> rcases r' with b | b <;>
      rcases (W.gluing.proj_eq_iff _ _).1 h with h | ⟨q, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    all_goals first
      | exact Or.inl (congrArg Sum.inl (p.restIncl_injective (Subtype.ext (Sum.inl.inj h))))
      | exact Or.inl (congrArg Sum.inr (p'.restIncl_injective (Subtype.ext (Sum.inr.inj h))))
      | exact absurd h Sum.inl_ne_inr
      | exact absurd h Sum.inr_ne_inl
      | exact absurd h₁ (inl_eq _ q)
      | exact absurd h₂ (inl_eq _ q)
      | exact absurd h₁ (inr_eq _ q)
      | exact absurd h₂ (inr_eq _ q)
      | (obtain ⟨y, rfl, rfl⟩ := mixed _ _ q h₁ h₂; exact Or.inr ⟨y, Or.inl ⟨rfl, rfl⟩⟩)
      | (obtain ⟨y, rfl, rfl⟩ := mixed _ _ q h₂ h₁; exact Or.inr ⟨y, Or.inr ⟨rfl, rfl⟩⟩)
  · have glue : ∀ y : Y.rim, restsMap W (Sum.inl (p.seamHomeo y).1) =
        restsMap W (Sum.inr (p'.seamHomeo y).1) := fun y =>
      (W.gluing.proj_eq_iff _ _).2 (Or.inr ⟨W.seamEquiv y.1, Or.inl
        ⟨(congrArg (fun z : M.boundary => (Sum.inl z.1 : M.sum M'))
            (restIncl_seamHomeo_apply p y)).trans (W.fst_eq y.1).symm,
          (congrArg (fun z : M'.boundary => (Sum.inr z.1 : M.sum M'))
            (restIncl_seamHomeo_apply p' y)).trans (W.snd_eq y.1).symm⟩⟩)
    rintro (rfl | ⟨y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    exacts [rfl, glue y, (glue y).symm]

/-- If the boundary of the glued manifold is the image of the two rests, it has a gluing
decomposition from them along which boundary values may split. -/
theorem exists_restsGluing : ∀ {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k}
    {p : BoundaryPart M Y} {p' : BoundaryPart M' Y} (W : p.GluedAlong p'),
    W.total.boundarySet = range (restsMap W) →
      ∃ h : GluingSequence (p.rest.sum p'.rest) W.total.boundary,
        ∀ r, (h.proj r).1 = W.gluing.proj
          (Sum.map (fun a => (p.restIncl a).1) (fun a => (p'.restIncl a).1) r)
  | 0, _, _, Y, p, p', W, hb => by
    refine ⟨.homeo (Manifold.homeoOfBijective
      (fun r => (⟨restsMap W r, hb.ge ⟨r, rfl⟩⟩ : W.total.boundary))
      ((restsMap W).continuous.subtype_mk _) ⟨fun r r' he => ?_, fun z => ?_⟩), fun r => ?_⟩
    · exact ((restsMap_eq_iff W r r').1 (congrArg Subtype.val he)).resolve_right
        fun ⟨y, _⟩ => isEmptyElim y
    · obtain ⟨r, hr⟩ := hb.le z.2
      exact ⟨r, Subtype.ext hr⟩
    · simp only [GluingSequence.proj]; rfl
  | _ + 1, _, _, Y, p, p', W, hb => by
    refine ⟨.glue
      { seam := Y.boundary
        fst := ⟨fun y => ⟨Sum.inl (p.seamHomeo y).1,
            (Manifold.inl_mem_boundarySet _).2 (p.seamHomeo y).2⟩,
          (continuous_inl.comp (continuous_subtype_val.comp p.seamHomeo.continuous)).subtype_mk _⟩
        snd := ⟨fun y => ⟨Sum.inr (p'.seamHomeo y).1,
            (Manifold.inr_mem_boundarySet _).2 (p'.seamHomeo y).2⟩,
          (continuous_inr.comp (continuous_subtype_val.comp p'.seamHomeo.continuous)).subtype_mk _⟩
        fst_injective := fun a b he => p.seamHomeo.injective
          (Subtype.ext (Sum.inl.inj (congrArg Subtype.val he)))
        snd_injective := fun a b he => p'.seamHomeo.injective
          (Subtype.ext (Sum.inr.inj (congrArg Subtype.val he)))
        disjoint_range := disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
          Sum.inl_ne_inr (congrArg Subtype.val (hp.trans hq.symm))
        proj := ⟨fun r => (⟨restsMap W r, hb.ge ⟨r, rfl⟩⟩ : W.total.boundary),
          (restsMap W).continuous.subtype_mk _⟩
        proj_surjective := fun z => ?_
        proj_eq_iff := fun r r' => Subtype.ext_iff.trans (restsMap_eq_iff W r r') }
      (.homeo (Homeomorph.refl _)), fun r => ?_⟩
    · obtain ⟨r, hr⟩ := hb.le z.2
      exact ⟨r, Subtype.ext hr⟩
    · simp only [GluingSequence.proj]; rfl

end BlobComplex.BoundaryPart

end
