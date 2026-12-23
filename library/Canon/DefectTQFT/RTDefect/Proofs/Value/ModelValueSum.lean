/-
Values of disjoint unions of walls from pictures.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.ModelSum
import Canon.DefectTQFT.RTDefect.Proofs.Value.ModelValue
import Canon.DefectTQFT.RTDefect.Proofs.Value.Sum

/-!
# Values of disjoint unions

Smooth models of two walls give one of their disjoint union, and its map is the tensor product of
their maps as soon as the flip of a union of circles is that of the flips; so the value of walls
is multiplicative for disjoint unions.

## Main results

* `FieldTheoryResults.RTDefect.fillingSum`: the model of a union of walls.
* `FieldTheoryResults.RTDefect.modelMap_modelSum`, `FieldTheoryResults.RTDefect.wallValue_sum`: multiplicativity.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} {Z : RTTheory k θ D} {F : FlipMaps Z}

variable {S S' T T' : BordismB.ExtendedSurface} {P : CircleModel θ S} {P' : CircleModel θ S'}
  {Q : CircleModel θ T} {Q' : CircleModel θ T'} {V : BordismB S.surface S'.surface}
  {V' : BordismB T.surface T'.surface}

/-- **The map of a union of models** is the tensor product of their maps, when the flip of the
outgoing circles of the union is that of their flips. -/
theorem modelMap_modelSum (hp : PicturesDetermine Z) (M : WallModel k P P' V)
    (N : WallModel k Q Q' V')
    (hF : (F P' ⊗ₘ F Q') ≫ (Z.μ _ _).hom ≫
        eqToHom (congrArg Z.obj (marked_circleModelSum P' Q' true).symm) =
      (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj (marked_circleModelSum P' Q' false).symm) ≫
        F (S := S'.sum T') (circleModelSum P' Q'))
    (n n' : ℤ) :
    (modelMap Z F M n ⊗ₘ modelMap Z F N n') ≫ (Z.μ _ _).hom ≫
        eqToHom (congrArg Z.obj (marked_circleModelSum P' Q' true).symm) =
      (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj (marked_circleModelSum P Q true).symm) ≫
        modelMap Z F (modelSum M N) (n + n') := by
  obtain ⟨G, hG⟩ := hp.exists_isPicture M
  obtain ⟨G', hG'⟩ := hp.exists_isPicture N
  obtain ⟨G'', hG'', hmap⟩ := exists_isPicture_sum Z hG hG'
  rw [modelMap_eq hp M hG, modelMap_eq hp N hG', modelMap_eq hp (modelSum M N) hG'',
    ← tensorHom_comp_tensorHom_assoc, hF]
  rw [reassoc_of% (hmap n n')]

variable {Wᵢ : WallPattern θ S.surface.carrier} {Wₒ : WallPattern θ S'.surface.carrier}
  {Uᵢ : WallPattern θ T.surface.carrier} {Uₒ : WallPattern θ T'.surface.carrier}
  {W : WallPattern θ V.carrier} {W' : WallPattern θ V'.carrier}
  {a : CircleMarks Wᵢ} {b : CircleMarks Wₒ} {a' : CircleMarks Uᵢ} {b' : CircleMarks Uₒ}

/-- **The model of a union of walls** made of models of the two. -/
def fillingSum (E : WallFilling k W a b) (E' : WallFilling k W' a' b') :
    WallFilling k (S := S.sum T) (S' := S'.sum T') (V := V.sum V') (sumPattern W W')
      (circleMarksSum a a') (circleMarksSum b b') where
  motion := motionSum E.motion E'.motion
  motion_inEnd s x := by
    rcases x with x | x
    · exact congrArg Sum.inl (E.motion_inEnd s x)
    · exact congrArg Sum.inr (E'.motion_inEnd s x)
  motion_outEnd s x := by
    rcases x with x | x
    · exact congrArg Sum.inl (E.motion_outEnd s x)
    · exact congrArg Sum.inr (E'.motion_outEnd s x)
  model := modelSum E.model E'.model
  image_support := by
    change Sum.map E.motion.last E'.motion.last ''
      (Sum.inl '' W.support ∪ Sum.inr '' W'.support) = _
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, rfl⟩
      · obtain ⟨i, x, hx⟩ := mem_iUnion.1
          (E.image_support.subset (mem_image_of_mem E.motion.last hw))
        obtain ⟨i', ψ, -, -, hband⟩ := exists_modelSum_left E.model E'.model i
        exact mem_iUnion.2 ⟨i', ψ x, (hband x 0).trans (congrArg Sum.inl hx)⟩
      · obtain ⟨i, x, hx⟩ := mem_iUnion.1
          (E'.image_support.subset (mem_image_of_mem E'.motion.last hw))
        obtain ⟨i', ψ, -, -, hband⟩ := exists_modelSum_right E.model E'.model i
        exact mem_iUnion.2 ⟨i', ψ x, (hband x 0).trans (congrArg Sum.inr hx)⟩
    · intro hz
      obtain ⟨i, y, rfl⟩ := mem_iUnion.1 hz
      rcases modelSum_sheet_cases E.model E'.model i with
        ⟨j, ψ, hψ, -, hband⟩ | ⟨j, ψ, hψ, -, hband⟩
      · obtain ⟨x, rfl⟩ := hψ.2 y
        obtain ⟨w, hw, he⟩ := E.image_support.ge (mem_iUnion.2 ⟨j, x, rfl⟩)
        exact ⟨Sum.inl w, .inl ⟨w, hw, rfl⟩, (congrArg Sum.inl he).trans (hband x 0).symm⟩
      · obtain ⟨x, rfl⟩ := hψ.2 y
        obtain ⟨w, hw, he⟩ := E'.image_support.ge (mem_iUnion.2 ⟨j, x, rfl⟩)
        exact ⟨Sum.inr w, .inr ⟨w, hw, rfl⟩, (congrArg Sum.inr he).trans (hband x 0).symm⟩
  front i y := by
    change (∀ᶠ r in 𝓝[>] (0 : ℝ), Sum.map E.motion.last.symm E'.motion.last.symm
        ((modelSum E.model E'.model).band i (y, r)) ∈ Sum.inl '' W.front ∪ Sum.inr '' W'.front) ∧
      ∀ᶠ r in 𝓝[<] (0 : ℝ), Sum.map E.motion.last.symm E'.motion.last.symm
        ((modelSum E.model E'.model).band i (y, r)) ∉ Sum.inl '' W.front ∪ Sum.inr '' W'.front
    rcases modelSum_sheet_cases E.model E'.model i with
      ⟨j, ψ, hψ, -, hband⟩ | ⟨j, ψ, hψ, -, hband⟩
    · obtain ⟨x, rfl⟩ := hψ.2 y
      simp only [hband, Sum.map_inl, mem_union, mem_image, Sum.inl.injEq, reduceCtorEq, and_false,
        exists_false, or_false, exists_eq_right]
      exact E.front j x
    · obtain ⟨x, rfl⟩ := hψ.2 y
      simp only [hband, Sum.map_inr, mem_union, mem_image, Sum.inr.injEq, reduceCtorEq, and_false,
        exists_false, false_or, exists_eq_right]
      exact E'.front j x
  colour_eq i y h := by
    rcases modelSum_sheet_cases E.model E'.model i with
      ⟨j, ψ, hψ, halg, hband⟩ | ⟨j, ψ, hψ, halg, hband⟩
    · obtain ⟨x, rfl⟩ := hψ.2 y
      have e : (motionSum E.motion E'.motion).last.symm
          ((modelSum E.model E'.model).band i (ψ x, 0)) =
            Sum.inl (E.motion.last.symm (E.model.band j (x, 0))) :=
        congrArg (motionSum E.motion E'.motion).last.symm (hband x 0)
      have hx : Sum.inl (E.motion.last.symm (E.model.band j (x, 0))) ∈
          (sumPattern W W').support := e ▸ h
      exact (congrArg (sumPattern W W').colour (Subtype.ext (a2 := ⟨_, hx⟩) e)).trans
        ((E.colour_eq j x ((inl_mem_support_sumPattern W W' _).1 hx)).trans halg.symm)
    · obtain ⟨x, rfl⟩ := hψ.2 y
      have e : (motionSum E.motion E'.motion).last.symm
          ((modelSum E.model E'.model).band i (ψ x, 0)) =
            Sum.inr (E'.motion.last.symm (E'.model.band j (x, 0))) :=
        congrArg (motionSum E.motion E'.motion).last.symm (hband x 0)
      have hx : Sum.inr (E'.motion.last.symm (E'.model.band j (x, 0))) ∈
          (sumPattern W W').support := e ▸ h
      exact (congrArg (sumPattern W W').colour (Subtype.ext (a2 := ⟨_, hx⟩) e)).trans
        ((E'.colour_eq j x ((inr_mem_support_sumPattern W W' _).1 hx)).trans halg.symm)

/-- **Values are multiplicative for disjoint unions**, when flips are. -/
theorem wallValue_sum (hp : PicturesDetermine Z) (V : ExtendedBordismB S S')
    (V' : ExtendedBordismB T T') {W : WallPattern θ V.toBordismB.carrier}
    {W' : WallPattern θ V'.toBordismB.carrier} (hW : IsWallBordism V.toBordismB W Wᵢ Wₒ)
    (hW' : IsWallBordism V'.toBordismB W' Uᵢ Uₒ) (hfill : Nonempty (WallFilling k W a b))
    (hfill' : Nonempty (WallFilling k W' a' b'))
    (hF : (F b.model ⊗ₘ F b'.model) ≫ (Z.μ _ _).hom ≫
        eqToHom (congrArg Z.obj (marked_circleModelSum b.model b'.model true).symm) =
      (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj (marked_circleModelSum b.model b'.model false).symm) ≫
        F (S := S'.sum T') (circleModelSum b.model b'.model)) :
    (wallValue Z F V W a b ⊗ₘ wallValue Z F V' W' a' b') ≫ (Z.μ _ _).hom ≫
        eqToHom (congrArg Z.obj (marked_circleModelSum b.model b'.model true).symm) =
      (Z.μ _ _).hom ≫
        eqToHom (congrArg Z.obj (marked_circleModelSum a.model a'.model true).symm) ≫
          wallValue Z F (V.sum V') (sumPattern W W') (circleMarksSum a a')
            (circleMarksSum b b') := by
  have hsum : Nonempty (WallFilling k (S := S.sum T) (S' := S'.sum T')
      (V := V.toBordismB.sum V'.toBordismB) (sumPattern W W') (circleMarksSum a a')
      (circleMarksSum b b')) := ⟨fillingSum hfill.some hfill'.some⟩
  have h := modelMap_modelSum hp hfill.some.model hfill'.some.model hF V.weight V'.weight
  have he := modelMap_eq_of_filling (F := F) hp (hW.sum hW') hsum.some
    (fillingSum hfill.some hfill'.some) (V.weight + V'.weight)
  simp only [wallValue]
  rw [dif_pos hfill, dif_pos hfill']
  exact h.trans (congrArg (fun g => (Z.μ _ _).hom ≫ eqToHom _ ≫ g)
    (he.symm.trans (Eq.symm (dif_pos hsum))))

end FieldTheoryResults.RTDefect

end
