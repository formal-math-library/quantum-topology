/-
The map of a coloured system of tetrahedra under automorphisms along its inner ribbons.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Gauge
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.System

/-!
# Gauge invariance of the map of a coloured system

A system with one colour of faces keeps its map when automorphisms of that colour on the glued
faces are moved from the coupon at one end of their ribbon to the coupon at the other.

## Main results

* `FieldTheoryResults.Orbifold.Gauge.isGraphMap_constData`: invariance of the map.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DGGPR RibbonGraphB DefectTQFT DefectTQFT.TetraSystem DefectTQFT.RT

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Gauge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- An arrow read at equal ends. -/
theorem arrow_mk_map_eqToHom {D : Type*} [Category D] (F : C ⥤ D) {A B A' B' : C} (a : A = A')
    (b : B = B') (g : A ⟶ B) :
    Arrow.mk (F.map (eqToHom a.symm ≫ g ≫ eqToHom b)) = Arrow.mk (F.map g) := by
  subst a b
  simp

/-- **The second image of a morphism between pairs of triples.** -/
theorem snd_map_pair {X₀ X₁ Y₀ Y₁ : C} (a : X₀ ≅ X₀) (b : X₁ ≅ X₁) (c : Y₀ ≅ Y₀) (d : Y₁ ≅ Y₁)
    (g : (⟨X₀, X₀, a⟩ : IsoGraph (𝟭 C)) ⊗ ⟨X₁, X₁, b⟩ ⟶ ⟨Y₀, Y₀, c⟩ ⊗ ⟨Y₁, Y₁, d⟩)
    {f : X₀ ⊗ X₁ ⟶ Y₀ ⊗ Y₁} (h : IsoGraph.fst.map g = f) :
    IsoGraph.snd.map g = (a.inv ⊗ₘ b.inv) ≫ f ≫ (c.hom ⊗ₘ d.hom) := by
  subst h
  simp [MonoidalCategoryStruct.tensorObj]
  rfl

variable [Preadditive C] [BraidedCategory C] [RigidCategory C] {k : Type v} [Field k]
  [Linear k C] [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

omit [Category.{v} C] [MonoidalCategory C] [Preadditive C] [BraidedCategory C] [RigidCategory C] in
/-- The colour of a base of a coupon of a dual graph, for colours of the ribbons. -/
theorem baseColour_dualGraph {E : Type*} [Category E] [MonoidalCategory E] [RightRigidCategory E]
    (col : Fin T.dualGraph.ribbons → E) (t : Fin T.card) (top : Bool) :
    T.dualGraph.baseColour col t top =
      col (T.baseAt t top 0).1 ⊗ col (T.baseAt t top 1).1 := by
  cases top <;> simp [RibbonGraphB.baseColour, dualGraph, RibbonGraphB.tensorList, legColour, upward, baseAt]

/-- **Moving automorphisms along glued faces keeps the map.** -/
theorem isGraphMap_constData (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {X : C}
    {f f' : Fin T.card → (X ⊗ X ⟶ X ⊗ X)} (φ : T.Arc → (X ≅ X))
    (hfree : ∀ a : T.Arc, T.mate a.1 = none → φ a = Iso.refl X)
    (hf : ∀ t, f' t =
      ((φ (T.arcOf (t, T.port t false 0))).inv ⊗ₘ (φ (T.arcOf (t, T.port t false 1))).inv) ≫ f t ≫
        ((φ (T.arcOf (t, T.port t true 0))).hom ⊗ₘ (φ (T.arcOf (t, T.port t true 1))).hom))
    {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} (h : (constData X f).IsGraphMap Z.map n m) :
    (constData (T := T) X f').IsGraphMap Z.map n m := by
  obtain ⟨e, hB, q, q', hT, hd, G, hq, hq', hin, hout, hG, rfl⟩ := h
  let R := ((constData X f).map e hB).ribbons hT hd
  have hd' : ((constData (T := T) X f').map e hB).MarksMatch := ⟨hd.free, hd.bottom, hd.top⟩
  let R' := ((constData (T := T) X f').map e hB).ribbons hT hd'
  obtain ⟨F⟩ := R.exists_reading
  let F' : R'.Reading :=
    { map := F.map, dom := F.dom, isOpen_dom := F.isOpen_dom, points_subset := F.points_subset
      contMDiffOn := F.contMDiffOn, injOn := F.injOn, bijective := F.bijective
      preserves := F.preserves, upward := F.upward, mem_openCube := F.mem_openCube
      bottom := F.bottom, top := F.top, bottom_injective := F.bottom_injective
      top_injective := F.top_injective, bottom_mem := F.bottom_mem, top_mem := F.top_mem
      scale := F.scale, scale_pos := F.scale_pos, width := F.width, width_pos := F.width_pos
      scale_width := F.scale_width, bottomMap := F.bottomMap, bottomSet := F.bottomSet
      topMap := F.topMap, topSet := F.topSet, bottomMap_spec := F.bottomMap_spec
      bottom_product := F.bottom_product, topMap_spec := F.topMap_spec
      top_product := F.top_product }
  let M : DecoratedCobordism S S' := ⟨V, F.cobordismGraph, n⟩
  let ψ : Fin (T.map e hB).dualGraph.ribbons → (X ≅ X) := fun r => φ (T.arcEquiv.symm r)
  have key := map_recolour_eq hθ hD Z M ψ (fun b hb => ?_)
    (fun t => R'.colouring.coupon t) (fun t g hg => ?_)
  · refine ⟨e, hB, q, q', hT, hd', F'.cobordismGraph, hq, hq', hin, hout,
      F'.figure_cobordismGraph, ?_⟩
    refine (Z.isGraphTQFT.1.map_congr ⟨V, G, n⟩ M ⟨Diffeomorph.refl _ _ _,
      CGP.isBordismEquiv_refl _, (BordismFigure.map_id_eq _).trans
        (hG.trans F.figure_cobordismGraph.symm), rfl⟩).trans (key.symm.trans ?_)
    rfl
  · obtain ⟨a, ha, rfl⟩ := (T.map e hB).isFree_iff.1 hb
    refine hfree _ ?_
    show T.mate (T.arcEquiv.symm (T.arcEquiv (T.arcOf a))).1 = none
    rw [Equiv.symm_apply_apply, T.arcOf_of_isArc (Or.inr ha)]
    exact ha
  · let col : Fin T.dualGraph.ribbons → IsoGraph (𝟭 C) := fun r => ⟨X, X, ψ r⟩
    have eb : ∀ top, T.dualGraph.baseColour col t top =
        (⟨X, X, φ (T.arcOf (t, T.port t top 0))⟩ : IsoGraph (𝟭 C)) ⊗
          ⟨X, X, φ (T.arcOf (t, T.port t top 1))⟩ := fun top => by
      exact (baseColour_dualGraph col t top).trans (by simp [col, ψ, baseAt])
    have h₁ := arrow_mk_map_eqToHom (IsoGraph.fst (F := 𝟭 C)) (eb false) (eb true) g
    have h₂ := arrow_mk_map_eqToHom (IsoGraph.snd (F := 𝟭 C)) (eb false) (eb true) g
    refine h₂.symm.trans ((congrArg Arrow.mk (snd_map_pair _ _ _ _ _ (f := f t) ?_)).trans ?_)
    · have := h₁.trans (hg.trans (Assembly.arrow_mk_eqToHom _ _ _))
      exact Arrow.mk_injective _ _ this
    · rw [← hf t]
      exact (Assembly.arrow_mk_eqToHom _ _ _).symm

end FieldTheoryResults.Orbifold.Gauge

end
