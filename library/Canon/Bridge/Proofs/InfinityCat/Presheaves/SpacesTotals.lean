import Canon.Bridge.Proofs.InfinityCat.Filtered.ElementsSmall
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointTotals
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UnderObjectsFibre
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.Cone

/-!
# The points over a colimit cocone of spaces

Let `h` be a colimit cocone in the spaces on a small simplicial set `K`, read on the cone on `K`.
The spaces under the point pull back to a left fibration over the cone, whose total retracts onto
the points of the apex as the cone does onto its tip; so the points over the diagram account up to
weak equivalence for all the points over the cone.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.3.

## Main results

* `InfinityCat.isWeakEquivalence_pullback_map_base_of_isColimitCocone`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace InfinityCat

/-- The points over a map out of a small simplicial set are small. -/
theorem small_pullback_altSliceUnder {B : SSet.{u + 1}} [∀ n, Small.{u} (B.obj n)]
    (f : B ⟶ kanComplexNerve.{u}) (m : SimplexCategoryᵒᵖ) :
    Small.{u} ((pullback (altSlice.forget (SSet.const kanComplexNerve.point.{u} :
      (Δ[0] : SSet.{u + 1}) ⟶ kanComplexNerve.{u})) f).obj m) := by
  let π := altSlice.forget (SSet.const kanComplexNerve.point.{u} :
    (Δ[0] : SSet.{u + 1}) ⟶ kanComplexNerve.{u})
  obtain ⟨G, h₀, hG⟩ := altSliceUnder.exists_mk_eq (pullback.fst π f)
  have h₁ : ι₁ ≫ G = pullback.snd π f ≫ f := by
    rw [← altSliceUnder.mk_forget G h₀, hG]
    exact pullback.condition
  obtain ⟨c, hc, hce⟩ := exists_commaCylinder_eq
    (p := (SSet.const kanComplexNerve.point.{u} : (Δ[0] : SSet.{u + 1}) ⟶ kanComplexNerve.{u}))
    (q := f) (lift (stdSimplex.isTerminalObj₀.from _) (pullback.snd π f)) G
    (by rw [h₀, lift_fst_assoc, comp_const]) (by rw [h₁, lift_snd_assoc])
  have : Mono c := by
    refine ⟨fun {W} x y e => pullback.hom_ext ?_ ?_⟩
    · have eG : x ▷ Δ[1] ≫ G = y ▷ Δ[1] ≫ G := by
        rw [← hc, ← commaCylinder_comp, ← commaCylinder_comp, e]
      rw [← hG, altSliceUnder.comp_mk, altSliceUnder.comp_mk]
      congr 1
    · have := congrArg (· ≫ comma.toProd _ _ ≫ snd _ _) e
      simpa only [Category.assoc, reassoc_of% hce, lift_snd] using this
  have := (hasSmallSimplices_simplicialNerve.{u} _).small_comma kanComplexNerve.point.{u} f m
  exact small_of_injective ((mono_iff_injective (c.app m)).1 inferInstance)

/-- In the spaces, the points over the diagram of a small colimit cocone account up to weak
equivalence for those over the cone. -/
theorem isWeakEquivalence_pullback_map_base_of_isColimitCocone {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n)) (h : K ⊗ Δ[1] ⟶ kanComplexNerve.{u})
    (a : kanComplexNerve.{u} _⦋0⦌) (hh : IsColimitCocone h a) :
    HigherCat.IsWeakEquivalence (pullback.map
      (altSlice.forget (SSet.const kanComplexNerve.point.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ kanComplexNerve.{u})) (cone.base K ≫ cone.desc h a hh.1)
      (altSlice.forget (SSet.const kanComplexNerve.point.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ kanComplexNerve.{u})) (cone.desc h a hh.1)
      (𝟙 _) (cone.base K) (𝟙 _) (by simp) (by simp)) := by
  have : kanComplexNerve.{u}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  let pt := kanComplexNerve.point.{u}
  let π := altSlice.forget (SSet.const pt : (Δ[0] : SSet.{u + 1}) ⟶ kanComplexNerve.{u})
  let t := cone.desc h a hh.1
  have hbody : cone.body K ≫ t = h := cone.body_desc _ _ _
  have hbase : cone.base K ≫ t = ι₀ ≫ h := by rw [Category.assoc, hbody]
  let p := pullback.snd π (cone.base K ≫ t)
  let q := pullback.snd π t
  let m := pullback.map π (cone.base K ≫ t) π t (𝟙 _) (cone.base K) (𝟙 _) (by simp) (by simp)
  change HigherCat.IsWeakEquivalence m
  have hm₁ : m ≫ pullback.fst π t = pullback.fst π (cone.base K ≫ t) :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hm₂ : m ≫ q = p ≫ cone.base K := pullback.lift_snd _ _ _
  have hq : leftFibrations q := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback π t) (altSlice.leftFibrations_forget _)
  have hp : leftFibrations p := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback π (cone.base K ≫ t)) (altSlice.leftFibrations_forget _)
  -- the families of points
  obtain ⟨T, hT₀, hT⟩ := altSliceUnder.exists_mk_eq (pullback.fst π t)
  have hT₁ : ι₁ ≫ T = q ≫ t := by
    rw [← altSliceUnder.mk_forget T hT₀, hT]
    exact pullback.condition
  have hτ₁ : ι₁ ≫ m ▷ Δ[1] ≫ T = p ≫ ι₀ ≫ h := by
    rw [ι₁_comp_assoc, hT₁, reassoc_of% hm₂]
    exact congrArg (p ≫ ·) hbase
  -- the total over the cone retracts onto the fibre over the tip
  let F := fibre q (cone.tip K)
  have hFq : F.ι ≫ q = SSet.const (cone.tip K) := fibre_ι_comp _ _
  obtain ⟨L, hL, hL₀⟩ := hq.exists_homotopy_lift₀ (q ▷ Δ[1] ≫ cone.push K) (𝟙 _)
    (by rw [ι₀_comp_assoc, cone.ι₀_push, Category.id_comp, Category.comp_id])
  let r : pullback π t ⟶ (F : SSet.{u + 1}) := Subcomplex.lift (ι₁ ≫ L)
    (range_le_fibre q (cone.tip K) _ (by
      rw [Category.assoc, hL, ι₁_comp_assoc, cone.ι₁_push, comp_const]))
  have hr : r ≫ F.ι = ι₁ ≫ L := Subcomplex.lift_ι _ _
  let D : (F : SSet.{u + 1}) ⊗ Δ[1] ⟶ (F : SSet.{u + 1}) := Subcomplex.lift (F.ι ▷ Δ[1] ≫ L)
    (range_le_fibre q (cone.tip K) _ (by
      rw [Category.assoc, hL, ← comp_whiskerRight_assoc, hFq]
      refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      exact (cone.eq_tip_of_mem (cone.tipPart_unionProd_le K n
        (Or.inr ⟨fun _ ↦ rfl, trivial⟩))).trans rfl))
  have hrw : HigherCat.IsWeakEquivalence r := by
    refine HigherCat.isWeakEquivalence_of_homotopyInverse r F.ι ?_ ?_
    · exact (HigherCat.HomotopyClass.mk_eq_of_homotopy
        (SSet.Homotopy.ofCylinder L hL₀ hr.symm)).symm
    · refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
        (SSet.Homotopy.ofCylinder D ?_ ?_)).symm <;> rw [← cancel_mono F.ι, Category.assoc]
      · rw [Subcomplex.lift_ι, ι₀_comp_assoc, hL₀, Category.comp_id, Category.id_comp]
      · rw [Subcomplex.lift_ι, ι₁_comp_assoc, Category.assoc, hr]
  -- the fibres are the points
  have hF := (isPullback_fibre q (cone.tip K)).paste_horiz (IsPullback.of_hasPullback π t)
  rw [const_comp, cone.desc_tip] at hF
  obtain ⟨θ, hθi, hθ⟩ := altSliceUnder.exists_isIso_fibre hF
    (F.ι ▷ Δ[1] ≫ T) (by rw [ι₀_comp_assoc, hT₀, comp_const])
    (by rw [← altSliceUnder.comp_mk F.ι T hT₀, hT])
  have hκ : HigherCat.IsWeakEquivalence (m ≫ r ≫ θ) := by
    have := small_pullback_altSliceUnder (cone.base K ≫ t)
    refine isWeakEquivalence_of_isColimitCocone_totals hh hp
      (τ := m ▷ Δ[1] ≫ T) (by rw [ι₀_comp_assoc, hT₀, comp_const]) hτ₁ (fun b ν hν => ?_) _
      (σ := (m ▷ Δ[1] ≫ L) ▷ Δ[1] ≫ T) (by rw [ι₀_comp_assoc, hT₀, comp_const]) ?_ ?_ ?_
    · have hb := (isPullback_fibre p b).paste_horiz
        (IsPullback.of_hasPullback π (cone.base K ≫ t))
      have e : (SSet.const b : Δ[0] ⟶ K) ≫ cone.base K ≫ t =
          SSet.const ((ι₀ ≫ h).app _ b) := by rw [const_comp, hbase]
      simp only [e] at hb
      obtain ⟨ν', hi, hν'⟩ := altSliceUnder.exists_isIso_fibre hb
        ((fibre p b).ι ▷ Δ[1] ≫ m ▷ Δ[1] ≫ T)
        (by rw [ι₀_comp_assoc, ι₀_comp_assoc, hT₀, comp_const, comp_const])
        (by
          simp only [← comp_whiskerRight_assoc]
          rw [← altSliceUnder.comp_mk _ T hT₀, hT, Category.assoc (fibre p b).ι m, hm₁])
      rw [MapSpace.family_injective (hν.trans hν'.symm)]
      exact HigherCat.isWeakEquivalence_of_isIso ν'
    · rw [ι₁_comp_assoc, Category.assoc (m ▷ Δ[1]) L, hT₁, reassoc_of% hL,
        ← comp_whiskerRight_assoc, hm₂, comp_whiskerRight_assoc, reassoc_of% cone.base_push, hbody]
    · rw [← comp_whiskerRight_assoc, ι₀_comp_assoc, hL₀, Category.comp_id]
    · rw [← Category.assoc m r θ, MapSpace.family_comp, hθ, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, Category.assoc m r F.ι, hr, ι₁_comp_assoc]
  exact (hrw.comp (HigherCat.isWeakEquivalence_of_isIso θ)).of_comp_right hκ

end InfinityCat
