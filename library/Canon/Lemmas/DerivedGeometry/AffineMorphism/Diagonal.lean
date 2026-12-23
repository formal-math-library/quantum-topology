import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal

/-!
# Affine diagonals

Affine diagonals are inherited by fibre products over the base.  A left fibration that is affine
over a left fibration with affine diagonal has affine diagonal when the base has pushouts, as
maps between affines are then affine.

## Main results

* `DerivedGeometry.hasAffineDiagonal_iff`: the diagonal as a map to the pullback.
* `DerivedGeometry.HasAffineDiagonal.isAffineMorphism_ends`: paths are affine over pairs of ends.
* `DerivedGeometry.HasAffineDiagonal.pullback`: products.
* `DerivedGeometry.isAffineMorphism_of_isStronglyInitial`: maps between affines.
* `DerivedGeometry.isAffineMorphism_diagonal_of_affine`: affine left fibrations.
* `DerivedGeometry.hasAffineDiagonal_pathFibreProduct`: fibre products by paths.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace DerivedGeometry

open InfinityCat

variable {B W X Y U Z S Z' : SSet.{u}}

/-- A left fibration over an infinity-category is an infinity-category. -/
theorem quasicategory_of_leftFibrations [Quasicategory B] {q : Y ⟶ B} (hq : leftFibrations q) :
    Quasicategory Y :=
  have := hq.innerFibration
  quasicategory_of_innerFibration q

/-- The pairs of points of a left fibration over one point of the base are a left fibration. -/
theorem leftFibrations_diagonalObj {q : Y ⟶ B} (hq : leftFibrations q) :
    leftFibrations (pullback.fst q q ≫ q) :=
  leftFibrations.fst_comp_pullback hq hq

/-- A prestack has affine diagonal exactly when its diagonal to the pullback is affine. -/
theorem hasAffineDiagonal_iff [Quasicategory B] {q : Y ⟶ B} (hq : leftFibrations q) :
    HasAffineDiagonal q ↔ IsAffineMorphism (pullback.diagonal q) := by
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hq)
  let e := (isPullback_fibreProduct q q).isoPullback
  have he : diagonal q ≫ e.hom = pullback.diagonal q := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.diagonal_fst]
      rfl
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.diagonal_snd]
      rfl
  have : Quasicategory (fibreProduct q q : SSet.{u}) :=
    quasicategory_of_leftFibrations (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
        (isPullback_fibreProduct q q).flip hq) hq)
  refine ⟨fun h ↦ he ▸ h.comp (isAffineMorphism_of_iso e), fun h ↦ ?_⟩
  have h' := h.comp (isAffineMorphism_of_iso e.symm)
  rwa [← he, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] at h'

/-- **Paths of a prestack with affine diagonal** are affine over the pairs of their ends. -/
theorem HasAffineDiagonal.isAffineMorphism_ends [Quasicategory B] {q : Y ⟶ B}
    (h : HasAffineDiagonal q) (hq : leftFibrations q) :
    IsAffineMorphism (VerticalPath.ends q) := by
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hq)
  refine isAffineMorphism_iff_forall_underObjects.2 fun y ↦ ?_
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ pullback q q)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hΔ : VerticalPath.refl q ≫ VerticalPath.ends q = pullback.diagonal q := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, VerticalPath.ends_fst, VerticalPath.refl_source, pullback.diagonal_fst]
    · rw [Category.assoc, VerticalPath.ends_snd, VerticalPath.refl_target, pullback.diagonal_snd]
  rw [← hsy, ← exists_isStronglyInitial_pullback_iff hτ hs]
  refine (exists_isStronglyInitial_iff_of_isEquivalence (isEquivalence_pullback_fst_of_section
    hq.rlp_monomorphisms_source (VerticalPath.refl_source q)
    (MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) τ (VerticalPath.ends q)
      hτ))).1 ?_
  exact (exists_isStronglyInitial_iff_of_iso
    (pullbackLeftPullbackSndIso τ (VerticalPath.ends q) (VerticalPath.refl q) ≪≫
      pullback.congrHom rfl hΔ)).2
      (((hasAffineDiagonal_iff hq).1 h).exists_isStronglyInitial_pullback hτ hs)

/-- The diagonal of a composite of left fibrations is affine if both diagonals are. -/
theorem isAffineMorphism_diagonal_comp [Quasicategory B] {π : Z ⟶ W} {p : W ⟶ B}
    (hπl : leftFibrations π) (hpl : leftFibrations p)
    (hπ : IsAffineMorphism (pullback.diagonal π)) (hp : IsAffineMorphism (pullback.diagonal p)) :
    IsAffineMorphism (pullback.diagonal (π ≫ p)) := by
  have := quasicategory_of_leftFibrations hpl
  have hc : leftFibrations (π ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hπl hpl
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hπl)
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hc)
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hpl)
  let m := pullback.map π π (π ≫ p) (π ≫ p) (𝟙 Z) (𝟙 Z) p
    (Category.id_comp _).symm (Category.id_comp _).symm
  have hm : IsAffineMorphism m :=
    hp.of_isPullback (pullback_map_diagonal_isPullback π π p)
      (MorphismProperty.pullbackMap (P := leftHornInclusions.{u}.rlp) (f := π ≫ p) (g := π ≫ p)
        (f' := p) (g' := p) hπl hπl rfl rfl)
  rw [show pullback.diagonal (π ≫ p) = pullback.diagonal π ≫ m by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.diagonal_fst, Category.assoc]
      erw [pullback.lift_fst]
      rw [Category.comp_id, pullback.diagonal_fst]
    · rw [pullback.diagonal_snd, Category.assoc]
      erw [pullback.lift_snd]
      rw [Category.comp_id, pullback.diagonal_snd]]
  exact hπ.comp hm

variable {π : Z ⟶ W} {π' : Z' ⟶ S} {ζ : Z' ⟶ Z} {l : S ⟶ W}

/-- The pairs over one point pull back along base change. -/
theorem isPullback_fst_map (h : IsPullback ζ π' π l) :
    IsPullback (pullback.fst π' π') (pullback.map π' π' π π ζ ζ l h.w.symm h.w.symm) ζ
      (pullback.fst π π) := by
  refine (IsPullback.of_right (h₁₂ := pullback.snd π π) (h₂₂ := π) (v₁₃ := π) ?_ ?_
    (IsPullback.of_hasPullback π π).flip).flip
  · have := (IsPullback.of_hasPullback π' π').flip.paste_horiz h
    rw [← h.w] at this
    rwa [pullback.lift_snd]
  · exact pullback.lift_fst _ _ _

/-- The diagonal pulls back to the diagonal of a base change. -/
theorem isPullback_diagonal (h : IsPullback ζ π' π l) :
    IsPullback ζ (pullback.diagonal π') (pullback.diagonal π)
      (pullback.map π' π' π π ζ ζ l h.w.symm h.w.symm) := by
  refine (IsPullback.of_right (h₁₂ := pullback.fst π' π') (h₂₂ := pullback.fst π π) (v₁₃ := ζ)
    ?_ ?_ (isPullback_fst_map h)).flip
  · rw [pullback.diagonal_fst, pullback.diagonal_fst]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  · refine pullback.hom_ext ?_ ?_ <;> rw [Category.assoc, Category.assoc]
    · erw [pullback.lift_fst]
      rw [pullback.diagonal_fst, Category.comp_id, pullback.diagonal_fst_assoc]
    · erw [pullback.lift_snd]
      rw [pullback.diagonal_snd, Category.comp_id, pullback.diagonal_snd_assoc]

/-- Base changes along left fibrations of maps with affine diagonal have affine diagonal. -/
theorem isAffineMorphism_diagonal_of_isPullback [Quasicategory W] (hπl : leftFibrations π)
    (hl : leftFibrations l) (h : IsPullback ζ π' π l)
    (hπ : IsAffineMorphism (pullback.diagonal π)) : IsAffineMorphism (pullback.diagonal π') := by
  have := quasicategory_of_leftFibrations hl
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hπl)
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) h hπl))
  exact hπ.of_isPullback (isPullback_diagonal h) (MorphismProperty.of_isPullback
    (P := leftHornInclusions.{u}.rlp) (isPullback_fst_map h)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) h.flip hl))

/-- **Products of prestacks with affine diagonal** have affine diagonal. -/
theorem HasAffineDiagonal.pullback [Quasicategory B] {p : X ⟶ B} {q : U ⟶ B}
    (hp : leftFibrations p) (hq : leftFibrations q) (hX : HasAffineDiagonal p)
    (hU : HasAffineDiagonal q) : HasAffineDiagonal (pullback.fst p q ≫ p) :=
  (hasAffineDiagonal_iff (leftFibrations.fst_comp_pullback hp hq)).2
    (isAffineMorphism_diagonal_comp
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) p q hq) hp
      (isAffineMorphism_diagonal_of_isPullback hq hp (IsPullback.of_hasPullback p q).flip
        ((hasAffineDiagonal_iff hq).1 hU))
      ((hasAffineDiagonal_iff hp).1 hX))

/-- **Maps between affines are affine** when the base has pushouts. -/
theorem isAffineMorphism_of_isStronglyInitial [Quasicategory B]
    (hpush : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) B) (G : X ⟶ Y)
    {q : Y ⟶ B} (hq : leftFibrations q) (hG : leftFibrations (G ≫ q))
    (hX : ∃ x : X _⦋0⦌, IsStronglyInitial x) (hY : ∃ y : Y _⦋0⦌, IsStronglyInitial y) :
    IsAffineMorphism G := by
  have := quasicategory_of_leftFibrations hq
  refine isAffineMorphism_iff_forall_underObjects.2 fun y ↦ ?_
  obtain ⟨x, hx⟩ := hX
  obtain ⟨b, hb⟩ := hY
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  rw [← hsy, ← exists_isStronglyInitial_pullback_iff hτ hs]
  exact exists_isStronglyInitial_of_isPullback (hasColimitsOfShape_iff_altSlice.1 hpush) hG hq
    (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hτ hq) rfl rfl hτ hx hb hs
    (IsPullback.of_hasPullback τ G).flip

/-- **Affine left fibrations have affine diagonal**, when the base has pushouts. -/
theorem isAffineMorphism_diagonal_of_affine [Quasicategory B]
    (hpush : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) B)
    {p : W ⟶ B} (hp : leftFibrations p) (hπl : leftFibrations π) (hπ : IsAffineMorphism π) :
    IsAffineMorphism (pullback.diagonal π) := by
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations hπl
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hπl)
  refine isAffineMorphism_of_forall_lift fun v ↦ ?_
  let w : W _⦋0⦌ := π.app _ ((pullback.fst π π).app _ v)
  obtain ⟨s, hs, hsw⟩ := exists_slice_vertex w
  let τ := altSlice.forget (SSet.const w : Δ[0] ⟶ W)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  let π' := pullback.fst τ π
  let ζ := pullback.snd τ π
  have hsq : IsPullback ζ π' π τ := (IsPullback.of_hasPullback τ π).flip
  have hζ : leftFibrations ζ :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) τ π hτ
  have hπ'l : leftFibrations π' :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) τ π hπl
  have := quasicategory_of_leftFibrations hτ
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hπ'l)
  let m := pullback.map π' π' π π ζ ζ τ hsq.w.symm hsq.w.symm
  obtain ⟨c, hc⟩ := hπ.exists_isStronglyInitial_pullback hτ hs
  have hT : ∃ t : (pullback π' π' : SSet.{u}) _⦋0⦌, IsStronglyInitial t :=
    (exists_isStronglyInitial_iff_of_iso (isPullback_fst_map hsq).isoPullback.symm).1
      ((hπ.of_isPullback (IsPullback.of_hasPullback π π).flip hπl).exists_isStronglyInitial_pullback
        hζ hc)
  have hlift : ∀ z : Z _⦋0⦌, π.app _ z = τ.app _ s →
      ∃ d : (pullback τ π : SSet.{u}) _⦋0⦌, π'.app _ d = s ∧ ζ.app _ d = z := fun z hz ↦ by
    refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.const s) (SSet.const z) (by
      rw [SSet.const_comp, SSet.const_comp, hz]) : Δ[0] ⟶ pullback τ π), ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
  obtain ⟨z₁, h₁, h₁'⟩ := hlift ((pullback.fst π π).app _ v) hsw.symm
  obtain ⟨z₂, h₂, h₂'⟩ := hlift ((pullback.snd π π).app _ v)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := π) (g := π)) _)
      v).symm.trans hsw.symm)
  let v' : (pullback π' π' : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (SSet.const z₁)
    (SSet.const z₂) (by rw [SSet.const_comp, SSet.const_comp, h₁, h₂]) : Δ[0] ⟶ pullback π' π')
  refine ⟨_, _, inferInstance, ζ, pullback.diagonal π', m, isPullback_diagonal hsq,
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) (isPullback_fst_map hsq) hζ,
    v', ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp]
    refine (congrArg SSet.yonedaEquiv (pullback.hom_ext ?_ ?_)).trans (SSet.yonedaEquiv_const v)
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, SSet.const_comp,
        SSet.const_comp, h₁']
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, SSet.const_comp,
        SSet.const_comp, h₂']
  · refine isAffineMorphism_iff_forall_underObjects.1
      (isAffineMorphism_of_isStronglyInitial hpush (pullback.diagonal π')
        (q := pullback.fst π' π' ≫ π' ≫ τ ≫ p) ?_ ?_ ⟨c, hc⟩ hT) v'
    · exact MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
        (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) π' π' hπ'l)
        (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hπ'l
          (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hτ hp))
    · rw [pullback.diagonal_fst_assoc]
      exact MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hπ'l
        (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hτ hp)

/-- **Fibre products by paths of prestacks with affine diagonal** have affine diagonal, when the
base has pushouts. -/
theorem hasAffineDiagonal_pathFibreProduct [Quasicategory B]
    (hpush : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) B)
    {P Q V : Over B} (f : P ⟶ V) (g : Q ⟶ V) (hP : leftFibrations P.hom)
    (hQ : leftFibrations Q.hom) (hV : leftFibrations V.hom) (dP : HasAffineDiagonal P.hom)
    (dQ : HasAffineDiagonal Q.hom) (dV : HasAffineDiagonal V.hom) :
    HasAffineDiagonal (pathFibreProduct f g).hom := by
  have hW := leftFibrations.fst_comp_pullback hP hQ
  have he := hV.leftFibrations_ends
  have hs := IsPullback.of_hasPullback (imagesOfPair f g) (VerticalPath.ends V.hom)
  have hπl : leftFibrations (pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom)) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ he
  have hπ : IsAffineMorphism (pullback.fst (imagesOfPair f g) (VerticalPath.ends V.hom)) :=
    (dV.isAffineMorphism_ends hV).of_isPullback_over he (p := pullback.fst V.hom V.hom ≫ V.hom)
      (leftFibrations_diagonalObj hV) (by
        rw [imagesOfPair, pullback.lift_fst_assoc, Category.assoc, Over.w f]
        exact hW) hs.flip
  exact (hasAffineDiagonal_iff (pathFibreProduct.leftFibrations_hom f g hP hQ hV)).2
    (isAffineMorphism_diagonal_comp hπl hW (isAffineMorphism_diagonal_of_affine hpush hW hπl hπ)
      ((hasAffineDiagonal_iff hW).1 (dP.pullback hP hQ dQ)))

end DerivedGeometry
