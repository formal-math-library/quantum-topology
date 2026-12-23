import Canon.Lemmas.DerivedGeometry.SmoothDescent.DetectedBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafArrows
import Canon.Lemmas.InfinityCat.MarkedDescent.ArrowsLocality

/-!
# Maps of quasi-coherent sheaves detected on a part of the dg points

Let sections of modules descend from the dg points of a prestack to a part of them.  Then maps of
quasi-coherent sheaves are those over this part, so that vertices which detect sections there detect
maps of sheaves.

## Main results

* `DerivedGeometry.subsingleton_hom_of_descends`: contractible arrows;
* `DerivedGeometry.hom_ext_of_descends`: discrete arrows.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat hiding const_app_vertex
open InfinityCat.MarkedPair (Descends baseAt)
open SatakeTheory SatakeTheory.Tori MonoidalClosed

noncomputable section

namespace DerivedGeometry

section Restriction

variable {K : SSet.{u}} {W : Over K} {A : K.Subcomplex}

/-- The restriction of a map to a part of its target. -/
abbrev overPart (W : Over K) (A : K.Subcomplex) : Over (A : SSet.{u}) :=
  Over.mk (pullback.snd W.hom A.ι)

/-- A section of a map, over a part of its target. -/
def partSection {m : K ⟶ W.left} (hm : m ≫ W.hom = 𝟙 K) : (A : SSet.{u}) ⟶ (overPart W A).left :=
  pullback.lift (A.ι ≫ m) (𝟙 _) (by rw [Category.assoc, hm, Category.comp_id, Category.id_comp])

/-- It is a section. -/
theorem partSection_hom {m : K ⟶ W.left} (hm : m ≫ W.hom = 𝟙 K) :
    partSection (A := A) hm ≫ (overPart W A).hom = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- **Homotopies of sections extend** from a part of the target along which the fibration is
local. -/
theorem exists_homotopy_of_overPart (hW : SSet.leftFibrations W.hom)
    (hA : IsLocalAlong (Over.homMk A.ι rfl : Over.mk (A.ι ≫ 𝟙 K) ⟶ Over.mk (𝟙 K)) W)
    {m m' : K ⟶ W.left} (hm : m ≫ W.hom = 𝟙 K) (hm' : m' ≫ W.hom = 𝟙 K)
    (h : ∃ H : (A : SSet.{u}) ⊗ Δ[1] ⟶ (overPart W A).left, H ≫ (overPart W A).hom = fst _ _ ∧
      ι₀ ≫ H = partSection hm ∧ ι₁ ≫ H = partSection hm') :
    ∃ L : K ⊗ Δ[1] ⟶ W.left, L ≫ W.hom = fst _ _ ∧ ι₀ ≫ L = m ∧ ι₁ ≫ L = m' := by
  obtain ⟨H, hH, h₀, h₁⟩ := h
  have := ((restricts_iff_isLocalAlong hW _).2 hA) ∂Δ[1].ι
    (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨G, hG, hGm, hGm'⟩ := exists_boundaryOne_family (π := W.hom) m m' (fst K Δ[1])
    (by rw [ι₀_fst, hm]) (by rw [ι₁_fst, hm'])
  obtain ⟨L, hL, hLG, -⟩ := LeftLocalization.exists_extension this G (H ≫ pullback.fst _ _)
    (hG.trans ((whiskerLeft_fst _ _).trans (Category.comp_id _).symm))
    (((Category.assoc _ _ _).trans (congrArg (H ≫ ·) pullback.condition)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.ι) hH).trans
        (congrArg (fst _ _ ≫ ·) (Category.comp_id _).symm))))
    (curry_injective (boundary.hom_ext fun j => by
      rw [← curry_natural_left, ← curry_natural_left, whisker_exchange_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, boundary.ι_ι]
      refine congrArg curry ?_
      have key {l : K ⟶ W.left} (hl : l ≫ W.hom = 𝟙 K) : A.ι ▷ Δ[0] ≫ fst _ _ ≫ l =
          fst _ _ ≫ partSection hl ≫ pullback.fst W.hom A.ι := by
        rw [whiskerRight_fst_assoc, partSection, pullback.lift_fst]
      fin_cases j
      · refine ((congrArg (A.ι ▷ Δ[0] ≫ ·) hGm').trans (key hm')).trans ?_
        rw [← h₁, Category.assoc, ← Category.assoc, ← whiskerLeft_δ_zero_eq]
        rfl
      · refine ((congrArg (A.ι ▷ Δ[0] ≫ ·) hGm).trans (key hm)).trans ?_
        rw [← h₀, Category.assoc, ← Category.assoc, ← whiskerLeft_δ_one_eq]
        rfl))
  exact ⟨L, hL.trans (Category.comp_id _), ends_of_boundaryOne hLG hGm hGm'⟩

/-- Values of sections that are joined in a fibre stay so over a part of the target. -/
theorem isVerticallyJoined_overPart {m m' : K ⟶ W.left} (hm : m ≫ W.hom = 𝟙 K)
    (hm' : m' ≫ W.hom = 𝟙 K) {y : (A : SSet.{u}) _⦋0⦌}
    (h : IsVerticallyJoined W.hom (m.app _ y.1) (m'.app _ y.1)) :
    IsVerticallyJoined (overPart W A).hom ((partSection hm).app _ y)
      ((partSection hm').app _ y) := by
  obtain ⟨e, he⟩ := h
  have hv : e.toMap ≫ W.hom = SSet.const y ≫ A.ι := yonedaEquiv.injective (by
    rw [const_comp, yonedaEquiv_comp, Edge.toMap, Equiv.apply_symm_apply, he,
      ← NatTrans.comp_app_apply, hm]
    exact (InfinityCat.const_app_edge y.1 (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm)
  let d : Δ[1] ⟶ (overPart W A).left := pullback.lift e.toMap (SSet.const y) hv
  have key {l : K ⟶ W.left} (hl : l ≫ W.hom = 𝟙 K) (i : Fin 2)
      (hi : e.toMap.app _ (stdSimplex.obj₀Equiv.symm i) = l.app _ y.1) :
      d.app _ (stdSimplex.obj₀Equiv.symm i) = (partSection hl).app _ y := by
    refine ArrowVertex.pullback_vertex_ext ?_ ?_
    · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_fst,
        partSection, pullback.lift_fst]
      exact hi
    · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_snd,
        partSection, pullback.lift_snd]
      exact const_app_vertex _ _
  refine ⟨(edgeOfHom d).ofEq (key hm 0 ((yonedaEquiv_symm_app_vertex_zero _).trans e.src_eq))
    (key hm' 1 ((yonedaEquiv_symm_app_vertex_one _).trans e.tgt_eq)), ?_⟩
  refine (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv
    (pullback.lift_snd _ _ _)).trans ((InfinityCat.const_app_edge y
      (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).trans (congrArg ((A : SSet.{u}).σ 0) ?_)))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (partSection_hom hm) (op ⦋0⦌)) y).symm

end Restriction

open Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {A : (dgPoints Y : SSet.{u + 1}).Subcomplex}
  (hA : Descends (moduleFamilyProj k)
    (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) A.ι)
  {P : Set ((A : SSet.{u + 1}) _⦋0⦌)} (hP : DetectsSections P)
  {F M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

include hA

/-- The arrows between two sheaves are local along the part to which modules descend. -/
theorem isLocalAlong_sheafArrows :
    IsLocalAlong (Over.homMk A.ι rfl : Over.mk (A.ι ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)) (sheafArrows F M) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  refine MarkedPair.isLocalAlong_sectionArrows_of_descends
    (isCoCartesianFibration_moduleFamilyProj k)
    ((sectionsAt.value_comp _).trans (sectionsAt.value_comp _).symm)
    (sectionsAt.isCoCartesianEdge_value F) (sectionsAt.isCoCartesianEdge_value M) _ (𝟙 _) ?_
  rw [Category.id_comp, show _ ≫ moduleFamilyProj k = _ from sectionsAt.value_comp F]
  exact hA

include hP

/-- **Maps of sheaves between which the arrows are contractible at dg points that detect sections**
where modules descend to: there is at most one. -/
theorem subsingleton_hom_of_descends
    (h : ∀ y ∈ P, SSet.trivialFibrations
      (toUnit (fibre (sheafArrows F M).hom y.1 : SSet.{u + 1}))) :
    Subsingleton (hoObj F ⟶ hoObj M) := by
  have := quasicategory_qcoh Y
  have : Quasicategory (sectionsAt (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
    (NFin.pt 1) : SSet.{u + 1}) := this
  have hW := leftFibrations_sheafArrows F M
  refine ⟨fun f g => ?_⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
  obtain ⟨m, hm⟩ := sectionsAt.exists_section e
  obtain ⟨m', hm'⟩ := sectionsAt.exists_section e'
  obtain ⟨H, hH, h₀, h₁⟩ := ((hP.hasContractibleSections hW (v := A.ι ≫ 𝟙 _) h).of_isLocalAlong
    hW _ (isLocalAlong_sheafArrows hA)).exists_homotopy hm.1 hm'.1
  exact sectionsAt.homMk_eq_of_homotopy hm hm' H (hH.trans (Category.comp_id _)) h₀ h₁

/-- **Maps of sheaves between which the arrows are discrete at dg points that detect sections**
where modules descend to: they are determined by their values at a dg point with edges to all others
there. -/
theorem hom_ext_of_descends
    (h : ∀ y ∈ P, ∀ (n : ℕ)
      (u : (∂Δ[n + 2] : SSet.{u + 1}) ⟶ (fibre (sheafArrows F M).hom y.1 : SSet.{u + 1})),
      ∃ t : Δ[n + 2] ⟶ _, ∂Δ[n + 2].ι ≫ t = u)
    {y₀ : (A : SSet.{u + 1}) _⦋0⦌} (hy₀ : ∀ y, Nonempty (Edge y₀ y))
    {f g : hoObj F ⟶ hoObj M}
    (hfg : (hoFunctor.map (underlyingEvaluation Y y₀.1)).toFunctor.map f =
      (hoFunctor.map (underlyingEvaluation Y y₀.1)).toFunctor.map g) : f = g := by
  have := quasicategory_qcoh Y
  have : Quasicategory (sectionsAt (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
    (NFin.pt 1) : SSet.{u + 1}) := this
  have hW := leftFibrations_sheafArrows F M
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
  obtain ⟨m, hm⟩ := sectionsAt.exists_section e
  obtain ⟨m', hm'⟩ := sectionsAt.exists_section e'
  have hj : IsVerticallyJoined (overPart (sheafArrows F M) A).hom
      ((partSection hm'.1).app _ y₀) ((partSection hm.1).app _ y₀) :=
    isVerticallyJoined_overPart hm'.1 hm.1 (isVerticallyJoined_of_underlyingEvaluation hm' hm
      ((Truncated.mapHomotopyCategory_homMk _ _).symm.trans
        (hfg.symm.trans (Truncated.mapHomotopyCategory_homMk _ _))))
  obtain ⟨H, hH, h₀, h₁⟩ := exists_homotopy_of_overPart hW (isLocalAlong_sheafArrows hA) hm.1 hm'.1
    (exists_homotopy_of_detectsSections (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp)
      _ _ hW) hP (fun y hy n u => by
        obtain ⟨κ⟩ : Nonempty (_ ≅ (fibre (sheafArrows F M).hom y.1 : SSet.{u + 1})) :=
          ⟨fibreIsoOfIsPullback (IsPullback.of_hasPullback (sheafArrows F M).hom A.ι) y⟩
        obtain ⟨t, ht⟩ := h y hy n (u ≫ κ.hom)
        exact ⟨t ≫ κ.inv, by
          rw [reassoc_of% ht, κ.hom_inv_id]
          exact Category.comp_id _⟩)
      (partSection_hom hm.1) (partSection_hom hm'.1) hy₀ hj)
  exact sectionsAt.homMk_eq_of_homotopy hm hm' H hH h₀ h₁

end DerivedGeometry
