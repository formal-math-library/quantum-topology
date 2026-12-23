/-
Ordered covers in the slices of a right fibration over a coherent nerve.
-/
import Canon.Bridge.Proofs.InfinityCat.SliceTrivialFibration
import Canon.Bridge.Proofs.InfinityCat.TrivialFibrationColimits
import Canon.HomologyTheories.Proofs.Descent.OrderCocone
import Canon.HomologyTheories.Proofs.Descent.OrderSlice

/-!
# Ordered covers in the slices of a right fibration over a coherent nerve

Let `π : W ⟶ N(C)` be a right fibration to a coherent nerve and `F` a diagram in `C` on an
ordered set with a greatest element.  The chains of the ordered set lift to `W` through any
vertex over the value at the greatest element.  For such a lift a cocone on a part of the slice
of `W` over a value restricts to a colimit on an ordered cover of it as in the coherent nerve:
the map of slices is a trivial fibration.

## Main results

* `SSet.RightFibrationCover.exists_lift_chains`
* `SSet.RightFibrationCover.isColimitCylinder_coneChain_of_cover`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)
open SSet.coneSlice (point factorPart upPart arrowsMap)
open SSet.overVertex (fullSlice)
open InfinityCat.altSliceOver (slimCocone ι₁_slimCocone)
open HomologyTheories (objectVertex orderSlim chainTop chainTop_last chainTop_castSucc
  orderArrow isGrowing_orderArrow factorPart_orderArrow_mono arrowsMap_orderArrow)

universe u

noncomputable section

namespace SSet.RightFibrationCover

section SliceAlong

variable {W S : SSet.{u}} (π : W ⟶ S) {x : W _⦋0⦌} {y : S _⦋0⦌} (h : π.app _ x = y)

/-- The map of slices over a vertex and over a given name of its image. -/
def sliceAlong : overVertex x ⟶ overVertex y :=
  overVertex.mapTo π x ≫ eqToHom (congrArg overVertex h)

theorem sliceAlong_val {m : SimplexCategoryᵒᵖ} (σ : (overVertex x).obj m) :
    ((sliceAlong π h).app m σ).1 = π.app _ σ.1 := by
  subst h
  rfl

theorem trivialFibrations_sliceAlong (hπ : IsRightFibration_o π) :
    trivialFibrations (sliceAlong π h) := by
  subst h
  simpa [sliceAlong] using trivialFibrations_mapTo hπ x

variable (Q : S _⦋0⦌ → Prop)

theorem sliceAlong_mem_fullSlice_iff {m : SimplexCategoryᵒᵖ} (σ : (overVertex x).obj m) :
    (sliceAlong π h).app m σ ∈ (fullSlice y Q).obj m ↔
      σ ∈ (fullSlice x fun v ↦ Q (π.app _ v)).obj m := by
  subst h
  refine forall_congr' fun i ↦ ?_
  simp only [sliceAlong, eqToHom_refl, Category.comp_id]
  rw [← NatTrans.naturality_apply]
  exact iff_of_eq (congrArg Q
    (ConcreteCategory.congr_hom (NatTrans.congr_app (overVertex.mapTo_forget π x) (op ⦋0⦌)) _))

/-- The map of the parts of the slices. -/
def partAlong : (fullSlice x fun v ↦ Q (π.app _ v) : SSet.{u}) ⟶ fullSlice y Q :=
  Subcomplex.lift ((fullSlice x fun v ↦ Q (π.app _ v)).ι ≫ sliceAlong π h) (by
    rintro m - ⟨σ, rfl⟩
    exact (sliceAlong_mem_fullSlice_iff π h Q σ.1).2 σ.2)

theorem trivialFibrations_partAlong (hπ : IsRightFibration_o π) :
    trivialFibrations (partAlong π h Q) := fun A C i hi ↦ ⟨fun {f g} sq ↦ by
  have := trivialFibrations_sliceAlong π h hπ i hi
  have w : CommSq (f ≫ (fullSlice x _).ι) i (sliceAlong π h) (g ≫ (fullSlice y Q).ι) :=
    ⟨by rw [Category.assoc, ← Category.assoc i, ← sq.w, Category.assoc]; rfl⟩
  refine ⟨⟨⟨Subcomplex.lift w.lift ?_, ?_, ?_⟩⟩⟩
  · rintro m - ⟨c, rfl⟩
    refine (sliceAlong_mem_fullSlice_iff π h Q _).1 ?_
    rw [show (sliceAlong π h).app m (w.lift.app m c) = (g.app m c).1 from
      ConcreteCategory.congr_hom (NatTrans.congr_app w.fac_right m) c]
    exact (g.app m c).2
  · exact (cancel_mono (fullSlice x _).ι).1
      ((Category.assoc _ _ _).trans
        ((congrArg (i ≫ ·) (Subfunctor.lift_ι _ _)).trans w.fac_left))
  · exact (cancel_mono (fullSlice y Q).ι).1 w.fac_right⟩

end SliceAlong

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
  {W : SSet.{u + 1}} {π : W ⟶ SimplicialNerve C}
  {X : Type (u + 1)} [Preorder X] {F : X ⥤ C}

/-- The chains of an ordered set with a greatest element lift along a right fibration to a
coherent nerve, through a given vertex over the greatest element. -/
theorem exists_lift_chains (hπ : IsRightFibration_o π) (F : X ⥤ C) {top : X}
    (htop : ∀ x, x ≤ top) (M : W _⦋0⦌) (hM : π.app _ M = objectVertex (F.obj top)) :
    ∃ Φ : CategoryTheory.nerve X ⟶ W, Φ.app _ (elementVertex top) = M ∧
      ∀ (m : SimplexCategoryᵒᵖ) (c : (CategoryTheory.nerve X).obj m),
        π.app m (Φ.app m c) = (CoherentNerve.ofNerve C).app m (c ⋙ F) := by
  let b := orderSlim F top (𝟭 X) htop
  have := trivialFibrations_sliceAlong π hM hπ
    (yonedaEquiv.symm (elementVertex top) : (Δ[0] : SSet.{u + 1}) ⟶ CategoryTheory.nerve X)
    (show Mono _ from stdSimplex.isTerminalObj₀.mono_from _)
  have sq : CommSq (yonedaEquiv.symm (overVertex.idVertex M))
      (yonedaEquiv.symm (elementVertex top) : (Δ[0] : SSet.{u + 1}) ⟶ CategoryTheory.nerve X)
      (sliceAlong π hM) b := ⟨by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    refine congrArg yonedaEquiv.symm (Subtype.ext ((sliceAlong_val π hM _).trans ?_))
    show π.app _ (W.map _ M) = _
    rw [NatTrans.naturality_apply, hM]
    refine (NatTrans.naturality_apply (CoherentNerve.ofNerve C) _ _).symm.trans ?_
    refine congrArg ((CoherentNerve.ofNerve C).app _) ?_
    refine Eq.trans (b := (CategoryTheory.nerve X).map (SimplexCategory.σ 0).op
      (elementVertex top) ⋙ F) ?_ (congrArg (· ⋙ F) (chain_ext fun i ↦ ?_))
    · exact (congrArg (fun c ↦ (CategoryTheory.nerve C).map (SimplexCategory.σ 0).op c)
        (ComposableArrows.ext₀ rfl : nerveEquiv.symm (F.obj top) = elementVertex top ⋙ F)).trans rfl
    · induction i using Fin.lastCases with
      | last => exact (chainTop_last top (𝟭 X) htop _).symm
      | cast i =>
        refine Eq.trans ?_ (chainTop_castSucc top (𝟭 X) htop (elementVertex top) i).symm
        rfl⟩
  refine ⟨sq.lift ≫ overVertex.forget M, ?_, fun m c ↦ ?_⟩
  · show (overVertex.forget M).app _ (sq.lift.app _ (elementVertex top)) = M
    have e : sq.lift.app _ (elementVertex top) = overVertex.idVertex M := by
      have := congrArg yonedaEquiv sq.fac_left
      rwa [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    rw [e, overVertex.forget_idVertex]
  · show π.app m (W.map _ (sq.lift.app m c).1) = _
    rw [NatTrans.naturality_apply, ← sliceAlong_val π hM,
      show (sliceAlong π hM).app m (sq.lift.app m c) = b.app m c from
        ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right m) c]
    refine (NatTrans.naturality_apply (CoherentNerve.ofNerve C) _ _).symm.trans ?_
    refine congrArg ((CoherentNerve.ofNerve C).app m) ?_
    exact congrArg (· ⋙ F) (chain_ext (s := (CategoryTheory.nerve X).map
      (overVertex.initialFace m.unop).op (chainTop top (𝟭 X) htop c)) fun i ↦
        chainTop_castSucc top (𝟭 X) htop c i)

variable (Φ : CategoryTheory.nerve X ⟶ W)
  {T : Type (u + 1)} [Category.{u + 1} T] (a : X) (f : T ⥤ X) (hle : ∀ t, f.obj t ≤ a)

/-- The lifted diagram followed by the element above it, in the slice over its value. -/
def chainsSlim : CategoryTheory.nerve T ⟶ overVertex (Φ.app _ (elementVertex a)) where
  app m := ↾fun t ↦ ⟨Φ.app (op ⦋m.unop.len + 1⦌) (chainTop a f hle t),
    (NatTrans.naturality_apply Φ _ _).symm.trans
      (congrArg (Φ.app _) (chain_ext fun _ ↦ chainTop_last a f hle t))⟩
  naturality m m' g := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext ?_
    refine Eq.trans (congrArg (Φ.app _) ?_) (NatTrans.naturality_apply Φ _ _)
    refine chain_ext fun i ↦ ?_
    show (chainTop a f hle _).obj i =
      (chainTop a f hle t).obj ((overVertex.extendLast g.unop).toOrderHom i)
    induction i using Fin.lastCases with
    | last => rw [overVertex.extendLast_last, chainTop_last, chainTop_last]
    | cast i =>
      rw [overVertex.extendLast_castSucc, chainTop_castSucc, chainTop_castSucc]
      rfl

/-- Collapsed to its cone, the lifted diagram in the slice is the lift of the cone. -/
theorem chainsSlim_slimCocone :
    chainsSlim Φ a f hle ▷ Δ[1] ≫ slimCocone _ = coneChain f a hle ≫ Φ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨t, e⟩ ↦ ?_
  show W.map _ (W.map _ (Φ.app (op ⦋m.unop.len + 1⦌) (chainTop a f hle t))) = Φ.app m _
  refine (W.map_comp_apply _ _ _).symm.trans ?_
  refine (NatTrans.naturality_apply Φ _ _).symm.trans ?_
  refine congrArg (Φ.app m) (chain_ext fun i ↦ ?_)
  show (chainTop a f hle t).obj ((overVertex.collapseExtend
      (stdSimplex.objEquiv e)).toOrderHom i.castSucc) =
    if (stdSimplex.objEquiv e).toOrderHom i = 0 then f.obj (t.obj i) else a
  rw [overVertex.collapseExtend_castSucc]
  split_ifs
  exacts [chainTop_castSucc a f hle t i, chainTop_last a f hle t]

variable {Φ}
  (hinj : ∀ (t : T) (A : C) (L : SimplexCategoryᵒᵖ), Function.Injective
    fun φ : (SimplicialCategory.sHom A (F.obj (f.obj t))).obj L ↦
      CoherentNerve.sComp φ (CoherentNerve.constSimplex (F.map (homOfLE (hle t))) L))
  {Q : (SimplicialNerve C) _⦋0⦌ → Prop}

/-- **Ordered covers along a right fibration.**  A colimit on the part over a class of objects
of the slice of `W` over the value at `a` restricts to a colimit on the cone of the diagram, once
the arrows of the diagram model the spaces of maps from the objects of the class. -/
theorem isColimitCylinder_coneChain_of_cover [Quasicategory (SimplicialNerve C)]
    (hπ : IsRightFibration_o π)
    (hΦ : ∀ (m : SimplexCategoryᵒᵖ) (c : (CategoryTheory.nerve X).obj m),
      π.app m (Φ.app m c) = (CoherentNerve.ofNerve C).app m (c ⋙ F))
    (hQ : ∀ (t : T) z, point z = F.obj (f.obj t) → Q z)
    (hK : ∀ z, KanComplex (coneSlice.homSpace z (objectVertex (F.obj a))))
    (hKG : ∀ t z, KanComplex
      (upPart.{u + 1} (factorPart (orderArrow F a f hle hinj t) (point z)) : SSet.{u + 1}))
    (hcover : ∀ z, Q z → Canon.IsWeakEquivalence
      ((mappingSimplex fun t ↦
          upPart.{u + 1} (factorPart (orderArrow F a f hle hinj t) (point z))).ι ≫
        snd (CategoryTheory.nerve T) (coneSlice.homSpace z (objectVertex (F.obj a)))))
    {Y : SSet.{u + 1}} [Quasicategory Y] (G : W ⟶ Y)
    (h : IsColimitCylinder ((fullSlice (Φ.app _ (elementVertex a)) fun v ↦ Q (π.app _ v)).ι ▷ Δ[1] ≫
      slimCocone _ ≫ G) (G.app _ (Φ.app _ (elementVertex a)))) :
    IsColimitCylinder (coneChain f a hle ≫ Φ ≫ G) (G.app _ (Φ.app _ (elementVertex a))) := by
  let p := Φ.app _ (elementVertex a)
  have hp : π.app _ p = objectVertex (F.obj a) :=
    (hΦ _ _).trans (congrArg ((CoherentNerve.ofNerve C).app _) (ComposableArrows.ext₀ rfl))
  have := hπ.innerFibration
  have : Quasicategory W := quasicategory_of_innerFibration π
  have := quasicategory_overVertex p
  have := quasicategory_fullSubcomplex (X := overVertex p)
    fun w ↦ Q (π.app _ ((overVertex.forget p).app _ w))
  let D := fullSlice p fun v ↦ Q (π.app _ v)
  let k₁ := D.ι ▷ Δ[1] ≫ slimCocone p ≫ G
  have hk₁ : ι₁ ≫ k₁ = SSet.const (G.app _ p) := by
    simp only [k₁]
    rw [ι₁_comp_assoc, reassoc_of% (ι₁_slimCocone p), SSet.const_comp, SSet.comp_const]
  have hq := trivialFibrations_partAlong π hp Q hπ
  obtain ⟨s, hs, hsr, hsq⟩ := exists_rightAnodyne_section hq
  have hk₂ : ι₁ ≫ s ▷ Δ[1] ≫ k₁ = SSet.const (G.app _ p) := by
    rw [ι₁_comp_assoc, hk₁, SSet.comp_const]
  have h₂ : IsColimitCylinder (s ▷ Δ[1] ≫ k₁) (G.app _ p) :=
    (IsColimitCylinder.precomp_iff_rightAnodyne hk₁ s hsr).2 h
  have h₃ := (coneSlice.isColimitCylinder_arrowsMap_iff_of_cover
    (isGrowing_orderArrow F a f hle hinj) (fun t z hz ↦ hQ (t.obj 0) z hz)
    (factorPart_orderArrow_mono F a f hle hinj)
    (fun t ↦ objectVertex (F.obj (f.obj (t.obj 0))))
    (fun _ ↦ rfl) hK hKG hcover hk₂).2 h₂
  have hval : ∀ m t, (sliceAlong π hp).app m ((chainsSlim Φ a f hle).app m t) =
      (orderSlim F a f hle).app m t :=
    fun m t ↦ Subtype.ext ((sliceAlong_val π hp _).trans (hΦ _ _))
  let f₁ : CategoryTheory.nerve T ⟶ (D : SSet.{u + 1}) :=
    Subcomplex.lift (chainsSlim Φ a f hle) (by
      rintro m - ⟨t, rfl⟩
      refine (sliceAlong_mem_fullSlice_iff π hp Q _).1 ?_
      rw [hval, ← arrowsMap_orderArrow F a f hle hinj hQ]
      exact Subtype.prop _)
  let e := arrowsMap (isGrowing_orderArrow F a f hle hinj) (fun t z hz ↦ hQ (t.obj 0) z hz)
  have hf₁ : f₁ ≫ partAlong π hp Q = (e ≫ s) ≫ partAlong π hp Q := by
    rw [Category.assoc, hsq, Category.comp_id]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext ((hval m t).trans ?_)
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (arrowsMap_orderArrow F a f hle hinj hQ) m) t).symm
  rw [← comp_whiskerRight_assoc] at h₃
  have h₄ := (IsColimitCylinder.precomp_iff_of_comp_trivialFibration_eq hq f₁ (e ≫ s) hf₁ hk₁).2 h₃
  rw [← reassoc_of% (chainsSlim_slimCocone Φ a f hle)]
  have e₁ : f₁ ▷ Δ[1] ≫ k₁ = chainsSlim Φ a f hle ▷ Δ[1] ≫ slimCocone p ≫ G :=
    (comp_whiskerRight_assoc f₁ D.ι Δ[1] _).symm.trans
      (congrArg (fun j ↦ j ▷ Δ[1] ≫ slimCocone p ≫ G) (Subfunctor.lift_ι _ _))
  exact e₁ ▸ h₄

end SSet.RightFibrationCover

end
