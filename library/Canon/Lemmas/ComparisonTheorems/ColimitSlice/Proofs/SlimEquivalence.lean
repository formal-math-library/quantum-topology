import Canon.Bridge.Proofs.InfinityCat.EquivalenceStronglyInitial
import Canon.Bridge.Proofs.InfinityCat.SlimSlice.Colimit
import Canon.Lemmas.ComparisonTheorems.ColimitSlice.Proofs.RelativeLifts
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant

/-!
# The slim slice under a diagram is equivalent to the fat slice

Let `p : K ⟶ C` be a diagram in a quasicategory.  A simplex of the fat slice `altSlice p` whose
boundary comes from the slim slice is joined to one that comes from the slim slice by two invertible
homotopies, which lie over the apex and are constant on the boundary.  So the map from the slim
slice to the fat slice is an equivalence, and each vertex of the fat slice is equivalent, over its
apex, to one that comes from the slim slice.

## Main results

* `ComparisonTheorems.ColimitSlice.isEquivalence_collapseMap`: the equivalence of the slices.
* `ComparisonTheorems.ColimitSlice.isStronglyInitial_iff_exists_slimSlice`: the strongly initial vertices
  of the fat slice in terms of those of the slim slice.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.CylinderHomotopy

namespace ComparisonTheorems.ColimitSlice

variable {K B C : SSet.{u}} {p : K ⟶ C}

/-- The cylinder over a product with the interval as a homotopy of cylinders. -/
def turn (K B : SSet.{u}) : (K ⊗ (B ⊗ Δ[1])) ⊗ Δ[1] ⟶ Δ[1] ⊗ ((K ⊗ B) ⊗ Δ[1]) where
  app _ := ↾fun x ↦ (x.1.2.2, ((x.1.1, x.1.2.1), x.2))

/-- Maps to the fat slice with the same cylinder and apex map are equal. -/
theorem lift_congr {G G' : (K ⊗ B) ⊗ Δ[1] ⟶ C} {v v' : B ⟶ C} {h₀ : ι₀ ≫ G = fst _ _ ≫ p}
    {h₁ : ι₁ ≫ G = snd _ _ ≫ v} {h₀' : ι₀ ≫ G' = fst _ _ ≫ p} {h₁' : ι₁ ≫ G' = snd _ _ ≫ v'}
    (hG : G = G') (hv : v = v') : altSlice.lift G v h₀ h₁ = altSlice.lift G' v' h₀' h₁' := by
  subst hG hv
  rfl

/-- A homotopy of cylinders that keeps both ends and the part over `D` is an invertible homotopy of
maps to the fat slice that lies over the apex and is constant on `D`. -/
theorem exists_homotopy_of_relStep [Quasicategory C] {D : B.Subcomplex}
    {G M : (K ⊗ B) ⊗ Δ[1] ⟶ C} (h : RelStep D G M) (v : B ⟶ C) (h₀ : ι₀ ≫ G = fst _ _ ≫ p)
    (h₁ : ι₁ ≫ G = snd _ _ ≫ v) (h₀' : ι₀ ≫ M = fst _ _ ≫ p) (h₁' : ι₁ ≫ M = snd _ _ ≫ v)
    {f g : B ⟶ altSlice p} (hf : altSlice.lift G v h₀ h₁ = f) (hg : altSlice.lift M v h₀' h₁' = g) :
    ∃ N : Homotopy f g, N.IsInvertible ∧ N.h ≫ altSlice.forget p = fst _ _ ≫ v ∧
      D.ι ▷ Δ[1] ≫ N.h = fst _ _ ≫ D.ι ≫ f := by
  subst hf hg
  obtain ⟨H, hG, hM, hH⟩ := h
  have hend (d : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{u}).obj d) (x : (K ⊗ B).obj d) (j : Fin 2) :
      H.app d (e, (x, endSimplex d j)) = G.app d (x, endSimplex d j) :=
    hH d e _ ((mem_fixedPart_iff _).2 (Or.inl (endSimplex_mem_boundary d j)))
  have hl₀ : ι₀ ≫ turn K B ≫ H = fst K (B ⊗ Δ[1]) ≫ p :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (hend d x.2.2 (x.1, x.2.1) 0).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) ((x.1, x.2.1) : (K ⊗ B).obj d))
  have hl₁ : ι₁ ≫ turn K B ≫ H = snd K (B ⊗ Δ[1]) ≫ fst _ _ ≫ v :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (hend d x.2.2 (x.1, x.2.1) 1).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) ((x.1, x.2.1) : (K ⊗ B).obj d))
  have hl : altSlice.lift _ _ hl₀ hl₁ ≫ altSlice.forget p = fst _ _ ≫ v := altSlice.lift_forget' ..
  refine ⟨.ofCylinder (altSlice.lift _ _ hl₀ hl₁) ((altSlice.comp_lift ..).trans
    (lift_congr hG rfl)) ((altSlice.comp_lift ..).trans (lift_congr hM rfl)), fun b ↦ ?_, hl, ?_⟩
  · have hb : (altSlice.forget p).app _ ((altSlice.lift _ _ hl₀ hl₁).app _
        ((Edge.id b).edge, stdSimplex.objMk₁ 1)) = v.app _ (Edge.id b).edge :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hl _) _
    obtain ⟨I⟩ := (altSlice.leftFibrations_forget p).isInvertibleEdge_of_map
      (e := (altSlice.lift _ _ hl₀ hl₁).app _ ((Edge.id b).edge, stdSimplex.objMk₁ 1))
      (by rw [hb]; exact ⟨((Edge.InvStruct.invStructId b).map v).ofEq rfl⟩)
    exact ⟨I.ofEq rfl⟩
  · refine (altSlice.comp_lift _ _ _ hl₀ hl₁).trans ?_
    rw [altSlice.comp_lift, altSlice.comp_lift]
    refine lift_congr ?_ rfl
    exact SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      hH d x.1.2.2 _ ((mem_fixedPart_iff _).2 (Or.inr x.1.2.1.2))

/-- A simplex of the fat slice under a diagram in a quasicategory whose boundary comes from the slim
slice is, relative to the boundary and over the apex, homotopic to one that comes from the slim
slice. -/
theorem exists_lift_collapseMap [Quasicategory C] {n : ℕ} (a : (∂Δ[n] : SSet.{u}) ⟶ slimSlice p)
    (g : Δ[n] ⟶ altSlice p) (hg : ∂Δ[n].ι ≫ g = a ≫ slimSlice.collapseMap p) :
    ∃ (z : Δ[n] ⟶ slimSlice p) (m : Δ[n] ⟶ altSlice p)
      (H : Homotopy (z ≫ slimSlice.collapseMap p) m) (N : Homotopy g m),
      (H.IsInvertible ∧ H.h ≫ altSlice.forget p = fst _ _ ≫ g ≫ altSlice.forget p ∧
        ∂Δ[n].ι ▷ Δ[1] ≫ H.h = fst _ _ ≫ a ≫ slimSlice.collapseMap p) ∧
      (N.IsInvertible ∧ N.h ≫ altSlice.forget p = fst _ _ ≫ g ≫ altSlice.forget p ∧
        ∂Δ[n].ι ▷ Δ[1] ≫ N.h = fst _ _ ≫ a ≫ slimSlice.collapseMap p) ∧ ∂Δ[n].ι ≫ z = a := by
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq g
  obtain ⟨x, hx, rfl, M, hGM, hxM⟩ := slimSlice.exists_lift a G v h₀ h₁ hg.symm
  have hM := comp_ends_eq_of_eqvGen (.rel _ _ (hGM.mono bot_le))
  have hx' : altSlice.lift (slimSlice.cylinderMap x) (SSet.yonedaEquiv.symm (slimSlice.apex x))
      (slimSlice.ι₀_cylinderMap x) (slimSlice.ι₁_cylinderMap x) =
        SSet.yonedaEquiv.symm x ≫ slimSlice.collapseMap p := by
    rw [SSet.yonedaEquiv_symm_comp, altSlice.yonedaEquiv_symm_eq_lift]
    exact lift_congr rfl rfl
  obtain ⟨N, hN, hNv, hNc⟩ := exists_homotopy_of_relStep hGM _ h₀ h₁ (hM.1.symm.trans h₀)
    (hM.2.symm.trans h₁) rfl rfl
  obtain ⟨H, hH, hHv, hHc⟩ := exists_homotopy_of_relStep hxM _ (slimSlice.ι₀_cylinderMap x)
    (slimSlice.ι₁_cylinderMap x) (hM.1.symm.trans h₀) (hM.2.symm.trans h₁) hx' rfl
  rw [altSlice.lift_forget']
  refine ⟨SSet.yonedaEquiv.symm x, _, H, N, ⟨hH, hHv, hHc.trans ?_⟩, ⟨hN, hNv, hNc.trans ?_⟩, hx⟩
  · rw [reassoc_of% hx]
  · rw [hg]

/-- The map from the slim slice under a diagram in a quasicategory to the fat slice has lifts
relative to boundaries. -/
theorem hasBoundaryLifts_collapseMap [Quasicategory C] (p : K ⟶ C) :
    HasBoundaryLifts (slimSlice.collapseMap p) := by
  intro n a g hg
  obtain ⟨z, m, H, N, ⟨hH, -, hHc⟩, ⟨hN, -, hNc⟩, hz⟩ := exists_lift_collapseMap a g hg
  exact ⟨z, m, H, N, hH, hN, hz, hHc, hNc⟩

/-- The map from the slim slice under a diagram in a quasicategory to the fat slice is an
equivalence of `∞`-categories. -/
theorem isEquivalence_collapseMap [Quasicategory C] (p : K ⟶ C) :
    IsEquivalence (slimSlice.collapseMap p) :=
  (hasBoundaryLifts_collapseMap p).isEquivalence

/-- Every vertex of the fat slice under a diagram in a quasicategory receives an invertible edge
over a degenerate edge from a vertex that comes from the slim slice. -/
theorem exists_edge_collapseMap [Quasicategory C] (h : (altSlice p) _⦋0⦌) :
    ∃ (c : (slimSlice p) _⦋0⦌) (e : SSet.Edge ((slimSlice.collapseMap p).app _ c) h),
      IsEquivalenceEdge_o e ∧
        (altSlice.forget p).app _ e.edge = C.σ 0 ((altSlice.forget p).app _ h) := by
  obtain ⟨z, m, H, N, ⟨hH, hHv, -⟩, ⟨hN, hNv, -⟩, -⟩ := exists_lift_collapseMap (n := 0)
    (Subcomplex.homOfLE boundary_zero.le ≫ Subcomplex.isInitialBot.to _)
    (SSet.yonedaEquiv.symm h) boundary.hom_ext₀
  let b : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 Δ[0])
  have hb : (SSet.yonedaEquiv.symm h).app _ b = h := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hid : (SSet.yonedaEquiv.symm h ≫ altSlice.forget p).app _ (SSet.Edge.id b).edge =
      (SSet.Edge.id ((altSlice.forget p).app _ h)).edge :=
    congrArg SSet.Edge.edge (SSet.Edge.map_id b _)
  have := (altSlice.leftFibrations_forget p).innerFibration
  have := quasicategory_of_innerFibration (altSlice.forget p)
  obtain ⟨r, hr, hrl⟩ := exists_composite_of_degenerate (p := altSlice.forget p)
    (q := (altSlice.forget p).app _ h) (H.track b) (hH b) (N.track b) (hN b)
    (SSet.Edge.id _) ⟨SSet.Edge.InvStruct.invStructId _⟩
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hHv _) _).trans hid)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hNv _) _).trans hid)
  refine ⟨z.app _ b, r.ofEq rfl hb, isEquivalenceEdge_of_edge_eq (e := r) rfl hr, hrl.trans ?_⟩
  rw [SSet.Edge.id_edge, σ_naturality_apply, hb]

/-- A vertex of the slim slice under a diagram in a quasicategory is strongly initial if and only if
its image in the fat slice is. -/
theorem isStronglyInitial_collapseMap_iff [Quasicategory C] (c : (slimSlice p) _⦋0⦌) :
    IsStronglyInitial ((slimSlice.collapseMap p).app _ c) ↔ IsStronglyInitial c :=
  ⟨isStronglyInitial_of_isEquivalence (isEquivalence_collapseMap p),
    slimSlice.isStronglyInitial_collapseMap⟩

/-- A vertex of the fat slice under a diagram in a quasicategory is strongly initial if and only if
it receives an invertible edge over a degenerate edge from the image of a strongly initial vertex of
the slim slice. -/
theorem isStronglyInitial_iff_exists_slimSlice [Quasicategory C] (h : (altSlice p) _⦋0⦌) :
    IsStronglyInitial h ↔ ∃ (c : (slimSlice p) _⦋0⦌)
      (e : SSet.Edge ((slimSlice.collapseMap p).app _ c) h), IsStronglyInitial c ∧
        IsEquivalenceEdge_o e ∧
          (altSlice.forget p).app _ e.edge = C.σ 0 ((altSlice.forget p).app _ h) := by
  have := (altSlice.leftFibrations_forget p).innerFibration
  have := quasicategory_of_innerFibration (altSlice.forget p)
  refine ⟨fun hh ↦ ?_, fun ⟨c, e, hc, ⟨I⟩, _⟩ ↦
    ((isStronglyInitial_collapseMap_iff c).2 hc).of_invStruct I⟩
  obtain ⟨c, e, he, hex⟩ := exists_edge_collapseMap h
  obtain ⟨I⟩ := id he
  exact ⟨c, e, (isStronglyInitial_collapseMap_iff c).1
    (hh.of_invStruct (SSet.Edge.InvStruct.invStructInv I)), he, hex⟩

end ComparisonTheorems.ColimitSlice
