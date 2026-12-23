import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.FusionFieldTheory.Proofs.LaxCoslice.CompleteOver
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Path components in homotopy pullback squares

A homotopy pullback square of Kan complexes has a point over any two points with the same image,
and two of its points whose images lie over a space weakly equivalent to the base are in one
component as soon as their other images agree.

## Main results

* `FusionFieldTheory.exists_filler_of_square`
* `FusionFieldTheory.π₀_mk_eq_of_square_right`, `FusionFieldTheory.π₀_mk_eq_of_square_left`
* `FusionFieldTheory.isWeakEquivalence_of_isPullback_fibration`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {W X Y Z W' X' Y' Z' S : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- A point of the source followed by a map is the image of the point. -/
theorem app_comp_const {K L : SSet.{u}} (h : K ⟶ L) (x : K _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const x ≫ h : Δ[0] ⟶ L) = h.app (op ⦋0⦌) x := by
  rw [SSet.const_comp, SSet.yonedaEquiv_const]

/-- The projection of a homotopy fibre product along a weak equivalence on the left is a weak
equivalence. -/
theorem isWeakEquivalence_hoPullback_snd_of_left {X Y Z : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] {f : X ⟶ Z} (g : Y ⟶ Z) (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (hoPullback.snd f g) := by
  have hM : IsWeakEquivalence (hoPullback.map (f := f) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y)
      (𝟙 Z) (by simp) (by simp)) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hf (isWeakEquivalence_id Y)
      (isWeakEquivalence_id Z) _ _
  have hp : IsWeakEquivalence (hoPullback.snd (𝟙 Z) g) :=
    (isWeakEquivalence_hoPullback_lift_id_left g).of_comp_left
      ((congrArg IsWeakEquivalence (hoPullback.lift_snd (a := g) (b := 𝟙 Y) (f := 𝟙 Z) (g := g)
        (by simp))).mpr (isWeakEquivalence_id Y))
  have e : hoPullback.map (f := f) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) (by simp)
      (by simp) ≫ hoPullback.snd (𝟙 Z) g = hoPullback.snd f g := by
    rw [hoPullback.map_snd, Category.comp_id]
  exact e ▸ hM.comp hp

/-- A pullback of a weakly equivalent Kan fibration is a weak equivalence. -/
theorem isWeakEquivalence_of_isPullback_fibration [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] [Fibration f] (h : IsPullback a b f g) (hf : IsWeakEquivalence f) :
    IsWeakEquivalence b := by
  have := (isWeakEquivalence_hoPullback_lift_of_fibration_fst h).comp
    (isWeakEquivalence_hoPullback_snd_of_left g hf)
  rwa [hoPullback.lift_snd] at this

/-- A point in the component of the image of a point under a Kan fibration lifts to the component
of the point. -/
theorem exists_app_eq_π₀_mk_eq {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] [SSet.KanComplex B]
    (x : E _⦋0⦌) (v : B _⦋0⦌) (h : SSet.π₀.mk (p.app (op ⦋0⦌) x) = SSet.π₀.mk v) :
    ∃ x' : E _⦋0⦌, p.app (op ⦋0⦌) x' = v ∧ SSet.π₀.mk x' = SSet.π₀.mk x := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  have hv : ∀ i : Fin 2, SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫
        (intervalVertex i : Δ[0] ⟶ Δ[1]) := fun i => (SSet.comp_const _ _).symm
  obtain ⟨G, hG, hG₀⟩ := exists_lift_homotopy p 0 (SSet.const x : (Δ[0] : SSet.{u}) ⟶ E)
    (CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (by
      rw [CartesianMonoidalCategory.lift_snd_assoc, hv 0, Category.assoc,
        intervalVertex_zero_comp_edge, SSet.comp_const, SSet.const_comp])
  let g : Δ[1] ⟶ E := CartesianMonoidalCategory.lift
    (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 _) ≫ G
  have hg : ∀ i : Fin 2, intervalVertex i ≫ g = CartesianMonoidalCategory.lift (𝟙 _)
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G := fun i => by
    rw [← Category.assoc]
    refine congrArg (· ≫ G) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
      Category.comp_id, intervalVertex]
  have hs : ∀ (k : Fin 2) (g : Δ[1] ⟶ E), (E.δ k) (SSet.yonedaEquiv g) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ k ≫ g) := fun k g => by
    obtain ⟨z, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨SSet.yonedaEquiv (intervalVertex 1 ≫ g), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hg, Category.assoc, hG,
      CartesianMonoidalCategory.lift_snd_assoc, hv 1, Category.assoc,
      intervalVertex_one_comp_edge, SSet.comp_const, SSet.yonedaEquiv_const]
  · have h₀ : SSet.yonedaEquiv (intervalVertex 0 ≫ g) = x := by
      rw [hg, hG₀, SSet.yonedaEquiv_const]
    refine (SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv g) ?_ ?_)).symm
    · rw [hs 1 g, SSet.stdSimplex.δ_one_eq_const]
      exact h₀
    · rw [hs 0 g, SSet.stdSimplex.δ_zero_eq_const]

variable [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]

/-- If one side of the base is weakly equivalent to it, two points of a homotopy pullback square
lying over that side are in one component when their images on the other side agree. -/
theorem π₀_mk_eq_of_square_right (h : IsHomotopyPullback a b f g) [SSet.KanComplex S] (j : S ⟶ Y)
    (hj : IsWeakEquivalence (j ≫ g)) {w w' : W _⦋0⦌} {y y' : S _⦋0⦌}
    (hy : j.app (op ⦋0⦌) y = b.app (op ⦋0⦌) w) (hy' : j.app (op ⦋0⦌) y' = b.app (op ⦋0⦌) w')
    (hx : a.app (op ⦋0⦌) w = a.app (op ⦋0⦌) w') : SSet.π₀.mk w = SSet.π₀.mk w' := by
  have hN : IsWeakEquivalence (hoPullback.fst f (j ≫ g)) :=
    isWeakEquivalence_hoPullback_fst_of_right f hj
  let N : hoPullback f (j ≫ g) ⟶ hoPullback f g :=
    hoPullback.map (𝟙 X) j (𝟙 Z) (by simp) (by simp)
  have key : ∀ (v : W _⦋0⦌) (z : S _⦋0⦌), j.app (op ⦋0⦌) z = b.app (op ⦋0⦌) v →
      ∃ q : (hoPullback f (j ≫ g)) _⦋0⦌,
        N.app (op ⦋0⦌) q = (hoPullback.lift h.w).app (op ⦋0⦌) v ∧
        (hoPullback.fst f (j ≫ g)).app (op ⦋0⦌) q = a.app (op ⦋0⦌) v := by
    intro v z e
    have e' : (SSet.const z : Δ[0] ⟶ S) ≫ j = SSet.const v ≫ b := by
      rw [SSet.const_comp, SSet.const_comp, e]
    have w₀ : (SSet.const v ≫ a : Δ[0] ⟶ X) ≫ f = SSet.const z ≫ j ≫ g := by
      rw [reassoc_of% e', Category.assoc, h.w]
    refine ⟨SSet.yonedaEquiv (hoPullback.lift w₀), ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, ← app_comp_const, hoPullback.lift_map, hoPullback.comp_lift]
      exact congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ (Category.comp_id _) e')
    · rw [← SSet.yonedaEquiv_comp, hoPullback.lift_fst, app_comp_const]
  obtain ⟨q, hq, hq₁⟩ := key w y hy
  obtain ⟨q', hq', hq₁'⟩ := key w' y' hy'
  have e : SSet.π₀.mk q = SSet.π₀.mk q' :=
    hN.bijective_mapπ₀.1 (congrArg SSet.π₀.mk (hq₁.trans (hx.trans hq₁'.symm)))
  refine h.isWeakEquivalence_lift.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hq, ← hq', ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, e]

/-- If one side of the base is weakly equivalent to it, two points of a homotopy pullback square
lying over that side are in one component when their images on the other side agree, the first
side. -/
theorem π₀_mk_eq_of_square_left (h : IsHomotopyPullback a b f g) [SSet.KanComplex S] (j : S ⟶ X)
    (hj : IsWeakEquivalence (j ≫ f)) {w w' : W _⦋0⦌} {x x' : S _⦋0⦌}
    (hx : j.app (op ⦋0⦌) x = a.app (op ⦋0⦌) w) (hx' : j.app (op ⦋0⦌) x' = a.app (op ⦋0⦌) w')
    (hy : b.app (op ⦋0⦌) w = b.app (op ⦋0⦌) w') : SSet.π₀.mk w = SSet.π₀.mk w' := by
  have hN : IsWeakEquivalence (hoPullback.snd (j ≫ f) g) :=
    isWeakEquivalence_hoPullback_snd_of_left g hj
  let N : hoPullback (j ≫ f) g ⟶ hoPullback f g :=
    hoPullback.map j (𝟙 Y) (𝟙 Z) (by simp) (by simp)
  have key : ∀ (v : W _⦋0⦌) (z : S _⦋0⦌), j.app (op ⦋0⦌) z = a.app (op ⦋0⦌) v →
      ∃ q : (hoPullback (j ≫ f) g) _⦋0⦌,
        N.app (op ⦋0⦌) q = (hoPullback.lift h.w).app (op ⦋0⦌) v ∧
        (hoPullback.snd (j ≫ f) g).app (op ⦋0⦌) q = b.app (op ⦋0⦌) v := by
    intro v z e
    have e' : (SSet.const z : Δ[0] ⟶ S) ≫ j = SSet.const v ≫ a := by
      rw [SSet.const_comp, SSet.const_comp, e]
    have w₀ : (SSet.const z : Δ[0] ⟶ S) ≫ j ≫ f = (SSet.const v ≫ b) ≫ g := by
      rw [reassoc_of% e', Category.assoc, h.w]
    refine ⟨SSet.yonedaEquiv (hoPullback.lift w₀), ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, ← app_comp_const, hoPullback.lift_map, hoPullback.comp_lift]
      exact congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ e' (Category.comp_id _))
    · rw [← SSet.yonedaEquiv_comp, hoPullback.lift_snd, app_comp_const]
  obtain ⟨q, hq, hq₁⟩ := key w x hx
  obtain ⟨q', hq', hq₁'⟩ := key w' x' hx'
  have e : SSet.π₀.mk q = SSet.π₀.mk q' :=
    hN.bijective_mapπ₀.1 (congrArg SSet.π₀.mk (hq₁.trans (hy.trans hq₁'.symm)))
  refine h.isWeakEquivalence_lift.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hq, ← hq', ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, e]

/-- A homotopy pullback square has a point over two points with the same image, and its image in
a second square is in the component of any point there over the images of the two points. -/
theorem exists_filler_of_square (h : IsHomotopyPullback a b f g) [SSet.KanComplex X']
    [SSet.KanComplex Y'] [SSet.KanComplex Z'] (h' : IsHomotopyPullback a' b' f' g')
    (mW : W ⟶ W') (mX : X ⟶ X') (mY : Y ⟶ Y') (mZ : Z ⟶ Z') (ha : a ≫ mX = mW ≫ a')
    (hb : b ≫ mY = mW ≫ b') (hf : f ≫ mZ = mX ≫ f') (hg : g ≫ mZ = mY ≫ g')
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (hxy : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) {s : W' _⦋0⦌}
    (hsx : a'.app (op ⦋0⦌) s = mX.app (op ⦋0⦌) x) (hsy : b'.app (op ⦋0⦌) s = mY.app (op ⦋0⦌) y) :
    ∃ w : W _⦋0⦌, SSet.π₀.mk (a.app (op ⦋0⦌) w) = SSet.π₀.mk x ∧
      SSet.π₀.mk (b.app (op ⦋0⦌) w) = SSet.π₀.mk y ∧
      SSet.π₀.mk (mW.app (op ⦋0⦌) w) = SSet.π₀.mk s := by
  have w₀ : (SSet.const x : Δ[0] ⟶ X) ≫ f = SSet.const y ≫ g := by
    rw [SSet.const_comp, SSet.const_comp, hxy]
  let v := SSet.yonedaEquiv (hoPullback.lift w₀)
  obtain ⟨c, hc⟩ := h.isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨w, ?_, ?_, ?_⟩
  · have := congrArg (SSet.mapπ₀ (hoPullback.fst f g)) hc
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hoPullback.lift_fst] at this
    simpa only [v, ← SSet.yonedaEquiv_comp, hoPullback.lift_fst, SSet.yonedaEquiv_const] using this
  · have := congrArg (SSet.mapπ₀ (hoPullback.snd f g)) hc
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hoPullback.lift_snd] at this
    simpa only [v, ← SSet.yonedaEquiv_comp, hoPullback.lift_snd, SSet.yonedaEquiv_const] using this
  · refine h'.isWeakEquivalence_lift.bijective_mapπ₀.1 ?_
    let M : hoPullback f g ⟶ hoPullback f' g' := hoPullback.map mX mY mZ hf hg
    have hM := congrArg (SSet.mapπ₀ M) hc
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply] at hM
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply]
    have e₁ : hoPullback.lift h.w ≫ M = mW ≫ hoPullback.lift h'.w := by
      rw [hoPullback.lift_map, hoPullback.comp_lift]
      exact hoPullback.lift_congr _ ha hb
    have e₂ : hoPullback.lift w₀ ≫ M = SSet.const s ≫ hoPullback.lift h'.w := by
      rw [hoPullback.lift_map, hoPullback.comp_lift]
      refine hoPullback.lift_congr _ ?_ ?_ <;> rw [SSet.const_comp, SSet.const_comp]
      · rw [hsx]
      · rw [hsy]
    rw [← e₁]
    refine hM.trans (congrArg SSet.π₀.mk ?_)
    rw [← SSet.yonedaEquiv_comp, e₂, app_comp_const]

end FusionFieldTheory
