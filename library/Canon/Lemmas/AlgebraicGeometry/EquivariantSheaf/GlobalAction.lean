/-
Multiplication by a function on every open.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Basic
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Syzygies
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistPullback

/-!
# Multiplication by a function on every open

A function of weight `m` given on every open and kept by restriction acts on every module as a
natural map from its twist by `m`, which commutes with the twist.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.globalMulHom`, `mulTwist`
* `AlgebraicGeometry.GradedRingDiagram.mulTwist_twist`
* `AlgebraicGeometry.GradedRingDiagram.exists_map_globalMulHom_eq`
-/

open CategoryTheory CategoryTheory.Linear DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {W : GradedRingDiagram P} {m : ℤ} (e : ∀ U, W.ring U)
  (he : ∀ U, e U ∈ W.piece U m) (hres : ∀ {U V : P} (h : U ≤ V), W.res h (e U) = e V)

/-- Multiplication by `e`, to an open and weight. -/
def globalMulHom (B : W.Site) : (Site.shiftWeight m).obj B ⟶ B :=
  Site.homMk (le_refl B.pos)
    (show e B.pos ∈ W.piece B.pos (B.wt - (B.wt - m)) by rw [sub_sub_cancel]; exact he _)

theorem globalMulHom_coe (B : W.Site) : (globalMulHom e he B).1 = e B.pos := rfl

include hres in
theorem shiftWeight_map_globalMulHom {B B' : W.Site} (g : B ⟶ B') :
    (Site.shiftWeight m).map g ≫ globalMulHom e he B' = globalMulHom e he B ≫ g := by
  apply Subtype.ext
  by_cases h : B.pos ≤ B'.pos
  · refine (Site.comp_coe_eq ((Site.shiftWeight m).map g) (globalMulHom e he B')
        (le_refl B'.pos)).trans
      (Eq.trans ?_ (Site.comp_coe_eq (globalMulHom e he B) g h).symm)
    rw [Site.shiftWeight_map_val, globalMulHom_coe, globalMulHom_coe]
    exact (congrArg (· * e B'.pos) (W.res_self B'.pos g.1)).trans
      ((mul_comm g.1 (e B'.pos)).trans (congrArg (· * g.1) (hres h).symm))
  · have hg : g = 0 := Subtype.ext (g.2.2 h)
    rw [hg, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]

/-- **Multiplication by `e`.** -/
def mulTwist : W.twist m ⟶ 𝟭 W.Modules where
  app M := ObjectProperty.homMk
    { app := fun B => M.obj.map (globalMulHom e he B)
      naturality := fun B B' f => by
        show M.obj.map ((Site.shiftWeight m).map f) ≫ M.obj.map (globalMulHom e he B') =
          M.obj.map (globalMulHom e he B) ≫ M.obj.map f
        rw [← M.obj.map_comp, ← M.obj.map_comp, shiftWeight_map_globalMulHom e he hres] }
  naturality _ _ φ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    (φ.hom.naturality (globalMulHom e he B)).symm

/-- Multiplication by `e` on a twisted module is the twist of multiplication by `e`. -/
theorem mulTwist_twist (M : W.Modules) :
    (mulTwist e he hres).app ((W.twist m).obj M) = (W.twist m).map ((mulTwist e he hres).app M) :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B => congrArg M.obj.map
    (Subtype.ext (Site.shiftWeight_map_val m (globalMulHom e he B)))

open scoped Classical in
include he in
/-- Multiplication by `e` on one weight. -/
theorem component_smul (M : W.Modules) (B : W.Site) (z : Tot M B.pos) :
    DirectSum.component ℂ ℤ (fun d => M.obj.obj (⟨B.pos, d⟩ : W.Site)) B.wt (e B.pos • z) =
      M.obj.map (globalMulHom e he B) (DirectSum.component ℂ ℤ
        (fun d => M.obj.obj (⟨B.pos, d⟩ : W.Site)) (B.wt - m) z) := by
  induction z using DirectSum.induction_on with
  | zero => exact (congrArg _ (smul_zero _)).trans ((map_zero _).trans
      ((congrArg _ (map_zero _)).trans (map_zero (M.obj.map (globalMulHom e he B)).hom)).symm)
  | add x y hx hy => exact (congrArg _ (smul_add _ _ _)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans ((congrArg _ (map_add _ _ _)).trans
        (map_add (M.obj.map (globalMulHom e he B)).hom _ _)).symm))
  | of d y =>
    show DirectSum.component ℂ ℤ _ B.wt (e B.pos • totOf M B.pos d y) = _
    rw [smul_totOf (show d + m = d + m from rfl) (he B.pos) y]
    by_cases hd : d + m = B.wt
    · obtain rfl : d = B.wt - m := by omega
      refine Eq.trans ?_ (congrArg (M.obj.map (globalMulHom e he B))
        (DirectSum.component.lof_self ℂ (M := fun d => M.obj.obj (⟨B.pos, d⟩ : W.Site))
          (B.wt - m) y)).symm
      obtain ⟨U, k⟩ := B
      have h := totOf_map_eq (M := M) (U := U) (show k - m + m = k by omega) y
        (Site.homMk (le_refl U) (show e U ∈ W.piece U (k - m + m - (k - m)) by
          rw [add_sub_cancel_left]; exact he U) :
          (⟨U, k - m⟩ : W.Site) ⟶ ⟨U, k - m + m⟩)
        (globalMulHom e he ⟨U, k⟩) rfl
      refine (congrArg (DirectSum.component ℂ ℤ _ k) h).trans ?_
      exact DirectSum.component.lof_self ℂ k _
    · refine Eq.trans (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hd)) ?_
      refine Eq.trans (map_zero (M.obj.map (globalMulHom e he B)).hom).symm
        (congrArg (M.obj.map (globalMulHom e he B)) ?_).symm
      exact DirectSum.of_eq_of_ne _ _ _ (show B.wt - m ≠ d by omega)

open scoped Classical in
include he in
/-- If on the sums of weights `e` kills only its multiples, so it does in every weight. -/
theorem exists_map_globalMulHom_eq {M : W.Modules}
    (h : ∀ U (z : Tot M U), e U • z = 0 → ∃ z', e U • z' = z) (B : W.Site)
    (x : M.obj.obj ((Site.shiftWeight m).obj B)) (hx : M.obj.map (globalMulHom e he B) x = 0) :
    ∃ y, M.obj.map (globalMulHom e he ((Site.shiftWeight m).obj B)) y = x := by
  have h0 : e B.pos • totOf M B.pos (B.wt - m) x = 0 := by
    rw [smul_totOf (show B.wt - m + m = B.wt by omega) (he B.pos) x]
    exact (congrArg (totOf M B.pos B.wt) hx).trans (map_zero _)
  obtain ⟨z', hz⟩ := h _ _ h0
  refine ⟨DirectSum.component ℂ ℤ (fun d => M.obj.obj (⟨B.pos, d⟩ : W.Site)) (B.wt - m - m) z', ?_⟩
  refine (component_smul e he M ((Site.shiftWeight m).obj B) z').symm.trans ?_
  exact (congrArg (DirectSum.component ℂ ℤ _ (B.wt - m)) hz).trans
    (DirectSum.component.lof_self ℂ (M := fun d => M.obj.obj (⟨B.pos, d⟩ : W.Site))
      (B.wt - m) x)

end AlgebraicGeometry.GradedRingDiagram

end
