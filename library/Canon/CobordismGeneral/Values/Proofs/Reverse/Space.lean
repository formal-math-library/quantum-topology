import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.HigherCat.CompleteSegalSpace
import Canon.Lemmas.HigherCat.InvertibleComponent
import Mathlib.AlgebraicTopology.SimplicialObject.Op

/-!
# Simplicial spaces read backwards

A simplicial space read backwards has the same levels, and its homotopy category is the opposite
one: arrows are turned around, identities stay and composition changes its order.  So the Segal
condition and completeness are kept.

## Main definitions and results

* `CobordismGeneral.Values.revSpace`: simplicial spaces read backwards.
* `CobordismGeneral.Values.backArrow`: arrows of the homotopy category, turned around.
* `CobordismGeneral.Values.isSegalSpace_revSpace`, `isCompleteSegalSpace_revSpace`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge CobordismLow.DimensionTwo

namespace CobordismGeneral.Values

/-- Simplicial spaces read backwards: Mathlib's `SimplicialObject.opFunctor` at simplicial sets,
reducible, so that the levels of a space read backwards are those of the space. -/
abbrev revSpace : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj SimplexCategory.rev.op

/-- Reading backwards is Mathlib's covariant involution of simplicial objects. -/
theorem revSpace_eq_opFunctor :
    revSpace.{u} = (SimplicialObject.opFunctor : SimplicialObject SSet.{u} ⥤ _) :=
  rfl

variable {Z Z' : SimplicialObject SSet.{u}}

/-- A Segal space read backwards is a Segal space. -/
theorem isSegalSpace_revSpace (h : IsSegalSpace Z) : IsSegalSpace (revSpace.obj Z) :=
  DualPart.isSegalSpace_reverseFirst_column (Y := Z ⋙ Functor.const SimplexCategoryᵒᵖ)
    (fun _ ↦ h) (op ⦋0⦌)

/-- Reading backwards twice changes nothing. -/
def revRev (Z : SimplicialObject SSet.{u}) : revSpace.obj (revSpace.obj Z) ⟶ Z where
  app n := 𝟙 (Z.obj n)
  naturality n n' θ := by
    change Z.map (SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop)).op ≫ 𝟙 _ = 𝟙 _ ≫ Z.map θ
    simp

/-- `revRev` is Mathlib's identification of the square of the involution with the identity. -/
theorem revRev_eq (Z : SimplicialObject SSet.{u}) :
    revRev Z = SimplicialObject.opFunctorCompOpFunctorIso.hom.app Z := by
  ext n : 2
  exact (SimplicialObject.opFunctorCompOpFunctorIso_hom_app_app Z n).symm ▸ rfl

theorem rev_map_const_zero :
    SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
  decide

theorem rev_map_const_one :
    SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
  decide

/-- The degenerate arrows of a simplicial space read backwards are those of the space. -/
theorem revSpace_σ (Z : SimplicialObject SSet.{u}) : (revSpace.obj Z).σ (0 : Fin 1) = Z.σ 0 :=
  congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ Z.map θ.op) (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A space of arrows, with source and target exchanged. -/
noncomputable def backHom (Z : SimplicialObject SSet.{u}) (x y : (Z _⦋0⦌) _⦋0⦌) :
    mapSpace Z x y ⟶ mapSpace (revSpace.obj Z) y x :=
  hoPullback.map (𝟙 _) (𝟙 _) (lift (snd _ _) (fst _ _))
    (by
      change lift (Z.map _) (Z.map _) ≫ _ = 𝟙 _ ≫ lift (Z.map (SimplexCategory.rev.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) (Z.map (SimplexCategory.rev.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op)
      rw [rev_map_const_zero, rev_map_const_one]
      ext : 1 <;> simp)
    (by ext : 1 <;> simp)

/-- An arrow of the homotopy category, turned around. -/
noncomputable def backArrow (u : HoArrow Z) : HoArrow (revSpace.obj Z) :=
  ⟨u.tgt, u.src, SSet.mapπ₀ (backHom Z u.src u.tgt) u.2.2⟩

/-- The arrow of an edge turned around. -/
theorem backArrow_ofEdge (e : (Z _⦋1⦌) _⦋0⦌) :
    backArrow (HoArrow.ofEdge e) = HoArrow.ofEdge (X := revSpace.obj Z) e := by
  refine Eq.trans ?_ (HoArrow.mk_point_eq_ofEdge (X := revSpace.obj Z) e
    (x := edgeTarget Z e) (y := edgeSource Z e)
    (congrArg (fun θ ↦ (Z.map (Quiver.Hom.op θ)).app (op ⦋0⦌) e) rev_map_const_zero)
    (congrArg (fun θ ↦ (Z.map (Quiver.Hom.op θ)).app (op ⦋0⦌) e) rev_map_const_one))
  refine congrArg (fun k ↦ (⟨_, _, k⟩ : HoArrow (revSpace.obj Z))) ?_
  refine (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)
  exact congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (Category.comp_id _) (Category.comp_id _)))

/-- An identity turned around is an identity. -/
theorem backArrow_id (x : (Z _⦋0⦌) _⦋0⦌) :
    backArrow (HoArrow.id x) = (HoArrow.id x : HoArrow (revSpace.obj Z)) :=
  (congrArg backArrow (HoArrow.id_eq_ofEdge x)).trans ((backArrow_ofEdge _).trans
    ((congrArg (fun f ↦ HoArrow.ofEdge (X := revSpace.obj Z) (f.app (op ⦋0⦌) x))
      (revSpace_σ Z).symm).trans (HoArrow.id_eq_ofEdge (X := revSpace.obj Z) x).symm))

/-- A composition witness read backwards. -/
noncomputable def backTriangle (Z : SimplicialObject SSet.{u}) (x y z : (Z _⦋0⦌) _⦋0⦌) :
    compSpace Z x y z ⟶ compSpace (revSpace.obj Z) z y x :=
  hoPullback.map (𝟙 _) (𝟙 _) (lift (snd _ _ ≫ snd _ _) (lift (snd _ _ ≫ fst _ _) (fst _ _)))
    (by
      change lift (Z.map _) (lift (Z.map _) (Z.map _)) ≫ _ = 𝟙 _ ≫ lift
        (Z.map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)).op)
        (lift (Z.map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).op)
          (Z.map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)).op))
      rw [show SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 by decide,
        show SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 by decide,
        show SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) =
          SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 by decide]
      ext : 1
      · simp
      · ext : 1 <;> simp)
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)

/-- The faces of a simplicial space read backwards. -/
theorem revSpace_δ (Z : SimplicialObject SSet.{u}) {n : ℕ} (i : Fin (n + 2)) :
    (revSpace.obj Z).δ i = Z.δ i.rev :=
  congrArg (fun θ : ⦋n⦌ ⟶ ⦋n + 1⦌ ↦ Z.map θ.op) (SimplexCategory.rev_map_δ i)

private theorem second_backHom (x y z : (Z _⦋0⦌) _⦋0⦌) :
    compSpace.second Z x y z ≫ backHom Z y z =
      backTriangle Z x y z ≫ compSpace.first (revSpace.obj Z) z y x := by
  refine (hoPullback.map_comp ..).trans ((hoPullback.map_congr _ _ ?_ rfl ?_).trans
    (hoPullback.map_comp ..).symm)
  · exact (Category.comp_id _).trans
      ((congrArg Z.δ (by decide : (0 : Fin 3) = Fin.rev 2)).trans
        ((revSpace_δ Z 2).symm.trans (Category.id_comp _).symm))
  · ext : 1 <;> simp

private theorem first_backHom (x y z : (Z _⦋0⦌) _⦋0⦌) :
    compSpace.first Z x y z ≫ backHom Z x y =
      backTriangle Z x y z ≫ compSpace.second (revSpace.obj Z) z y x := by
  refine (hoPullback.map_comp ..).trans ((hoPullback.map_congr _ _ ?_ rfl ?_).trans
    (hoPullback.map_comp ..).symm)
  · exact (Category.comp_id _).trans
      ((congrArg Z.δ (by decide : (2 : Fin 3) = Fin.rev 0)).trans
        ((revSpace_δ Z 0).symm.trans (Category.id_comp _).symm))
  · ext : 1 <;> simp

private theorem composite_backHom (x y z : (Z _⦋0⦌) _⦋0⦌) :
    compSpace.composite Z x y z ≫ backHom Z x z =
      backTriangle Z x y z ≫ compSpace.composite (revSpace.obj Z) z y x := by
  refine (hoPullback.map_comp ..).trans ((hoPullback.map_congr _ _ ?_ rfl ?_).trans
    (hoPullback.map_comp ..).symm)
  · exact (Category.comp_id _).trans
      ((congrArg Z.δ (by decide : (1 : Fin 3) = Fin.rev 1)).trans
        ((revSpace_δ Z 1).symm.trans (Category.id_comp _).symm))
  · ext : 1 <;> simp

/-- Composition is turned around with the arrows. -/
theorem isComposite_backArrow {u v w : HoArrow Z} (h : HoArrow.IsComposite u v w) :
    HoArrow.IsComposite (backArrow v) (backArrow u) (backArrow w) := by
  obtain ⟨x, y, z, a, b, c, ⟨t, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h
  refine ⟨z, y, x, _, _, _, ⟨(backTriangle Z x y z).app (op ⦋0⦌) t, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · exact congrArg (fun k ↦ (⟨z, y, k⟩ : HoArrow (revSpace.obj Z)))
      ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
        (congrArg (fun φ ↦ φ.app (op ⦋0⦌) t) (second_backHom x y z))))
  · exact congrArg (fun k ↦ (⟨y, x, k⟩ : HoArrow (revSpace.obj Z)))
      ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
        (congrArg (fun φ ↦ φ.app (op ⦋0⦌) t) (first_backHom x y z))))
  · exact congrArg (fun k ↦ (⟨z, x, k⟩ : HoArrow (revSpace.obj Z)))
      ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
        (congrArg (fun φ ↦ φ.app (op ⦋0⦌) t) (composite_backHom x y z))))

private theorem map_backHom (φ : Z ⟶ Z') (x y : (Z _⦋0⦌) _⦋0⦌) :
    mapSpace.map φ x y ≫ backHom Z' _ _ =
      backHom Z x y ≫ mapSpace.map (revSpace.map φ) y x := by
  refine (hoPullback.map_comp ..).trans ((hoPullback.map_congr _ _ ?_ rfl ?_).trans
    (hoPullback.map_comp ..).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · ext : 1 <;> simp

/-- Turning around commutes with maps. -/
theorem backArrow_map (φ : Z ⟶ Z') (u : HoArrow Z) :
    backArrow (u.map φ) = (backArrow u).map (revSpace.map φ) := by
  obtain ⟨x, y, k⟩ := u
  obtain ⟨k, rfl⟩ := SSet.π₀.mk_surjective k
  refine congrArg (fun k ↦ (⟨_, _, k⟩ : HoArrow (revSpace.obj Z'))) ?_
  simp only [HoArrow.map, HoArrow.src, HoArrow.tgt, backArrow, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk (congrArg (fun f ↦ f.app (op ⦋0⦌) k) (map_backHom φ x y))

/-- An invertible arrow turned around is invertible. -/
theorem isIso_backArrow {u : HoArrow Z} (h : u.IsIso) : (backArrow u).IsIso := by
  obtain ⟨⟨v, hv⟩, v', hv'⟩ := h
  exact ⟨⟨backArrow v', backArrow_id u.tgt ▸ isComposite_backArrow hv'⟩,
    backArrow v, backArrow_id u.src ▸ isComposite_backArrow hv⟩

/-- The same arrows are invertible in a simplicial space read backwards. -/
theorem isInvertible_revSpace_iff (e : (Z _⦋1⦌) _⦋0⦌) :
    IsInvertible (revSpace.obj Z) e ↔ IsInvertible Z e := by
  have h : ∀ {Z : SimplicialObject SSet.{u}} {e : (Z _⦋1⦌) _⦋0⦌}, IsInvertible Z e →
      IsInvertible (revSpace.obj Z) e := fun he ↦ (HoArrow.isIso_ofEdge_iff _).1
    (backArrow_ofEdge _ ▸ isIso_backArrow ((HoArrow.isIso_ofEdge_iff _).2 he))
  exact ⟨fun he ↦ (h he).map (revRev Z), h⟩

private theorem isWeakEquivalence_lift_congr {K L : SSet.{u}} {S T : L.Subcomplex} {f g : K ⟶ L}
    (hS : SSet.Subcomplex.range f ≤ S) (hT : SSet.Subcomplex.range g ≤ T) (e : S = T) (e' : f = g)
    (h : IsWeakEquivalence (SSet.Subcomplex.lift f hS)) :
    IsWeakEquivalence (SSet.Subcomplex.lift g hT) := by
  subst e e'
  exact h

/-- **A complete Segal space read backwards is complete.** -/
theorem isCompleteSegalSpace_revSpace (h : IsCompleteSegalSpace Z) :
    IsCompleteSegalSpace (revSpace.obj Z) :=
  ⟨isSegalSpace_revSpace h.1, isWeakEquivalence_lift_congr (K := Z _⦋0⦌) (L := Z _⦋1⦌)
    (f := Z.σ 0) (g := (revSpace.obj Z).σ 0) _ (range_σ_zero_le_invSpace (revSpace.obj Z))
    (S := invSpace Z) (T := invSpace (revSpace.obj Z))
    (Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦
      (forall_congr' fun _ ↦ isInvertible_revSpace_iff _).symm))
    (revSpace_σ Z).symm h.2⟩

end CobordismGeneral.Values
