/-
Marked factorization homology balances its coefficients.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesTurns
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Marked
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ElementLoops
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSiteLoop
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTurns

/-!
# Balancing is forced

When marked factorization homology has the coefficients `(A, θ)` and `(M, E)` and sends the full
turn of the marked disc to `φ`, then `φ_{m ⊙ a} = E_{m,a} ∘ (φ_m ⊙ θ_a⁻¹)`: turning the marked disc
with a disc glued beside the mark turns both discs and carries the second once round the mark.

* `FactorizationHomology.Bridge.move_markLoop`, `move_discLoop`, `move_besideLoop`: the full turns
  on values.
* `FactorizationHomology.IsMarkedFactorizationHomologyOf.isBalancedBy`: the theorem.
* `FactorizationHomology.exists_isMarkedFactorizationHomologyOf_iff`: marked factorization homology
  exists exactly for balanced coefficients.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam
open scoped MonoidalRightAction

noncomputable section

namespace FactorizationHomology

namespace Bridge

open MarkedPointSurface DiskFunctor DiskFunctor.Elements FactorizationHomology.Surface

section Cells

variable {k : Type w} [CommRing k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}

theorem forgetFam_markLoop_symm (t : unitInterval) :
    forgetFam.map (markLoop.{w}.symm t).1 ≍ Mfld2Op.centreTurn.{w + 1} (1 - t) :=
  heq_of_eq rfl

/-- The clockwise turn of the marked plane reads as `φ`. -/
theorem tri_markLoop {M : Pr.{w, w, w + 1} k} {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier}
    (h : SendsTurnTo 𝔾 M φ) :
    (markedData 𝔾).tri (partTriangle (X := markedPlaneObj) (Y := markedPlaneObj)
        (Z := markedPlaneObj) (𝟙 _) (𝟙 _) (markLoop.symm.cast rfl (Category.comp_id _))) =
      ⟨_, _, _, 𝟙 (single M), 𝟙 (single M), 𝟙 (single M),
        twistCell M φ ≫ eqToHom (Category.comp_id _).symm⟩ := by
  obtain ⟨x, ⟨γ, hγ, hx⟩, hT⟩ := h
  exact tri_of_lift_homotopy (A := markedPlaneObj) (C := markedPlaneObj) isFirstMarked_one
    isFirstMarked_one forgetFam_obj_one forgetFam_obj_one markLoop.symm
    (fun t => (forgetFam_markLoop_symm t).trans (heq_of_eq (hγ t).symm)) hx hT

/-- The anticlockwise turn of a plane without mark reads as `θ`. -/
theorem tri_discLoop {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (h : IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ Mkd2Op.unmarked ≫ 𝔾) A θ) :
    (markedData 𝔾).tri (partTriangle (X := planeObj) (Y := planeObj)
        (Z := planeObj) (𝟙 _) (𝟙 _) (discLoop.cast rfl (Category.comp_id _))) =
      ⟨_, _, _, 𝟙 (single A), 𝟙 (single A), 𝟙 (single A),
        twistCell A θ ≫ eqToHom (Category.comp_id _).symm⟩ := by
  refine CellMap.tri_eq_of_app_triangle 𝔾 _ _ _ _ (Eq.trans ?_ (h.2.2.1.trans
    (congrArg (fun q => PrOp.triangle (𝟙 (single A)) (𝟙 (single A)) q) ?_)))
  · refine congrArg (fun z => 𝔾.app (op ⦋2⦌) z) (Subtype.ext ?_)
    refine Eq.trans ?_ (OperadicNerve.nerveMap_triangle continuous_unmarkedFunctor_map _ _ _).symm
    refine OperadicNerve.triangle_congr ?_ ?_ ?_
    · exact (unmarkedFamFunctor.map_id _).symm.trans
        (congrArg unmarkedFamFunctor.map HalfPlane.rotationIsotopy_one.symm)
    · exact (unmarkedFamFunctor.map_id _).symm.trans
        (congrArg unmarkedFamFunctor.map (Disk2Op.PlanesEmbedding.toHom_refl 1).symm)
    · exact fun t => Subtype.ext (funext fun i => by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl)
  · exact (Category.comp_id _).symm.trans (congrArg (twistCell A θ ≫ ·) (eqToHom_refl _ rfl).symm)

theorem cellApp_twistCell {M : Pr.{w, w, w + 1} k} (φ : 𝟭 M.carrier ≅ 𝟭 M.carrier)
    (m : M.carrier) :
    cellApp (twistCell M φ) ((singleIn M).obj m) = (singleIn M).map (φ.hom.app m) := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- A loop at an identity read as a cell, on given products. -/
theorem cellApp_cast_id {X X₀ : PrOp.Fam.{w} k} {i : X ⟶ X} (hi : i = 𝟙 X) {p : i ⟶ i}
    {p' : i ⟶ i ≫ i} (hii : i = i ≫ i) (hp : p' = p ≫ eqToHom hii) {p₀ : 𝟙 X₀ ⟶ 𝟙 X₀}
    (hT : (⟨X, X, X, i, i, i, p'⟩ : Tri k) =
      ⟨X₀, X₀, X₀, 𝟙 X₀, 𝟙 X₀, 𝟙 X₀, p₀ ≫ eqToHom (Category.comp_id _).symm⟩) (hX : X = X₀)
    (hF : Hom.functor i = 𝟭 X.total) (c : X₀.total) (ζ : c ⟶ c) (hζ : cellApp p₀ c = ζ) :
    cellApp p ((totalCast hX.symm).obj c) ≫ (eqToIso hF).hom.app _ =
      (eqToIso hF).hom.app _ ≫ (totalCast hX.symm).map ζ := by
  subst hX hi hζ
  obtain ⟨-, hc⟩ : True ∧ HEq p' (p₀ ≫ eqToHom (Category.comp_id (𝟙 X)).symm) := by
    simpa using hT
  obtain rfl : p = p₀ := (cancel_mono (eqToHom hii)).1 (hp.symm.trans (eq_of_heq hc))
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A loop at an identity that reads as a cell acts, run backwards, as that cell. -/
theorem move_id_of_tri {X : {_X : coveringClass.{w + 1}.Wide // True}} (γ : Path (𝟙 X.1) (𝟙 X.1))
    {X₀ : PrOp.Fam.{w} k} {p₀ : 𝟙 X₀ ⟶ 𝟙 X₀}
    (hT : (markedData 𝔾).tri (partTriangle (X := X) (Y := X) (Z := X) (𝟙 _) (𝟙 _)
        (γ.cast rfl (Category.comp_id _))) =
      ⟨X₀, X₀, X₀, 𝟙 X₀, 𝟙 X₀, 𝟙 X₀, p₀ ≫ eqToHom (Category.comp_id _).symm⟩)
    (hX : readObj (markedData 𝔾) X = X₀) (c : X₀.total) (ζ : c ⟶ c) (hζ : cellApp p₀ c = ζ) :
    Elements.move (𝟙 (⟨X, (totalCast hX.symm).obj c⟩ : (markedReading 𝔾).Elements)) γ.symm =
      Elements.lift ((totalCast hX.symm).map ζ) := by
  refine congrArg (Elements.Hom.mk (F := markedReading 𝔾) (X := ⟨X, (totalCast hX.symm).obj c⟩)
    (Y := ⟨X, (totalCast hX.symm).obj c⟩) (𝟙 X.1)) ?_
  rw [Path.symm_symm]
  exact cellApp_cast_id (readHom_id _) (readHom_comp_id (markedData 𝔾) (𝟙 X.1)).symm
    ((readCell_eq (markedData 𝔾) (X := X) (Y := X) (Z := X) (Category.comp_id (𝟙 X.1)) _ γ
      (Path.Homotopic.refl _)).trans (congrArg (_ ≫ ·) (readCell_id_right (markedData 𝔾) (X := X)
        (Y := X) (𝟙 X.1) _ (fun _ => (Category.comp_id _).symm) _))) hT hX _ c ζ hζ

end Cells

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
  (hM : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E)

/-- The glued disc beside the marked plane, on values. -/
abbrev gluedMor (m : M.carrier) (a : A.carrier) :
    (⟨markedPlaneDisk, (pointPairIn hM).obj (m, a)⟩ : (markedReading 𝔾).Elements) ⟶
      ⟨markedPlaneObj, (pointIn hM).obj (m ⊙ᵣ a)⟩ :=
  Elements.move (pointAttachMor hM m a) dotPath.symm

/-- The glued disc is natural in the values. -/
theorem lift_gluedMor {m m' : M.carrier} {a a' : A.carrier} (f : m ⟶ m') (g : a ⟶ a') :
    Elements.lift ((pointPairIn hM).map (show (m, a) ⟶ (m', a') from (f, g))) ≫ gluedMor hM m' a' =
      gluedMor hM m a ≫ Elements.lift ((pointIn hM).map (f ⊙ᵣₘ g)) := by
  refine (comp_move _ _ _).trans ((move_ext ?_ _ _ fun t => ?_).trans (move_comp _ _ _).symm)
  · rw [MonoidalRightAction.actionHom_def]
    exact lift_familyMor (pointAttachIso hM) (show (m, a) ⟶ (m', a') from (f, g))
  · exact (pathPrecomp_apply _ _ _ _ _ t).trans ((Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (pathPostcomp_apply _ _ _ _ _ t).symm))

/-- The glued disc carried once round anticlockwise is the glued disc after `E`. -/
theorem move_gluedMor (m : M.carrier) (a : A.carrier) :
    Elements.move (gluedMor hM m a) ((turnLoop attachSector).map continuous_glueDiscIn) =
      gluedMor hM m a ≫ Elements.lift ((pointIn hM).map (E.aut m a).hom) := by
  have h : Elements.move (pointAttachMor hM m a) dotLoopPath =
      pointAttachMor hM m a ≫ Elements.lift ((pointIn hM).map (E.aut m a).hom) := by
    conv_rhs => rw [← point_loop_eq hM m a]
    rw [Category.assoc, lift_comp_lift, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, lift_id, Category.comp_id]
  exact move_carried (pointAttachMor hM m a) dotPath _ h

variable {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier}

/-- The marked plane turned once round anticlockwise acts by `φ`. -/
theorem move_markLoop (hφ : SendsTurnTo 𝔾 M φ) (m : M.carrier) :
    Elements.move (𝟙 (⟨markedPlaneObj, (pointIn hM).obj m⟩ : (markedReading 𝔾).Elements))
        markLoop = Elements.lift ((pointIn hM).map (φ.hom.app m)) := by
  have h := move_id_of_tri (X := markedPlaneObj) (X₀ := single M) (p₀ := twistCell M φ)
    markLoop.symm (tri_markLoop hφ) (readObj_markedPlane hM) ((singleIn M).obj m)
    ((singleIn M).map (φ.hom.app m)) (cellApp_twistCell φ m)
  rw [Path.symm_symm] at h
  exact h

/-- A plane without mark turned once round anticlockwise acts by `θ⁻¹`. -/
theorem move_discLoop
    (hA : IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ Mkd2Op.unmarked ≫ 𝔾) A θ)
    (a : A.carrier) :
    Elements.move (𝟙 (⟨planeObj, (planeObjIn hM).obj a⟩ : (markedReading 𝔾).Elements))
        discLoop = Elements.lift ((planeObjIn hM).map (θ.inv.app a)) :=
  move_id_inv (X := planeObj) discLoop ((planeObjIn hM).mapIso (θ.app a))
    (move_id_of_tri (X := planeObj) (X₀ := single A) (p₀ := twistCell A θ) discLoop
      (tri_discLoop hA) (readObj_plane hM) ((singleIn A).obj a) ((singleIn A).map (θ.hom.app a))
      (cellApp_twistCell θ a))

/-- The marked plane and a plane beside it both turned act by `φ` and `θ⁻¹`. -/
theorem move_besideLoop (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾) (hφ : SendsTurnTo 𝔾 M φ)
    (hA : IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ Mkd2Op.unmarked ≫ 𝔾) A θ)
    (m : M.carrier) (a : A.carrier) :
    Elements.move
        (𝟙 (⟨markedPlaneDisk, (pointPairIn hM).obj (m, a)⟩ : (markedReading 𝔾).Elements))
        besideLoop =
      Elements.lift ((pointPairIn hM).map
        (show (m, a) ⟶ (m, a) from (φ.hom.app m, θ.inv.app a))) := by
  obtain ⟨c, -⟩ := exists_pointCoord hM h hG
  exact move_id_conj (X := markedPlaneDisk) besideLoop (c.app (m, a))
    ((pairPairing h hG markedPlane plane).move_id besideLoop markLoop discLoop
      besideLoop_fst besideLoop_snd (move_markLoop hM hφ m) (move_discLoop hM hA a))
    (c.hom.naturality (show (m, a) ⟶ (m, a) from (φ.hom.app m, θ.inv.app a))).symm

/-- Turning both discs and carrying the glued one round is turning the marked plane. -/
theorem move_besideLoop_comp (m : M.carrier) (a : A.carrier) :
    Elements.move
        (𝟙 (⟨markedPlaneDisk, (pointPairIn hM).obj (m, a)⟩ : (markedReading 𝔾).Elements))
        besideLoop ≫
        Elements.move (gluedMor hM m a) ((turnLoop attachSector).map continuous_glueDiscIn) =
      gluedMor hM m a ≫ Elements.move
        (𝟙 (⟨markedPlaneObj, (pointIn hM).obj (m ⊙ᵣ a)⟩ : (markedReading 𝔾).Elements))
        markLoop :=
  move_id_comp_move (gluedMor hM m a) besideLoop _ markLoop (besideLoop_glueDiscIn attachSector)

end Bridge

open Bridge DiskFunctor DiskFunctor.Elements

variable {k : Type w} [Field k]

/-- **Marked factorization homology balances its coefficients.** -/
theorem IsMarkedFactorizationHomologyOf.isBalancedBy {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
    {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    {E : TensorCat.BraidedModuleCategory A.carrier M.carrier} {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier} (h𝔾 : IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ) :
    E.IsBalancedBy θ φ := by
  obtain ⟨hFH, hA, hM, hφ⟩ := h𝔾
  refine ⟨hA.2.1, fun m a => ?_⟩
  have hi : IsIso (Hom.fibre (gluedMor hM m a)) :=
    @isIso_move _ _ _ _ _ _ _ _ (pointAttachMor hM m a)
      (isIso_familyMor (pointAttachIso hM) (m, a)) _ dotPath.symm
  have h₁ := move_besideLoop_comp hM m a
  rw [move_besideLoop hM hFH.2.2.1.1 hFH.2.2.1 hφ hA, move_markLoop hM hφ, move_gluedMor hM] at h₁
  have h₂ := (congrArg (· ≫ lift ((pointIn hM).map (E.aut m a).hom))
    (lift_gluedMor hM (m := m) (m' := m) (a := a) (a' := a) (φ.hom.app m)
      (θ.inv.app a))).symm.trans ((Category.assoc _ _ _).trans h₁)
  have h₃ := @lift_injective_comp _ _ _ _ _ _ _ _ _ _ (gluedMor hM m a) hi _ _
    ((congrArg (gluedMor hM m a ≫ ·) (lift_comp_lift ((pointIn hM).map _) _).symm).trans
      ((Category.assoc _ _ _).symm.trans h₂))
  exact ((singleEquiv (readObj_markedPlane hM)).functor.map_injective
    (((pointIn hM).map_comp _ _).trans h₃)).symm

/-- **Marked factorization homology exists exactly for balanced coefficients.** -/
theorem exists_isMarkedFactorizationHomologyOf_iff (A : Pr.{w, w, w + 1} k)
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
    (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (M : Pr.{w, w, w + 1} k)
    [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier) (φ : 𝟭 M.carrier ≅ 𝟭 M.carrier) :
    (∃ 𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k, IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ) ↔
      E.IsBalancedBy θ φ :=
  ⟨fun ⟨_, h⟩ => h.isBalancedBy, fun h =>
    have ⟨𝔾, _, _, h𝔾, _⟩ := exists_isMarkedFactorizationHomologyOf A h.1 (𝟙 _) M E φ h
    ⟨𝔾, h𝔾⟩⟩

end FactorizationHomology

end
