import Canon.HigherFusion.Condensation.Proofs.Calculus.Calculus
import Canon.HigherFusion.Condensation.Proofs.Calculus.NullSquare
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Maps out of a product, evaluated at an object of one factor

A map `a : H ⊗ Q ⟶ R` gives a map `Q ⟶ R` for every object of `H`. Objects in one path component
give homotopic maps, so whether the square formed by these maps is null depends only on the path
component.

## Main definitions

* `HigherFusion.Condensation.actionAt a h`: the map `a` evaluated at the object `h`.

## Main results

* `HigherFusion.Condensation.IsNullSquare.actionAt_congr`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {H Q Q' R R' A B C D : NUpleSimplicialSpace.{u} n}

/-- A constant map after any map is constant at the same object. -/
@[reassoc (attr := simp)]
theorem comp_toObj (f : C ⟶ D) (a : A.Obj) : f ≫ toObj D a = toObj C a := by
  ext K : 2
  exact SSet.comp_const _ _

/-- A constant map followed by any map is constant at the image of the object. -/
theorem toObj_comp (a : A.Obj) (g : A ⟶ B) : toObj C a ≫ g = toObj C (objMap g a) := by
  ext K : 2
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact congrArg (fun t => t.app (op ⦋0⦌) a) (g.naturality (toZero K.unop).op)

/-- The map `a : H ⊗ Q ⟶ R` evaluated at the object `h` of `H`. -/
def actionAt (a : H ⊗ Q ⟶ R) (h : H.Obj) : Q ⟶ R :=
  lift (toObj Q h) (𝟙 Q) ≫ a

/-- Evaluation at an object turns a square of maps out of products into a square. -/
theorem actionAt_square {φ : Q ⟶ Q'} {φ₂ : R ⟶ R'} {a : H ⊗ Q ⟶ R} {a' : H ⊗ Q' ⟶ R'}
    (w : a ≫ φ₂ = (H ◁ φ) ≫ a') (h : H.Obj) : actionAt a h ≫ φ₂ = φ ≫ actionAt a' h := by
  rw [actionAt, actionAt, Category.assoc, w, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The values of a map out of a product along an `I`-family of objects, as a natural family of
maps out of `I`. -/
noncomputable def actionFamily (I : SSet.{u}) (a : H ⊗ Q ⟶ R)
    (γ : NUpleSimplicialSpace.Obj (H ⋙ ihom I)) : Q ⟶ R ⋙ ihom I where
  app K := MonoidalClosed.curry
    (lift (MonoidalClosed.uncurry (X := H.obj K) ((toObj Q γ).app K)) (snd I (Q.obj K)) ≫ a.app K)
  naturality K L φ := by
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans
      (Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_right _ _))
    have hγ : I ◁ Q.map φ ≫ MonoidalClosed.uncurry (X := H.obj L) ((toObj Q γ).app L) =
        MonoidalClosed.uncurry (X := H.obj K) ((toObj Q γ).app K) ≫ H.map φ :=
      (MonoidalClosed.uncurry_natural_left _ _).symm.trans
        ((congrArg MonoidalClosed.uncurry ((toObj Q γ).naturality φ)).trans
          (MonoidalClosed.uncurry_natural_right _ _))
    have e : I ◁ Q.map φ ≫ lift (MonoidalClosed.uncurry (X := H.obj L) ((toObj Q γ).app L))
          (snd I (Q.obj L)) =
        lift (MonoidalClosed.uncurry (X := H.obj K) ((toObj Q γ).app K)) (snd I (Q.obj K)) ≫
          (H.map φ ⊗ₘ Q.map φ) := by
      rw [comp_lift, lift_map, hγ, whiskerLeft_snd]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.app L) e).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (a.naturality φ)).trans (Category.assoc _ _ _).symm)))

/-- The ends of the homotopy are the values at the ends of the path. -/
theorem actionFamily_app_ev (a : H ⊗ Q ⟶ R) (γ : NUpleSimplicialSpace.Obj (H ⋙ ihom Δ[1]))
    (i : Fin 2)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (actionFamily Δ[1] a γ).app K ≫ pathSpace.ev (R.obj K) i =
      (actionAt a ((pathSpace.ev (H.obj (op (zeroIndex n))) i).app (op ⦋0⦌) γ)).app K := by
  rw [pathSpace.comp_ev]
  refine (congrArg (pathSpace.incl _ i ≫ ·) (MonoidalClosed.uncurry_curry _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.app K) ?_))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, ← pathSpace.comp_ev]
    let e : H ⋙ ihom Δ[1] ⟶ H :=
      { app := fun K => pathSpace.ev (H.obj K) i
        naturality := fun _ _ φ => pathSpace.map_ev (H.map φ) i }
    exact (congrArg (fun t => t.app K) (toObj_comp (C := Q) γ e)).trans
      (congrArg (fun t => t.app K) (lift_fst (toObj Q (objMap e γ)) (𝟙 Q))).symm
  · refine Eq.trans ?_ (congrArg (fun t => t.app K) (lift_snd (toObj Q _) (𝟙 Q))).symm
    simp [pathSpace.incl]

/-- Whether the values of two maps out of products form a null square depends only on the path
component of the object at which they are evaluated. -/
theorem IsNullSquare.actionAt_congr {φ : Q ⟶ Q'} {φ₂ : R ⟶ R'} {a : H ⊗ Q ⟶ R}
    {a' : H ⊗ Q' ⟶ R'} (w : a ≫ φ₂ = (H ◁ φ) ≫ a') (kH : ∀ K, SSet.KanComplex (H.obj K))
    (kR : ∀ K, SSet.KanComplex (R.obj K)) (kR' : ∀ K, SSet.KanComplex (R'.obj K)) {h h' : H.Obj}
    (e : SSet.π₀.mk h = SSet.π₀.mk h')
    (hn : IsNullSquare φ φ₂ (actionAt a h) (actionAt a' h)) :
    IsNullSquare φ φ₂ (actionAt a h') (actionAt a' h') := by
  have := kH (op (zeroIndex n))
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge h h').2 (nonempty_edge_of_π₀_mk_eq _ e)
  let γ : NUpleSimplicialSpace.Obj (H ⋙ ihom Δ[1]) := SSet.yonedaEquiv c
  have hγ : ∀ {z : H.Obj} (i : Fin 2),
      c ≫ pathSpace.ev (H.obj (op (zeroIndex n))) i = SSet.const z →
        (pathSpace.ev (H.obj (op (zeroIndex n))) i).app (op ⦋0⦌) γ = z := fun i hz =>
    (SSet.yonedaEquiv_comp c _).symm.trans
      ((congrArg SSet.yonedaEquiv hz).trans (SSet.yonedaEquiv_const _))
  let ev : ∀ (X : NUpleSimplicialSpace.{u} n), Fin 2 → (X ⋙ ihom Δ[1] ⟶ X) := fun X i =>
    { app := fun K => pathSpace.ev (X.obj K) i
      naturality := fun _ _ φ => pathSpace.map_ev (X.map φ) i }
  let ψ : R ⋙ ihom Δ[1] ⟶ R' ⋙ ihom Δ[1] := Functor.whiskerRight φ₂ (ihom Δ[1])
  have hev : ∀ i, ev R i ≫ φ₂ = ψ ≫ ev R' i := fun i => by
    ext K : 2
    exact (pathSpace.map_ev (φ₂.app K) i).symm
  have he : ∀ {Q₀ R₀ : NUpleSimplicialSpace.{u} n} (b : H ⊗ Q₀ ⟶ R₀) {z : H.Obj} (i : Fin 2),
      c ≫ pathSpace.ev (H.obj (op (zeroIndex n))) i = SSet.const z →
        actionFamily Δ[1] b γ ≫ ev R₀ i = actionAt b z := fun b z i hz => by
    ext K : 2
    rw [NatTrans.comp_app, ← hγ i hz]
    exact actionFamily_app_ev b γ i K
  have hG : actionFamily Δ[1] a γ ≫ ψ = φ ≫ actionFamily Δ[1] a' γ := by
    ext K : 2
    refine (MonoidalClosed.curry_natural_right _ _).symm.trans (Eq.trans
      (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_left _ _))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (NatTrans.congr_app w K)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ a'.app K) ?_).trans (Category.assoc _ _ _))))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have h₁ : Δ[1] ◁ φ.app K ≫ MonoidalClosed.uncurry ((toObj Q' γ).app K) =
          MonoidalClosed.uncurry ((toObj Q γ).app K) := by
        rw [← MonoidalClosed.uncurry_natural_left, ← NatTrans.comp_app, comp_toObj]
      simpa using h₁.symm
    · simp
  have kP : ∀ {R₀ : NUpleSimplicialSpace.{u} n}, (∀ K, SSet.KanComplex (R₀.obj K)) →
      ∀ K, SSet.KanComplex ((R₀ ⋙ ihom Δ[1]).obj K) := fun k K => by
    have := k K
    exact kanComplex_pathSpace _
  have hP : IsNullSquare φ ψ (actionFamily Δ[1] a γ) (actionFamily Δ[1] a' γ) := by
    refine IsNullSquare.of_postcomp (w := ev R 0) (w' := ev R' 0) (φ₃ := φ₂) ?_ hG (hev 0)
      (kP kR) (kP kR') kR kR' (fun K => ?_) fun K => ?_
    · rw [he a 0 h₀, he a' 0 h₀]
      exact hn
    · have := kR K
      exact isWeakEquivalence_pathSpace_ev _ 0
    · have := kR' K
      exact isWeakEquivalence_pathSpace_ev _ 0
  have := hP.postcomp hG (hev 1)
  rwa [he a 1 h₁, he a' 1 h₁] at this

end HigherFusion.Condensation
