import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.CornerDiagram
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictLevelPoints
import Canon.Lemmas.InfinityCat.StrictSquarePoints

/-!
# Level points with their squares

The strict squares of the levels, out of the corners, give dg points of the fibre product whose
paths are known at each object: they are the ones that the squares determine.  So such a point is
comparable with any other point over a square out of the same corner.

## Main results

* `DerivedGeometry.SupportConditions.exists_levelPoints_square`: over the models.
* `DerivedGeometry.SupportConditions.exists_levelPoints_discreteSquare`: from points over ordinary
  algebras.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open CommDGAlgCat (eq_zero_of_mem_degreeZeroDeg)

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k]

variable {J : Type (u + 1)} [SmallCategory J] {FA FB FC : J ⥤ CommAlgCat.{u} k}
  {σ : FA ⟶ FB} {ε : FB ⟶ FA} (γ : FB ⟶ FC)

/-- The triangles of a point over the strict square at an object. -/
abbrev IsLevelSquarePoint (hσ : σ ≫ ε = 𝟙 FA) {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)
    (j : J) {x : X.points _⦋0⦌} {w : U.points _⦋0⦌} (v : V.points _⦋0⦌)
    (p : (Prestack.fibreProduct f g).points _⦋0⦌)
    (b : Edge w ((pathFibreProduct.snd f.hom g.hom).left.app _ p)) : Prop :=
  IsSquarePoint f.hom g.hom (modelPoints k) ((modelFunctor k).map ((toCornerNat γ hσ).app j))
    ((modelFunctor k).map ((cornerFst σ ε γ).app j))
    ((modelFunctor k).map ((cornerEnd σ ε γ).app j))
    ((discreteModelFunctor k).map (γ.app j)) ((modelFunctor k).map ((fromTargetNat ε γ).app j))
    (x := x) (w := w) v (pathFibreProduct.vertexPath f.hom g.hom p) b

/-- **Points over the models of a diagram of sections give level points with their squares.** -/
theorem exists_levelPoints_square (hσ : σ ≫ ε = 𝟙 FA) {X U V : Prestack k} (f : X ⟶ V)
    (g : U ⟶ V)
    (x : nerve J ⟶ X.points)
    (hx : x ≫ X.proj = nerveMap (FA ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (v : nerve J ⟶ V.points)
    (hv : v ≫ V.proj = nerveMap (FB ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (w : nerve J ⟶ U.points)
    (hw : w ≫ U.proj = nerveMap (FC ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (hvx : TransportsTo V.proj (InfinityCat.nerveHomotopy
      (Functor.whiskerRight ε (discreteModelFunctor k)) ≫ modelPoints k) v
      (x ≫ Prestack.Hom.points f))
    (hvw : TransportsTo V.proj (InfinityCat.nerveHomotopy
      (Functor.whiskerRight γ (discreteModelFunctor k)) ≫ modelPoints k) v
      (w ≫ Prestack.Hom.points g)) :
    ∃ y : nerve J ⟶ (Prestack.dgPoints (Prestack.fibreProduct f g) : SSet.{u + 1}),
      y ≫ Prestack.dgPoints.algebra _ = CoherentNerve.nerveToCoherent
        ((levelDiagram ε γ ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k) ∧
      TransportsTo X.proj (InfinityCat.nerveHomotopy
        (Functor.whiskerRight (fromBaseNat σ ε γ) (modelFunctor k)) ≫ modelPoints k) x
        (y ≫ (Prestack.dgPoints _).ι ≫ fst _ _ ≫
          Prestack.Hom.points (Prestack.fibreProduct.fst f g)) ∧
      ∃ (Hb : nerve J ⊗ Δ[1] ⟶ U.points) (h₀ : ι₀ ≫ Hb = w)
        (h₁ : ι₁ ≫ Hb = y ≫ (Prestack.dgPoints _).ι ≫ fst _ _ ≫
          Prestack.Hom.points (Prestack.fibreProduct.snd f g)),
        Hb ≫ U.proj = InfinityCat.nerveHomotopy
          (Functor.whiskerRight (fromTargetNat ε γ) (modelFunctor k)) ≫ modelPoints k ∧
        ∀ j, IsLevelSquarePoint γ hσ f g j (x := x.app _ (nerveEquiv.symm j))
          (w := w.app _ (nerveEquiv.symm j)) (v.app _ (nerveEquiv.symm j))
          ((y ≫ (Prestack.dgPoints _).ι ≫ fst _ _).app _ (nerveEquiv.symm j))
          (componentEdge Hb h₀ h₁ (nerveEquiv.symm j)) := by
  have := animatedAlgebras.quasicategory k
  let M := modelFunctor k
  let ε' := Functor.whiskerRight (toCornerNat γ hσ) M
  let pr := Functor.whiskerRight (cornerFst σ ε γ) M
  let s := Functor.whiskerRight (cornerSection σ ε γ) M
  let α := Functor.whiskerRight (cornerEnd σ ε γ) M
  let β := Functor.whiskerRight (fromTargetNat ε γ) M
  have hs : s ≫ pr = 𝟙 _ := (Functor.whiskerRight_comp _ _ _).symm.trans
    ((congrArg (Functor.whiskerRight · M) (cornerSection_fst σ ε γ)).trans
      (Functor.whiskerRight_id _))
  have hsα : s ≫ α = Functor.whiskerRight (fromBaseNat σ ε γ) M :=
    (Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg (Functor.whiskerRight · M) (cornerSection_end σ ε γ))
  have hεpr : ε' ≫ pr = Functor.whiskerRight ε (discreteModelFunctor k) :=
    NatTrans.ext (funext fun j => (M.map_comp _ _).symm.trans
      (congrArg (fun t => M.map t) (NatTrans.congr_app (toCornerNat_fst γ hσ) j)))
  have hsq : ε' ≫ α = Functor.whiskerRight γ (discreteModelFunctor k) ≫ β :=
    NatTrans.ext (funext fun j => (M.map_comp _ _).symm.trans
      ((congrArg (fun t => M.map t) (NatTrans.congr_app (toCornerNat_end γ hσ) j)).trans
        (M.map_comp _ _)))
  have hpr : IsInvertibleTransformation (InfinityCat.nerveHomotopy pr ≫ modelPoints k) :=
    isInvertibleTransformation_semifreeDiagram pr fun j =>
      isHomologyBijective_resolutionMap_fibreFst _ 1 fun m hm a ha =>
        eq_zero_of_mem_degreeZeroDeg hm.ne ha
  have hvx' : TransportsTo V.proj (InfinityCat.nerveHomotopy (ε' ≫ pr) ≫ modelPoints k) v
      (x ≫ Prestack.Hom.points f) := by
    rw [hεpr]
    exact hvx
  obtain ⟨y, hy, hy₁, Hb, hb₀, hb₁, hHb, hyj⟩ := InfinityCat.exists_squarePoints (X := X.obj) (U := U.obj)
    (V := V.obj) f.hom g.hom (modelPoints k) X.property U.property V.property ε' pr s hs α
    (Functor.whiskerRight γ (discreteModelFunctor k)) β hsq hpr x hx v hv w hw hvx' hvw
  let y' : nerve J ⟶ (Prestack.dgPoints (Prestack.fibreProduct f g) : SSet.{u + 1}) :=
    Subcomplex.lift (lift (Y := DGAlgebra k) y
      (nerveMap (levelDiagram ε γ ⋙ M) ≫ semifreeDiagram k)) (by
      rintro d _ ⟨z, rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hy d) z)
  have e : y' ≫ (Prestack.dgPoints _).ι =
      lift (Y := DGAlgebra k) y (nerveMap (levelDiagram ε γ ⋙ M) ≫ semifreeDiagram k) :=
    Subcomplex.lift_ι _ _
  have e' : y' ≫ (Prestack.dgPoints _).ι ≫ fst _ _ = y :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) e).trans (lift_fst _ _))
  have e₂ : y' ≫ (Prestack.dgPoints _).ι ≫ fst _ _ ≫
      Prestack.Hom.points (Prestack.fibreProduct.snd f g) =
        y ≫ Prestack.Hom.points (Prestack.fibreProduct.snd f g) :=
    congrArg (· ≫ Prestack.Hom.points (Prestack.fibreProduct.snd f g)) e'
  refine ⟨y', ?_, ?_, Hb, hb₀, hb₁.trans e₂.symm, hHb, fun j => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) e).trans (lift_snd _ _))
  · rw [hsα] at hy₁
    convert hy₁ using 1
    exact congrArg (· ≫ Prestack.Hom.points (Prestack.fibreProduct.fst f g)) e'
  · have key : ∀ {z z' : nerve J ⟶ (Prestack.fibreProduct f g).points} (_ : z = z')
        (h : ι₁ ≫ Hb = z ≫ Prestack.Hom.points (Prestack.fibreProduct.snd f g))
        (h' : ι₁ ≫ Hb = z' ≫ Prestack.Hom.points (Prestack.fibreProduct.snd f g)),
        IsLevelSquarePoint γ hσ f g j (x := x.app _ (nerveEquiv.symm j))
          (w := w.app _ (nerveEquiv.symm j)) (v.app _ (nerveEquiv.symm j))
          (z.app _ (nerveEquiv.symm j)) (componentEdge Hb hb₀ h (nerveEquiv.symm j)) →
        IsLevelSquarePoint γ hσ f g j (x := x.app _ (nerveEquiv.symm j))
          (w := w.app _ (nerveEquiv.symm j)) (v.app _ (nerveEquiv.symm j))
          (z'.app _ (nerveEquiv.symm j)) (componentEdge Hb hb₀ h' (nerveEquiv.symm j)) := by
      rintro z _ rfl h h' H
      exact H
    exact key e'.symm hb₁ _ (hyj j)

/-- **Points over ordinary algebras give level points with their squares**, after moving them
along the comparison. -/
theorem exists_levelPoints_discreteSquare (hσ : σ ≫ ε = 𝟙 FA) {X U V : Prestack k} (f : X ⟶ V)
    (g : U ⟶ V)
    (Φ : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hΦ₀ : ι₀ ≫ Φ = discretePoints k)
    (hΦ₁ : ι₁ ≫ Φ = nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (x : nerve J ⟶ X.points)
    (hx : x ≫ X.proj = nerveMap (FA ⋙ ULiftHom.up) ≫ discretePoints k)
    (v : nerve J ⟶ V.points)
    (hv : v ≫ V.proj = nerveMap (FB ⋙ ULiftHom.up) ≫ discretePoints k)
    (w : nerve J ⟶ U.points)
    (hw : w ≫ U.proj = nerveMap (FC ⋙ ULiftHom.up) ≫ discretePoints k)
    (hvx : TransportsTo V.proj (InfinityCat.nerveHomotopy
      (Functor.whiskerRight ε ULiftHom.up) ≫ discretePoints k) v (x ≫ Prestack.Hom.points f))
    (hvw : TransportsTo V.proj (InfinityCat.nerveHomotopy
      (Functor.whiskerRight γ ULiftHom.up) ≫ discretePoints k) v (w ≫ Prestack.Hom.points g)) :
    ∃ (y : nerve J ⟶ (Prestack.dgPoints (Prestack.fibreProduct f g) : SSet.{u + 1}))
      (x' : nerve J ⟶ X.points) (v' : nerve J ⟶ V.points) (w' : nerve J ⟶ U.points),
      y ≫ Prestack.dgPoints.algebra _ = CoherentNerve.nerveToCoherent
        ((levelDiagram ε γ ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k) ∧
      TransportsTo X.proj (nerveMap (FA ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ) x x' ∧
      TransportsTo V.proj (nerveMap (FB ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ) v v' ∧
      TransportsTo U.proj (nerveMap (FC ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ) w w' ∧
      TransportsTo X.proj (InfinityCat.nerveHomotopy
        (Functor.whiskerRight (fromBaseNat σ ε γ) (modelFunctor k)) ≫ modelPoints k) x'
        (y ≫ (Prestack.dgPoints _).ι ≫ fst _ _ ≫
          Prestack.Hom.points (Prestack.fibreProduct.fst f g)) ∧
      ∃ (Hb : nerve J ⊗ Δ[1] ⟶ U.points) (h₀ : ι₀ ≫ Hb = w')
        (h₁ : ι₁ ≫ Hb = y ≫ (Prestack.dgPoints _).ι ≫ fst _ _ ≫
          Prestack.Hom.points (Prestack.fibreProduct.snd f g)),
        Hb ≫ U.proj = InfinityCat.nerveHomotopy
          (Functor.whiskerRight (fromTargetNat ε γ) (modelFunctor k)) ≫ modelPoints k ∧
        ∀ j, IsLevelSquarePoint γ hσ f g j (x := x'.app _ (nerveEquiv.symm j))
          (w := w'.app _ (nerveEquiv.symm j)) (v'.app _ (nerveEquiv.symm j))
          ((y ≫ (Prestack.dgPoints _).ι ≫ fst _ _).app _ (nerveEquiv.symm j))
          (componentEdge Hb h₀ h₁ (nerveEquiv.symm j)) := by
  let G : ULiftHom.{u + 1} (CommAlgCat.{u} k) ⥤ ULiftHom.{u + 1} (SemifreeAlgebraMaps k) :=
    ULiftHom.down ⋙ discreteModelFunctor k
  have hstart : ∀ F : J ⥤ CommAlgCat.{u} k,
      ι₀ ≫ nerveMap (F ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ =
        nerveMap (F ⋙ ULiftHom.up) ≫ discretePoints k := fun F => by
    rw [ι₀_comp_assoc, hΦ₀]
  have hend : ∀ F : J ⥤ CommAlgCat.{u} k, ι₁ ≫ nerveMap (F ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ =
      nerveMap (F ⋙ discreteModelFunctor k) ≫ modelPoints k := fun F => by
    rw [ι₁_comp_assoc, hΦ₁]
    rfl
  obtain ⟨Hx, hx₀, hHx⟩ := leftFibrations.exists_lift_from_zero X.property
    (nerveMap (FA ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ) x (hx.trans (hstart FA).symm)
  obtain ⟨Hv, hv₀, hHv⟩ := leftFibrations.exists_lift_from_zero V.property
    (nerveMap (FB ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ) v (hv.trans (hstart FB).symm)
  obtain ⟨Hw, hw₀, hHw⟩ := leftFibrations.exists_lift_from_zero U.property
    (nerveMap (FC ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ) w (hw.trans (hstart FC).symm)
  have hx' : TransportsTo X.proj (nerveMap (FA ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ) x (ι₁ ≫ Hx) :=
    hx₀ ▸ .of_lift Hx hHx
  have hv' : TransportsTo V.proj (nerveMap (FB ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ) v (ι₁ ≫ Hv) :=
    hv₀ ▸ .of_lift Hv hHv
  have hw' : TransportsTo U.proj (nerveMap (FC ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ) w (ι₁ ≫ Hw) :=
    hw₀ ▸ .of_lift Hw hHw
  have key : ∀ {F F' : J ⥤ CommAlgCat.{u} k} (η : F ⟶ F') {z z' z₁ z₁' : nerve J ⟶ V.points},
      TransportsTo V.proj (InfinityCat.nerveHomotopy
        (Functor.whiskerRight η ULiftHom.up) ≫ discretePoints k) z z' →
      TransportsTo V.proj (nerveMap (F ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ) z z₁ →
      TransportsTo V.proj (nerveMap (F' ⋙ ULiftHom.up) ▷ Δ[1] ≫ Φ) z' z₁' →
      TransportsTo V.proj (InfinityCat.nerveHomotopy
        (Functor.whiskerRight η (discreteModelFunctor k)) ≫ modelPoints k) z₁ z₁' := by
    intro F F' η z z' z₁ z₁' h h₁ h₁'
    have := TransportsTo.naturality (q := V.proj) V.property
      (InfinityCat.nerveHomotopy (Functor.whiskerRight η ULiftHom.up) ▷ Δ[1] ≫ Φ) (z₁ := z₁)
      (z₁' := z₁') (by rw [ι₀_comp_assoc, hΦ₀]; exact h)
      (by rw [← comp_whiskerRight_assoc, ι₀_nerveHomotopy]; exact h₁)
      (by rw [← comp_whiskerRight_assoc, ι₁_nerveHomotopy]; exact h₁')
    rw [ι₁_comp_assoc, hΦ₁, ← Category.assoc, nerveHomotopy_whiskerRight] at this
    exact this
  obtain ⟨y, hy, hy₁, hy₂⟩ := exists_levelPoints_square γ hσ f g (ι₁ ≫ Hx)
    ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hHx).trans (hend FA))) (ι₁ ≫ Hv)
    ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hHv).trans (hend FB))) (ι₁ ≫ Hw)
    ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hHw).trans (hend FC)))
    (key ε hvx hv' (hx'.map (Prestack.Hom.points_proj f)))
    (key γ hvw hv' (hw'.map (Prestack.Hom.points_proj g)))
  exact ⟨y, _, _, _, hy, hx', hv', hw', hy₁, hy₂⟩

end DerivedGeometry.SupportConditions
