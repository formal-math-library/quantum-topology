import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift

universe u

namespace OrthogonalSpectrum

open CategoryTheory OnePoint OrthogonalSpectrum.ShiftBuild

theorem shiftFunctor_obj_σ (X : OrthogonalSpectrum.{u}) (m n p k : ℕ) (h : n + p = k)
    (x : X.X (n + m)) (v : OnePoint (Fin p → ℝ)) :
    ((shiftFunctor m).obj X).σ n p k h x v =
      X.act (k + m) (permOrth (shiftPerm h m)) (X.σ (n + m) p (k + m) (by omega) x v) :=
  rfl

theorem shiftPerm_three_cycle_zero :
    (shiftPerm (n := 0) (p := 1) (k := 1) rfl 2 0 : ℕ) = 2 := by
  decide

theorem shiftPerm_three_cycle_one :
    (shiftPerm (n := 0) (p := 1) (k := 1) rfl 2 1 : ℕ) = 0 := by
  decide

theorem shiftFunctor_map_f (m : ℕ) {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) (n : ℕ) :
    ((shiftFunctor m).map f).f n = f.f (n + m) :=
  rfl

theorem smashSphereFunctor_map_mk (m : ℕ) {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) (n : ℕ)
    (x : X.X n) (v : OnePoint (Fin m → ℝ)) :
    ((smashSphereFunctor m).map f).f n (SmashProduct.mk _ _ x v) =
      SmashProduct.mk _ _ (f.f n x) v :=
  rfl

theorem lambdaNatTrans_app_mk (m : ℕ) (X : OrthogonalSpectrum.{u}) (n : ℕ) (x : X.X n)
    (v : OnePoint (Fin m → ℝ)) :
    ((lambdaNatTrans m).app X).f n (SmashProduct.mk _ _ x v) = X.lambda n m (n + m) rfl (x, v) :=
  rfl

theorem lambdaNatTrans_naturality_f (m : ℕ) {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y)
    (n : ℕ) (z : SmashLevel X m n) :
    ((lambdaNatTrans m).app Y).f n (((smashSphereFunctor m).map f).f n z) =
      f.f (n + m) (((lambdaNatTrans m).app X).f n z) :=
  congrArg (fun φ => φ.f n z) ((lambdaNatTrans m).naturality f)

theorem lambdaNatTrans_zero_mk (X : OrthogonalSpectrum.{u}) (n : ℕ) (x : X.X n) :
    ((lambdaNatTrans 0).app X).f n
        (SmashProduct.mk _ _ x ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) = x :=
  X.σ_zero n x

theorem twistIso_hom_f_apply (X : OrthogonalSpectrum.{u}) (k m n : ℕ) (x : X.X (n + k + m)) :
    (twistIso X k m).hom.f n x = cast (congrArg X.X (by omega))
      (X.twist n k m (cast (congrArg X.X (by omega : n + k + m = n + (k + m))) x)) :=
  rfl

theorem twistIso_inv_f_hom_f (X : OrthogonalSpectrum.{u}) (k m n : ℕ) (x : X.X (n + k + m)) :
    (twistIso X k m).inv.f n ((twistIso X k m).hom.f n x) = x :=
  congrArg (fun φ => φ.f n x) (twistIso X k m).hom_inv_id

theorem tauPerm_one_one_zero : (tauPerm 0 1 1 0 : ℕ) = 1 := by
  rw [tauPerm_val]
  rfl

theorem twistIso_zero_hom_f (X : OrthogonalSpectrum.{u}) (m n : ℕ) (x : X.X (n + 0 + m)) :
    (twistIso X 0 m).hom.f n x = cast (congrArg X.X (by omega : n + 0 + m = n + m + 0)) x :=
  tauFun_zero_left X m n x

section Equivariant

variable {G : Type} [Group G] [TopologicalSpace G]
  (X : OrthogonalGSpectrum.{u} G) {m : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)
  (hρ : Continuous ρ)

theorem shiftTrivialG_obj_ρ_f (k : ℕ) (g : G) (n : ℕ) (x : X.obj.V.X (n + k)) :
    (((shiftTrivialG k).obj X).obj.ρ g).f n x = (X.obj.ρ g).f (n + k) x :=
  rfl

theorem shiftG_one_ρ_f (k : ℕ) (g : G) (n : ℕ) (x : X.obj.V.X (n + k)) :
    ((shiftG X (1 : G →* Matrix.orthogonalGroup (Fin k) ℝ) continuous_const).obj.ρ g).f n x =
      (((shiftTrivialG k).obj X).obj.ρ g).f n x := by
  change X.obj.V.act (n + k) (blockOrth rfl 1 ((1 : G →* Matrix.orthogonalGroup (Fin k) ℝ) g))
    ((X.obj.ρ g).f (n + k) x) = _
  rw [MonoidHom.one_apply, blockOrth_one, X.obj.V.act_one]
  rfl

theorem shiftG_one_eq (k : ℕ) :
    shiftG X (1 : G →* Matrix.orthogonalGroup (Fin k) ℝ) continuous_const =
      (shiftTrivialG k).obj X := by
  have e : (shiftG X (1 : G →* Matrix.orthogonalGroup (Fin k) ℝ) continuous_const).obj.ρ =
      ((shiftTrivialG k).obj X).obj.ρ :=
    MonoidHom.ext fun g => hom_ext' (funext fun n => funext fun x => shiftG_one_ρ_f X k g n x)
  change (⟨⟨(shiftFunctor k).obj X.obj.V,
      (shiftG X (1 : G →* Matrix.orthogonalGroup (Fin k) ℝ) continuous_const).obj.ρ⟩,
      (shiftG X (1 : G →* Matrix.orthogonalGroup (Fin k) ℝ) continuous_const).property⟩ :
        OrthogonalGSpectrum.{u} G) =
    ⟨⟨(shiftFunctor k).obj X.obj.V, ((shiftTrivialG k).obj X).obj.ρ⟩,
      ((shiftTrivialG k).obj X).property⟩
  congr 2

def shiftTrivialGIsoShiftGOne (k : ℕ) :
    (shiftTrivialG k).obj X ≅
      shiftG X (1 : G →* Matrix.orthogonalGroup (Fin k) ℝ) continuous_const :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) fun g =>
    hom_ext' (funext fun n => funext fun x => (shiftG_one_ρ_f X k g n x).symm))

theorem shiftTrivialGIsoShiftGOne_hom_f (k n : ℕ) (x : X.obj.V.X (n + k)) :
    (shiftTrivialGIsoShiftGOne X k).hom.hom.hom.f n x = x :=
  rfl

theorem shiftTrivialGIsoShiftGOne_inv_f (k n : ℕ) (x : X.obj.V.X (n + k)) :
    (shiftTrivialGIsoShiftGOne X k).inv.hom.hom.f n x = x :=
  rfl

theorem shiftG_ρ_f (g : G) (n : ℕ) (x : X.obj.V.X (n + m)) :
    ((shiftG X ρ hρ).obj.ρ g).f n x =
      X.obj.V.act (n + m) (blockOrth rfl 1 (ρ g)) ((X.obj.ρ g).f (n + m) x) :=
  rfl

theorem shiftG_continuous (n : ℕ) :
    Continuous fun p : G × X.obj.V.X (n + m) => ((shiftG X ρ hρ).obj.ρ p.1).f n p.2 :=
  continuous_shiftGAct X.obj ρ hρ X.property n

theorem smashG_ρ_mk [LocallyCompactSpace G] (g : G) (n : ℕ) (x : X.obj.V.X n)
    (v : OnePoint (Fin m → ℝ)) :
    ((smashG X ρ hρ).obj.ρ g).f n (SmashProduct.mk _ _ x v) =
      SmashProduct.mk _ _ ((X.obj.ρ g).f n x)
        (OnePoint.map ((ρ g : Matrix (Fin m) (Fin m) ℝ).mulVec) v) :=
  rfl

theorem smashG_continuous [LocallyCompactSpace G] (n : ℕ) :
    Continuous fun p : G × SmashLevel X.obj.V m n => ((smashG X ρ hρ).obj.ρ p.1).f n p.2 :=
  continuous_smashGAct X.obj ρ hρ X.property n

theorem lambdaG_hom_mk [LocallyCompactSpace G] (n : ℕ) (x : X.obj.V.X n)
    (v : OnePoint (Fin m → ℝ)) :
    (lambdaG X ρ hρ).hom.hom.f n (SmashProduct.mk _ _ x v) =
      X.obj.V.lambda n m (n + m) rfl (x, v) :=
  rfl

theorem twistG_hom_f_apply (k n : ℕ) (x : X.obj.V.X (n + k + m)) :
    (twistG X ρ hρ k).hom.hom.hom.f n x = cast (congrArg X.obj.V.X (by omega))
      (X.obj.V.twist n k m (cast (congrArg X.obj.V.X (by omega : n + k + m = n + (k + m))) x)) :=
  rfl

theorem twistG_hom_inv_id (k : ℕ) : (twistG X ρ hρ k).hom ≫ (twistG X ρ hρ k).inv = 𝟙 _ :=
  (twistG X ρ hρ k).hom_inv_id

end Equivariant

section Rotation

attribute [local instance] locallyCompactSpace_orthogonalGroup

theorem smashG_swap_mk (X : OrthogonalGSpectrum.{u} (Matrix.orthogonalGroup (Fin 2) ℝ))
    (n : ℕ) (x : X.obj.V.X n) :
    ((smashG X (MonoidHom.id _) continuous_id).obj.ρ (permOrth (Equiv.swap 0 1))).f n
        (SmashProduct.mk _ _ x ((![1, 0] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ))) =
      SmashProduct.mk _ _ ((X.obj.ρ (permOrth (Equiv.swap 0 1))).f n x)
        ((![0, 1] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) := by
  have e : ((permOrth (Equiv.swap (0 : Fin 2) 1) : Matrix.orthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 0] = ![0, 1] := by
    rw [permOrth, Matrix.permMatrix_mulVec]
    ext i
    fin_cases i <;> simp
  exact congrArg (fun w : Fin 2 → ℝ => SmashProduct.mk _ _
    ((X.obj.ρ (permOrth (Equiv.swap 0 1))).f n x) (w : OnePoint (Fin 2 → ℝ))) e

theorem shiftG_swap_ρ_f (X : OrthogonalGSpectrum.{u} (Matrix.orthogonalGroup (Fin 2) ℝ))
    (n : ℕ) (x : X.obj.V.X (n + 2)) :
    ((shiftG X (MonoidHom.id _) continuous_id).obj.ρ (permOrth (Equiv.swap 0 1))).f n x =
      X.obj.V.act (n + 2) (blockOrth rfl 1 (permOrth (Equiv.swap 0 1)))
        ((X.obj.ρ (permOrth (Equiv.swap 0 1))).f (n + 2) x) :=
  rfl

theorem lambdaG_swap_hom_mk (X : OrthogonalGSpectrum.{u} (Matrix.orthogonalGroup (Fin 2) ℝ))
    (n : ℕ) (x : X.obj.V.X n) (v : OnePoint (Fin 2 → ℝ)) :
    (lambdaG X (MonoidHom.id _) continuous_id).hom.hom.f n (SmashProduct.mk _ _ x v) =
      X.obj.V.lambda n 2 (n + 2) rfl (x, v) :=
  rfl

theorem neg_one_ne_one_orthogonal_one : (-1 : Matrix.orthogonalGroup (Fin 1) ℝ) ≠ 1 := by
  intro h
  have e := congrArg (fun A : Matrix.orthogonalGroup (Fin 1) ℝ =>
    (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
  simp [Unitary.coe_neg] at e
  norm_num at e

theorem smashG_sign_mk (X : OrthogonalGSpectrum.{u} (Matrix.orthogonalGroup (Fin 1) ℝ))
    (n : ℕ) (x : X.obj.V.X n) (w : Fin 1 → ℝ) :
    ((smashG X (MonoidHom.id _) continuous_id).obj.ρ (-1)).f n
        (SmashProduct.mk _ _ x (w : OnePoint (Fin 1 → ℝ))) =
      SmashProduct.mk _ _ ((X.obj.ρ (-1)).f n x) ((-w : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) := by
  have e : ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).mulVec w =
      -w := by
    simp [Unitary.coe_neg, Matrix.neg_mulVec]
  exact congrArg (fun w' : Fin 1 → ℝ => SmashProduct.mk _ _
    ((X.obj.ρ (-1)).f n x) (w' : OnePoint (Fin 1 → ℝ))) e

theorem shiftG_sign_ρ_f (X : OrthogonalGSpectrum.{u} (Matrix.orthogonalGroup (Fin 1) ℝ))
    (n : ℕ) (x : X.obj.V.X (n + 1)) :
    ((shiftG X (MonoidHom.id _) continuous_id).obj.ρ (-1)).f n x =
      X.obj.V.act (n + 1) (blockOrth rfl 1 (-1)) ((X.obj.ρ (-1)).f (n + 1) x) :=
  rfl

end Rotation

theorem lambdaG_unit_hom_f (X : OrthogonalGSpectrum.{u} Unit) {m : ℕ}
    (ρ : Unit →* Matrix.orthogonalGroup (Fin m) ℝ) (hρ : Continuous ρ) (n : ℕ) :
    (lambdaG X ρ hρ).hom.hom.f n = lambdaFun X.obj.V m n :=
  rfl

end OrthogonalSpectrum
