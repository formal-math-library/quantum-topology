/-
Acting twice at a family of no discs is the associativity, up to twists.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachTwice
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.LiftedTensor

/-!
# Acting twice, for attached discs

When a path between the two ways of attaching two discs reads the associativity of the action, and
the given path of families is, as planes, the motion of the halves followed by that path, acting
twice on the system is the associativity followed by twists of the two labels.

## Main results

* `TwiceData.tensorAt_inv_of_twists`: the formula, for given twists.
* `TwiceData.exists_tensorAt_inv`: there are twists with the formula.
-/

universe vA uA v u w vM uM uY uS

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements
open Canon (DiscConfiguration swapFirst)

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A} {O : PlaneMultiplication K}
  {X₀ : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {M : Type uM} [Category.{vM} M] {e : M ≌ F.obj X₀} {Φ : A ⥤ M ⥤ M}
  {Xd : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {R : RoundModel.{w, w + 1, uY} (configModel K.mem) X₀.1} {D : DiscElements K e Φ Xd}
  {M' : Type uS} [TopologicalSpace M'] {o : Canon.SurfaceOrientation M'}
  {φ : DiscSystem.Map R.system (DiscSystem.disc o)} {J : Canon.DiscJoining o o}
  {L : DiscSystem.JoinLift φ J}

namespace TwiceData

variable {B : D.Beside R L.join} {y₀ : R.system.Y 0}
  {Xt : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {T : TwoDiscElements D ((O.surfaceValue e R).obj y₀ Fin.elim0) Xt}
  (W : TwiceData O B y₀ T)

omit [MonoidalCategory A] in
/-- The halves beside the family, attached, start at the halves of the lifted disc. -/
theorem attach_source :
    (configHom (DiscConfiguration.pair 0) ≫ B.beside 0 y₀) ≫ D.attachBase =
      R.map 2 (R.system.pre (DiscConfiguration.pair 0) (L.join 0 y₀)) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (B.beside_attach y₀)).trans
    (R.map_pre _ _).symm)

include W in
/-- Attaching twice ends at the lifted disc and its image. -/
theorem attach_target :
    W.twice ≫ T.leftBase ≫ D.attachBase =
      R.map 2 (R.system.pre (DiscConfiguration.relabel (swapFirst 0))
        (L.join 1 (L.join 0 y₀))) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.attachBase) W.twice_left).trans
    ((Category.assoc _ _ _).trans ((congrArg₂ (· ≫ ·) (configHom_relabel (swapFirst 0)).symm
      (B.beside_attach _)).trans (R.map_pre _ _).symm)))

/-- Acting twice on the system is the associativity of the attachment followed by the twists by
which attaching the first disc differs from extending twice. -/
theorem tensorAt_inv_of_twists
    (ass : ∀ a b, (Φ.obj (a ⊗ b)).obj ((O.surfaceValue e R).obj y₀ Fin.elim0) ⟶
      (Φ.obj b).obj ((Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0)))
    (assocPath : Path (T.mulBase ≫ D.attachBase) (T.leftBase ≫ D.attachBase))
    (hassoc : ∀ a b, move (T.mul a b ≫ D.attach _ (a ⊗ b)) assocPath ≫
      Elements.lift (e.functor.map (ass a b)) = T.left a b ≫ D.attach _ b)
    (γ : Path (R.system.pre (DiscConfiguration.pair 0) (L.join 0 y₀))
      (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (hγ : ((pathPostcomp hC W.halves D.attachBase (attach_source (B := B) (L := L))
        (Category.assoc _ _ _)).trans (pathPrecomp hC W.twice assocPath rfl
          W.attach_target)).Homotopic (γ.map (R.map 2).continuous))
    (Pt : ∀ a : A, (Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0) ⟶
      (Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) (Rt : 𝟭 A ≅ 𝟭 A)
    (htw : ∀ a b, W.hom a b ≫ T.left a b ≫ D.liftMap (Pt a) (Rt.hom.app b) = B.pushed O y₀ a b)
    (a b : A) : ((DiscElements.Beside.liftedIso O B).tensorAt y₀ γ a b).inv =
      ass a b ≫ (Φ.obj b).map (Pt a) ≫ (Φ.map (Rt.hom.app b)).app _ := by
  let Z := ass a b ≫ (Φ.obj b).map (Pt a) ≫ (Φ.map (Rt.hom.app b)).app _
  let x : Fin 2 → A := Fin.cons a (Fin.cons b Fin.elim0)
  let X₁ := O.toSurface (((O.surfaceOps e R).fuseAt (L.join 0 y₀) x).hom ≫
    (B.comparisonAt O y₀ (a ⊗ b) Fin.elim0).inv ≫ Z)
  let rest := ((O.surfaceValue e R).cast rfl
      (Canon.DiscTuple.cons_swapFirst a b Fin.elim0).symm).inv ≫
    ((O.surfaceOps e R).relabelAt (swapFirst 0) (L.join 1 (L.join 0 y₀))
      (Fin.cons b (Fin.cons a Fin.elim0))).hom ≫
    (B.comparisonAt O (L.join 0 y₀) b (Fin.cons a Fin.elim0)).inv ≫
      (Φ.obj b).map (B.comparisonAt O y₀ a Fin.elim0).inv
  let X₂ := O.toSurface (y := R.system.pre (DiscConfiguration.relabel (swapFirst 0))
    (L.join 1 (L.join 0 y₀))) (X := x) rest
  -- the start: fusing, extending and attaching, followed by the map
  have h₁ : X₁ = (O.fuseHom x ≫ B.extend O y₀ (a ⊗ b) Fin.elim0 (𝟙 _)) ≫
      (D.attach _ (a ⊗ b) ≫ Elements.lift (e.functor.map Z)) := by
    refine (O.toSurface_fuseAt _ x _).trans ((congrArg (O.fuseHom x ≫ ·)
      (O.toSurface_comp (B.comparisonAt O y₀ (a ⊗ b) Fin.elim0).inv Z)).trans ?_)
    have h := B.toSurface_comparisonAt_inv O y₀ (a ⊗ b) Fin.elim0 (𝟙 _)
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    refine (congrArg (fun z => O.fuseHom x ≫ z ≫ Elements.lift (e.functor.map Z)) h).trans ?_
    exact (congrArg (O.fuseHom x ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
  -- the end: extending twice and attaching
  have h₂ : X₂ = B.pushed O y₀ a b ≫ D.attach _ b := by
    refine (O.toSurface_cast rfl (Canon.DiscTuple.cons_swapFirst a b Fin.elim0) _).trans ?_
    refine (congrArg (Elements.lift _ ≫ ·) ((O.toSurface_relabelAt (swapFirst 0) _ _ _).trans
      (congrArg (PlaneMultiplication.relabelHom K _ _ ≫ ·) (B.toSurface_comparisonAt_inv O
        (L.join 0 y₀) b (Fin.cons a Fin.elim0) (B.comparisonAt O y₀ a Fin.elim0).inv)))).trans ?_
    simp only [DiscElements.Beside.pushed, Category.assoc]
  -- the start is carried to the end along the halves and the attachment
  have h₃ : move X₁ (γ.map (R.map 2).continuous) = X₂ := by
    refine (move_congr X₁ hγ.symm).trans ((move_trans X₁ _ _).symm.trans ?_)
    have e₁ : move X₁ (pathPostcomp hC W.halves D.attachBase (attach_source (B := B) (L := L))
        (Category.assoc W.twice T.mulBase D.attachBase)) =
        W.hom a b ≫ (T.mul a b ≫ D.attach _ (a ⊗ b) ≫ Elements.lift (e.functor.map Z)) := by
      refine Eq.trans ?_ ((congrArg (· ≫ (D.attach _ (a ⊗ b) ≫ Elements.lift (e.functor.map Z)))
        (W.hom_comp_mul a b)).trans (Category.assoc _ _ _))
      refine Eq.trans ?_ (move_comp _ _ _).symm
      exact move_ext h₁ _ _ fun t => congrArg (W.halves t ≫ ·) (Category.comp_id _).symm
    have e₂ : W.hom a b ≫ move (T.mul a b ≫ D.attach _ (a ⊗ b)) assocPath ≫
        Elements.lift (e.functor.map Z) = B.pushed O y₀ a b ≫ D.attach _ b := by
      refine Eq.trans ?_ ((congrArg (· ≫ D.attach _ b) (htw a b)))
      rw [show Z = ass a b ≫ ((Φ.obj b).map (Pt a) ≫ (Φ.map (Rt.hom.app b)).app _) from rfl,
        e.functor.map_comp, ← lift_comp_lift]
      refine (congrArg (W.hom a b ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Elements.lift (e.functor.map ((Φ.obj b).map (Pt a) ≫
          (Φ.map (Rt.hom.app b)).app _))) (hassoc a b)).trans ((Category.assoc _ _ _).trans
            (congrArg (T.left a b ≫ ·) (D.liftMap_attach (Pt a) (Rt.hom.app b)).symm))))).trans ?_
      simp only [Category.assoc]
      rfl
    refine Eq.trans ?_ (e₂.trans h₂.symm)
    refine Eq.trans ?_ ((congrArg (W.hom a b ≫ ·) (move_comp _ _ _)).trans (comp_move _ _ _)).symm
    refine move_ext (e₁.trans (congrArg (W.hom a b ≫ ·) (Category.assoc _ _ _).symm)) _ _
      fun t => ?_
    exact congrArg₂ (· ≫ ·) (W.hom_base a b).symm (Category.comp_id (assocPath t)).symm
  have h₄ : ((O.surfaceValue e R).transport γ x).hom ≫ rest =
      ((O.surfaceOps e R).fuseAt (L.join 0 y₀) x).hom ≫
        (B.comparisonAt O y₀ (a ⊗ b) Fin.elim0).inv ≫ Z := by
    refine O.toSurface_injective ?_
    refine (O.toSurface_transport γ x rest).trans ((move_ext h₃.symm _
      (γ.map (R.map 2).continuous).symm fun t => rfl).trans ?_)
    exact (move_trans _ _ _).trans ((move_congr _ ⟨(Path.Homotopy.reflTransSymm _).symm⟩).trans
      (move_refl _))
  refine Eq.trans (b := (B.comparisonAt O y₀ (a ⊗ b) Fin.elim0).hom ≫
    ((O.surfaceOps e R).fuseAt (L.join 0 y₀) x).inv ≫
      ((O.surfaceValue e R).transport γ x).hom ≫ rest) ?_ ?_
  · simp only [DiscSystem.JoinLift.LiftedIso.tensorAt, Iso.trans_inv, Iso.symm_inv,
      Functor.mapIso_inv, Category.assoc]
    exact Category.assoc (B.comparisonAt O y₀ (a ⊗ b) Fin.elim0).hom _ _
  · refine (congrArg (fun z => _ ≫ _ ≫ z) h₄).trans ?_
    exact ((congrArg ((B.comparisonAt O y₀ (a ⊗ b) Fin.elim0).hom ≫ ·)
      (Iso.inv_hom_id_assoc _ _)).trans (Iso.hom_inv_id_assoc _ _))

variable [Limits.HasZeroMorphisms A] [K.one.Full] [K.one.Faithful]

include W in
/-- Acting twice on the system is the associativity of the attachment, up to twists. -/
theorem exists_tensorAt_inv
    (ass : ∀ a b, (Φ.obj (a ⊗ b)).obj ((O.surfaceValue e R).obj y₀ Fin.elim0) ⟶
      (Φ.obj b).obj ((Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0)))
    (assocPath : Path (T.mulBase ≫ D.attachBase) (T.leftBase ≫ D.attachBase))
    (hassoc : ∀ a b, move (T.mul a b ≫ D.attach _ (a ⊗ b)) assocPath ≫
      Elements.lift (e.functor.map (ass a b)) = T.left a b ≫ D.attach _ b)
    (γ : Path (R.system.pre (DiscConfiguration.pair 0) (L.join 0 y₀))
      (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (hγ : ((pathPostcomp hC W.halves D.attachBase (attach_source (B := B) (L := L))
        (Category.assoc _ _ _)).trans (pathPrecomp hC W.twice assocPath rfl
          W.attach_target)).Homotopic (γ.map (R.map 2).continuous)) :
    ∃ (Pt : ∀ a : A, (Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0) ⟶
        (Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) (Rt : 𝟭 A ≅ 𝟭 A),
      ∀ a b, ((DiscElements.Beside.liftedIso O B).tensorAt y₀ γ a b).inv =
        ass a b ≫ (Φ.obj b).map (Pt a) ≫ (Φ.map (Rt.hom.app b)).app _ :=
  have ⟨Pt, Rt, htw⟩ := W.exists_twists
  ⟨Pt, Rt, W.tensorAt_inv_of_twists ass assocPath hassoc γ hγ Pt Rt htw⟩

end TwiceData

end FactorizationHomology.Bridge

end
