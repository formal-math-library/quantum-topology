/-
Two discs attached at a family of no discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachLifted
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachTwoData

/-!
# Two discs attached at a family of no discs

At a family `y₀` of no discs two planes map to the object beside two discs, keeping both. Two labels
extend along this morphism. Multiplying then agrees, along the halves of a disc, with fusing and
extending; attaching the first disc then agrees with extending twice up to twists of the two
parts, one depending on the first label alone, the other natural in the second.

## Main definitions

* `FactorizationHomology.Bridge.TwiceData`: the morphism of two planes and the path of halves.
* `TwiceData.hom`, `DiscElements.Beside.pushed`: the extension of two labels, and extending twice.

## Main results

* `TwiceData.hom_comp_mul`, `TwiceData.exists_twists`.
-/

universe vA uA v u w vM uM uY uS

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements
open Canon (DiscConfiguration fixFirst swapFirst rotateThree)

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A} (O : PlaneMultiplication K)
  {X₀ : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {M : Type uM} [Category.{vM} M] {e : M ≌ F.obj X₀} {Φ : A ⥤ M ⥤ M}
  {Xd : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {R : RoundModel.{w, w + 1, uY} (configModel K.mem) X₀.1} {D : DiscElements K e Φ Xd}
  {join : ∀ r, C(R.system.Y r, R.system.Y (r + 1))}

/-- Two planes beside a family of no discs, and the halves of a disc as they multiply there. -/
structure TwiceData (B : D.Beside R join) (y₀ : R.system.Y 0)
    {Xt : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
      P D}}
    (T : TwoDiscElements D ((O.surfaceValue e R).obj y₀ Fin.elim0) Xt) where
  /-- The two planes. -/
  twice : planes 2 ⟶ Xt.1
  twice_fst : twice ≫ T.mulBase ≫ D.fstBase = pick Fin.elim0 ≫ R.map 0 y₀
  twice_two : twice ≫ T.twoBase = 𝟙 _
  twice_left : twice ≫ T.leftBase = pick (swapFirst 0).symm ≫ B.beside 1 (join 0 y₀)
  /-- The embedding by which the discs multiply beside the object. -/
  mulBase₂ : planes.{w} 2 ⟶ planes 1
  /-- The motion of the halves to it. -/
  mulPath : Path (configHom (DiscConfiguration.pair 0)) mulBase₂
  mul_snd : ∀ a b, T.mul a b ≫ D.snd _ (a ⊗ b) = T.two a b ≫
    move (O.mulTo (Fin.cons a (Fin.cons b Fin.elim0)) (a := a ⊗ b) rfl)
      (mulPath.cast (O.mulTo_base _ _) rfl)
  /-- The halves beside the family. -/
  halves : Path (configHom (DiscConfiguration.pair 0) ≫ B.beside 0 y₀) (twice ≫ T.mulBase)
  halves_fst : ∀ t, halves t ≫ D.fstBase = pick Fin.elim0 ≫ R.map 0 y₀
  halves_snd : ∀ t, halves t ≫ D.sndBase = mulPath t

namespace DiscElements.Beside

variable (B : D.Beside R join) (y₀ : R.system.Y 0) (a b : A)

omit [Category.{vA} A] [MonoidalCategory A] in
theorem cons_cons_one : (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → A) 1 = b :=
  rfl

/-- The second label extends the first extension. -/
def pushed : K.pt 2 (Fin.cons a (Fin.cons b Fin.elim0)) ⟶
    D.pt ((Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) b :=
  Elements.lift ((K.mult 2).map
      (eqToHom (Canon.DiscTuple.cons_swapFirst a b Fin.elim0))) ≫
    PlaneMultiplication.relabelHom K (swapFirst 0) (Fin.cons b (Fin.cons a Fin.elim0)) ≫
      B.extend O (join 0 y₀) b (Fin.cons a Fin.elim0) (B.comparisonAt O y₀ a Fin.elim0).inv

theorem pushed_base :
    Hom.base (B.pushed O y₀ a b) = pick (swapFirst 0).symm ≫ B.beside 1 (join 0 y₀) := by
  rw [pushed, comp_base, comp_base, B.extend_base, PlaneMultiplication.relabelHom_eq_sel,
    PlaneCoordinates.sel_base]
  exact Category.id_comp _

theorem pushed_fst : B.pushed O y₀ a b ≫ D.fst _ b =
    K.sel (fun _ : Fin 1 => (0 : Fin 2)) (Function.injective_of_subsingleton _)
        (Fin.cons a (Fin.cons b Fin.elim0)) (Fin.cons a Fin.elim0)
        (Fin.cases rfl fun i => i.elim0) ≫
      O.toSurface (B.comparisonAt O y₀ a Fin.elim0).inv := by
  rw [pushed, Category.assoc, Category.assoc, B.extend_fst,
    PlaneMultiplication.relabelHom_eq_sel, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ O.toSurface _) (K.hom_ext_πTo (Fin.cases ?_ fun i => i.elim0))
  simp only [Category.assoc, PlaneCoordinates.sel_πTo]
  erw [K.lift_eqToHom_comp_πTo]
  rfl

theorem pushed_snd : B.pushed O y₀ a b ≫ D.snd _ b =
    K.πTo (Fin.cons a (Fin.cons b Fin.elim0)) (1 : Fin 2) (cons_cons_one a b) := by
  rw [pushed, Category.assoc, Category.assoc, B.extend_snd,
    PlaneMultiplication.relabelHom_eq_sel, K.sel_πTo]
  erw [K.lift_eqToHom_comp_πTo]
  rfl

end DiscElements.Beside

namespace TwiceData

variable {B : D.Beside R join} {y₀ : R.system.Y 0}
  {Xt : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {T : TwoDiscElements D ((O.surfaceValue e R).obj y₀ Fin.elim0) Xt} {O}
  (W : TwiceData O B y₀ T) (a b : A)

/-- The labels at no discs. -/
abbrev noneSel : K.pt 2 (Fin.cons a (Fin.cons b Fin.elim0)) ⟶ K.pt 0 Fin.elim0 :=
  K.sel Fin.elim0 elim0_injective _ _ fun i => i.elim0

/-- Two labels, beside the two discs. -/
def hom : K.pt 2 (Fin.cons a (Fin.cons b Fin.elim0)) ⟶ T.pt a b :=
  (T.isPairing a b).pair W.twice (noneSel a b ≫ O.toSurface (𝟙 _)) (𝟙 _) W.twice_fst W.twice_two

theorem hom_base : Hom.base (W.hom a b) = W.twice :=
  IsPairing.pair_base ..

@[reassoc]
theorem hom_fst : W.hom a b ≫ T.fst a b = noneSel a b ≫ O.toSurface (𝟙 _) :=
  IsPairing.pair_fst ..

@[reassoc]
theorem hom_two : W.hom a b ≫ T.two a b = 𝟙 _ :=
  IsPairing.pair_snd ..

theorem isIso_toSurface_id {r : ℕ} (y : R.system.Y r) (X : Fin r → A) :
    IsIso (Hom.fibre (O.toSurface (𝟙 ((O.surfaceValue e R).obj y X)))) := by
  change IsIso (e.counitInv.app _ ≫ e.functor.map (𝟙 _))
  exact IsIso.comp_isIso' (e.counitIso.app _).isIso_inv inferInstance

theorem isIso_hom : IsIso (Hom.fibre (W.hom a b)) := by
  have := isIso_toSurface_id (O := O) (e := e) (R := R) y₀ (Fin.elim0 : Fin 0 → A)
  have := isIso_fibre_comp' (noneSel (K := K) a b)
    (O.toSurface (𝟙 ((O.surfaceValue e R).obj y₀ Fin.elim0)))
  have : IsIso (Hom.fibre (𝟙 (K.pt 2 (Fin.cons a (Fin.cons b Fin.elim0))))) :=
    ((F.mapId _).app _).isIso_hom
  exact IsPairing.isIso_pair ..

/-- Extending is natural in both labels. -/
theorem hom_natural {a' b' : A} (f : a ⟶ a') (g : b ⟶ b') :
    Elements.lift ((K.mult 2).map ((labelPair A).map (show (a, b) ⟶ (a', b') from (f, g)))) ≫
        W.hom a' b' = W.hom a b ≫ T.liftMap f g := by
  refine (T.isPairing a' b').hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (Elements.lift _ ≫ ·)
      (W.hom_fst a' b')).trans (Category.assoc _ _ _).symm)).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans ((congrArg (W.hom a b ≫ ·) (T.liftMap_fst f g)).trans
          (W.hom_fst a b))).symm)
    exact congrArg (· ≫ O.toSurface _) (K.hom_ext fun i => i.elim0)
  · refine ((Category.assoc _ _ _).trans ((congrArg (Elements.lift _ ≫ ·)
      (W.hom_two a' b')).trans (Category.comp_id _))).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans ((congrArg (W.hom a b ≫ ·) (T.liftMap_two f g)).trans
          (W.hom_two_assoc a b _))).symm)
    rfl

/-- Fusing, then extending, carried along the halves, is multiplying. -/
theorem hom_comp_mul :
    move (O.fuseHom (Fin.cons a (Fin.cons b Fin.elim0)) ≫
        B.extend O y₀ (a ⊗ b) Fin.elim0 (𝟙 _))
      (W.halves.cast (congrArg (configHom (DiscConfiguration.pair 0) ≫ ·)
        (B.extend_base O y₀ (a ⊗ b) Fin.elim0 (𝟙 _))) rfl) = W.hom a b ≫ T.mul a b := by
  refine (D.isPairing _ (a ⊗ b)).hom_ext ?_ ?_
  · refine (move_comp _ _ _).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (W.hom_fst a b)).symm)
    have h : (O.fuseHom (Fin.cons a (Fin.cons b Fin.elim0)) ≫
        B.extend O y₀ (a ⊗ b) Fin.elim0 (𝟙 _)) ≫ D.fst _ (a ⊗ b) =
          noneSel a b ≫ O.toSurface (𝟙 _) := by
      refine (Category.assoc _ _ _).trans ((congrArg (O.fuseHom _ ≫ ·)
        (B.extend_fst O y₀ (a ⊗ b) Fin.elim0 (𝟙 _))).trans ?_)
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ O.toSurface _) (K.hom_ext fun i => i.elim0))
    exact (move_ext h _ (Path.refl _) fun t => W.halves_fst t).trans (move_refl _)
  · refine (move_comp _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (W.hom a b ≫ ·) (W.mul_snd a b)).trans
        ((W.hom_two_assoc a b _)))).symm)
    refine move_ext ?_ _ _ fun t => W.halves_snd t
    refine (Category.assoc _ _ _).trans ((congrArg (O.fuseHom _ ≫ ·)
      (B.extend_snd O y₀ (a ⊗ b) Fin.elim0 (𝟙 _))).trans ?_)
    refine (O.fuseHom_πTo_zero _ _).trans ((O.sel_mulTo (y := Fin.cons a (Fin.cons b Fin.elim0))
      (firstTwo_injective 0) _ (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)) rfl).symm.trans ?_)
    refine (congrArg (· ≫ O.mulTo _ rfl) (K.hom_ext_πTo (Fin.cases ?_
      (Fin.cases ?_ fun i => i.elim0)))).trans (Category.id_comp _)
    · rw [K.sel_πTo, Category.id_comp]
      rfl
    · rw [K.sel_πTo, Category.id_comp]
      rfl

section Twists

variable [Limits.HasZeroMorphisms A] [K.one.Full] [K.one.Faithful]

/-- Attaching the first disc is extending twice, up to twists of the two parts. -/
theorem exists_twists : ∃ (Pt : ∀ a : A,
      (Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0) ⟶
        (Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) (Rt : 𝟭 A ≅ 𝟭 A),
    ∀ a b, W.hom a b ≫ T.left a b ≫ D.liftMap (Pt a) (Rt.hom.app b) = B.pushed O y₀ a b := by
  have hbase : ∀ a b, Hom.base (B.pushed O y₀ a b) = Hom.base (W.hom a b ≫ T.left a b) :=
    fun a b => (B.pushed_base O y₀ a b).trans
      (W.twice_left.symm.trans (congrArg (· ≫ T.leftBase) (W.hom_base a b)).symm)
  have hiso : ∀ a b, IsIso (Hom.fibre (W.hom a b ≫ T.left a b)) := fun a b =>
    have := W.isIso_hom a b
    isIso_fibre_comp' _ _
  have hfst : ∀ a b, IsIso (Hom.fibre ((W.hom a b ≫ T.left a b) ≫ D.fst _ b)) := fun a b =>
    have := hiso a b
    isIso_fibre_comp' _ _
  have hsnd : ∀ a b, IsIso (Hom.fibre ((W.hom a b ≫ T.left a b) ≫ D.snd _ b)) := fun a b =>
    have := hiso a b
    isIso_fibre_comp' _ _
  have hP : ∀ a b, ∃ φ : (Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0) ⟶ _,
      ((W.hom a b ≫ T.left a b) ≫ D.fst _ b) ≫ Elements.lift (e.functor.map φ) =
        B.pushed O y₀ a b ≫ D.fst _ b := fun a b => by
    have := hfst a b
    obtain ⟨φ, hφ, -⟩ := existsUnique_comp_lift ((W.hom a b ≫ T.left a b) ≫ D.fst _ b)
      (B.pushed O y₀ a b ≫ D.fst _ b) (congrArg (· ≫ D.fstBase) (hbase a b))
    exact ⟨e.functor.preimage φ, by rw [Functor.map_preimage]; exact hφ⟩
  have hR : ∀ a b, ∃ ρ : b ⟶ b, IsIso ρ ∧
      ((W.hom a b ≫ T.left a b) ≫ D.snd _ b) ≫ Elements.lift (K.one.map ρ) =
        B.pushed O y₀ a b ≫ D.snd _ b := fun a b => by
    have := hsnd a b
    obtain ⟨φ, hφ, -⟩ := existsUnique_comp_lift ((W.hom a b ≫ T.left a b) ≫ D.snd _ b)
      (B.pushed O y₀ a b ≫ D.snd _ b) (congrArg (· ≫ D.sndBase) (hbase a b))
    have h₁ : IsIso (Hom.fibre (B.pushed O y₀ a b ≫ D.snd _ b)) := by
      rw [B.pushed_snd]
      infer_instance
    rw [← hφ, comp_lift] at h₁
    have := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (hsnd a b) h₁
    exact ⟨K.one.preimage φ, @isIso_of_fully_faithful _ _ _ _ K.one _ _ _ _ _
      (by rw [Functor.map_preimage]; exact this), by rw [Functor.map_preimage]; exact hφ⟩
  choose Pt₂ hPt using hP
  choose Rt₂ hRt₁ hRt using hR
  have hnat : ∀ {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b'),
      Elements.lift ((K.mult 2).map ((labelPair A).map (show (a, b) ⟶ (a', b') from (f, g)))) ≫
          (W.hom a' b' ≫ T.left a' b') =
        (W.hom a b ≫ T.left a b) ≫ D.liftMap ((Φ.map f).app _) g := fun {a a' b b'} f g =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.left a' b') (W.hom_natural a b f g)).trans
      ((Category.assoc _ _ _).trans ((congrArg (W.hom a b ≫ ·) (T.liftMap_left f g)).trans
        (Category.assoc _ _ _).symm)))
  have hPb : ∀ a b b', Pt₂ a b = Pt₂ a b' := fun a b b' => by
    have := hfst a b
    refine e.functor.map_injective
      (lift_injective_comp ((W.hom a b ≫ T.left a b) ≫ D.fst _ b) ?_)
    have h : Elements.lift ((K.mult 2).map ((labelPair A).map
        (show (a, b) ⟶ (a, b') from (𝟙 a, 0)))) ≫ ((W.hom a b' ≫ T.left a b') ≫ D.fst _ b') =
        (W.hom a b ≫ T.left a b) ≫ D.fst _ b := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.fst _ b') (hnat _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg ((W.hom a b ≫ T.left a b) ≫ ·) ?_)))
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
      exact DiscElements.Beside.liftMap_id_fst _ _
    refine (hPt a b).trans (Eq.trans ?_ (congrArg (· ≫ Elements.lift (e.functor.map (Pt₂ a b'))) h))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (Elements.lift _ ≫ ·) (hPt a b'))).symm
    rw [B.pushed_fst, B.pushed_fst]
    refine Eq.trans (congrArg (· ≫ O.toSurface _) (K.hom_ext (Fin.cases ?_ fun i => i.elim0)))
      (Category.assoc _ _ _)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (Elements.lift _ ≫ ·)
      (K.sel_π _ _ _ _ 0)).trans (K.lift_comp_πTo _ _ _))).symm
    refine (K.sel_π _ _ _ _ 0).trans ?_
    exact congrArg (fun z => _ ≫ Elements.lift (K.one.map z)) (Category.id_comp _).symm
  have hRab : ∀ {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b'),
      g ≫ Rt₂ a' b' = Rt₂ a b ≫ g := fun {a a' b b'} f g => by
    have := hsnd a b
    refine K.one.map_injective (lift_injective_comp ((W.hom a b ≫ T.left a b) ≫ D.snd _ b) ?_)
    have h : Elements.lift ((K.mult 2).map ((labelPair A).map
        (show (a, b) ⟶ (a', b') from (f, g)))) ≫ ((W.hom a' b' ≫ T.left a' b') ≫ D.snd _ b') =
        ((W.hom a b ≫ T.left a b) ≫ D.snd _ b) ≫ Elements.lift (K.one.map g) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.snd _ b') (hnat f g)).trans
        ((Category.assoc _ _ _).trans ((congrArg ((W.hom a b ≫ T.left a b) ≫ ·)
          (D.liftMap_snd _ g)).trans (Category.assoc _ _ _).symm)))
    have hp : Elements.lift ((K.mult 2).map ((labelPair A).map
        (show (a, b) ⟶ (a', b') from (f, g)))) ≫ (B.pushed O y₀ a' b' ≫ D.snd _ b') =
        (B.pushed O y₀ a b ≫ D.snd _ b) ≫ Elements.lift (K.one.map g) := by
      refine ((congrArg (Elements.lift _ ≫ ·) (B.pushed_snd O y₀ a' b')).trans
        (K.lift_comp_πTo _ _ _)).trans (Eq.trans ?_
          (congrArg (· ≫ Elements.lift (K.one.map g)) (B.pushed_snd O y₀ a b)).symm)
      refine Eq.trans ?_ (congrArg (· ≫ Elements.lift (K.one.map g))
        (K.πTo_rfl (Fin.cons a (Fin.cons b Fin.elim0)) 1).symm)
      exact congrArg (fun z => _ ≫ Elements.lift (K.one.map z)) (Category.comp_id g)
    rw [K.one.map_comp, K.one.map_comp, ← lift_comp_lift, ← lift_comp_lift]
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Elements.lift (K.one.map (Rt₂ a' b')))
      h.symm).trans ((Category.assoc _ _ _).trans ((congrArg (Elements.lift _ ≫ ·)
        (hRt a' b')).trans hp)))).trans ((congrArg (· ≫ Elements.lift (K.one.map g))
          (hRt a b)).symm.trans (Category.assoc _ _ _))
  refine ⟨fun a => Pt₂ a a, NatIso.ofComponents
    (fun b => @asIso _ _ _ _ (Rt₂ b b) (hRt₁ b b))
    (fun {b b'} g => hRab g g), fun a b => ?_⟩
  refine (D.isPairing _ b).hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (W.hom a b ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (T.left a b ≫ ·) (D.liftMap_fst _ _)))).trans ?_))
    show W.hom a b ≫ T.left a b ≫ D.fst _ b ≫ Elements.lift (e.functor.map (Pt₂ a a)) = _
    rw [hPb a a b]
    simpa only [Category.assoc] using hPt a b
  · refine ((Category.assoc _ _ _).trans ((congrArg (W.hom a b ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (T.left a b ≫ ·) (D.liftMap_snd _ _)))).trans ?_))
    show W.hom a b ≫ T.left a b ≫ D.snd _ b ≫ Elements.lift (K.one.map (Rt₂ b b)) = _
    rw [show Rt₂ b b = Rt₂ a b from by simpa using hRab (0 : a ⟶ b) (𝟙 b)]
    simpa only [Category.assoc] using hRt a b

end Twists

end TwiceData

end FactorizationHomology.Bridge

end
