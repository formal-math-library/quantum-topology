/-
Attaching a disc compares the action with the lifted joining.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachBeside

/-!
# The action compared with the lifted joining

Extending a map out of a value beside a label commutes with the maps of labels, with paths of
families and with renumbering, splitting and forgetting, the operations being shifted past the
label. So attaching compares the action with a lifted joining on the values of a round model.

## Main definitions

* `DiscElements.Beside.liftedIso`: the comparison.

## Main results

* `DiscElements.Beside.extend_map`, `extend_transport`, `extend_of_coordinates`: extending
  commutes with the maps of values and with the operations.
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
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A}
  {X₀ : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {M : Type uM} [Category.{vM} M] {e : M ≌ F.obj X₀} {Φ : A ⥤ M ⥤ M}
  {Xd : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}

namespace DiscElements.Beside

/-- The labels after the first. -/
abbrev tailSel {r : ℕ} (a : A) (X : Fin r → A) : K.pt (r + 1) (Fin.cons a X) ⟶ K.pt r X :=
  K.sel Fin.succ (Fin.succ_injective r) (Fin.cons a X) X (Fin.cons_succ (α := fun _ => A) a X)

variable [MonoidalCategory A] (O : PlaneMultiplication K)
  {R : RoundModel.{w, w + 1, uY} (configModel K.mem) X₀.1}
  {D : DiscElements K e Φ Xd} {join : ∀ r, C(R.system.Y r, R.system.Y (r + 1))}
  (B : D.Beside R join) {r : ℕ}

omit [MonoidalCategory A] in
/-- A map of the labels after the first, before picking them. -/
theorem lift_tailSel (a : A) {X X' : Fin r → A} (f : X ⟶ X') :
    Elements.lift ((K.mult (r + 1)).map (((Canon.DiscTuple.prepend A r).obj a).map f)) ≫
        tailSel a X' = tailSel a X ≫ Elements.lift ((K.mult r).map f) := by
  refine K.hom_ext fun i => ?_
  refine ((Category.assoc _ _ _).trans ((congrArg (Elements.lift _ ≫ ·) (K.sel_π _ _ _ _ i)).trans
    (K.lift_comp_πTo _ _ _))).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (tailSel a X ≫ ·)
    (K.lift_comp_π f i)).trans (K.sel_π_assoc _ _ _ _ i _))).symm
  refine Eq.trans ?_ (congrArg (· ≫ Elements.lift (K.one.map (f i)))
    (K.πTo_rfl (Fin.cons a X) i.succ).symm)
  exact congrArg (fun z => _ ≫ Elements.lift (K.one.map z)) (Category.comp_id (f i))

theorem extend_map (y : R.system.Y r) (a : A) {X X' : Fin r → A} (f : X ⟶ X') :
    Elements.lift ((K.mult (r + 1)).map (((Canon.DiscTuple.prepend A r).obj a).map f)) ≫
        B.extend O y a X' (𝟙 _) =
      B.extend O y a X ((((O.surfaceValue e R) r).obj ⟨y⟩).map f ≫ 𝟙 _) := by
  refine (D.isPairing _ a).hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans
      (congrArg (Elements.lift _ ≫ ·) (B.extend_fst O y a X' (𝟙 _)))).trans
      (Eq.trans ?_ (B.extend_fst O y a X _).symm)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ O.toSurface _)
      (lift_tailSel a f))).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (tailSel a X ≫ ·) (O.toSurface_map y f (𝟙 _)).symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (Elements.lift _ ≫ ·)
      (B.extend_snd O y a X' (𝟙 _))).trans (K.lift_comp_πTo _ _ _))).trans
      (Eq.trans ?_ (B.extend_snd O y a X _).symm)
    exact congrArg (fun z => _ ≫ Elements.lift (K.one.map z)) (Category.id_comp _)

omit [MonoidalCategory A] in
/-- A map of the label leaves the first part of a pair. -/
theorem liftMap_id_fst (m : M) {a b : A} (g : a ⟶ b) :
    D.liftMap (𝟙 m) g ≫ D.fst m b = D.fst m a := by
  rw [DiscElements.liftMap_fst, CategoryTheory.Functor.map_id, lift_id, Category.comp_id]

theorem extend_label (y : R.system.Y r) {a b : A} (g : a ⟶ b) (X : Fin r → A) :
    Elements.lift ((K.mult (r + 1)).map (((Canon.DiscTuple.prepend A r).map g).app X)) ≫
        B.extend O y b X (𝟙 _) =
      B.extend O y a X (𝟙 _) ≫ D.liftMap (𝟙 _) g := by
  refine (D.isPairing _ b).hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (Elements.lift _ ≫ ·)
      (B.extend_fst O y b X (𝟙 _))).trans (Category.assoc _ _ _).symm)).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans ((congrArg (B.extend O y a X (𝟙 _) ≫ ·)
        (liftMap_id_fst (D := D) _ g)).trans (B.extend_fst O y a X (𝟙 _)))).symm)
    refine congrArg (· ≫ O.toSurface _) (K.hom_ext fun i => ?_)
    refine ((Category.assoc _ _ _).trans ((congrArg (Elements.lift _ ≫ ·)
      (K.sel_π _ _ _ _ i)).trans (K.lift_comp_πTo _ _ _))).trans (Eq.trans ?_
      (K.sel_π _ _ _ _ i).symm)
    exact congrArg (fun z => _ ≫ Elements.lift (K.one.map z)) (Category.id_comp _)
  · refine ((Category.assoc _ _ _).trans ((congrArg (Elements.lift _ ≫ ·)
      (B.extend_snd O y b X (𝟙 _))).trans (K.lift_comp_πTo _ _ _))).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans ((congrArg (B.extend O y a X (𝟙 _) ≫ ·)
        (D.liftMap_snd (𝟙 _) g)).trans (B.extend_snd_assoc O y a X (𝟙 _) _))).symm)
    refine Eq.trans ?_ (congrArg (· ≫ Elements.lift (K.one.map g))
      (K.πTo_rfl (Fin.cons a X) 0).symm)
    exact congrArg (fun z => _ ≫ Elements.lift (K.one.map z)) (Category.comp_id g)

theorem extend_transport {y y' : R.system.Y r} (p : Path y y') (a : A) (X : Fin r → A) :
    move (B.extend O y' a X (𝟙 _)) ((p.symm.map (B.beside r).continuous).cast
        (B.extend_base O y' a X (𝟙 _)) rfl) =
      B.extend O y a X (((O.surfaceValue e R).transport p X).hom ≫ 𝟙 _) := by
  refine (D.isPairing _ a).hom_ext ?_ ?_
  · refine (move_comp _ _ _).trans (Eq.trans ?_ ((B.extend_fst O y a X _).trans
      ((congrArg (tailSel a X ≫ ·) (O.toSurface_transport p X (𝟙 _))).trans
        (comp_move _ _ _))).symm)
    refine move_ext (B.extend_fst O y' a X (𝟙 _)) _ _ fun t => ?_
    exact B.beside_fst (p.symm t)
  · refine (move_comp _ _ _).trans (((move_ext (B.extend_snd O y' a X (𝟙 _)) _ (Path.refl _)
      fun t => ?_).trans (move_refl _)).trans (B.extend_snd O y a X _).symm)
    exact (B.beside_snd (p.symm t)).trans (K.πTo_base _ _ _).symm

variable (a : A)

/-- Renumbering beside a label. -/
abbrev relabelBeside (τ : Equiv.Perm (Fin r)) (X : Fin r → A) :
    K.pt (r + 1) (Fin.cons a (X ∘ τ)) ⟶ K.pt (r + 1) (Fin.cons a X) :=
  Elements.lift ((K.mult (r + 1)).map (eqToHom (Canon.DiscTuple.cons_fixFirst A a τ X))) ≫
    PlaneMultiplication.relabelHom K (fixFirst τ) (Fin.cons a X)

/-- Splitting beside a label. -/
abbrev fuseBeside (X : Fin (r + 2) → A) :
    K.pt (r + 3) (Fin.cons a X) ⟶
      K.pt (r + 2) (Fin.cons a ((Canon.DiscTuple.merge A r).obj X)) :=
  Elements.lift ((K.mult (r + 3)).map (eqToHom (Canon.DiscJoining.cons_split a X))) ≫
    PlaneMultiplication.relabelHom K (rotateThree r) _ ≫ O.fuseHom _ ≫
    Elements.lift ((K.mult (r + 2)).map (eqToHom (Canon.DiscJoining.merge_split a X))) ≫
    PlaneMultiplication.relabelHom K (swapFirst r) _

/-- Forgetting beside a label. -/
abbrev unitBeside (X : Fin r → A) :
    K.pt (r + 1) (Fin.cons a X) ⟶ K.pt (r + 2) (Fin.cons a (Fin.cons (𝟙_ A) X)) :=
  O.dropHom (Fin.cons a X) ≫
    Elements.lift ((K.mult (r + 2)).map (eqToHom (Canon.DiscJoining.cons_addUnit a X))) ≫
    PlaneMultiplication.relabelHom K (swapFirst r) _

omit [MonoidalCategory A] in
theorem relabelBeside_tail (τ : Equiv.Perm (Fin r)) (X : Fin r → A) :
    relabelBeside a τ X ≫ tailSel a X =
      tailSel a (X ∘ τ) ≫ PlaneMultiplication.relabelHom K τ X := by
  refine K.hom_ext_πTo fun i => ?_
  simp only [relabelBeside, tailSel, PlaneMultiplication.relabelHom_eq_sel, Category.assoc,
    PlaneCoordinates.sel_πTo, PlaneCoordinates.lift_eqToHom_comp_πTo]
  rfl

omit [MonoidalCategory A] in
theorem relabelBeside_head (τ : Equiv.Perm (Fin r)) (X : Fin r → A) :
    relabelBeside a τ X ≫ K.πTo (Fin.cons a X) (0 : Fin (r + 1))
        (Fin.cons_zero (α := fun _ => A) a X) =
      K.πTo (Fin.cons a (X ∘ τ)) (0 : Fin (r + 1)) (Fin.cons_zero (α := fun _ => A) a _) := by
  simp only [relabelBeside, PlaneMultiplication.relabelHom_eq_sel, Category.assoc,
    PlaneCoordinates.sel_πTo, PlaneCoordinates.lift_eqToHom_comp_πTo]
  rfl

theorem fuseBeside_tail (X : Fin (r + 2) → A) :
    fuseBeside O a X ≫ tailSel a _ = tailSel a X ≫ O.fuseHom X := by
  refine K.hom_ext_πTo (Fin.cases ?_ fun i => ?_)
  · simp only [fuseBeside, tailSel, PlaneMultiplication.relabelHom_eq_sel, Category.assoc,
      PlaneCoordinates.sel_πTo, PlaneCoordinates.lift_eqToHom_comp_πTo]
    refine (congrArg (fun z => _ ≫ _ ≫ z) (O.fuseHom_πTo_zero _ _)).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) (O.fuseHom_πTo_zero _ _)).symm)
    erw [O.sel_mulAt, O.lift_eqToHom_mulAt, O.sel_mulAt]
    exact O.mulAt_congr _ (funext (Fin.cases rfl (Fin.cases rfl fun j => j.elim0))) _ _ _ _
  · simp only [fuseBeside, tailSel, PlaneMultiplication.relabelHom_eq_sel, Category.assoc,
      PlaneCoordinates.sel_πTo, PlaneCoordinates.lift_eqToHom_comp_πTo]
    refine (congrArg (fun z => _ ≫ _ ≫ z) (O.fuseHom_πTo_succ _ i.succ _)).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) (O.fuseHom_πTo_succ _ i _)).symm)
    erw [K.sel_πTo, K.lift_eqToHom_comp_πTo, K.sel_πTo]
    rfl

theorem fuseBeside_head (X : Fin (r + 2) → A) :
    fuseBeside O a X ≫ K.πTo (Fin.cons a ((Canon.DiscTuple.merge A r).obj X)) (0 : Fin (r + 2))
        (Fin.cons_zero (α := fun _ => A) a _) =
      K.πTo (Fin.cons a X) (0 : Fin (r + 3)) (Fin.cons_zero (α := fun _ => A) a _) := by
  simp only [fuseBeside, PlaneMultiplication.relabelHom_eq_sel, Category.assoc,
    PlaneCoordinates.sel_πTo, PlaneCoordinates.lift_eqToHom_comp_πTo]
  refine (congrArg (fun z => _ ≫ _ ≫ z) (O.fuseHom_πTo_succ _ 0 _)).trans ?_
  erw [K.sel_πTo, K.lift_eqToHom_comp_πTo]
  rfl

theorem unitBeside_tail (X : Fin r → A) :
    unitBeside O a X ≫ tailSel a _ = tailSel a X ≫ O.dropHom X := by
  refine K.hom_ext_πTo (Fin.cases ?_ fun i => ?_)
  · simp only [unitBeside, tailSel, PlaneMultiplication.relabelHom_eq_sel, Category.assoc,
      PlaneCoordinates.sel_πTo]
    erw [K.lift_eqToHom_comp_πTo]
    refine (O.dropHom_πTo_zero _ _).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (tailSel a X ≫ ·) (O.dropHom_πTo_zero _ _))).symm)
    exact (O.sel_unitAt _ _ _ _ _).symm
  · simp only [unitBeside, tailSel, PlaneMultiplication.relabelHom_eq_sel, Category.assoc,
      PlaneCoordinates.sel_πTo]
    erw [K.lift_eqToHom_comp_πTo]
    refine (O.dropHom_πTo_succ _ i.succ _).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (tailSel a X ≫ ·) (O.dropHom_πTo_succ _ i _))).symm)
    exact (K.sel_πTo _ _ _ _ i _).symm

theorem unitBeside_head (X : Fin r → A) :
    unitBeside O a X ≫ K.πTo (Fin.cons a (Fin.cons (𝟙_ A) X)) (0 : Fin (r + 2))
        (Fin.cons_zero (α := fun _ => A) a _) =
      K.πTo (Fin.cons a X) (0 : Fin (r + 1)) (Fin.cons_zero (α := fun _ => A) a _) := by
  simp only [unitBeside, PlaneMultiplication.relabelHom_eq_sel, Category.assoc,
    PlaneCoordinates.sel_πTo]
  erw [K.lift_eqToHom_comp_πTo]
  exact O.dropHom_πTo_succ _ 0 _

variable {a}

/-- A morphism of the labels which commutes with picking turns extensions into extensions. -/
theorem extend_of_coordinates {s : ℕ} {y : R.system.Y r} {z : R.system.Y s} {X : Fin r → A}
    {Z : Fin s → A} {g : (O.surfaceValue e R).obj y X ⟶ (O.surfaceValue e R).obj z Z}
    (Ĝ : K.pt (r + 1) (Fin.cons a X) ⟶ K.pt (s + 1) (Fin.cons a Z)) {t : K.pt r X ⟶ K.pt s Z}
    (ht : O.toSurface (g ≫ 𝟙 _) = t ≫ O.toSurface (𝟙 _))
    (h₁ : Ĝ ≫ tailSel a Z = tailSel a X ≫ t)
    (h₂ : Ĝ ≫ K.πTo (Fin.cons a Z) (0 : Fin (s + 1)) (Fin.cons_zero (α := fun _ => A) a _) =
      K.πTo (Fin.cons a X) (0 : Fin (r + 1)) (Fin.cons_zero (α := fun _ => A) a _)) :
    Ĝ ≫ B.extend O z a Z (𝟙 _) = B.extend O y a X (g ≫ 𝟙 _) := by
  refine (D.isPairing _ a).hom_ext ?_ ?_
  · rw [Category.assoc, extend_fst, extend_fst, ht, reassoc_of% h₁]
  · rw [Category.assoc, extend_snd, extend_snd, h₂]

/-! ### The comparison -/

theorem comparisonAt_map (y : R.system.Y r) (a : A) {X X' : Fin r → A} (f : X ⟶ X') :
    (Φ.obj a).map ((((O.surfaceValue e R) r).obj ⟨y⟩).map f) ≫
        (B.comparisonAt O y a X').hom =
      (B.comparisonAt O y a X).hom ≫ (((O.surfaceValue e R) (r + 1)).obj ⟨join r y⟩).map
        (((Canon.DiscTuple.prepend A r).obj a).map f) :=
  B.comparisonAt_square O y a X _ _ _ (fun h => O.toSurface_map (join r y) _ h)
    ((B.extend_map O y a f).trans (congrArg (B.extend O y a X) (Category.comp_id _)))

theorem comparisonAt_label (y : R.system.Y r) {a b : A} (g : a ⟶ b) (X : Fin r → A) :
    (Φ.map g).app ((O.surfaceValue e R).obj y X) ≫ (B.comparisonAt O y b X).hom =
      (B.comparisonAt O y a X).hom ≫ (((O.surfaceValue e R) (r + 1)).obj ⟨join r y⟩).map
        (((Canon.DiscTuple.prepend A r).map g).app X) := by
  refine (Iso.eq_comp_inv _).1 (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine (Iso.inv_comp_eq _).1 ?_
  refine O.toSurface_injective ?_
  have hb := B.toSurface_comparisonAt_inv O y b X (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hb
  have ha := B.toSurface_comparisonAt_inv O y a X (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at ha
  refine (O.toSurface_comp _ _).trans ?_
  rw [ha, Category.assoc]
  refine Eq.trans ?_ ((O.toSurface_map (join r y)
    (((Canon.DiscTuple.prepend A r).map g).app X) _).trans ((congrArg (Elements.lift _ ≫ ·)
      hb).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.attach _ b)
        (B.extend_label O y g X)).trans (Category.assoc _ _ _))))).symm
  rw [DiscElements.liftMap_attach, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

theorem comparisonAt_transport {y y' : R.system.Y r} (p : Path y y') (a : A) (X : Fin r → A) :
    (Φ.obj a).map ((O.surfaceValue e R).transport p X).hom ≫ (B.comparisonAt O y' a X).hom =
      (B.comparisonAt O y a X).hom ≫
        ((O.surfaceValue e R).transport (p.map (join r).continuous) (Fin.cons a X)).hom := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  refine O.toSurface_injective ?_
  have hb := B.toSurface_comparisonAt_inv O y' a X (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hb
  refine (B.toSurface_comparisonAt_inv O y a X _).trans (Eq.trans ?_
    (O.toSurface_transport (p.map (join r).continuous) _ _).symm)
  rw [← Category.comp_id ((O.surfaceValue e R).transport p X).hom, ← B.extend_transport O p a X,
    move_comp]
  exact move_ext hb.symm _ _ fun t => B.beside_attach (p.symm t)

section LiftedJoining

variable {M' : Type uS} [TopologicalSpace M'] {o : Canon.SurfaceOrientation M'}
  {φ : DiscSystem.Map R.system (DiscSystem.disc o)} {J : Canon.DiscJoining o o}
  {L : DiscSystem.JoinLift φ J}

/-- Attaching compares the action with the lifted joining. -/
def liftedIso (B : D.Beside R L.join) : L.LiftedIso (O.surfaceOps e R) Φ where
  comparison r := NatIso.ofComponents (fun a =>
      NatIso.ofComponents (fun y =>
        NatIso.ofComponents (fun X => B.comparisonAt O y.as a X)
          fun f => B.comparisonAt_map O y.as a f) <| by
        rintro y y' ⟨p⟩
        ext X
        exact B.comparisonAt_transport O p a X) <| by
      intro a b g
      ext y X
      exact B.comparisonAt_label O y.as g X
  comparison_relabel {r} τ y a X := Iso.ext <|
    B.comparisonAt_square O _ a _ _ _ (relabelBeside a τ X)
      (fun h => by
        refine (congrArg O.toSurface (Category.assoc _ _ _)).trans ?_
        refine (O.toSurface_cast (L.join_relabel τ y) _ _).trans ?_
        exact (congrArg (Elements.lift _ ≫ ·) (O.toSurface_relabelAt _ _ _ h)).trans
          (Category.assoc _ _ _).symm)
      ((extend_of_coordinates O B (relabelBeside a τ X) (O.toSurface_relabelAt τ y X (𝟙 _))
        (relabelBeside_tail a τ X) (relabelBeside_head a τ X)).trans
          (congrArg (B.extend O _ a _) (Category.comp_id _)))
  comparison_fuse {r} y a X := Iso.ext <|
    B.comparisonAt_square O _ a _ _ _ (fuseBeside O a X)
      (fun h => by
        simp only [DiscSystem.JoinLift.shiftFuseAt, Iso.trans_hom, Category.assoc]
        rw [O.toSurface_cast, O.toSurface_relabelAt, O.toSurface_fuseAt, O.toSurface_cast,
          O.toSurface_relabelAt])
      ((extend_of_coordinates O B (fuseBeside O a X) (O.toSurface_fuseAt y X (𝟙 _))
        (fuseBeside_tail O a X) (fuseBeside_head O a X)).trans
          (congrArg (B.extend O _ a _) (Category.comp_id _)))
  comparison_unit {r} y a X := Iso.ext <|
    B.comparisonAt_square O _ a _ _ _ (unitBeside O a X)
      (fun h => by
        simp only [DiscSystem.JoinLift.shiftUnitAt, Iso.trans_hom, Category.assoc]
        refine (O.toSurface_cast (L.join_drop y) rfl _).trans ?_
        rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.id_comp]
        refine (O.toSurface_unitAt _ _ _).trans (congrArg (O.dropHom _ ≫ ·) ?_)
        refine (O.toSurface_cast _ _ _).trans (congrArg (Elements.lift _ ≫ ·) ?_)
        exact O.toSurface_relabelAt _ _ _ h)
      ((extend_of_coordinates O B (unitBeside O a X) (O.toSurface_unitAt y X (𝟙 _))
        (unitBeside_tail O a X) (unitBeside_head O a X)).trans
          (congrArg (B.extend O _ a _) (Category.comp_id _)))

end LiftedJoining

end DiscElements.Beside

end FactorizationHomology.Bridge

end
