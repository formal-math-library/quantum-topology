/-
The five equations of the standard motions, and their consequences beside further planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Words

/-!
# Motions on coordinates

A multiplication and a unit at families of planes are balanced when the standard motions of one,
two and three planes carry the words of generators to one another with the associator, the
unitors, the braiding and the twist. The same then holds beside any number of further planes:
such motions move the first coordinate and keep the others.

## Main definitions

* `PlaneMultiplication.IsBalanced`: the five equations.

## Main results

* `PlaneMultiplication.move_eq_of_first`: from the first planes to all.
* `PlaneMultiplication.IsBalanced.move_assocRight` and the others.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A} {k m n r : ℕ}

/-- A plane kept by a configuration, read after it. -/
theorem configHom_comp_planeProj_kept (c : DiscConfiguration m n) {a : Fin m} {j : Fin n}
    (ha : c.target a = j) (hc : c.centre a = 0) (hs : c.scale a = 1)
    (h : ∀ i, i ≠ a → c.target i ≠ j) : configHom.{w} c ≫ planeProj j = planeProj a := by
  refine toHom_comp_planeProj _ ha ?_ h
  rw [complexMap_spreadConfig, hc, hs]
  exact spreadMap_zero_one

/-- The planes that a configuration sends to one, read after it. -/
theorem configHom_comp_planeProj_part (c : DiscConfiguration m n) (c₀ : DiscConfiguration k 1)
    {s : Fin k → Fin m} (hs : Function.Injective s) {j : Fin n}
    (hj : ∀ a, c.target (s a) = j) (h : ∀ i, (∀ a, s a ≠ i) → c.target i ≠ j)
    (hc : ∀ a, c.centre (s a) = c₀.centre a) (hscale : ∀ a, c.scale (s a) = c₀.scale a) :
    configHom.{w} c ≫ planeProj j = pick s ≫ configHom c₀ := by
  refine toHom_comp_planeProj_eq_pick _ _ hs hj h fun a => ?_
  show planeCoords ∘ spreadMap (c.centre (s a)) (c.scale (s a)) ∘ planeCoords.symm = _
  rw [hc, hscale]
  rfl

/-- A path of morphisms of the configurations of a motion, run backwards. -/
def motionBack (M : DiscMotion m n) {Z : C(DiscConfiguration m n, planes.{w} m ⟶ planes.{w} n)}
    {g : planes.{w} m ⟶ planes.{w} n} (h : g = Z (M.config 1)) :
    Path g (Z (M.config 0)) where
  toFun t := Z (M.config (σ t))
  continuous_toFun :=
    Z.continuous.comp ((continuous_motion_config M).comp unitInterval.continuous_symm)
  source' := by rw [unitInterval.symm_zero]; exact h.symm
  target' := by rw [unitInterval.symm_one]

theorem motionBack_apply (M : DiscMotion m n)
    {Z : C(DiscConfiguration m n, planes.{w} m ⟶ planes.{w} n)}
    {g : planes.{w} m ⟶ planes.{w} n} (h : g = Z (M.config 1)) (t : I) :
    motionBack M h t = Z (M.config (σ t)) :=
  rfl

namespace PlaneMultiplication

/-- Morphisms compared by a motion among the first planes are compared by it beside the others. -/
theorem move_eq_of_first (M : DiscMotion m (r + 1)) (M₀ : DiscMotion k 1) {X : Fin m → A}
    {X₀ : Fin k → A} {y : A} {T : Fin r → A} {W W' : K.pt m X ⟶ K.pt (r + 1) (Fin.cons y T)}
    {W₀ W₀' : K.pt k X₀ ⟶ K.pt (0 + 1) (Fin.cons y Fin.elim0)} {s : Fin k → Fin m}
    (hs : Function.Injective s) {e : ∀ i, X (s i) = X₀ i}
    {e' : ∀ i, (Fin.cons y T : Fin (r + 1) → A) (keepFirst Fin.elim0 i) =
      (Fin.cons y Fin.elim0 : Fin (0 + 1) → A) i}
    (h₀ : W ≫ K.sel _ (keepFirst_injective elim0_injective) _ _ e' = K.sel s hs X X₀ e ≫ W₀)
    (h₀' : W' ≫ K.sel _ (keepFirst_injective elim0_injective) _ _ e' = K.sel s hs X X₀ e ≫ W₀')
    (hbase : Hom.base W = configHom (M.config 1))
    (hbase₀ : Hom.base W₀ = configHom (M₀.config 1))
    (H : ∀ g (γ : Path (Hom.base W₀) g), (∀ t, γ t = configHom (M₀.config (σ t))) →
      Elements.move W₀ γ = W₀')
    (hfirst : ∀ t, configHom.{w} (M.config t) ≫ planeProj 0 = pick s ≫ configHom (M₀.config t))
    (hsucc : ∀ j, W ≫ K.π (Fin.cons y T) (Fin.succ j) = W' ≫ K.π (Fin.cons y T) (Fin.succ j))
    (hkept : ∀ t (j : Fin r), configHom.{w} (M.config t) ≫ planeProj j.succ =
      configHom (M.config 1) ≫ planeProj j.succ)
    {g : planes.{w} m ⟶ planes.{w} (r + 1)} (γ : Path (Hom.base W) g)
    (ht : ∀ t, γ t = configHom (M.config (σ t))) : Elements.move W γ = W' := by
  refine K.hom_ext (Fin.cases ?_ fun j => ?_)
  · have h : K.π (Fin.cons y T) 0 = K.sel _ (keepFirst_injective elim0_injective) _ _ e' ≫
        K.πTo (Fin.cons y Fin.elim0) 0 rfl :=
      ((K.sel_πTo _ _ _ e' 0 rfl).trans (K.πTo_rfl _ _)).symm
    refine (move_comp _ _ γ).trans ?_
    have k₀ : ∀ (V : K.pt m X ⟶ K.pt (r + 1) (Fin.cons y T))
        (V₀ : K.pt k X₀ ⟶ K.pt (0 + 1) (Fin.cons y Fin.elim0)),
        V ≫ K.sel _ (keepFirst_injective elim0_injective) _ _ e' = K.sel s hs X X₀ e ≫ V₀ →
        V ≫ K.π (Fin.cons y T) 0 =
          K.sel s hs X X₀ e ≫ V₀ ≫ K.πTo (Fin.cons y Fin.elim0) 0 rfl :=
      fun V V₀ hV => (congrArg (V ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hV).trans (Category.assoc _ _ _)))
    refine Eq.trans ?_ (k₀ W' W₀' h₀').symm
    refine Eq.trans ?_ (congrArg (fun V => K.sel s hs X X₀ e ≫ V ≫ _)
      (H _ (motionBack M₀ hbase₀) (motionBack_apply M₀ hbase₀)))
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (move_comp _ _ _)).trans (comp_move _ _ _)).symm
    refine move_ext (k₀ W W₀ h₀) _ _ fun t => ?_
    show γ t ≫ planeProj 0 = pick s ≫ configHom (M₀.config (σ t)) ≫
      Hom.base (K.πTo (Fin.cons y Fin.elim0) 0 rfl)
    rw [ht, hfirst, K.πTo_base, planeProj_zero, Category.comp_id]
  · rw [move_comp, ← hsucc]
    refine move_eq_self _ _ fun t => ?_
    show γ t ≫ planeProj j.succ = Hom.base W ≫ planeProj j.succ
    rw [ht, hkept, hbase]

variable [MonoidalCategory A] (O : PlaneMultiplication K)

theorem fuseTo_base {X : Fin (r + 2) → A} {Y : Fin (r + 1) → A}
    (h : (DiscTuple.merge A r).obj X = Y) :
    Hom.base (O.fuseTo X Y h) = configHom (DiscConfiguration.pair r) :=
  Category.comp_id _

theorem dropTo_base {X : Fin r → A} {Y : Fin (r + 1) → A}
    (h : (DiscTuple.addUnit A r).obj X = Y) :
    Hom.base (O.dropTo X Y h) = configHom (DiscConfiguration.drop r) :=
  Category.comp_id _

variable (a b c : A) (T : Fin r → A)

theorem assocRight_base :
    Hom.base (O.assocRight a b c T) = configHom ((DiscMotion.assoc r).config 1) := by
  rw [config_assoc_one, ← configHom_comp, ← configHom_comp, ← configHom_comp, configHom_relabel,
    configHom_relabel]
  exact congrArg₂ (fun f g => pick _ ≫ f ≫ pick _ ≫ g) (O.fuseTo_base _) (O.fuseTo_base _)

theorem braidRight_base :
    Hom.base (O.braidRight a b T) = configHom ((DiscMotion.halfTurn r).config 1) := by
  rw [config_halfTurn_one, ← configHom_comp, configHom_relabel]
  exact congrArg (pick _ ≫ ·) (O.fuseTo_base _)

omit [MonoidalCategory A] in
theorem id_base_grow (X : Fin (r + 1) → A) (ε : ℂ) (hε : ‖ε‖ = 1) :
    Hom.base (𝟙 (K.pt (r + 1) X)) = configHom ((DiscMotion.grow r ε hε).config 1) := by
  rw [config_grow_one, configHom_relabel_one]
  rfl

omit [MonoidalCategory A] in
theorem id_base_fullTurn (X : Fin (r + 1) → A) :
    Hom.base (𝟙 (K.pt (r + 1) X)) = configHom ((DiscMotion.fullTurn r).config 1) := by
  rw [config_fullTurn_one, configHom_relabel_one]
  rfl

/-- The standard motions of one, two and three planes act as the structure of the balanced
category. -/
structure IsBalanced [BraidedCategory A] [BalancedBraided A] : Prop where
  assoc : ∀ a b c g (γ : Path (Hom.base (O.assocRight a b c (Fin.elim0 : Fin 0 → A))) g),
    (∀ t, γ t = configHom ((DiscMotion.assoc 0).config (σ t))) →
      Elements.move (O.assocRight a b c Fin.elim0) γ = O.assocLeft a b c Fin.elim0
  unit_left : ∀ a g
      (γ : Path (Hom.base (𝟙 (K.pt (0 + 1) (Fin.cons a (Fin.elim0 : Fin 0 → A))))) g),
    (∀ t, γ t = configHom ((DiscMotion.grow 0 1 norm_one).config (σ t))) →
      Elements.move (𝟙 _) γ = O.unitLeftWord a Fin.elim0
  unit_right : ∀ a g
      (γ : Path (Hom.base (𝟙 (K.pt (0 + 1) (Fin.cons a (Fin.elim0 : Fin 0 → A))))) g),
    (∀ t, γ t = configHom ((DiscMotion.grow 0 (-1) (by simp)).config (σ t))) →
      Elements.move (𝟙 _) γ = O.unitRightWord a Fin.elim0
  braiding : ∀ a b g (γ : Path (Hom.base (O.braidRight a b (Fin.elim0 : Fin 0 → A))) g),
    (∀ t, γ t = configHom ((DiscMotion.halfTurn 0).config (σ t))) →
      Elements.move (O.braidRight a b Fin.elim0) γ = O.braidLeft a b Fin.elim0
  twist : ∀ a g
      (γ : Path (Hom.base (𝟙 (K.pt (0 + 1) (Fin.cons a (Fin.elim0 : Fin 0 → A))))) g),
    (∀ t, γ t = configHom ((DiscMotion.fullTurn 0).config (σ t))) →
      Elements.move (𝟙 _) γ =
        Elements.lift ((K.mult 1).map
          (DiscTuple.consIso (BalancedBraided.twist a) (Fin.elim0 : Fin 0 → A)).hom)

variable {O} [BraidedCategory A] [BalancedBraided A] (h : O.IsBalanced)
include h

theorem IsBalanced.move_assocRight {g : planes.{w} (r + 3) ⟶ planes.{w} (r + 1)}
    (γ : Path (Hom.base (O.assocRight a b c T)) g)
    (ht : ∀ t, γ t = configHom ((DiscMotion.assoc r).config (σ t))) :
    Elements.move (O.assocRight a b c T) γ = O.assocLeft a b c T := by
  refine move_eq_of_first (DiscMotion.assoc r) (DiscMotion.assoc 0) keepThree_injective
    (O.assocRight_selOne a b c T) (O.assocLeft_selOne a b c T) (O.assocRight_base a b c T)
    (O.assocRight_base a b c _) (h.assoc a b c) (fun t => ?_) (fun j => ?_) (fun t j => ?_) γ ht
  · refine configHom_comp_planeProj_part _ _ keepThree_injective
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))) ?_
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
    exact Fin.cases (fun e => (e 0 rfl).elim) (Fin.cases (fun e => (e 1 rfl).elim)
      (Fin.cases (fun e => (e 2 rfl).elim) fun i _ => Fin.succ_ne_zero i))
  · rw [← K.πTo_rfl]
    exact (O.assocRight_πTo_succ a b c T j rfl).trans (O.assocLeft_πTo_succ a b c T j rfl).symm
  · have hj : ∀ i : Fin (r + 3), i ≠ j.succ.succ.succ →
        (Fin.cons 0 (Fin.cons 0 id) : Fin (r + 3) → Fin (r + 1)) i ≠ j.succ :=
      Fin.cases (fun _ => (Fin.succ_ne_zero j).symm) (Fin.cases
        (fun _ => (Fin.succ_ne_zero j).symm) (Fin.cases (fun _ => (Fin.succ_ne_zero j).symm)
          fun i hi e => hi (congrArg (fun a => a.succ.succ) e)))
    exact (configHom_comp_planeProj_kept _ (a := j.succ.succ.succ) rfl rfl rfl hj).trans
      (configHom_comp_planeProj_kept _ (a := j.succ.succ.succ) rfl rfl rfl hj).symm

theorem IsBalanced.move_unitLeft {g : planes.{w} (r + 1) ⟶ planes.{w} (r + 1)}
    (γ : Path (Hom.base (𝟙 (K.pt (r + 1) (Fin.cons a T)))) g)
    (ht : ∀ t, γ t = configHom ((DiscMotion.grow r 1 norm_one).config (σ t))) :
    Elements.move (𝟙 _) γ = O.unitLeftWord a T := by
  refine move_eq_of_first (DiscMotion.grow r 1 norm_one) (DiscMotion.grow 0 1 norm_one)
    (keepFirst_injective elim0_injective) (Category.id_comp _ |>.trans (Category.comp_id _).symm)
    (O.unitLeftWord_selOne a T) (id_base_grow _ _ _) (id_base_grow _ _ _) (h.unit_left a)
    (fun t => ?_) (fun j => ?_) (fun t j => ?_) γ ht
  · exact configHom_comp_planeProj_part _ _ (keepFirst_injective elim0_injective)
      (Fin.cases rfl fun i => i.elim0)
      (Fin.cases (fun e => (e 0 rfl).elim) fun i _ => Fin.succ_ne_zero i)
      (Fin.cases rfl fun i => i.elim0) (Fin.cases rfl fun i => i.elim0)
  · rw [← K.πTo_rfl, Category.id_comp]
    exact (O.unitLeftWord_πTo_succ a T j rfl).symm
  · exact (configHom_comp_planeProj_kept _ (a := j.succ) rfl rfl rfl fun _ hi => hi).trans
      (configHom_comp_planeProj_kept _ (a := j.succ) rfl rfl rfl fun _ hi => hi).symm

theorem IsBalanced.move_unitRight {g : planes.{w} (r + 1) ⟶ planes.{w} (r + 1)}
    (γ : Path (Hom.base (𝟙 (K.pt (r + 1) (Fin.cons a T)))) g)
    (ht : ∀ t, γ t = configHom ((DiscMotion.grow r (-1) (by simp)).config (σ t))) :
    Elements.move (𝟙 _) γ = O.unitRightWord a T := by
  refine move_eq_of_first (DiscMotion.grow r (-1) (by simp)) (DiscMotion.grow 0 (-1) (by simp))
    (keepFirst_injective elim0_injective) (Category.id_comp _ |>.trans (Category.comp_id _).symm)
    (O.unitRightWord_selOne a T) (id_base_grow _ _ _) (id_base_grow _ _ _) (h.unit_right a)
    (fun t => ?_) (fun j => ?_) (fun t j => ?_) γ ht
  · exact configHom_comp_planeProj_part _ _ (keepFirst_injective elim0_injective)
      (Fin.cases rfl fun i => i.elim0)
      (Fin.cases (fun e => (e 0 rfl).elim) fun i _ => Fin.succ_ne_zero i)
      (Fin.cases rfl fun i => i.elim0) (Fin.cases rfl fun i => i.elim0)
  · rw [← K.πTo_rfl, Category.id_comp]
    exact (O.unitRightWord_πTo_succ a T j rfl).symm
  · exact (configHom_comp_planeProj_kept _ (a := j.succ) rfl rfl rfl fun _ hi => hi).trans
      (configHom_comp_planeProj_kept _ (a := j.succ) rfl rfl rfl fun _ hi => hi).symm

theorem IsBalanced.move_braidRight {g : planes.{w} (r + 2) ⟶ planes.{w} (r + 1)}
    (γ : Path (Hom.base (O.braidRight a b T)) g)
    (ht : ∀ t, γ t = configHom ((DiscMotion.halfTurn r).config (σ t))) :
    Elements.move (O.braidRight a b T) γ = O.braidLeft a b T := by
  refine move_eq_of_first (DiscMotion.halfTurn r) (DiscMotion.halfTurn 0) keepTwo_injective
    (O.braidRight_selOne a b T) (O.braidLeft_selOne a b T) (O.braidRight_base a b T)
    (O.braidRight_base a b _) (h.braiding a b) (fun t => ?_) (fun j => ?_) (fun t j => ?_) γ ht
  · exact configHom_comp_planeProj_part _ _ keepTwo_injective
      (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
      (Fin.cases (fun e => (e 0 rfl).elim) (Fin.cases (fun e => (e 1 rfl).elim)
        fun i _ => Fin.succ_ne_zero i))
      (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
      (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  · rw [← K.πTo_rfl]
    exact (O.braidRight_πTo_succ a b T j rfl).trans (O.braidLeft_πTo_succ a b T j rfl).symm
  · have hj : ∀ i : Fin (r + 2), i ≠ j.succ.succ →
        (Fin.cons 0 id : Fin (r + 2) → Fin (r + 1)) i ≠ j.succ :=
      Fin.cases (fun _ => (Fin.succ_ne_zero j).symm) (Fin.cases
        (fun _ => (Fin.succ_ne_zero j).symm) fun i hi e => hi (congrArg (·.succ) e))
    exact (configHom_comp_planeProj_kept _ (a := j.succ.succ) rfl rfl rfl hj).trans
      (configHom_comp_planeProj_kept _ (a := j.succ.succ) rfl rfl rfl hj).symm

theorem IsBalanced.move_twist {g : planes.{w} (r + 1) ⟶ planes.{w} (r + 1)}
    (γ : Path (Hom.base (𝟙 (K.pt (r + 1) (Fin.cons a T)))) g)
    (ht : ∀ t, γ t = configHom ((DiscMotion.fullTurn r).config (σ t))) :
    Elements.move (𝟙 _) γ =
      Elements.lift ((K.mult (r + 1)).map (DiscTuple.consIso (BalancedBraided.twist a) T).hom) := by
  refine move_eq_of_first (DiscMotion.fullTurn r) (DiscMotion.fullTurn 0)
    (keepFirst_injective elim0_injective) (Category.id_comp _ |>.trans (Category.comp_id _).symm)
    (K.lift_consIso_sel _ elim0_injective T Fin.elim0 fun i => i.elim0) (id_base_fullTurn _)
    (id_base_fullTurn _) (h.twist a) (fun t => ?_) (fun j => ?_) (fun t j => ?_) γ ht
  · exact configHom_comp_planeProj_part _ _ (keepFirst_injective elim0_injective)
      (Fin.cases rfl fun i => i.elim0)
      (Fin.cases (fun e => (e 0 rfl).elim) fun i _ => Fin.succ_ne_zero i)
      (Fin.cases rfl fun i => i.elim0) (Fin.cases rfl fun i => i.elim0)
  · rw [← K.πTo_rfl, Category.id_comp]
    exact (K.lift_consIso_πTo_succ _ T j rfl).symm
  · exact (configHom_comp_planeProj_kept _ (a := j.succ) rfl rfl rfl fun _ hi => hi).trans
      (configHom_comp_planeProj_kept _ (a := j.succ) rfl rfl rfl fun _ hi => hi).symm

end PlaneMultiplication

end FactorizationHomology.Bridge

end
