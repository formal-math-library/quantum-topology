/-
Classes of tame paths of maps of planes and their lifts to round families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Models
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Value
import Mathlib.Topology.Homotopy.Product

/-!
# Classes of tame paths

Classes of paths of morphisms compose. The classes of tame paths from a map of planes to round maps
differ by the image of a class of paths of round families, which is unique when round families are
mapped faithfully.

## Main definitions

* `FactorizationHomology.Bridge.compClass`: composition of classes of paths of morphisms.
* `RoundModel.roundClass`: the chosen class to a round map.
* `RoundModel.compose`: a class to a configuration, composed with one to a round map.

## Main results

* `RoundModel.exists_lift_class`, `RoundModel.compose_natural`, `RoundModel.compose_assoc`.
-/

open CategoryTheory Canon

noncomputable section

namespace FactorizationHomology.Bridge

universe v u vC uC uY

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (hC : ContinuousComp C) {P : C → Prop}

/-- Composition of paths of morphisms. -/
def compPath {X Y Z : C} {a a' : X ⟶ Y} {g g' : Y ⟶ Z} (α : Path a a') (γ : Path g g')
    {h h' : X ⟶ Z} (w : a ≫ g = h) (w' : a' ≫ g' = h') : Path h h' :=
  ((α.prod γ).map (hC X Y Z)).cast w.symm w'.symm

/-- Composition of classes of paths of morphisms. -/
def compClass {X Y Z : C} {a a' : X ⟶ Y} {g g' : Y ⟶ Z}
    (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a')
    (q : FundamentalGroupoid.mk g ⟶ FundamentalGroupoid.mk g') {h h' : X ⟶ Z} (w : a ≫ g = h)
    (w' : a' ≫ g' = h') : FundamentalGroupoid.mk h ⟶ FundamentalGroupoid.mk h' :=
  ((Path.Homotopic.prod p q).map ⟨_, hC X Y Z⟩).cast w.symm w'.symm

/-- Composition of classes respects composition of paths. -/
theorem compClass_comp {X Y Z : C} {a a' a'' : X ⟶ Y} {g g' g'' : Y ⟶ Z}
    (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a')
    (p' : FundamentalGroupoid.mk a' ⟶ FundamentalGroupoid.mk a'')
    (q : FundamentalGroupoid.mk g ⟶ FundamentalGroupoid.mk g')
    (q' : FundamentalGroupoid.mk g' ⟶ FundamentalGroupoid.mk g'') {h h' h'' : X ⟶ Z}
    (w : a ≫ g = h) (w' : a' ≫ g' = h') (w'' : a'' ≫ g'' = h'') :
    compClass hC (p ≫ p') (q ≫ q') w w'' =
      compClass hC p q w w' ≫ compClass hC p' q' w' w'' := by
  obtain ⟨α⟩ := p
  obtain ⟨α'⟩ := p'
  obtain ⟨γ⟩ := q
  obtain ⟨γ'⟩ := q'
  refine congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => ?_) : compPath hC (α.trans α') (γ.trans γ') w w'' =
      (compPath hC α γ w w').trans (compPath hC α' γ' w' w''))
  simp only [compPath, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.prod_coe,
    Path.trans_apply]
  split_ifs <;> rfl

/-- Composition of classes is associative. -/
theorem compClass_assoc {X Y Z W : C} {a a' : X ⟶ Y} {b b' : Y ⟶ Z} {g g' : Z ⟶ W}
    (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a')
    (q : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b')
    (u : FundamentalGroupoid.mk g ⟶ FundamentalGroupoid.mk g') {c c' : X ⟶ Z} {e e' : Y ⟶ W}
    {h h' : X ⟶ W} (hc : a ≫ b = c) (hc' : a' ≫ b' = c') (he : b ≫ g = e) (he' : b' ≫ g' = e')
    (w : c ≫ g = h) (w' : c' ≫ g' = h') (v : a ≫ e = h) (v' : a' ≫ e' = h') :
    compClass hC (compClass hC p q hc hc') u w w' =
      compClass hC p (compClass hC q u he he') v v' := by
  obtain ⟨α⟩ := p
  obtain ⟨β⟩ := q
  obtain ⟨γ⟩ := u
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Category.assoc _ _ _) :
    compPath hC (compPath hC α β hc hc') γ w w' = compPath hC α (compPath hC β γ he he') v v')

theorem compClass_id_left {X Y Z : C} (a : X ⟶ Y) {g g' : Y ⟶ Z} (γ : Path g g') {h h' : X ⟶ Z}
    (w : a ≫ g = h) (w' : a ≫ g' = h') :
    compClass hC (𝟙 (FundamentalGroupoid.mk a)) (Path.Homotopic.Quotient.mk γ) w w' =
      Path.Homotopic.Quotient.mk (pathPrecomp hC a γ w w') :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext rfl :
    compPath hC (Path.refl a) γ w w' = pathPrecomp hC a γ w w')

theorem compClass_id_right {X Y Z : C} {a a' : X ⟶ Y} (α : Path a a') (g : Y ⟶ Z) {h h' : X ⟶ Z}
    (w : a ≫ g = h) (w' : a' ≫ g = h') :
    compClass hC (Path.Homotopic.Quotient.mk α) (𝟙 (FundamentalGroupoid.mk g)) w w' =
      Path.Homotopic.Quotient.mk (pathPostcomp hC α g w w') :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext rfl :
    compPath hC α (Path.refl g) w w' = pathPostcomp hC α g w w')

/-- A composite class as one on the second factor and then one on the first. -/
theorem compClass_eq_comp {X Y Z : C} {a a' : X ⟶ Y} {g g' : Y ⟶ Z}
    (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a')
    (q : FundamentalGroupoid.mk g ⟶ FundamentalGroupoid.mk g') {h h' : X ⟶ Z} (w : a ≫ g = h)
    (w' : a' ≫ g' = h') :
    compClass hC p q w w' =
      compClass hC (𝟙 _) q w rfl ≫ compClass hC p (𝟙 _) rfl w' := by
  rw [← compClass_comp, Category.id_comp, Category.comp_id]

namespace DiskFunctor

variable {hC} (F : DiskFunctor.{v, u} hC P)

/-- The comparisons of composites are natural in both classes. -/
theorem mapComp_compClass {X Y Z : {D : C // P D}} {a a' : X.1 ⟶ Y.1} {b b' : Y.1 ⟶ Z.1}
    {c c' : X.1 ⟶ Z.1} (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a')
    (q : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b') (w : a ≫ b = c)
    (w' : a' ≫ b' = c') (x : F.obj X) :
    ((F.map X Z).map (compClass hC p q w w')).app x ≫ (F.mapComp a' b' c' w').hom.app x =
      (F.mapComp a b c w).hom.app x ≫ ((F.map Y Z).map q).app (((F.map X Y).obj ⟨a⟩).obj x) ≫
        ((F.map Y Z).obj ⟨b'⟩).map (((F.map X Y).map p).app x) := by
  obtain ⟨α⟩ := p
  obtain ⟨β⟩ := q
  refine (congrArg (fun m => (NatTrans.app m x) ≫ _) ((congrArg _
    ((compClass_eq_comp hC _ _ w w').trans
    (congrArg₂ (· ≫ ·) (compClass_id_left hC a β w rfl)
      (compClass_id_right hC α b' rfl w')))).trans ((F.map X Z).map_comp _ _))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (F.mapComp_left α b' rfl w' x)).trans ?_)
  rw [← Category.assoc, F.mapComp_right a β w rfl x, Category.assoc]
  rfl

end DiskFunctor

/-- A class of paths with a representative of a given kind. -/
def IsTameClass {X Y : C} (T : ∀ f g : X ⟶ Y, Path f g → Prop) {f g : X ⟶ Y}
    (p : FundamentalGroupoid.mk f ⟶ FundamentalGroupoid.mk g) : Prop :=
  ∃ γ : Path f g, T f g γ ∧ Path.Homotopic.Quotient.mk γ = p

namespace IsTameClass

variable {X Y : C} {T : ∀ f g : X ⟶ Y, Path f g → Prop}

theorem refl (h : ∀ f, T f f (Path.refl f)) (f : X ⟶ Y) :
    IsTameClass T (𝟙 (FundamentalGroupoid.mk f)) :=
  ⟨_, h f, rfl⟩

theorem comp (htrans : ∀ {f g h : X ⟶ Y} {γ : Path f g} {δ : Path g h},
      T f g γ → T g h δ → T f h (γ.trans δ)) {f g h : X ⟶ Y}
    {p : FundamentalGroupoid.mk f ⟶ FundamentalGroupoid.mk g}
    {q : FundamentalGroupoid.mk g ⟶ FundamentalGroupoid.mk h} (hp : IsTameClass T p)
    (hq : IsTameClass T q) : IsTameClass T (p ≫ q) := by
  obtain ⟨γ, hγ, rfl⟩ := hp
  obtain ⟨δ, hδ, rfl⟩ := hq
  exact ⟨_, htrans hγ hδ, Path.Homotopic.Quotient.mk_trans γ δ⟩

end IsTameClass

namespace RoundModel

variable {hC} {D : PlaneModel P} {M : C} {R : RoundModel.{vC, uC, uY} D M}
  {tame : ∀ r (f g : (D.obj r).1 ⟶ M), Path f g → Prop}
  {tamePlanes : ∀ s r (a b : (D.obj s).1 ⟶ (D.obj r).1), Path a b → Prop}
  (hS : R.Straightening hC tame tamePlanes)

include hS in
/-- A tame composite. -/
theorem isTameClass_compClass {s r : ℕ} {a b : (D.obj s).1 ⟶ (D.obj r).1}
    {f g : (D.obj r).1 ⟶ M} {p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b}
    {q : FundamentalGroupoid.mk f ⟶ FundamentalGroupoid.mk g} {h h' : (D.obj s).1 ⟶ M}
    (w : a ≫ f = h) (w' : b ≫ g = h') (hp : IsTameClass (tamePlanes s r) p)
    (hq : IsTameClass (tame r) q) : IsTameClass (tame s) (compClass hC p q w w') := by
  obtain ⟨α, hα, rfl⟩ := hp
  obtain ⟨γ, hγ, rfl⟩ := hq
  refine ⟨(pathPrecomp hC a γ w rfl).trans (pathPostcomp hC α g rfl w'),
    hS.trans (hS.precomp a w rfl hγ) (hS.postcomp g rfl w' hα), ?_⟩
  rw [compClass_eq_comp, compClass_id_left, compClass_id_right, Path.Homotopic.Quotient.mk_trans]
  rfl

include hS in
/-- Two tame classes to round maps differ by a class of paths of families. -/
theorem exists_lift_class {r : ℕ} {g : (D.obj r).1 ⟶ M} {y y' : R.system.Y r}
    {p : FundamentalGroupoid.mk g ⟶ FundamentalGroupoid.mk (R.map r y)}
    {p' : FundamentalGroupoid.mk g ⟶ FundamentalGroupoid.mk (R.map r y')}
    (hp : IsTameClass (tame r) p) (hp' : IsTameClass (tame r) p') :
    ∃ q : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y',
      p ≫ (FundamentalGroupoid.map (R.map r)).map q = p' := by
  obtain ⟨γ, hγ, rfl⟩ := hp
  obtain ⟨γ', hγ', rfl⟩ := hp'
  obtain ⟨δ, hδ⟩ := hS.exists_lift (γ.symm.trans γ') (hS.trans (hS.symm hγ) hγ')
  refine ⟨Path.Homotopic.Quotient.mk δ, ?_⟩
  refine (congrArg (_ ≫ ·) ((Path.Homotopic.Quotient.eq.2 hδ).symm.trans
    (Path.Homotopic.Quotient.mk_trans _ _))).trans ?_
  refine (Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans ?_
  exact (congrArg (fun e => Path.Homotopic.Quotient.trans e _)
    ((congrArg (Path.Homotopic.Quotient.trans _) (Path.Homotopic.Quotient.mk_symm γ)).trans
      (Path.Homotopic.Quotient.trans_symm _))).trans (Path.Homotopic.Quotient.refl_trans _)

/-- The chosen round family near a map of planes. -/
def round {r : ℕ} (g : (D.obj r).1 ⟶ M) : R.system.Y r :=
  (hS.exists_tame g).choose

/-- The chosen class to a round map. -/
def roundClass {r : ℕ} (g : (D.obj r).1 ⟶ M) :
    FundamentalGroupoid.mk g ⟶ FundamentalGroupoid.mk (R.map r (round hS g)) :=
  Path.Homotopic.Quotient.mk (hS.exists_tame g).choose_spec.choose

theorem isTameClass_roundClass {r : ℕ} (g : (D.obj r).1 ⟶ M) :
    IsTameClass (tame r) (roundClass hS g) :=
  ⟨_, (hS.exists_tame g).choose_spec.choose_spec, rfl⟩

variable (hC) (R)

/-- A class to the morphism of a configuration, composed with a class to a round map. -/
def compose {s r : ℕ} {a : (D.obj s).1 ⟶ (D.obj r).1} {g : (D.obj r).1 ⟶ M}
    {h : (D.obj s).1 ⟶ M} {c : DiscConfiguration s r} {y : R.system.Y r} {z : R.system.Y s}
    (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk (D.hom c))
    (u : FundamentalGroupoid.mk g ⟶ FundamentalGroupoid.mk (R.map r y)) (w : a ≫ g = h)
    (hz : R.system.pre c y = z) :
    FundamentalGroupoid.mk h ⟶ FundamentalGroupoid.mk (R.map s z) :=
  compClass hC p u w ((R.map_pre c y).symm.trans (congrArg (R.map s) hz))

variable {hC} {R}

/-- Composites follow the classes of paths of configurations and families. -/
theorem compose_natural {s r : ℕ} {a : (D.obj s).1 ⟶ (D.obj r).1} {g : (D.obj r).1 ⟶ M}
    {h : (D.obj s).1 ⟶ M} {c c' : DiscConfiguration s r} {y y' : R.system.Y r} {z : R.system.Y s}
    (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk (D.hom c))
    (u : FundamentalGroupoid.mk g ⟶ FundamentalGroupoid.mk (R.map r y)) (w : a ≫ g = h)
    (q : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y')
    (e : FundamentalGroupoid.mk c ⟶ FundamentalGroupoid.mk c') (hz : R.system.pre c' y' = z) :
    R.compose hC p u w rfl ≫ (FundamentalGroupoid.map (R.map s)).map
        ((R.system.preFunctor c).map q ≫
          (FundamentalGroupoid.map ((R.system.orbitMap y').toMap s)).map e ≫
            eqToHom (congrArg FundamentalGroupoid.mk hz)) =
      R.compose hC (p ≫ (FundamentalGroupoid.map D.hom).map e)
        (u ≫ (FundamentalGroupoid.map (R.map r)).map q) w hz := by
  subst hz
  obtain ⟨δ⟩ := q
  obtain ⟨ε⟩ := e
  have h₁ : (FundamentalGroupoid.map (R.map s)).map ((R.system.preFunctor c).map
      (X := ⟨y⟩) (Y := ⟨y'⟩) (Path.Homotopic.Quotient.mk δ)) =
    compClass hC (𝟙 _) (Path.Homotopic.Quotient.mk (δ.map (R.map r).continuous))
      (R.map_pre c y).symm (R.map_pre c y').symm :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => R.map_pre c (δ t)) :
      (δ.map (R.system.pre c).continuous).map (R.map s).continuous =
        compPath hC (Path.refl _) (δ.map (R.map r).continuous) (R.map_pre c y).symm
          (R.map_pre c y').symm)
  have h₂ : (FundamentalGroupoid.map (R.map s)).map
      ((FundamentalGroupoid.map ((R.system.orbitMap y').toMap s)).map
        (X := ⟨c⟩) (Y := ⟨c'⟩) (Path.Homotopic.Quotient.mk ε)) =
    compClass hC (Path.Homotopic.Quotient.mk (ε.map D.hom.continuous)) (𝟙 _)
      (R.map_pre c y').symm (R.map_pre c' y').symm :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => R.map_pre (ε t) y') :
      (ε.map ((R.system.orbitMap y').toMap s).continuous).map (R.map s).continuous =
        compPath hC (ε.map D.hom.continuous) (Path.refl _) (R.map_pre c y').symm
          (R.map_pre c' y').symm)
  let G := FundamentalGroupoid.map (R.map s)
  refine (congrArg (_ ≫ ·) ((congrArg G.map (congrArg (_ ≫ ·) (Category.comp_id _))).trans
    ((G.map_comp _ _).trans (congrArg₂ (· ≫ ·) h₁ h₂)))).trans ?_
  refine (congrArg (_ ≫ ·) ((compClass_comp hC _ _ _ _ (R.map_pre c y).symm (R.map_pre c y').symm
    (R.map_pre c' y').symm).symm.trans (congrArg₂ (fun a b => compClass hC a b (R.map_pre c y).symm
      (R.map_pre c' y').symm) (Category.id_comp _) (Category.comp_id _)))).trans ?_
  exact (compClass_comp hC p _ u _ w (R.map_pre c y).symm (R.map_pre c' y').symm).symm

/-- Composites are associative. -/
theorem compose_assoc {q s r : ℕ} {a : (D.obj q).1 ⟶ (D.obj s).1}
    {b : (D.obj s).1 ⟶ (D.obj r).1} {c : (D.obj q).1 ⟶ (D.obj r).1} {g : (D.obj r).1 ⟶ M}
    {g' : (D.obj s).1 ⟶ M} {h : (D.obj q).1 ⟶ M} {e : DiscConfiguration q s}
    {d : DiscConfiguration s r} {y : R.system.Y r}
    (p : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk (D.hom e))
    (p' : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk (D.hom d))
    (u : FundamentalGroupoid.mk g ⟶ FundamentalGroupoid.mk (R.map r y)) (hc : a ≫ b = c)
    (w : b ≫ g = g') (v : a ≫ g' = h) (v' : c ≫ g = h) :
    R.compose hC ((RoundModel.self D r).compose hC p p' hc rfl) u v'
        (R.system.pre_pre e d y).symm =
      R.compose hC p (R.compose hC p' u w rfl) v rfl :=
  compClass_assoc hC p p' u _ _ _ _ _ _ _ _

end RoundModel

end FactorizationHomology.Bridge

end
