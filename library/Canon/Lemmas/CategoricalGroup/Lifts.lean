import Canon.CategoryTheory.Monoidal.CategoricalGroup.Lift
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Lifts of a homomorphism into a categorical group form a torsor

Let `C` be a categorical group with `A = Aut (𝟙_ C)`.  Multiplying the tensorators of a monoidal
functor `F : Discrete G ⥤ C` by a twisted 2-cocycle `β : G × G → A` gives another one, `twist F β`.
Up to monoidal isomorphism `twist F β` only depends on the class of `β`, distinct classes give
distinct functors, and every monoidal functor with isomorphic objects is obtained this way.

For a homomorphism `c : G →* Skeleton C` the classes of lifts of `c` are therefore a torsor under
the second cohomology of `G` with coefficients in `A`, as soon as there is one.

## Main results

* `CategoryTheory.IsCategoricalGroup.twist_iso_twist_iff`: `twist F β ≅ twist F γ` exactly when
  `β` and `γ` differ by a coboundary.
* `CategoryTheory.IsCategoricalGroup.exists_twist_iso`: transitivity.
* `CategoryTheory.IsCategoricalGroup.exists_torsor_isTwist`: the torsor structure whose translation
  is `Lift.IsTwist`.
-/

universe v u w

open CategoryTheory MonoidalCategory groupCohomology

namespace CategoryTheory.IsCategoricalGroup

attribute [local instance] commGroupAutUnit groupSkeleton

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [IsCategoricalGroup C]

variable {G : Type w} [Monoid G]

/-- A twisted 2-cocycle for the conjugation action of the objects `x g`. -/
def IsTwistedCocycle (x : G → C) (β : G × G → Aut (𝟙_ C)) : Prop :=
  ∀ g h k, conj (x g) (β (h, k)) * β (g, h * k) = β (g * h, k) * β (g, h)

theorem IsTwistedCocycle.one (x : G → C) : IsTwistedCocycle x 1 := fun _ _ _ => by simp

theorem IsTwistedCocycle.mul {x : G → C} {β γ : G × G → Aut (𝟙_ C)} (hβ : IsTwistedCocycle x β)
    (hγ : IsTwistedCocycle x γ) : IsTwistedCocycle x (β * γ) := fun g h k => by
  simp only [Pi.mul_apply, map_mul]
  rw [mul_mul_mul_comm, hβ, hγ, mul_mul_mul_comm]

theorem IsTwistedCocycle.congr {x y : G → C} {β : G × G → Aut (𝟙_ C)}
    (hβ : IsTwistedCocycle x β) (e : ∀ g, x g ≅ y g) : IsTwistedCocycle y β := fun g h k => by
  rw [← conj_congr (e g)]
  exact hβ g h k

theorem discrepancy_change_functorFamily_eq_one_iff (F : MonoidalFunctor (Discrete G) C)
    (β : G × G → Aut (𝟙_ C)) :
    (∀ g h k, discrepancy (change (functorFamily F) β) g h k = 1) ↔
      IsTwistedCocycle (fun g => F.obj ⟨g⟩) β := by
  refine forall_congr' fun g => forall_congr' fun h => forall_congr' fun k => ?_
  rw [discrepancy_change, discrepancy_functorFamily, one_mul, div_mul_eq_mul_div, div_div,
    div_eq_one]

omit [IsCategoricalGroup C] in
/-- Left unitality at the neutral element. -/
theorem ε_comp_functorFamily (F : MonoidalFunctor (Discrete G) C) :
    Functor.LaxMonoidal.ε F.toFunctor ▷ F.obj ⟨1⟩ ≫ compTo (functorFamily F) (one_mul 1) =
      (λ_ (F.obj ⟨1⟩)).hom := by
  rw [Functor.LaxMonoidal.left_unitality F.toFunctor (⟨1⟩ : Discrete G),
    Subsingleton.elim (λ_ (⟨1⟩ : Discrete G)).hom (eqToHom (Discrete.ext (one_mul _))),
    eqToHom_map]
  rfl

/-- Two monoidal functors on `Discrete G` with compatibly isomorphic objects are isomorphic. -/
noncomputable def isoOfComponents (F F' : MonoidalFunctor (Discrete G) C)
    (e : ∀ g : G, F.obj ⟨g⟩ ≅ F'.obj ⟨g⟩)
    (he : ∀ g h, (functorFamily F g h).hom ≫ (e (g * h)).hom =
      ((e g).hom ⊗ₘ (e h).hom) ≫ (functorFamily F' g h).hom) : F ≅ F' := by
  let η : F.toFunctor ≅ F'.toFunctor := Discrete.natIso fun g => e g.as
  have hη : NatTrans.IsMonoidal η.hom :=
    { unit := by
        have h₁ : compTo (functorFamily F) (one_mul 1) ≫ (e 1).hom =
            ((e 1).hom ⊗ₘ (e 1).hom) ≫ compTo (functorFamily F') (one_mul 1) := by
          have aux : ∀ {m : G} (p : 1 * 1 = m), compTo (functorFamily F) p ≫ (e m).hom =
              ((e 1).hom ⊗ₘ (e 1).hom) ≫ compTo (functorFamily F') p := by
            intro m p
            subst p
            simpa only [compTo_rfl] using he 1 1
          exact aux _
        refine (tensorRight (F'.obj ⟨1⟩)).map_injective ?_
        change (Functor.LaxMonoidal.ε F.toFunctor ≫ (e 1).hom) ▷ F'.obj ⟨1⟩ =
          Functor.LaxMonoidal.ε F'.toFunctor ▷ F'.obj ⟨1⟩
        rw [← cancel_mono (compTo (functorFamily F') (one_mul 1)), ε_comp_functorFamily,
          ← cancel_epi (𝟙_ C ◁ (e 1).hom), leftUnitor_naturality, ← ε_comp_functorFamily,
          comp_whiskerRight, Category.assoc, Category.assoc, h₁, MonoidalCategory.tensorHom_def']
        simp only [Category.assoc]
        exact whisker_exchange_assoc _ _ _
      tensor := fun g h => he g.as h.as }
  exact
    { hom := ⟨η.hom, hη⟩
      inv := ⟨η.inv, inferInstance⟩
      hom_inv_id := MonoidalFunctor.Hom.ext η.hom_inv_id
      inv_hom_id := MonoidalFunctor.Hom.ext η.inv_hom_id }

/-- The component at `g` of an isomorphism of monoidal functors on `Discrete G`. -/
def isoApp {F F' : MonoidalFunctor (Discrete G) C} (e : F ≅ F') (g : G) :
    F.obj ⟨g⟩ ≅ F'.obj ⟨g⟩ where
  hom := e.hom.hom.app ⟨g⟩
  inv := e.inv.hom.app ⟨g⟩
  hom_inv_id := congrArg (fun t => t.app ⟨g⟩) (congrArg MonoidalFunctor.Hom.hom e.hom_inv_id)
  inv_hom_id := congrArg (fun t => t.app ⟨g⟩) (congrArg MonoidalFunctor.Hom.hom e.inv_hom_id)

omit [IsCategoricalGroup C] in
theorem functorFamily_isoApp {F F' : MonoidalFunctor (Discrete G) C} (e : F ≅ F') (g h : G) :
    (functorFamily F g h).hom ≫ (isoApp e (g * h)).hom =
      ((isoApp e g).hom ⊗ₘ (isoApp e h).hom) ≫ (functorFamily F' g h).hom :=
  NatTrans.IsMonoidal.tensor (τ := e.hom.hom) (⟨g⟩ : Discrete G) ⟨h⟩

/-- The monoidal functor with the objects of `F` and tensorators multiplied by `β`. -/
noncomputable def twist (F : MonoidalFunctor (Discrete G) C) (β : G × G → Aut (𝟙_ C))
    (hβ : IsTwistedCocycle (fun g => F.obj ⟨g⟩) β) : MonoidalFunctor (Discrete G) C :=
  monoidalFunctorOf (change (functorFamily F) β)
    ((discrepancy_change_functorFamily_eq_one_iff F β).2 hβ)

@[simp] theorem twist_obj (F : MonoidalFunctor (Discrete G) C) {β : G × G → Aut (𝟙_ C)}
    (hβ : IsTwistedCocycle (fun g => F.obj ⟨g⟩) β) (g : G) :
    (twist F β hβ).obj ⟨g⟩ = F.obj ⟨g⟩ := rfl

theorem functorFamily_twist (F : MonoidalFunctor (Discrete G) C) {β : G × G → Aut (𝟙_ C)}
    (hβ : IsTwistedCocycle (fun g => F.obj ⟨g⟩) β) :
    functorFamily (twist F β hβ) = change (functorFamily F) β := rfl

omit [IsCategoricalGroup C] in
theorem change_hom {x : G → C} (φ : ∀ g h, x g ⊗ x h ≅ x (g * h)) (β : G × G → Aut (𝟙_ C))
    (g h : G) : (change φ β g h).hom = (φ g h).hom ≫ (unitAct (β (g, h)) (x (g * h))).hom := rfl

theorem twist_eq_of_eq (F : MonoidalFunctor (Discrete G) C) {β β' : G × G → Aut (𝟙_ C)}
    (hβ : IsTwistedCocycle (fun g => F.obj ⟨g⟩) β) (h : β = β') :
    twist F β hβ = twist F β' (h ▸ hβ) := by
  subst h
  rfl

/-- The tensor product of the actions of two automorphisms of the unit. -/
theorem tensorHom_unitAct (a b : Aut (𝟙_ C)) (X Y : C) :
    (unitAct a X).hom ⊗ₘ (unitAct b Y).hom = (unitAct (a * conj X b) (X ⊗ Y)).hom := by
  rw [MonoidalCategory.tensorHom_def, whiskerLeft_unitAct_eq, unitAct_tensor, unitAct_comp]

/-- Twisting by the trivial cocycle does nothing. -/
noncomputable def twistOne (F : MonoidalFunctor (Discrete G) C) :
    twist F 1 (.one _) ≅ F :=
  isoOfComponents _ _ (fun _ => Iso.refl _) fun g h => by
    simp [functorFamily_twist, change_hom]

/-- Twisting twice is twisting by the product. -/
noncomputable def twistTwist (F : MonoidalFunctor (Discrete G) C) {β γ : G × G → Aut (𝟙_ C)}
    (hβ : IsTwistedCocycle (fun g => F.obj ⟨g⟩) β) (hγ : IsTwistedCocycle (fun g => F.obj ⟨g⟩) γ) :
    twist (twist F β hβ) γ hγ ≅ twist F (β * γ) (hβ.mul hγ) :=
  isoOfComponents _ _ (fun _ => Iso.refl _) fun g h => by
    change ((((functorFamily F g h).hom ≫ (unitAct (β (g, h)) _).hom) ≫
        (unitAct (γ (g, h)) _).hom)) ≫ 𝟙 (F.obj ⟨g * h⟩) =
      (𝟙 (F.obj ⟨g⟩) ⊗ₘ 𝟙 (F.obj ⟨h⟩)) ≫ (functorFamily F g h).hom ≫
        (unitAct (β (g, h) * γ (g, h)) _).hom
    simp [unitAct_comp]

/-- Twisting is invariant under monoidal isomorphisms. -/
noncomputable def twistCongr {F F' : MonoidalFunctor (Discrete G) C} (e : F ≅ F')
    {β : G × G → Aut (𝟙_ C)} (hβ : IsTwistedCocycle (fun g => F.obj ⟨g⟩) β) :
    twist F β hβ ≅ twist F' β (hβ.congr (isoApp e)) :=
  isoOfComponents (twist F β hβ) (twist F' β (hβ.congr (isoApp e))) (fun g => isoApp e g)
    fun g h => by
      change ((functorFamily F g h).hom ≫ (unitAct (β (g, h)) _).hom) ≫ (isoApp e (g * h)).hom =
        ((isoApp e g).hom ⊗ₘ (isoApp e h).hom) ≫ (functorFamily F' g h).hom ≫
          (unitAct (β (g, h)) _).hom
      rw [Category.assoc, unitAct_naturality, reassoc_of% (functorFamily_isoApp e g h)]

/-- Two twists of the same functor are isomorphic exactly when the cocycles differ by a
coboundary. -/
theorem twist_iso_twist_iff (F : MonoidalFunctor (Discrete G) C) {β γ : G × G → Aut (𝟙_ C)}
    (hβ : IsTwistedCocycle (fun g => F.obj ⟨g⟩) β) (hγ : IsTwistedCocycle (fun g => F.obj ⟨g⟩) γ) :
    Nonempty (twist F β hβ ≅ twist F γ hγ) ↔
      ∃ a : G → Aut (𝟙_ C), ∀ g h,
        conj (F.obj ⟨g⟩) (a h) / a (g * h) * a g = β (g, h) / γ (g, h) := by
  constructor
  · rintro ⟨e⟩
    let a : G → Aut (𝟙_ C) := fun g => (unitActEquiv (F.obj ⟨g⟩)).symm (isoApp e g)
    have ha : ∀ g, (isoApp e g).hom = (unitAct (a g) (F.obj ⟨g⟩)).hom := fun g =>
      congrArg Iso.hom ((unitActEquiv (F.obj ⟨g⟩)).apply_symm_apply (isoApp e g)).symm
    refine ⟨a, fun g h => ?_⟩
    have he := functorFamily_isoApp e g h
    rw [ha, ha, ha] at he
    change ((functorFamily F g h).hom ≫ (unitAct (β (g, h)) _).hom) ≫
        (unitAct (a (g * h)) _).hom = ((unitAct (a g) (F.obj ⟨g⟩)).hom ⊗ₘ
          (unitAct (a h) (F.obj ⟨h⟩)).hom) ≫ (functorFamily F g h).hom ≫
            (unitAct (γ (g, h)) _).hom at he
    rw [tensorHom_unitAct, unitAct_naturality_assoc, Category.assoc, cancel_epi, unitAct_comp,
      unitAct_comp] at he
    rw [div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul, mul_comm (conj _ _), ← unitAct_inj he]
  · rintro ⟨a, ha⟩
    refine ⟨isoOfComponents _ _ (fun g => unitAct (a g) (F.obj ⟨g⟩)) fun g h => ?_⟩
    change ((functorFamily F g h).hom ≫ (unitAct (β (g, h)) _).hom) ≫
        (unitAct (a (g * h)) _).hom = ((unitAct (a g) (F.obj ⟨g⟩)).hom ⊗ₘ
          (unitAct (a h) (F.obj ⟨h⟩)).hom) ≫ (functorFamily F g h).hom ≫
            (unitAct (γ (g, h)) _).hom
    rw [tensorHom_unitAct, unitAct_naturality_assoc, Category.assoc, unitAct_comp, unitAct_comp]
    have h₁ := ha g h
    rw [div_mul_eq_mul_div, div_eq_div_iff_mul_eq_mul, mul_comm (conj _ _)] at h₁
    rw [h₁]

/-- Every monoidal functor with objects isomorphic to those of `F` is a twist of `F`. -/
theorem exists_twist_iso (F F' : MonoidalFunctor (Discrete G) C)
    (e : ∀ g, F.obj ⟨g⟩ ≅ F'.obj ⟨g⟩) :
    ∃ (β : G × G → Aut (𝟙_ C)) (hβ : IsTwistedCocycle (fun g => F.obj ⟨g⟩) β),
      Nonempty (twist F β hβ ≅ F') := by
  obtain ⟨β, hβ⟩ := exists_change (functorFamily F)
    fun g h => (e g ⊗ᵢ e h) ≪≫ functorFamily F' g h ≪≫ (e (g * h)).symm
  have he : ∀ g h, (change (functorFamily F) β g h).hom ≫ (e (g * h)).hom =
      ((e g).hom ⊗ₘ (e h).hom) ≫ (functorFamily F' g h).hom := fun g h => by
    rw [hβ]
    simp
  have hc : IsTwistedCocycle (fun g => F.obj ⟨g⟩) β :=
    (discrepancy_change_functorFamily_eq_one_iff F β).1 fun g h k => by
      rw [discrepancy_congr _ (functorFamily F') e he, discrepancy_functorFamily]
  exact ⟨β, hc, ⟨isoOfComponents _ _ e he⟩⟩

end Twist

section Torsor

variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]
  {G : Type u} [Group G] {c : G →* Skeleton C}

/-- The coefficients of the lifts of `c`: the automorphisms of the unit, acted on through `c`. -/
noncomputable abbrev liftCoeff (c : G →* Skeleton C) :=
  Rep.res c (unitAutModule C)

theorem Lift.conj_obj (F : Lift c) (g : G) : conj (F.1.obj ⟨g⟩) = conjHom (c g) := by
  rw [← conjHom_toSkeleton, F.2]

/-- The function to `Aut (𝟙_ C)` underlying a cochain. -/
def toUnitFun (z : G × G → liftCoeff c) : G × G → Aut (𝟙_ C) := fun p => Additive.toMul (z p)

theorem isTwistedCocycle_toUnitFun (z : cocycles₂ (liftCoeff c)) (F : Lift c) :
    IsTwistedCocycle (fun g => F.1.obj ⟨g⟩) (toUnitFun ⇑z) := fun g h j => by
  have hz := congrArg Additive.toMul ((mem_cocycles₂_iff (⇑z)).1 z.2 g h j)
  simp only [F.conj_obj]
  exact hz.symm

theorem sub_mem_coboundaries₂_iff (z z' : cocycles₂ (liftCoeff c)) :
    ⇑z - ⇑z' ∈ coboundaries₂ (liftCoeff c) ↔ ∃ a : G → Aut (𝟙_ C), ∀ g h,
      conjHom (c g) (a h) / a (g * h) * a g = toUnitFun ⇑z (g, h) / toUnitFun ⇑z' (g, h) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun g => Additive.toMul (a g), fun g h =>
      congrArg Additive.toMul (congrFun ha (g, h))⟩
  · rintro ⟨a, ha⟩
    exact ⟨fun g => Additive.ofMul (a g),
      funext fun p => congrArg Additive.ofMul (ha p.1 p.2)⟩

/-- A lift twisted by a cocycle. -/
noncomputable def twistLift (z : cocycles₂ (liftCoeff c)) (F : Lift c) : Lift c :=
  ⟨twist F.1 (toUnitFun ⇑z) (isTwistedCocycle_toUnitFun z F), fun g => F.2 g⟩

/-- The action of a 2-cocycle on classes of lifts. -/
noncomputable def twistClass (z : cocycles₂ (liftCoeff c)) (q : LiftClass c) : LiftClass c :=
  _root_.Quotient.liftOn q (fun F => LiftClass.mk (twistLift z F))
    fun F _ ⟨i⟩ => LiftClass.mk_eq_mk_iff.2 ⟨twistCongr i (isTwistedCocycle_toUnitFun z F)⟩

theorem twistClass_eq_iff (z z' : cocycles₂ (liftCoeff c)) (q : LiftClass c) :
    twistClass z q = twistClass z' q ↔ H2π (liftCoeff c) z = H2π (liftCoeff c) z' := by
  induction q using _root_.Quotient.inductionOn with
  | h F =>
    rw [H2π_eq_iff, sub_mem_coboundaries₂_iff]
    refine LiftClass.mk_eq_mk_iff.trans ?_
    rw [twistLift, twistLift, twist_iso_twist_iff]
    simp only [F.conj_obj]

theorem twistClass_zero (q : LiftClass c) : twistClass 0 q = q := by
  induction q using _root_.Quotient.inductionOn with
  | h F =>
    exact LiftClass.mk_eq_mk_iff.2
      ⟨eqToIso (twist_eq_of_eq F.1 (isTwistedCocycle_toUnitFun 0 F) rfl) ≪≫ twistOne F.1⟩

theorem twistClass_add (z z' : cocycles₂ (liftCoeff c)) (q : LiftClass c) :
    twistClass (z + z') q = twistClass z (twistClass z' q) := by
  induction q using _root_.Quotient.inductionOn with
  | h F =>
    refine LiftClass.mk_eq_mk_iff.2
      ⟨eqToIso (twist_eq_of_eq F.1 (isTwistedCocycle_toUnitFun (z + z') F) ?_) ≪≫
        (twistTwist F.1 (isTwistedCocycle_toUnitFun z' F) (isTwistedCocycle_toUnitFun z F)).symm⟩
    exact funext fun p => congrArg Additive.toMul (add_comm (z p) (z' p))

/-- A class of degree two twists by any representing cocycle. -/
noncomputable def twistByClass (x : groupCohomology (liftCoeff c) 2) (q : LiftClass c) :
    LiftClass c :=
  twistClass
    (Function.surjInv ((ModuleCat.epi_iff_surjective (H2π (liftCoeff c))).1 inferInstance) x) q

theorem twistByClass_H2π (z : cocycles₂ (liftCoeff c)) (q : LiftClass c) :
    twistByClass (H2π (liftCoeff c) z) q = twistClass z q :=
  (twistClass_eq_iff _ _ q).2 (Function.surjInv_eq _ _)

theorem iCocycles_isoCocycles₂_inv (z : cocycles₂ (liftCoeff c)) (g h : G) :
    iCocycles (liftCoeff c) 2 ((isoCocycles₂ (liftCoeff c)).inv z) ![g, h] = z (g, h) := by
  rw [isoCocycles₂_inv_comp_iCocycles_apply]
  rfl

/-- `Lift.IsTwist` is translation by `twistByClass`. -/
theorem isTwist_iff (x : groupCohomology (liftCoeff c) 2) (F F' : Lift c) :
    Lift.IsTwist x F F' ↔ twistByClass x (LiftClass.mk F) = LiftClass.mk F' := by
  constructor
  · rintro ⟨β, rfl, e, he⟩
    obtain ⟨z, rfl⟩ : ∃ z, (isoCocycles₂ (liftCoeff c)).inv z = β :=
      ⟨_, Iso.hom_inv_id_apply (isoCocycles₂ (liftCoeff c)) β⟩
    refine (twistByClass_H2π z _).trans (LiftClass.mk_eq_mk_iff.2 ⟨isoOfComponents _ _ e ?_⟩)
    intro g h
    have h₁ := he g h
    rw [iCocycles_isoCocycles₂_inv] at h₁
    exact (Category.assoc _ _ _).trans h₁
  · intro hx
    induction x using H2_induction_on with
    | h z =>
      obtain ⟨i⟩ := LiftClass.mk_eq_mk_iff.1 ((twistByClass_H2π z _).symm.trans hx)
      refine ⟨(isoCocycles₂ (liftCoeff c)).inv z, rfl, fun g => isoApp i g, fun g h => ?_⟩
      rw [iCocycles_isoCocycles₂_inv]
      exact (Category.assoc _ _ _).symm.trans (functorFamily_isoApp i g h)

theorem twistByClass_zero (q : LiftClass c) : twistByClass 0 q = q := by
  rw [← map_zero (H2π (liftCoeff c)).hom, twistByClass_H2π, twistClass_zero]

theorem twistByClass_add (x y : groupCohomology (liftCoeff c) 2) (q : LiftClass c) :
    twistByClass (x + y) q = twistByClass x (twistByClass y q) := by
  induction x using H2_induction_on with
  | h z =>
    induction y using H2_induction_on with
    | h z' => rw [← map_add, twistByClass_H2π, twistByClass_H2π, twistByClass_H2π, twistClass_add]

/-- The classes of lifts form a torsor: twisting is free and transitive. -/
theorem twistByClass_bijective (q : LiftClass c) :
    Function.Bijective fun x : groupCohomology (liftCoeff c) 2 => twistByClass x q := by
  refine ⟨fun x y h => ?_, fun q' => ?_⟩
  · induction x using H2_induction_on with
    | h z =>
      induction y using H2_induction_on with
      | h z' =>
        exact (twistClass_eq_iff z z' q).1
          ((twistByClass_H2π z q).symm.trans (h.trans (twistByClass_H2π z' q)))
  · induction q using _root_.Quotient.inductionOn with
    | h F =>
      induction q' using _root_.Quotient.inductionOn with
      | h F' =>
        obtain ⟨β, hβ, ⟨i⟩⟩ := exists_twist_iso F.1 F'.1 fun g =>
          (toSkeleton_eq_toSkeleton_iff.1 ((F.2 g).trans (F'.2 g).symm)).some
        have hz : (fun p => Additive.ofMul (β p) : G × G → liftCoeff c) ∈
            cocycles₂ (liftCoeff c) :=
          (mem_cocycles₂_iff _).2 fun g h j => by
            have h₁ := congrArg Additive.ofMul (hβ g h j).symm
            simp only [F.conj_obj] at h₁
            exact h₁
        exact ⟨H2π (liftCoeff c) ⟨_, hz⟩, (twistByClass_H2π _ _).trans (LiftClass.mk_eq_mk_iff.2
          ⟨eqToIso (twist_eq_of_eq F.1 (isTwistedCocycle_toUnitFun ⟨_, hz⟩ F) rfl) ≪≫ i⟩)⟩

/-- **Lifts form a torsor.**  There is an action of `H²(G, Aut (𝟙_ C))` on the classes of lifts of
`c` whose translations are the twists; it is free and transitive. -/
theorem exists_torsor_isTwist :
    ∃ act : AddAction (groupCohomology (liftCoeff c) 2) (LiftClass c),
      (∀ x F F', act.vadd x (LiftClass.mk F) = LiftClass.mk F' ↔ Lift.IsTwist x F F') ∧
        ∀ q, Function.Bijective fun x => act.vadd x q :=
  ⟨{ vadd := twistByClass
     zero_vadd := twistByClass_zero
     add_vadd := twistByClass_add },
    fun x F F' => (isTwist_iff x F F').symm, twistByClass_bijective⟩

end Torsor

end CategoryTheory.IsCategoricalGroup
