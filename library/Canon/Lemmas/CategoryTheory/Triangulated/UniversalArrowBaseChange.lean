import Mathlib.Algebra.FiveLemma
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.RingTheory.Flat.Basic

/-!
# Pushing universal arrows along a flat change of scalars

Let `e : G ⋙ v ≅ u ⋙ G'` be a square of functors, `w : u W ⟶ V`, and let `A → A'` be a flat map of
commutative rings acting on `W` and `V`, compatibly with `w`. An arrow `x : X ⟶ G W` and a scalar
`a` of `A'` give the arrow `v x ≫ e ≫ G' w` followed by `a`, so a map
`A' ⊗ Hom(X, G W) → Hom(v X, G' V)`. For exact `v` the objects at all whose shifts this map is
bijective form a thick subcategory, and if it is bijective at `X`, and the corresponding map for
`u` alone at the source of a universal arrow `η : X ⟶ G S`, then `v η ≫ e` is universal at `V`:
pullback along a flat map commutes with the left adjoint of pullback as soon as it does so on
generators.

## Main results

* `CategoryTheory.UniversalBaseChange.baseChangeMap`: the map.
* `CategoryTheory.UniversalBaseChange.isTriangulated_baseChangeBijective`: the thick subcategory.
* `CategoryTheory.UniversalBaseChange.bijective_comp_map`: universality of the pushed arrow.
* `CategoryTheory.UniversalBaseChange.bijective_baseChangeMap_shift`: invariance under shifts,
  for squares in no given relation with the shifts (`exists_shiftSquare`).
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated
open scoped ZeroObject TensorProduct

namespace CategoryTheory.UniversalBaseChange

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Preadditive C] [Preadditive D] [Preadditive C'] [Preadditive D']
  {G : D ⥤ C} {G' : D' ⥤ C'} {u : D ⥤ D'} {v : C ⥤ C'} [G.Additive] [G'.Additive] [v.Additive]
  (e : G ⋙ v ≅ u ⋙ G') {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A']
  {W : D} {V : D'} (j : A →+* End W) (j' : A' →+* End V) (w : u.obj W ⟶ V)

/-- The arrows into an object with an action of a ring, on which the ring acts after. -/
def ArrowsTo (_j : A →+* End W) (X : C) (G : D ⥤ C) := X ⟶ G.obj W

instance (X : C) : AddCommGroup (ArrowsTo j X G) := inferInstanceAs (AddCommGroup (X ⟶ G.obj W))

instance (X : C) : Module A (ArrowsTo j X G) where
  smul a x := show X ⟶ G.obj W from (show X ⟶ G.obj W from x) ≫ G.map (j a)
  one_smul x := show (show X ⟶ G.obj W from x) ≫ G.map (j 1) = x by
    rw [map_one, End.one_def, G.map_id, comp_id]
  mul_smul a b x := show (show X ⟶ G.obj W from x) ≫ G.map (j (a * b)) =
      ((show X ⟶ G.obj W from x) ≫ G.map (j b)) ≫ G.map (j a) by
    rw [map_mul, End.mul_def, G.map_comp, assoc]
  smul_zero a := zero_comp
  smul_add a x y := Preadditive.add_comp _ _ _ _ _ _
  add_smul a b x := show (show X ⟶ G.obj W from x) ≫ G.map (j (a + b)) =
      (show X ⟶ G.obj W from x) ≫ G.map (j a) + (show X ⟶ G.obj W from x) ≫ G.map (j b) by
    rw [map_add, G.map_add, Preadditive.comp_add]
  zero_smul x := show (show X ⟶ G.obj W from x) ≫ G.map (j 0) = 0 by
    rw [map_zero, G.map_zero, comp_zero]

/-- An arrow into an object with an action, as an arrow. -/
abbrev toArrow {X : C} (x : ArrowsTo j X G) : X ⟶ G.obj W := x

/-- Composition before, linearly. -/
def precomp {X₁ X₂ : C} (f : X₁ ⟶ X₂) : ArrowsTo j X₂ G →ₗ[A] ArrowsTo j X₁ G where
  toFun x := show X₁ ⟶ G.obj W from f ≫ toArrow j x
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := (assoc _ _ _).symm

/-- The pushed value of an arrow. -/
abbrev pushValue {X : C} (x : X ⟶ G.obj W) : v.obj X ⟶ G'.obj V :=
  v.map x ≫ e.hom.app W ≫ G'.map w

omit [Preadditive D'] [G.Additive] [G'.Additive] [CommRing A'] [Algebra A A'] in
/-- The pushed value is additive. -/
theorem pushValue_add {X : C} (x y : ArrowsTo j X G) :
    pushValue e w (toArrow j (x + y)) =
      pushValue e w (toArrow j x) + pushValue e w (toArrow j y) := by
  rw [show toArrow j (x + y) = toArrow j x + toArrow j y from rfl, pushValue, v.map_add,
    Preadditive.add_comp]

variable (hw : ∀ a : A, u.map (j a) ≫ w = w ≫ j' (algebraMap A A' a))

include hw in
omit [Preadditive C] [Preadditive C'] [G.Additive] [G'.Additive] [v.Additive] in
theorem pushValue_smul {X : C} (x : X ⟶ G.obj W) (a : A) :
    pushValue e w (x ≫ G.map (j a)) = pushValue e w x ≫ G'.map (j' (algebraMap A A' a)) := by
  have h : v.map (G.map (j a)) ≫ e.hom.app W = e.hom.app W ≫ G'.map (u.map (j a)) :=
    e.hom.naturality (j a)
  rw [pushValue, v.map_comp, assoc, reassoc_of% h, ← G'.map_comp, hw, G'.map_comp]
  simp only [assoc]

/-- The map `A' ⊗ Hom(X, G W) → Hom(v X, G' V)`. -/
def baseChangeMap (X : C) : A' ⊗[A] ArrowsTo j X G →+ (v.obj X ⟶ G'.obj V) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk'
      (fun a' => AddMonoidHom.mk'
        (fun x => pushValue e w (toArrow j x) ≫ G'.map (j' a'))
        fun x y => by rw [pushValue_add, Preadditive.add_comp])
      fun a b => AddMonoidHom.ext fun x => by
        show pushValue e w (toArrow j x) ≫ G'.map (j' (a + b)) = _
        rw [map_add, G'.map_add, Preadditive.comp_add]
        rfl)
    fun a a' x => by
      show pushValue e w (toArrow j x) ≫ G'.map (j' (a • a')) =
        pushValue e w (toArrow j x ≫ G.map (j a)) ≫ G'.map (j' a')
      rw [pushValue_smul e j j' w hw, Algebra.smul_def, mul_comm, map_mul, End.mul_def,
        G'.map_comp]
      exact (assoc _ _ _).symm

theorem baseChangeMap_tmul {X : C} (a' : A') (x : ArrowsTo j X G) :
    baseChangeMap e j j' w hw X (a' ⊗ₜ x) = pushValue e w (toArrow j x) ≫ G'.map (j' a') :=
  rfl

/-- The map is natural in the object. -/
theorem baseChangeMap_precomp {X₁ X₂ : C} (f : X₁ ⟶ X₂) (z : A' ⊗[A] ArrowsTo j X₂ G) :
    baseChangeMap e j j' w hw X₁ ((precomp j f).lTensor A' z) =
      v.map f ≫ baseChangeMap e j j' w hw X₂ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a' x =>
    rw [LinearMap.lTensor_tmul, baseChangeMap_tmul, baseChangeMap_tmul]
    show pushValue e w (f ≫ toArrow j x) ≫ G'.map (j' a') = _
    rw [pushValue, v.map_comp]
    simp only [assoc]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, Preadditive.comp_add]

/-- Bijectivity passes to retracts. -/
theorem bijective_of_retract {X Y : C} (h : Retract X Y)
    (hY : Function.Bijective (baseChangeMap e j j' w hw Y)) :
    Function.Bijective (baseChangeMap e j j' w hw X) := by
  have hid : ∀ z, (precomp j h.i).lTensor A' ((precomp j h.r).lTensor A' z) = z := fun z => by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      show precomp (G := G) j h.i ∘ₗ precomp j h.r = LinearMap.id from
        LinearMap.ext fun x => (assoc _ _ _).symm.trans
          ((congrArg (· ≫ toArrow j x) h.retract).trans (id_comp _)),
      LinearMap.lTensor_id, LinearMap.id_apply]
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
  · rw [← hid z, hY.1 (a₁ := (precomp j h.r).lTensor A' z) (a₂ := 0)
      (by rw [baseChangeMap_precomp, hz, comp_zero, map_zero]), map_zero]
  · obtain ⟨z, hz⟩ := hY.2 (v.map h.r ≫ y)
    exact ⟨(precomp j h.i).lTensor A' z, by
      rw [baseChangeMap_precomp, hz, ← assoc, ← v.map_comp, h.retract, v.map_id, id_comp]⟩


section Shift

variable [HasShift C ℤ] [HasShift D ℤ] [HasShift C' ℤ] [HasShift D' ℤ]

variable [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- An action moved along a shift. -/
def shiftEnd (n : ℤ) : A →+* End (W⟦n⟧) where
  toFun a := (shiftFunctor D n).map (j a)
  map_one' := by
    rw [map_one, End.one_def, CategoryTheory.Functor.map_id]
    rfl
  map_mul' a b := by
    rw [map_mul, End.mul_def, Functor.map_comp]
    rfl
  map_zero' := by rw [map_zero, Functor.map_zero]
  map_add' a b := by rw [map_add, Functor.map_add]

variable [G.CommShift ℤ] [G'.CommShift ℤ] [u.CommShift ℤ] [v.CommShift ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive]

/-- The comparison moved along a shift. -/
abbrev shiftArrow (n : ℤ) : u.obj (W⟦n⟧) ⟶ V⟦n⟧ :=
  (u.commShiftIso n).hom.app W ≫ (shiftFunctor D' n).map w

omit [Preadditive C] [Preadditive C'] [G.Additive] [G'.Additive] [v.Additive] [G.CommShift ℤ]
  [G'.CommShift ℤ] [v.CommShift ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C' n).Additive] in
include hw in
theorem map_shiftEnd (n : ℤ) (a : A) :
    u.map (shiftEnd j n a) ≫ shiftArrow w n =
      shiftArrow w n ≫ shiftEnd j' n (algebraMap A A' a) := by
  have h : u.map ((shiftFunctor D n).map (j a)) ≫ (u.commShiftIso n).hom.app W =
      (u.commShiftIso n).hom.app W ≫ (shiftFunctor D' n).map (u.map (j a)) :=
    (u.commShiftIso n).hom.naturality (j a)
  show u.map ((shiftFunctor D n).map (j a)) ≫ _ = _ ≫ (shiftFunctor D' n).map (j' _)
  rw [shiftArrow, reassoc_of% h, ← Functor.map_comp, hw, Functor.map_comp, assoc]

omit [Preadditive C] [Preadditive D] [Preadditive C'] [Preadditive D'] [G.Additive] [G'.Additive]
  [v.Additive] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive] in
/-- Any square is, at the translates by `n`, the translate of a square. -/
theorem exists_shiftSquare (n : ℤ) :
    ∃ e₀ : G ⋙ v ≅ u ⋙ G', ∀ Y : D,
      v.map ((G.commShiftIso n).inv.app Y) ≫ e.hom.app (Y⟦n⟧) =
        (v.commShiftIso n).hom.app (G.obj Y) ≫ (shiftFunctor C' n).map (e₀.hom.app Y) ≫
          (G'.commShiftIso n).inv.app (u.obj Y) ≫ G'.map ((u.commShiftIso n).inv.app Y) := by
  let t : (G ⋙ v) ⋙ shiftFunctor C' n ≅ (u ⋙ G') ⋙ shiftFunctor C' n :=
    ((G ⋙ v).commShiftIso n).symm ≪≫ Functor.isoWhiskerLeft _ e ≪≫ (u ⋙ G').commShiftIso n
  refine ⟨((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C' n)).whiskeringRight D
    ).preimageIso t, fun Y => ?_⟩
  have h : (shiftFunctor C' n).map
      ((((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C' n)).whiskeringRight D
        ).preimageIso t).hom.app Y) = t.hom.app Y :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C' n)).map_preimage _
  rw [h]
  simp [t, Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_inv_app,
    ← Functor.map_comp]

omit [Preadditive C] [Preadditive D] [Preadditive C'] [Preadditive D'] [G.Additive] [G'.Additive]
  [v.Additive] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive] in
/-- A square compatible with shifts is the translate of itself. -/
theorem shiftSquare_of_commShift [NatTrans.CommShift e.hom ℤ] (n : ℤ) (Y : D) :
    v.map ((G.commShiftIso n).inv.app Y) ≫ e.hom.app (Y⟦n⟧) =
      (v.commShiftIso n).hom.app (G.obj Y) ≫ (shiftFunctor C' n).map (e.hom.app Y) ≫
        (G'.commShiftIso n).inv.app (u.obj Y) ≫ G'.map ((u.commShiftIso n).inv.app Y) := by
  have h' := NatTrans.shift_app e.hom n Y
  simp only [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_inv_app,
    Functor.comp_obj] at h'
  rw [h']
  simp only [assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp]
  simp

variable (e₀ : G ⋙ v ≅ u ⋙ G')

/-- **The map does not see shifts.** -/
theorem bijective_baseChangeMap_shift {X : C} (n : ℤ)
    (hkey : v.map ((G.commShiftIso n).inv.app W) ≫ e.hom.app (W⟦n⟧) =
      (v.commShiftIso n).hom.app (G.obj W) ≫ (shiftFunctor C' n).map (e₀.hom.app W) ≫
        (G'.commShiftIso n).inv.app (u.obj W) ≫ G'.map ((u.commShiftIso n).inv.app W))
    (h : Function.Bijective (baseChangeMap e₀ j j' w hw X)) :
    Function.Bijective (baseChangeMap e (shiftEnd j n) (shiftEnd j' n) (shiftArrow w n)
      (map_shiftEnd j j' w hw n) (X⟦n⟧)) := by
  let β : ArrowsTo j X G →ₗ[A] ArrowsTo (shiftEnd j n) (X⟦n⟧) G :=
    { toFun := fun x => show X⟦n⟧ ⟶ G.obj (W⟦n⟧) from
        (shiftFunctor C n).map (toArrow j x) ≫ (G.commShiftIso n).inv.app W
      map_add' := fun x y => show (shiftFunctor C n).map (toArrow j x + toArrow j y) ≫ _ = _ by
        rw [Functor.map_add, Preadditive.add_comp]
        rfl
      map_smul' := fun a x => show (shiftFunctor C n).map (toArrow j x ≫ G.map (j a)) ≫ _ = _ by
        rw [Functor.map_comp, assoc]
        exact (congrArg (_ ≫ ·) ((G.commShiftIso n).inv.naturality (j a))).trans
          (assoc _ _ _).symm }
  let γ : (v.obj X ⟶ G'.obj V) →+ (v.obj (X⟦n⟧) ⟶ G'.obj (V⟦n⟧)) :=
    AddMonoidHom.mk'
      (fun y => (v.commShiftIso n).hom.app X ≫ (shiftFunctor C' n).map y ≫
        (G'.commShiftIso n).inv.app V)
      fun y z => by rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  have hff := (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)).map_bijective X (G.obj W)
  have hff' := (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C' n)).map_bijective (v.obj X)
    (G'.obj V)
  have hβ : Function.Bijective β :=
    ((((G.commShiftIso n).app W).symm.homToEquiv :
      (X⟦n⟧ ⟶ (G.obj W)⟦n⟧) ≃ (X⟦n⟧ ⟶ G.obj (W⟦n⟧)))).bijective.comp hff
  have hγ : Function.Bijective γ :=
    ((((v.commShiftIso n).app X).symm.homFromEquiv :
        ((v.obj X)⟦n⟧ ⟶ G'.obj (V⟦n⟧)) ≃ (v.obj (X⟦n⟧) ⟶ G'.obj (V⟦n⟧))).bijective.comp
      (((G'.commShiftIso n).app V).symm.homToEquiv :
        ((v.obj X)⟦n⟧ ⟶ (G'.obj V)⟦n⟧) ≃ ((v.obj X)⟦n⟧ ⟶ G'.obj (V⟦n⟧))).bijective).comp hff'
  have key : baseChangeMap e (shiftEnd j n) (shiftEnd j' n) (shiftArrow w n)
      (map_shiftEnd j j' w hw n) (X⟦n⟧) ∘ β.lTensor A' = γ ∘ baseChangeMap e₀ j j' w hw X := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      simp only [Function.comp_apply, LinearMap.lTensor_tmul, baseChangeMap_tmul]
      show (v.map ((shiftFunctor C n).map (toArrow j x) ≫ (G.commShiftIso n).inv.app W) ≫
          e.hom.app (W⟦n⟧) ≫ G'.map (shiftArrow w n)) ≫
            G'.map ((shiftFunctor D' n).map (j' a)) =
        (v.commShiftIso n).hom.app X ≫ (shiftFunctor C' n).map
          ((v.map (toArrow j x) ≫ e₀.hom.app W ≫ G'.map w) ≫ G'.map (j' a)) ≫
            (G'.commShiftIso n).inv.app V
      have h₁ : v.map ((shiftFunctor C n).map (toArrow j x)) ≫
          (v.commShiftIso n).hom.app (G.obj W) =
            (v.commShiftIso n).hom.app X ≫ (shiftFunctor C' n).map (v.map (toArrow j x)) :=
        (v.commShiftIso n).hom.naturality _
      have h₂ : ∀ {Y Z : D'} (f : Y ⟶ Z), (G'.commShiftIso n).inv.app Y ≫
          G'.map ((shiftFunctor D' n).map f) =
            (shiftFunctor C' n).map (G'.map f) ≫ (G'.commShiftIso n).inv.app Z := fun f =>
        ((G'.commShiftIso n).inv.naturality f).symm
      rw [v.map_comp, assoc, assoc, assoc, reassoc_of% hkey, reassoc_of% h₁, shiftArrow,
        ← G'.map_comp_assoc, Iso.inv_hom_id_app_assoc, reassoc_of% (h₂ w), h₂]
      simp only [Functor.map_comp, assoc]
    | add p q hp hq =>
      simp only [Function.comp_apply, map_add] at hp hq ⊢
      rw [hp, hq]
  exact (Function.Bijective.of_comp_iff _
    (LinearEquiv.lTensor A' (LinearEquiv.ofBijective β hβ)).bijective).1 (key ▸ hγ.comp h)

end Shift

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- The objects at all whose shifts the map is bijective. -/
def baseChangeBijective : ObjectProperty C := fun X =>
  ∀ m : ℤ, Function.Bijective (baseChangeMap e j j' w hw (X⟦m⟧))

instance : (baseChangeBijective e j j' w hw).IsClosedUnderIsomorphisms where
  of_iso i h m :=
    bijective_of_retract e j j' w hw (Retract.ofIso ((shiftFunctor C m).mapIso i).symm) (h m)

instance : (baseChangeBijective e j j' w hw).IsStableUnderRetracts where
  of_retract r h m := bijective_of_retract e j j' w hw (r.map (shiftFunctor C m)) (h m)

variable [Module.Flat A A'] [HasZeroObject C'] [HasShift C' ℤ]
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C'] [v.CommShift ℤ] [v.IsTriangulated]

/-- The five lemma at the middle of a distinguished triangle. -/
theorem bijective_obj₂ {T : Triangle C} (hT : T ∈ distTriang C)
    (h₀ : Function.Bijective (baseChangeMap e j j' w hw (T.obj₁⟦(1 : ℤ)⟧)))
    (h₃ : Function.Bijective (baseChangeMap e j j' w hw T.obj₃))
    (h₁ : Function.Bijective (baseChangeMap e j j' w hw T.obj₁))
    (h₄ : Function.Bijective (baseChangeMap e j j' w hw (T.obj₃⟦(-1 : ℤ)⟧))) :
    Function.Bijective (baseChangeMap e j j' w hw T.obj₂) := by
  let Ω := fun X => baseChangeMap e j j' w hw X
  have ex₁ : ∀ S ∈ distTriang C, Function.Exact
      ((precomp (G := G) j S.mor₂).lTensor A') ((precomp (G := G) j S.mor₁).lTensor A') := by
    intro S hS
    refine Module.Flat.lTensor_exact A' fun x => ⟨fun hx => ?_, ?_⟩
    · obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ S hS (toArrow j x) hx
      exact ⟨g, hg.symm⟩
    · rintro ⟨g, rfl⟩
      show S.mor₁ ≫ S.mor₂ ≫ toArrow j g = 0
      rw [← assoc, comp_distTriang_mor_zero₁₂ _ hS, zero_comp]
  have ex₂ : ∀ S ∈ distTriang C, Function.Exact
      (Preadditive.leftComp (G'.obj V) (v.map S.mor₂))
      (Preadditive.leftComp (G'.obj V) (v.map S.mor₁)) := by
    intro S hS x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (v.map_distinguished S hS) x hx
      exact ⟨g, hg.symm⟩
    · rintro ⟨g, rfl⟩
      show v.map S.mor₁ ≫ v.map S.mor₂ ≫ g = 0
      rw [← assoc, ← v.map_comp, comp_distTriang_mor_zero₁₂ _ hS, v.map_zero, zero_comp]
  have hc : ∀ {X₁ X₂ : C} (f : X₁ ⟶ X₂),
      (Preadditive.leftComp (G'.obj V) (v.map f)).comp (Ω X₂) =
        (Ω X₁).comp ((precomp j f).lTensor A').toAddMonoidHom :=
    fun f => AddMonoidHom.ext fun z => (baseChangeMap_precomp e j j' w hw f z).symm
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    ((precomp (G := G) j T.mor₃).lTensor A').toAddMonoidHom
    ((precomp (G := G) j T.mor₂).lTensor A').toAddMonoidHom
    ((precomp (G := G) j T.mor₁).lTensor A').toAddMonoidHom
    ((precomp (G := G) j T.invRotate.mor₁).lTensor A').toAddMonoidHom
    (Preadditive.leftComp (G'.obj V) (v.map T.mor₃))
    (Preadditive.leftComp (G'.obj V) (v.map T.mor₂))
    (Preadditive.leftComp (G'.obj V) (v.map T.mor₁))
    (Preadditive.leftComp (G'.obj V) (v.map T.invRotate.mor₁))
    (Ω _) (Ω _) (Ω _) (Ω _) (Ω _) (hc _) (hc _) (hc _) (hc _)
    (ex₁ _ (rot_of_distTriang _ hT)) (ex₁ _ hT) (ex₁ _ (inv_rot_of_distTriang _ hT))
    (ex₂ _ (rot_of_distTriang _ hT)) (ex₂ _ hT) (ex₂ _ (inv_rot_of_distTriang _ hT))
    h₀.2 h₃ h₁ h₄.1

instance isTriangulated_baseChangeBijective :
    (baseChangeBijective e j j' w hw).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun m => by
    have hz : IsZero ((0 : C)⟦m⟧) := (shiftFunctor C m).map_isZero (isZero_zero C)
    have : Subsingleton (ArrowsTo j ((0 : C)⟦m⟧) G) := ⟨fun x y => hz.eq_of_src _ _⟩
    exact ⟨fun p q _ => Subsingleton.elim p q,
      fun y => ⟨0, (v.map_isZero hz).eq_of_src _ _⟩⟩⟩
  isStableUnderShiftBy n :=
    { le_shift := fun X h m => bijective_of_retract e j j' w hw
        (Retract.ofIso ((shiftFunctorAdd C n m).app X).symm) (h (n + m)) }
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun m => by
    refine bijective_obj₂ e j j' w hw (Triangle.shift_distinguished T hT m) ?_ (h₃ m) (h₁ m) ?_
    · exact bijective_of_retract e j j' w hw
        (Retract.ofIso ((shiftFunctorAdd C m 1).app _).symm) (h₁ (m + 1))
    · exact bijective_of_retract e j j' w hw
        (Retract.ofIso ((shiftFunctorAdd C m (-1)).app _).symm) (h₃ (m + -1))

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Module.Flat A A'] [HasZeroObject C'] [HasShift C' ℤ] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [Pretriangulated C'] [v.CommShift ℤ] [v.IsTriangulated] in
/-- **The pushed arrow is universal at `V`** when the maps at the source of a universal arrow
are bijective. -/
theorem bijective_comp_map [u.Additive] {X : C} {S : D} (η : X ⟶ G.obj S)
    (hη : Function.Bijective fun φ : S ⟶ W => η ≫ G.map φ)
    (hX : Function.Bijective (baseChangeMap e j j' w hw X))
    (hS : Function.Bijective
      (baseChangeMap (G := 𝟭 D) (G' := 𝟭 D') (v := u) (Iso.refl u) j j' w hw S)) :
    Function.Bijective fun φ : u.obj S ⟶ V => (v.map η ≫ e.hom.app S) ≫ G'.map φ := by
  let α : ArrowsTo j S (𝟭 D) →ₗ[A] ArrowsTo j X G :=
    { toFun := fun φ => show X ⟶ G.obj W from η ≫ G.map (toArrow j φ)
      map_add' := fun a b => show η ≫ G.map (toArrow j a + toArrow j b) = _ by
        rw [G.map_add, Preadditive.comp_add]
        rfl
      map_smul' := fun a φ => show η ≫ G.map (toArrow j φ ≫ j a) = _ by
        rw [G.map_comp, ← assoc]
        rfl }
  have hα : Function.Bijective (α.lTensor A') :=
    (LinearEquiv.lTensor A' (LinearEquiv.ofBijective α hη)).bijective
  have key : (fun φ : u.obj S ⟶ V => (v.map η ≫ e.hom.app S) ≫ G'.map φ) ∘
      baseChangeMap (G := 𝟭 D) (G' := 𝟭 D') (v := u) (Iso.refl u) j j' w hw S =
        baseChangeMap e j j' w hw X ∘ α.lTensor A' := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a φ =>
      simp only [Function.comp_apply, LinearMap.lTensor_tmul, baseChangeMap_tmul]
      have h : v.map (G.map (toArrow j φ)) ≫ e.hom.app W =
          e.hom.app S ≫ G'.map (u.map (toArrow j φ)) := e.hom.naturality _
      show (v.map η ≫ e.hom.app S) ≫ G'.map ((u.map (toArrow j φ) ≫ 𝟙 _ ≫ w) ≫ j' a) =
        (v.map (η ≫ G.map (toArrow j φ)) ≫ e.hom.app W ≫ G'.map w) ≫ G'.map (j' a)
      rw [id_comp, G'.map_comp, G'.map_comp, v.map_comp]
      simp only [assoc, reassoc_of% h]
    | add p q hp hq =>
      simp only [Function.comp_apply, map_add, G'.map_add, Preadditive.comp_add] at hp hq ⊢
      rw [hp, hq]
  exact (Function.Bijective.of_comp_iff _ hS).1 (key ▸ hX.comp hα)

end CategoryTheory.UniversalBaseChange

end
