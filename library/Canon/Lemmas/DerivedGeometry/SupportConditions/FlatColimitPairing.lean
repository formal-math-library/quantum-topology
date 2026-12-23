/-
Colimits of a functor of finitely presented modules along a system with flat colimit.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# A functor along a system of finitely presented modules with flat colimit

Let `V` be a directed system of finitely presented modules over a commutative ring `C` whose
colimit `P` is flat, `h` a module, and `Φ` an additive invariant of modules with a natural map
`α : h ⊗ V ⟶ Φ V` that is bijective on finite free modules. Since every transition map of `V`
factors through a finite free module at a later stage, the colimit of `Φ V` is `h ⊗ P`: an
element of a stage comes from `h ⊗ P` at a later stage, and an element of `h ⊗ V a` killed by `α`
dies at a later stage.

This is step N5 of the route for support conditions on complete intersection stacks: there `Φ`
is a Hom out of a tensor product with the dual of a coherent sheaf on a regular scheme, which is
defined on the perfect modules only. So the statements ask for `Φ` on an object property of
modules containing the stages and the finite free modules.

## Main results

* `DerivedGeometry.SupportConditions.exists_transition_factor_finiteFree`: the transition maps
  factor through finite free modules.
* `DerivedGeometry.SupportConditions.exists_unique_toFlatColimit`: the compatible maps to
  `h ⊗ P`, with which `Φ V` has colimit `h ⊗ P`.
-/

universe u v w

open TensorProduct CategoryTheory

namespace DerivedGeometry.SupportConditions

variable {C : Type u} [CommRing C] {ι : Type v} [Preorder ι] [IsDirectedOrder ι]
  {V : ι → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module C (V a)]
  {t : ∀ a b, a ≤ b → V a →ₗ[C] V b} [DirectedSystem V (t · · ·)]
  {P : Type u} [AddCommGroup P] [Module C P]

/-- Every transition map of a directed system of finitely presented modules with flat colimit
factors, at a later stage, through a finite free module. -/
theorem exists_transition_factor_finiteFree [Nonempty ι] [Module.Flat C P]
    [∀ a, Module.FinitePresentation C (V a)] (p : ∀ a, V a →ₗ[C] P)
    (hp : ∀ a b h, p b ∘ₗ t a b h = p a) (hsurj : ∀ y, ∃ a x, p a x = y)
    (hzero : ∀ a x, p a x = 0 → ∃ b, ∃ h : a ≤ b, t a b h x = 0) (a : ι) :
    ∃ c, ∃ h : a ≤ c, ∃ (k : ℕ) (f : V a →ₗ[C] Fin k → C) (g : (Fin k → C) →ₗ[C] V c),
      t a c h = g ∘ₗ f := by
  classical
  obtain ⟨k, f, g, hfg⟩ := Module.Flat.exists_factorization_of_finitePresentation (p a)
  let f' : V a →ₗ[C] Fin k → C := (Finsupp.linearEquivFunOnFinite C C (Fin k)).toLinearMap ∘ₗ f
  let g' : (Fin k → C) →ₗ[C] P :=
    g ∘ₗ (Finsupp.linearEquivFunOnFinite C C (Fin k)).symm.toLinearMap
  have hfg' : g' ∘ₗ f' = p a := by
    rw [hfg]; ext x
    simp [f', g']
  -- lift the images of the basis to one stage after `a`
  choose st el hel using fun j : Fin k => hsurj (g' (Pi.single j 1))
  obtain ⟨b, hb⟩ := Finset.exists_le (insert a (Finset.univ.image st))
  have hab : a ≤ b := hb a (Finset.mem_insert_self _ _)
  have hsb (j : Fin k) : st j ≤ b :=
    hb _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let gb : (Fin k → C) →ₗ[C] V b :=
    (Pi.basisFun C (Fin k)).constr C fun j => t (st j) b (hsb j) (el j)
  have hgb : p b ∘ₗ gb = g' := by
    refine (Pi.basisFun C (Fin k)).ext fun j => ?_
    simp only [LinearMap.comp_apply, gb, Module.Basis.constr_basis]
    rw [← LinearMap.comp_apply, hp, hel, Pi.basisFun_apply]
  -- the two maps from `V a` agree on finitely many generators at one later stage
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule C (V a)).FG)
  have hdiff (x : V a) : p b (t a b hab x - gb (f' x)) = 0 := by
    rw [map_sub, ← LinearMap.comp_apply (p b), hp, ← LinearMap.comp_apply (p b), hgb,
      ← LinearMap.comp_apply g', hfg', sub_self]
  choose st' hst' hkill using fun x : V a => hzero b _ (hdiff x)
  obtain ⟨c, hc⟩ := Finset.exists_le (insert b (s.image st'))
  have hbc : b ≤ c := hc b (Finset.mem_insert_self _ _)
  refine ⟨c, hab.trans hbc, k, f', t b c hbc ∘ₗ gb, LinearMap.ext_on hs fun x hx => ?_⟩
  have hxc : st' x ≤ c := hc _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  have h0 : t b c hbc (t a b hab x - gb (f' x)) = 0 := by
    have := DirectedSystem.map_map' t (hst' x) hxc (t a b hab x - gb (f' x))
    rw [hkill, map_zero] at this
    exact this.symm
  rw [map_sub, sub_eq_zero] at h0
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h0, DirectedSystem.map_map' t hab hbc x]

section Functor

variable (D : ObjectProperty (ModuleCat.{u} C)) (Φ : D.FullSubcategory ⥤ AddCommGrpCat.{w})
  (h : Type u) [AddCommGroup h] [Module C h]
  (α : ∀ X : D.FullSubcategory, h ⊗[C] X.obj →+ Φ.obj X)
  (hα : ∀ (X Y : D.FullSubcategory) (m : X ⟶ Y) (z : h ⊗[C] X.obj),
    (Φ.map m).hom (α X z) = α Y (m.hom.hom.lTensor h z))
  (hfree : ∀ k : ℕ, D (ModuleCat.of C (Fin k → C)))
  (hbij : ∀ k : ℕ, Function.Bijective (α ⟨ModuleCat.of C (Fin k → C), hfree k⟩))
  (hV : ∀ a, D (ModuleCat.of C (V a)))

include hα hbij in
/-- Along a directed system of finitely presented modules with flat colimit, every value of a
functor with a natural map from `h ⊗ ·`, bijective on finite free modules, comes from this map at
a later stage, and an element killed by this map dies at a later stage. -/
theorem exists_later_preimage_and_exists_later_eq_zero [Nonempty ι] [Module.Flat C P]
    [∀ a, Module.FinitePresentation C (V a)] (p : ∀ a, V a →ₗ[C] P)
    (hp : ∀ a b h, p b ∘ₗ t a b h = p a) (hsurj : ∀ y, ∃ a x, p a x = y)
    (hzero : ∀ a x, p a x = 0 → ∃ b, ∃ h : a ≤ b, t a b h x = 0) (a : ι) :
    ∃ c, ∃ hc : a ≤ c,
      (∀ y, ∃ z, (Φ.map (X := ⟨_, hV a⟩) (Y := ⟨_, hV c⟩)
        (ObjectProperty.homMk (ModuleCat.ofHom (t a c hc)))).hom y = α ⟨_, hV c⟩ z) ∧
      ∀ x, α ⟨_, hV a⟩ x = 0 → (t a c hc).lTensor h x = 0 := by
  obtain ⟨c, hc, k, f, g, hfg⟩ := exists_transition_factor_finiteFree p hp hsurj hzero a
  let F : D.FullSubcategory := ⟨_, hfree k⟩
  let mf : (⟨_, hV a⟩ : D.FullSubcategory) ⟶ F := ObjectProperty.homMk (ModuleCat.ofHom f)
  let mg : F ⟶ ⟨_, hV c⟩ := ObjectProperty.homMk (ModuleCat.ofHom g)
  refine ⟨c, hc, fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨z, hz⟩ := (hbij k).2 ((Φ.map mf).hom y)
    refine ⟨g.lTensor h z, ?_⟩
    have e : ObjectProperty.homMk (ModuleCat.ofHom (t a c hc)) = mf ≫ mg :=
      ObjectProperty.hom_ext _ (by ext x; exact LinearMap.congr_fun hfg x)
    rw [e, Φ.map_comp]
    exact (congrArg (Φ.map mg).hom hz.symm).trans (hα F ⟨_, hV c⟩ mg z)
  · have h0 : f.lTensor h x = 0 :=
      (hbij k).1 ((hα ⟨_, hV a⟩ F mf x).symm.trans (by rw [hx, map_zero, map_zero]))
    rw [hfg, LinearMap.lTensor_comp, LinearMap.comp_apply, h0, map_zero]

include hα hbij in
/-- **Colimit of a functor along a system with flat colimit.** There is one compatible family of
maps from the values to `h ⊗ P` that gives back the maps of `h ⊗ ·`; it exhibits `h ⊗ P` as the
colimit of the values: jointly surjective, and what goes to zero dies at a later stage. -/
theorem exists_unique_toFlatColimit [Nonempty ι] [Module.Flat C P]
    [∀ a, Module.FinitePresentation C (V a)] (p : ∀ a, V a →ₗ[C] P)
    (hp : ∀ a b h, p b ∘ₗ t a b h = p a) (hsurj : ∀ y, ∃ a x, p a x = y)
    (hzero : ∀ a x, p a x = 0 → ∃ b, ∃ h : a ≤ b, t a b h x = 0) :
    ∃! β : ∀ a, Φ.obj ⟨_, hV a⟩ →+ h ⊗[C] P,
      (∀ a b (hab : a ≤ b) y, β b ((Φ.map (X := ⟨_, hV a⟩) (Y := ⟨_, hV b⟩)
          (ObjectProperty.homMk (ModuleCat.ofHom (t a b hab)))).hom y) = β a y) ∧
      (∀ a x, β a (α ⟨_, hV a⟩ x) = (p a).lTensor h x) ∧
      (∀ z, ∃ a y, β a y = z) ∧
      ∀ a y, β a y = 0 → ∃ b, ∃ hab : a ≤ b, (Φ.map (X := ⟨_, hV a⟩) (Y := ⟨_, hV b⟩)
          (ObjectProperty.homMk (ModuleCat.ofHom (t a b hab)))).hom y = 0 := by
  classical
  let T (a b : ι) (hab : a ≤ b) := (Φ.map (X := ⟨_, hV a⟩) (Y := ⟨_, hV b⟩)
    (ObjectProperty.homMk (ModuleCat.ofHom (t a b hab)))).hom
  have hT {a b c : ι} (hab : a ≤ b) (hbc : b ≤ c) (y : Φ.obj ⟨_, hV a⟩) :
      T b c hbc (T a b hab y) = T a c (hab.trans hbc) y := by
    have e : ObjectProperty.homMk (P := D) (X := ⟨_, hV a⟩) (Y := ⟨_, hV c⟩)
        (ModuleCat.ofHom (t a c (hab.trans hbc))) =
        ObjectProperty.homMk (ModuleCat.ofHom (t a b hab)) ≫
          (ObjectProperty.homMk (ModuleCat.ofHom (t b c hbc)) :
            (⟨_, hV b⟩ : D.FullSubcategory) ⟶ ⟨_, hV c⟩) :=
      ObjectProperty.hom_ext _ (by ext x; exact (DirectedSystem.map_map' t hab hbc x).symm)
    simp only [T, e, Φ.map_comp]
    rfl
  have hαT {a b : ι} (hab : a ≤ b) (x : h ⊗[C] V a) :
      T a b hab (α ⟨_, hV a⟩ x) = α ⟨_, hV b⟩ ((t a b hab).lTensor h x) :=
    hα ⟨_, hV a⟩ ⟨_, hV b⟩ _ x
  have hpt {a b : ι} (hab : a ≤ b) (x : h ⊗[C] V a) :
      (p b).lTensor h ((t a b hab).lTensor h x) = (p a).lTensor h x := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hp]
  have htt {a b c : ι} (hab : a ≤ b) (hbc : b ≤ c) (x : h ⊗[C] V a) :
      (t b c hbc).lTensor h ((t a b hab).lTensor h x) = (t a c (hab.trans hbc)).lTensor h x := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    exact congrArg (fun m => LinearMap.lTensor h m x)
      (LinearMap.ext fun v => DirectedSystem.map_map' t hab hbc v)
  have ht0 (a : ι) : t a a le_rfl = LinearMap.id :=
    LinearMap.ext fun x => DirectedSystem.map_self' t x
  have : DirectedSystem (fun a => h ⊗[C] V a) fun a b hab => (t a b hab).lTensor h :=
    ⟨fun a x => by simp [ht0 a],
     fun a b c hab hbc x => htt hab hbc x⟩
  have hp' (a b : ι) (hab : a ≤ b) (x : V a) : p b (t a b hab x) = p a x :=
    LinearMap.congr_fun (hp a b hab) x
  let e : Module.DirectLimit V t ≃ₗ[C] P := LinearEquiv.ofBijective
    (Module.DirectLimit.lift C ι V t p hp') (by
      refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
      · obtain ⟨a, x, rfl⟩ := Module.DirectLimit.exists_of z
        rw [Module.DirectLimit.lift_of] at hz
        obtain ⟨b, hab, hb⟩ := hzero a x hz
        rw [← Module.DirectLimit.of_f (hij := hab), hb, map_zero]
      · obtain ⟨a, x, rfl⟩ := hsurj y
        exact ⟨Module.DirectLimit.of C ι V t a x, Module.DirectLimit.lift_of _ _ _⟩)
  let E := (e.lTensor h).symm ≪≫ₗ TensorProduct.directLimitRight t h
  have hE (a : ι) (x : h ⊗[C] V a) :
      E ((p a).lTensor h x) = Module.DirectLimit.of C ι _ _ a x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m v =>
      have : e.symm (p a v) = Module.DirectLimit.of C ι V t a v :=
        e.symm_apply_eq.2 (Module.DirectLimit.lift_of p hp' v).symm
      simp [E, this]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  have tsurj (z : h ⊗[C] P) : ∃ a x, (p a).lTensor h x = z := by
    obtain ⟨a, x, hx⟩ := Module.DirectLimit.exists_of (E z)
    exact ⟨a, x, E.injective (by rw [hE, hx])⟩
  have tzero {a : ι} (x : h ⊗[C] V a) (hx : (p a).lTensor h x = 0) :
      ∃ b, ∃ hab : a ≤ b, (t a b hab).lTensor h x = 0 :=
    Module.DirectLimit.of.zero_exact (by rw [← hE a x, hx, map_zero])
  -- later stages, and the value in `h ⊗ P` of an element of `Φ` at a stage
  have later (a : ι) (y : Φ.obj ⟨_, hV a⟩) :
      ∃ b, ∃ hab : a ≤ b, ∃ x, T a b hab y = α ⟨_, hV b⟩ x := by
    obtain ⟨c, hc, h₁, -⟩ :=
      exists_later_preimage_and_exists_later_eq_zero D Φ h α hα hfree hbij hV p hp hsurj hzero a
    exact ⟨c, hc, h₁ y⟩
  have indep {a b b' : ι} (hab : a ≤ b) (hab' : a ≤ b') (y : Φ.obj ⟨_, hV a⟩)
      (x : h ⊗[C] V b) (x' : h ⊗[C] V b') (hx : T a b hab y = α ⟨_, hV b⟩ x)
      (hx' : T a b' hab' y = α ⟨_, hV b'⟩ x') :
      (p b).lTensor h x = (p b').lTensor h x' := by
    obtain ⟨d, hd, hd'⟩ := exists_ge_ge b b'
    obtain ⟨c, hc, -, h₂⟩ :=
      exists_later_preimage_and_exists_later_eq_zero D Φ h α hα hfree hbij hV p hp hsurj hzero d
    have h0 : α ⟨_, hV d⟩ ((t b d hd).lTensor h x - (t b' d hd').lTensor h x') = 0 := by
      rw [map_sub, ← hαT, ← hαT, ← hx, ← hx', hT, hT, sub_self]
    have h1 := congrArg ((p c).lTensor h) (h₂ _ h0)
    rwa [map_zero, map_sub, map_sub, htt, htt, hpt, hpt, sub_eq_zero] at h1
  choose st hst el hel using later
  have βadd (a : ι) (y y' : Φ.obj ⟨_, hV a⟩) :
      (p (st a (y + y'))).lTensor h (el a (y + y')) =
        (p (st a y)).lTensor h (el a y) + (p (st a y')).lTensor h (el a y') := by
    obtain ⟨d, hd, hd'⟩ := exists_ge_ge (st a y) (st a y')
    rw [indep (hst a (y + y')) ((hst a y).trans hd) (y + y') _
      ((t _ d hd).lTensor h (el a y) + (t _ d hd').lTensor h (el a y')) (hel a (y + y')) ?_,
      map_add, hpt, hpt]
    rw [map_add, map_add, ← hαT, ← hαT, ← hel, ← hel, hT, hT]
  refine ⟨fun a => AddMonoidHom.mk' (fun y => (p (st a y)).lTensor h (el a y)) (βadd a),
    ⟨fun a b hab y => ?_, fun a x => ?_, fun z => ?_, fun a y hy => ?_⟩, ?_⟩
  · exact indep (hab.trans (hst b (T a b hab y))) (hst a y) y _ _
      ((hT hab _ y).symm.trans (hel b (T a b hab y))) (hel a y)
  · refine (indep (hst a (α ⟨_, hV a⟩ x)) le_rfl (α ⟨_, hV a⟩ x) _ x (hel a _) ?_)
    rw [hαT, ht0, LinearMap.lTensor_id, LinearMap.id_apply]
  · obtain ⟨a, x, rfl⟩ := tsurj z
    refine ⟨a, α ⟨_, hV a⟩ x, indep (hst a _) le_rfl _ _ x (hel a _) ?_⟩
    rw [hαT, ht0, LinearMap.lTensor_id, LinearMap.id_apply]
  · obtain ⟨b, hb, hb0⟩ := tzero (el a y) hy
    exact ⟨b, (hst a y).trans hb, (hT (hst a y) hb y).symm.trans (by
      rw [hel a y, hαT, hb0, map_zero])⟩
  · rintro β ⟨hcomp, hαβ, -, -⟩
    funext a
    refine AddMonoidHom.ext fun y => ?_
    change β a y = (p (st a y)).lTensor h (el a y)
    rw [← hcomp a (st a y) (hst a y) y]
    exact (congrArg (β (st a y)) (hel a y)).trans (hαβ _ _)

end Functor

end DerivedGeometry.SupportConditions
