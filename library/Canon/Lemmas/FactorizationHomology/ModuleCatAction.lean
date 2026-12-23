/-
Modules over ordinary algebras as modules of the category of `k`-modules acting on itself.
-/
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.FactorizationHomology.LeftActionOfRight
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Modules over algebras in the category of modules

* `FactorizationHomology.ModuleCatAction.existsUnique_hom_internalEnd`: in any module category the
  actions of an algebra on an object are its maps to the internal endomorphisms.
* `FactorizationHomology.ModuleCatAction.ofModule`, `FactorizationHomology.ModuleCatAction.act`:
  modules over an algebra `B` over `k`, and modules over `B` in the category of `k`-modules.
-/

universe w v u u'

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj
open scoped TensorProduct

noncomputable section

namespace FactorizationHomology.ModuleCatAction

attribute [local instance] Bridge.leftActionOfRight

section General

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M]

/-- Every action of an algebra `R` on an object comes from exactly one map of `R` to the internal
endomorphisms. -/
theorem existsUnique_hom_internalEnd {R : Mon A} (Q : Mod M R.X)
    [(actionLeft A Q.X).IsLeftAdjoint] :
    ∃! ρ : R ⟶ Mon.braidedOpposite (internalEnd Q.X),
      Q.X ⊴ᵣ ρ.hom ≫ internalHomEv Q.X Q.X = γ[R.X, Q.X] := by
  let N := Q.X
  let γ' : N ⊙ᵣ R.X ⟶ N := γ[R.X, N]
  let E := (actionLeft A N).rightAdjoint.obj N
  let adj := Adjunction.ofIsLeftAdjoint (actionLeft A N)
  let ev : N ⊙ᵣ E ⟶ N := internalHomEv N N
  have hev {X : A} (f : X ⟶ E) : (adj.homEquiv X N).symm f = N ⊴ᵣ f ≫ ev :=
    adj.homEquiv_counit X N f
  have hext {X : A} {f g : X ⟶ E} (h : N ⊴ᵣ f ≫ ev = N ⊴ᵣ g ≫ ev) : f = g :=
    (adj.homEquiv X N).symm.injective ((hev f).trans (h.trans (hev g).symm))
  let r : R.X ⟶ E := adj.homEquiv R.X N γ'
  have hr : N ⊴ᵣ r ≫ ev = γ' := (hev r).symm.trans ((adj.homEquiv R.X N).symm_apply_apply γ')
  have h₁ : η[R.X] ≫ r = η[E] := hext (by
    have h : N ⊴ᵣ η[R.X] ≫ γ' = (ρᵣ N).hom := ModObj.one_smul (M := R.X) Q.X
    have h' : N ⊴ᵣ η[E] ≫ ev = (ρᵣ N).hom :=
      (hev _).symm.trans ((adj.homEquiv _ N).symm_apply_apply _)
    rw [actionHomRight_comp, Category.assoc, hr, h, h'])
  have h₂ : μ[R.X] ≫ r = (r ⊗ₘ r) ≫ (β_ E E).hom ≫ μ[E] := hext (by
    have h : N ⊴ᵣ μ[R.X] ≫ γ' = (N ⊴ᵣ (β_ R.X R.X).hom ≫ (αᵣ N R.X R.X).hom) ≫
      γ' ⊵ᵣ R.X ≫ γ' := ModObj.mul_smul (M := R.X) Q.X
    have h' : N ⊴ᵣ μ[E] ≫ ev = (αᵣ N E E).hom ≫ ev ⊵ᵣ E ≫ ev :=
      (hev _).symm.trans ((adj.homEquiv _ N).symm_apply_apply _)
    have h'' : N ⊴ᵣ (r ⊗ₘ r) ≫ (αᵣ N E E).hom = (αᵣ N R.X R.X).hom ≫ (N ⊴ᵣ r) ⊵ᵣ R.X ≫
        (N ⊙ᵣ E) ⊴ᵣ r := by
      have := actionAssocIso_hom_naturality (𝟙 N) r r
      rw [id_actionHom, id_actionHom, actionHom_def] at this
      exact this
    rw [actionHomRight_comp, Category.assoc, hr, h, BraidedCategory.braiding_naturality_assoc,
      actionHomRight_comp, actionHomRight_comp, Category.assoc, Category.assoc, Category.assoc, h',
      reassoc_of% h'', action_exchange_assoc, hr, ← comp_actionHomLeft_assoc, hr])
  have : IsMonHom (N := (Mon.braidedOpposite (internalEnd (A := A) N)).X) r := ⟨h₁, h₂⟩
  exact ⟨Mon.Hom.mk r, hr, fun ρ hρ => Mon.Hom.ext (hext (hρ.trans hr.symm))⟩

end General

section Modules

attribute [local instance] ModuleCat.MonModuleEquivalenceAlgebra.inverseObj

variable (k : Type w) [CommRing k] (B : Type w) [Ring B] [Algebra k B]

/-- An algebra over `k`, as an algebra in `k`-modules. -/
abbrev algebraMon : Mon (ModuleCat.{w} k) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k B)

variable (P : Type w) [AddCommGroup P] [Module k P] [Module B P] [IsScalarTower k B P]

/-- The action of `B` on a module, on the tensor product. -/
def actOn : P ⊗[k] B →ₗ[k] P := TensorProduct.lift (Algebra.lsmul k k P (A := B)).toLinearMap.flip

/-- A `B`-module, as one in `k`-modules, on which `k`-modules act by the tensor product. -/
def ofModule : Mod (ModuleCat.{w} k) (algebraMon k B).X where
  X := ModuleCat.of k P
  mod :=
    { smul := ModuleCat.ofHom (actOn k B P)
      one_smul := by
        refine ModuleCat.MonoidalCategory.tensor_ext fun (p : P) (c : k) => ?_
        change (algebraMap k B c) • p = c • p
        exact algebraMap_smul B c p
      mul_smul := by
        refine ModuleCat.MonoidalCategory.tensor_ext₃ fun (p : P) (a : B) (b : B) => ?_
        change (LinearMap.mul' k B (a ⊗ₜ[k] b)) • p = a • b • p
        rw [LinearMap.mul'_apply, SemigroupAction.mul_smul] }

/-- An action in `k`-modules that is scalar multiplication is that of the ordinary module. -/
theorem mk_eq_ofModule (h : ModObj (algebraMon k B).X (ModuleCat.of k P))
    (hs : h.smul = ModuleCat.ofHom (actOn k B P)) :
    CategoryTheory.Mod.mk (ModuleCat.of k P) (mod := h) = ofModule k B P := by
  obtain ⟨s, _, _⟩ := h
  obtain rfl : s = ModuleCat.ofHom (actOn k B P) := hs
  rfl

variable {k B}

/-- The action of an element on a module in `k`-modules. -/
def act (Q : Mod (ModuleCat.{w} k) (algebraMon k B).X) : B →ₐ[k] Module.End k Q.X :=
  let γ' : Q.X ⊗ (algebraMon k B).X ⟶ Q.X := γ[(algebraMon k B).X, Q.X]
  let s : B →ₗ[k] Module.End k Q.X := (TensorProduct.curry γ'.hom).flip
  AlgHom.ofLinearMap s (LinearMap.ext fun q => by
      have h := congrArg (fun f : Q.X ⊗ 𝟙_ (ModuleCat.{w} k) ⟶ Q.X => f.hom (q ⊗ₜ[k] (1 : k)))
        (ModObj.one_smul (M := (algebraMon k B).X) Q.X)
      change γ'.hom (q ⊗ₜ[k] (algebraMap k B 1)) = (1 : k) • q at h
      rw [map_one, one_smul] at h
      exact h) fun a b => LinearMap.ext fun q => by
      have h := congrArg (fun f : Q.X ⊗ (algebraMon k B).X ⊗ (algebraMon k B).X ⟶ Q.X =>
        f.hom (q ⊗ₜ[k] (a ⊗ₜ[k] b))) (ModObj.mul_smul (M := (algebraMon k B).X) Q.X)
      change γ'.hom (q ⊗ₜ[k] (LinearMap.mul' k B (a ⊗ₜ[k] b))) =
        γ'.hom (γ'.hom (q ⊗ₜ[k] b) ⊗ₜ[k] a) at h
      rw [LinearMap.mul'_apply] at h
      exact h

/-- A map of algebras over `k`, as one of algebras in `k`-modules. -/
abbrev algebraHom {R : Type w} [Ring R] [Algebra k R] (φ : R →ₐ[k] B) :
    algebraMon k R ⟶ algebraMon k B :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.map (AlgCat.ofHom φ)

/-- A map in `k`-modules is one of modules if it commutes with the action of every element. -/
theorem isModHom_iff {Q Q' : Mod (ModuleCat.{w} k) (algebraMon k B).X} (f : Q.X ⟶ Q'.X) :
    IsModHom (algebraMon k B).X f ↔ ∀ b q, f.hom (act Q b q) = act Q' b (f.hom q) := by
  constructor
  · rintro ⟨h⟩ b q
    exact congrArg (fun g : Q.X ⊗ (algebraMon k B).X ⟶ Q'.X => g.hom (q ⊗ₜ[k] b)) h
  · refine fun h => ⟨ModuleCat.MonoidalCategory.tensor_ext fun q (b : B) => h b q⟩

/-- On a module over `B` an element acts by scalar multiplication. -/
theorem act_ofModule (b : B) (p : P) : act (ofModule k B P) b p = b • p := rfl

variable (k B) in
/-- The linear endomorphisms of a module are those of the module in `k`-modules. -/
def endOfModule : Module.End B P ≃* End (ofModule k B P) where
  toFun a :=
    have : IsModHom (algebraMon k B).X (M := (ofModule k B P).X) (N := (ofModule k B P).X)
        (ModuleCat.ofHom (a.restrictScalars k)) :=
      (isModHom_iff (Q := ofModule k B P) (Q' := ofModule k B P) _).2 fun b p => a.map_smul b p
    Mod.Hom.mk (ModuleCat.ofHom (a.restrictScalars k))
  invFun f :=
    { f.hom.hom.toAddHom with
      map_smul' := fun b p => (isModHom_iff (Q := ofModule k B P) f.hom).1 f.isModHom b p }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- In `k`-modules every object has internal endomorphisms. -/
theorem isLeftAdjoint_actionLeft (N : ModuleCat.{w} k) :
    (actionLeft (ModuleCat.{w} k) N).IsLeftAdjoint :=
  (ihom.adjunction N).isLeftAdjoint

attribute [local instance] isLeftAdjoint_actionLeft

variable (k B) in
/-- A module over `B` as an action through the internal endomorphisms of the `k`-module. -/
def ofAction : algebraMon k B ⟶ Mon.braidedOpposite (internalEnd (ModuleCat.of k P)) :=
  (existsUnique_hom_internalEnd (ofModule k B P)).choose

variable (k B) in
/-- The action through the internal endomorphisms is scalar multiplication. -/
theorem ofAction_internalHomEv :
    ModuleCat.of k P ⊴ᵣ (ofAction k B P).hom ≫ internalHomEv (ModuleCat.of k P) _ =
      ModuleCat.ofHom (actOn k B P) :=
  (existsUnique_hom_internalEnd (ofModule k B P)).choose_spec.1

section Induced

open Opposite

variable {R : Type w} [Ring R] [Algebra k R] (φ : R →ₐ[k] B) {P}
  {N : Type w} [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]

/-- A map from an ordinary `R`-module to a `B`-module in `k`-modules is `R`-linear if it takes the
action of `R` to that through `φ`. -/
theorem isModHom_comap_iff {Q : Mod (ModuleCat.{w} k) (algebraMon k B).X}
    (v : ModuleCat.of k N ⟶ Q.X) :
    IsModHom (algebraMon k R).X (M := (ofModule k R N).X)
        (N := ((Mod.comap (algebraHom φ).hom).obj Q).X) v ↔
      ∀ (r : R) (n : N), v.hom (r • n) = act Q (φ r) (v.hom n) :=
  isModHom_iff (Q := ofModule k R N) (Q' := (Mod.comap (algebraHom φ).hom).obj Q) v

/-- A `B`-module with a universal `R`-linear map from the `R`-module `N` corepresents the `R`-linear
maps from `N` to the `B`-modules in `k`-modules. -/
def corepresentableBy (u : N →ₗ[k] P) (hu : ∀ (r : R) (n : N), u (r • n) = φ r • u n)
    (huniv : ∀ (Q : Type w) [AddCommGroup Q] [Module k Q] [Module B Q] [IsScalarTower k B Q]
      (v : N →ₗ[k] Q), (∀ (r : R) (n : N), v (r • n) = φ r • v n) →
        ∃! f : P →ₗ[B] Q, ∀ n, f (u n) = v n) :
    (Mod.comap (algebraHom φ).hom ⋙
      coyoneda.obj (op (ofModule k R N))).CorepresentableBy (ofModule k B P) := by
  let F := Mod.comap (D := ModuleCat.{w} k) (algebraHom φ).hom ⋙
    coyoneda.obj (op (ofModule k R N))
  have : IsModHom (algebraMon k R).X (M := (ofModule k R N).X)
      (N := ((Mod.comap (algebraHom φ).hom).obj (ofModule k B P)).X) (ModuleCat.ofHom u) :=
    (isModHom_comap_iff φ (Q := ofModule k B P) (ModuleCat.ofHom u)).2 hu
  let U : F.obj (ofModule k B P) := Mod.Hom.mk (ModuleCat.ofHom u)
  have key (Q : Mod (ModuleCat.{w} k) (algebraMon k B).X) :
      Function.Bijective fun f : ofModule k B P ⟶ Q => (F.map f U : F.obj Q) := by
    let : Module B Q.X := Module.compHom Q.X (act Q).toRingHom
    have : IsScalarTower k B Q.X := ⟨fun c b q => by
      change act Q (c • b) q = c • act Q b q
      rw [map_smul, LinearMap.smul_apply]⟩
    constructor
    · intro f g hfg
      have h n : f.hom.hom (u n) = g.hom.hom (u n) :=
        congrArg (fun t : ofModule k R N ⟶ _ => t.hom.hom n) hfg
      have hf := (isModHom_iff f.hom).1 f.isModHom
      have hg := (isModHom_iff g.hom).1 g.isModHom
      let f' : P →ₗ[B] Q.X := { f.hom.hom.toAddHom with map_smul' := fun b p => hf b p }
      let g' : P →ₗ[B] Q.X := { g.hom.hom.toAddHom with map_smul' := fun b p => hg b p }
      have := (huniv Q.X (g.hom.hom ∘ₗ u) fun r n => by
        change g.hom.hom (u (r • n)) = act Q (φ r) (g.hom.hom (u n))
        rw [hu]
        exact hg (φ r) (u n)).unique (y₁ := f') (y₂ := g') h (fun _ => rfl)
      exact Mod.hom_ext _ _ (ModuleCat.hom_ext (LinearMap.ext fun p => LinearMap.congr_fun this p))
    · intro v
      let v' : N →ₗ[k] Q.X := v.hom.hom
      obtain ⟨f, hf, -⟩ := huniv Q.X v' ((isModHom_comap_iff φ v.hom).1 v.isModHom)
      let f₀ : (ofModule k B P).X ⟶ Q.X := ModuleCat.ofHom (f.restrictScalars k)
      have : IsModHom (algebraMon k B).X f₀ :=
        (isModHom_iff (Q := ofModule k B P) f₀).2 fun b p => f.map_smul b p
      exact ⟨Mod.Hom.mk f₀, Mod.hom_ext _ _ (ModuleCat.hom_ext (LinearMap.ext hf))⟩
  exact { homEquiv := Equiv.ofBijective _ (key _), homEquiv_comp := fun _ _ => rfl }

/-- The algebra `B` is the module induced from the algebra `R`. -/
def corepresentableBySelf : (Mod.comap (algebraHom φ).hom ⋙
    coyoneda.obj (op (ofModule k R R))).CorepresentableBy (ofModule k B B) :=
  corepresentableBy φ φ.toLinearMap (fun r n => map_mul φ r n) fun Q _ _ _ _ v hv => by
    refine ⟨LinearMap.toSpanSingleton B Q (v 1), fun r => ?_, fun f hf => LinearMap.ext_ring ?_⟩
    · have := hv r 1
      rw [smul_eq_mul, _root_.mul_one] at this
      exact this.symm
    · rw [LinearMap.toSpanSingleton_apply, one_smul, ← hf 1]
      exact congrArg f (map_one φ).symm

end Induced

end Modules

end FactorizationHomology.ModuleCatAction

end
