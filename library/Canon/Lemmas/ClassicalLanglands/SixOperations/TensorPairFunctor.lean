import Canon.Lemmas.ClassicalLanglands.SixOperations.ExactLeftAdjoint
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPair
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Lifts of local functors to modules with two actions

Let `(S, P)` and `(S', P)` be tensor pairs into sheaves of rings `E` and `E'`. An additive functor
from `S`-modules to `S'`-modules that is local along the identity and takes the constants to the
constants lifts to a functor from `E`-modules to `E'`-modules, and so does a right adjoint of it,
to an adjoint. If the functor keeps monomorphisms then the right adjoint of the lift keeps
K-injective complexes.

## Main definitions

* `ClassicalLanglands.IsTensorPair.liftMap`, `ClassicalLanglands.IsTensorPair.liftModuleIso`
* `ClassicalLanglands.IsTensorPair.liftFunctor`
* `ClassicalLanglands.IsTensorPair.liftFunctorIso`: it lifts the functor.
* `ClassicalLanglands.IsTensorPair.liftAdjunction`
* `ClassicalLanglands.IsTensorPair.isKInjective_map_liftFunctor`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits

universe u

namespace ClassicalLanglands.IsTensorPair

variable {Y : TopCat.{u}} {S S' P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {K : Type u} [CommRing K] {cS : ∀ U : Opens Y, K →+* S.obj.obj (op U)}
  {cS' : ∀ U : Opens Y, K →+* S'.obj.obj (op U)} {cP : ∀ U : Opens Y, K →+* P.obj.obj (op U)}
  {Q Q' : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {φ₀ : S.obj ⟶ Q} {π₀ : P.obj ⟶ Q}
  {φ₀' : S'.obj ⟶ Q'} {π₀' : P.obj ⟶ Q'}
  {E E' : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {toE : Q ⟶ E.obj} {toE' : Q' ⟶ E'.obj}
  {φ : S ⟶ E} {π : P ⟶ E} {φ' : S' ⟶ E'} {π' : P ⟶ E'}
  (h : IsTensorPair cS cP φ₀ π₀) (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  (h' : IsTensorPair cS' cP φ₀' π₀') (hφ' : φ'.hom = φ₀' ≫ toE') (hπ' : π'.hom = π₀' ≫ toE')

section Action

include h hφ hπ in
theorem map_mul_comm (U : Opens Y) (s : S.obj.obj (op U)) (p : P.obj.obj (op U)) :
    φ.hom.app (op U) s * π.hom.app (op U) p = π.hom.app (op U) p * φ.hom.app (op U) s := by
  rw [hφ, hπ]
  exact (map_mul (toE.app (op U)).hom _ _).symm.trans
    ((congrArg (toE.app (op U)).hom (h.comm U s p)).trans (map_mul (toE.app (op U)).hom _ _))

/-- The second action of a module over `E`, on the module of the first. -/
def moduleAction (N : SheafOfModules.{u} E) :
    CommutingAction P ((SheafOfModules.restrictScalars φ).obj N) where
  act V :=
    { toFun := fun p =>
        { toFun := fun (x : N.val.obj (op V)) =>
            (π.hom.app (op V) p • x : N.val.obj (op V))
          map_add' := fun (x y : N.val.obj (op V)) =>
            smul_add (π.hom.app (op V) p : E.obj.obj (op V)) x y
          map_smul' := fun s (x : N.val.obj (op V)) => by
            change π.hom.app (op V) p • φ.hom.app (op V) s • x =
              φ.hom.app (op V) s • π.hom.app (op V) p • x
            rw [smul_smul, smul_smul, h.map_mul_comm hφ hπ] }
      map_one' := LinearMap.ext fun (x : N.val.obj (op V)) => by
        change π.hom.app (op V) 1 • x = x
        rw [map_one, one_smul]
      map_mul' := fun p q => LinearMap.ext fun (x : N.val.obj (op V)) => by
        change π.hom.app (op V) (p * q) • x = π.hom.app (op V) p • π.hom.app (op V) q • x
        rw [map_mul, mul_smul]
      map_zero' := LinearMap.ext fun (x : N.val.obj (op V)) => by
        change π.hom.app (op V) 0 • x = 0
        rw [map_zero, zero_smul]
      map_add' := fun p q => LinearMap.ext fun (x : N.val.obj (op V)) => by
        change π.hom.app (op V) (p + q) • x = π.hom.app (op V) p • x + π.hom.app (op V) q • x
        rw [map_add, add_smul] }
  map_act {V W} i p (x : N.val.obj (op V)) := by
    change resHom N i (π.hom.app (op V) p • x) =
      π.hom.app (op W) (P.obj.map (homOfLE i).op p) • resHom N i x
    rw [resHom_smul, ← NatTrans.naturality_apply π.hom (homOfLE i).op p]

theorem hasConstants_moduleAction (N : SheafOfModules.{u} E) :
    (h.moduleAction hφ hπ N).HasConstants cS cP := fun V c (x : N.val.obj (op V)) => by
  change π.hom.app (op V) (cP V c) • x = φ.hom.app (op V) (cS V c) • x
  rw [hφ, hπ]
  exact congrArg (fun q : Q.obj (op V) => toE.app (op V) q • x) (h.constants V c).symm

theorem isHom_restrictScalars_map {A B : SheafOfModules.{u} E} (f : A ⟶ B) :
    (h.moduleAction hφ hπ A).IsHom (h.moduleAction hφ hπ B)
      ((SheafOfModules.restrictScalars φ).map f) :=
  fun V p x => (f.val.app (op V)).hom.map_smul (π.hom.app (op V) p) x

end Action

section Mono

variable {X : TopCat.{u}} {S₁ E₁ : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₁ : S₁ ⟶ E₁}

/-- A functor over a functor keeping monomorphisms keeps them. -/
theorem preservesMonomorphisms_of_restrictScalarsIso
    {L : SheafOfModules.{u} E ⥤ SheafOfModules.{u} E₁}
    {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S₁}
    (e : L ⋙ SheafOfModules.restrictScalars φ₁ ≅ SheafOfModules.restrictScalars φ ⋙ Θ)
    [Θ.PreservesMonomorphisms] : L.PreservesMonomorphisms := ⟨fun {A B} f _ => by
  have : Mono ((SheafOfModules.toSheaf.{u} S).map ((SheafOfModules.restrictScalars φ).map f)) :=
    inferInstanceAs (Mono ((SheafOfModules.toSheaf.{u} E).map f))
  have : Mono ((SheafOfModules.restrictScalars φ).map f) :=
    (SheafOfModules.toSheaf.{u} S).mono_of_mono_map this
  have : Mono ((SheafOfModules.restrictScalars φ₁).map (L.map f)) := by
    have e' : (SheafOfModules.restrictScalars φ₁).map (L.map f) =
        e.hom.app A ≫ Θ.map ((SheafOfModules.restrictScalars φ).map f) ≫ e.inv.app B :=
      (NatIso.naturality_2 e f).symm
    rw [e']
    infer_instance
  have : Mono ((SheafOfModules.toSheaf.{u} E₁).map (L.map f)) :=
    inferInstanceAs (Mono ((SheafOfModules.toSheaf.{u} S₁).map
      ((SheafOfModules.restrictScalars φ₁).map (L.map f))))
  exact (SheafOfModules.toSheaf.{u} E₁).mono_of_mono_map this⟩

end Mono

section Lift

variable [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  {N M : SheafOfModules.{u} S} (a : CommutingAction P N) (ha : a.HasConstants cS cP)
  (b : CommutingAction P M) (hb : b.HasConstants cS cP)

include hφ in
/-- The module of the first action of the module of a commuting action. -/
def liftModuleIso : (SheafOfModules.restrictScalars φ).obj (h.liftModule a ha toE) ≅ N where
  hom := homOfApp (fun _ => AddMonoidHom.id _) (fun _ _ => rfl)
    fun U s x => h.liftModule_smul_left a ha hφ U s x
  inv := homOfApp (fun _ => AddMonoidHom.id _) (fun _ _ => rfl)
    fun U s x => (h.liftModule_smul_left a ha hφ U s x).symm
  hom_inv_id := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  inv_hom_id := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- It takes the second action to the given one. -/
theorem isHom_liftModuleIso_hom :
    (h.moduleAction hφ hπ (h.liftModule a ha toE)).IsHom a (h.liftModuleIso hφ a ha).hom :=
  fun U p x => h.liftModule_smul_right a ha hπ U p x

/-- The inverse takes the given action to the second one. -/
theorem isHom_liftModuleIso_inv :
    a.IsHom (h.moduleAction hφ hπ (h.liftModule a ha toE)) (h.liftModuleIso hφ a ha).inv :=
  fun U p x => (h.liftModule_smul_right a ha hπ U p x).symm

variable {a b}

/-- A commuting map, as a map of the modules over `E`. -/
def liftMap (g : N ⟶ M) (hg : a.IsHom b g) :
    h.liftModule a ha toE ⟶ h.liftModule b hb toE :=
  h.homMk hφ hπ (fun U => (g.val.app (op U)).hom.toAddMonoidHom)
    (fun i x => PresheafOfModules.naturality_apply g.val (homOfLE i).op x)
    (fun U s x => (congrArg (g.val.app (op U)).hom (h.liftModule_smul_left a ha hφ U s x)).trans
      (((g.val.app (op U)).hom.map_smul s x).trans (h.liftModule_smul_left b hb hφ U s _).symm))
    (fun U p x => (congrArg (g.val.app (op U)).hom (h.liftModule_smul_right a ha hπ U p x)).trans
      ((hg U p x).trans (h.liftModule_smul_right b hb hπ U p _).symm))

end Lift

variable [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE']
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE']
  {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} [Θ.Additive] (hΘ : IsLocalAlong (𝟙 Y) Θ)
  (hc : ∀ N : SheafOfModules.{u} E, ((h.moduleAction hφ hπ N).map hΘ).HasConstants cS' cP)

/-- The lift of a local functor to the modules with two actions. -/
def liftFunctor : SheafOfModules.{u} E ⥤ SheafOfModules.{u} E' where
  obj N := h'.liftModule ((h.moduleAction hφ hπ N).map hΘ) (hc N) toE'
  map f := h'.liftMap hφ' hπ' _ _ _ ((h.isHom_restrictScalars_map hφ hπ f).map hΘ)
  map_id N := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <|
    LinearMap.ext fun x => congrArg (fun g => g.val.app U x)
      (((SheafOfModules.restrictScalars φ) ⋙ Θ).map_id N)
  map_comp f g := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <|
    LinearMap.ext fun x => congrArg (fun ψ => ψ.val.app U x)
      (((SheafOfModules.restrictScalars φ) ⋙ Θ).map_comp f g)

instance liftFunctor_additive : (h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc).Additive where
  map_add {_ _ f g} := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => congrArg (fun ψ => ψ.val.app U x)
      (((SheafOfModules.restrictScalars φ) ⋙ Θ).map_add (f := f) (g := g))

/-- The module of the first action of a lift. -/
def liftObjIso (N : SheafOfModules.{u} E) :
    (SheafOfModules.restrictScalars φ').obj ((h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc).obj N) ≅
      Θ.obj ((SheafOfModules.restrictScalars φ).obj N) :=
  h'.liftModuleIso hφ' _ (hc N)

/-- The lift, followed by restriction to the first action, is the functor. -/
def liftFunctorIso :
    h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc ⋙ SheafOfModules.restrictScalars φ' ≅
      SheafOfModules.restrictScalars φ ⋙ Θ :=
  NatIso.ofComponents (fun N => h.liftObjIso hφ hπ h' hφ' hπ' hΘ hc N) fun _ =>
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

theorem isHom_liftObjIso_hom (N : SheafOfModules.{u} E) :
    (h'.moduleAction hφ' hπ' ((h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc).obj N)).IsHom
      ((h.moduleAction hφ hπ N).map hΘ) (h.liftObjIso hφ hπ h' hφ' hπ' hΘ hc N).hom :=
  fun U p x => h'.liftModule_smul_right _ (hc N) hπ' U p x

theorem isHom_liftObjIso_inv (N : SheafOfModules.{u} E) :
    ((h.moduleAction hφ hπ N).map hΘ).IsHom
      (h'.moduleAction hφ' hπ' ((h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc).obj N))
      (h.liftObjIso hφ hπ h' hφ' hπ' hΘ hc N).inv :=
  fun U p x => (h'.liftModule_smul_right _ (hc N) hπ' U p x).symm

/-- A map of modules of the first action that commutes with the second is one over `E'`. -/
def ofIsHom {A B : SheafOfModules.{u} E'}
    (f : (SheafOfModules.restrictScalars φ').obj A ⟶ (SheafOfModules.restrictScalars φ').obj B)
    (hf : (h'.moduleAction hφ' hπ' A).IsHom (h'.moduleAction hφ' hπ' B) f) : A ⟶ B :=
  h'.homMk hφ' hπ' (fun U => (f.val.app (op U)).hom.toAddMonoidHom)
    (fun i x => PresheafOfModules.naturality_apply f.val (homOfLE i).op x)
    (fun U s x => (f.val.app (op U)).hom.map_smul s x) hf

variable [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  {G : SheafOfModules.{u} S' ⥤ SheafOfModules.{u} S} [G.Additive] (hG : IsLocalAlong (𝟙 Y) G)
  (hd : ∀ N : SheafOfModules.{u} E', ((h'.moduleAction hφ' hπ' N).map hG).HasConstants cS cP)
  (adj : Θ ⊣ G)

/-- The lifts of adjoint functors are adjoint. -/
def liftAdjunction :
    h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc ⊣ h'.liftFunctor hφ' hπ' h hφ hπ hG hd :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N N' =>
        { toFun := fun f => h.ofIsHom hφ hπ
            (adj.homEquiv _ _ ((h.liftObjIso hφ hπ h' hφ' hπ' hΘ hc N).inv ≫
                (SheafOfModules.restrictScalars φ').map f) ≫
              (h'.liftObjIso hφ' hπ' h hφ hπ hG hd N').inv)
            ((((h.moduleAction hφ hπ N).isHom_homEquiv_iff hΘ hG adj
              (h'.moduleAction hφ' hπ' N') _).2
                ((h.isHom_liftObjIso_inv hφ hπ h' hφ' hπ' hΘ hc N).comp
                  (h'.isHom_restrictScalars_map hφ' hπ' f))).comp
              (h'.isHom_liftObjIso_inv hφ' hπ' h hφ hπ hG hd N'))
          invFun := fun g => h'.ofIsHom hφ' hπ'
            ((h.liftObjIso hφ hπ h' hφ' hπ' hΘ hc N).hom ≫
              (adj.homEquiv _ _).symm ((SheafOfModules.restrictScalars φ).map g ≫
                (h'.liftObjIso hφ' hπ' h hφ hπ hG hd N').hom))
            ((h.isHom_liftObjIso_hom hφ hπ h' hφ' hπ' hΘ hc N).comp
              (((h.moduleAction hφ hπ N).isHom_homEquiv_iff hΘ hG adj
                (h'.moduleAction hφ' hπ' N') _).1 (by
                  rw [Equiv.apply_symm_apply]
                  exact (h.isHom_restrictScalars_map hφ hπ g).comp
                    (h'.isHom_liftObjIso_hom hφ' hπ' h hφ hπ hG hd N'))))
          left_inv := fun f => by
            refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
              (LinearMap.ext fun x => ?_))
            exact congrArg (fun ψ => ψ.val.app U x) ((adj.homEquiv _ _).symm_apply_apply
              ((h.liftObjIso hφ hπ h' hφ' hπ' hΘ hc N).inv ≫
                (SheafOfModules.restrictScalars φ').map f))
          right_inv := fun g => by
            refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
              (LinearMap.ext fun x => ?_))
            exact congrArg (fun ψ => ψ.val.app U x) ((adj.homEquiv _ _).apply_symm_apply
              ((SheafOfModules.restrictScalars φ).map g ≫
                (h'.liftObjIso hφ' hπ' h hφ hπ hG hd N').hom)) }
      homEquiv_naturality_left_symm := fun {N N₁ N'} f g => by
        refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
          (LinearMap.ext fun x => ?_))
        exact congrArg (fun ψ => ψ.val.app U x) (adj.homEquiv_naturality_left_symm
          ((SheafOfModules.restrictScalars φ).map f)
          ((SheafOfModules.restrictScalars φ).map g ≫
            (h'.liftObjIso hφ' hπ' h hφ hπ hG hd N').hom))
      homEquiv_naturality_right := fun {N N' N₁'} f g => by
        refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
          (LinearMap.ext fun x => ?_))
        exact congrArg (fun ψ => ψ.val.app U x) (adj.homEquiv_naturality_right
          ((h.liftObjIso hφ hπ h' hφ' hπ' hΘ hc N).inv ≫
            (SheafOfModules.restrictScalars φ').map f)
          ((SheafOfModules.restrictScalars φ').map g)) }

include adj hΘ hc hG hd in
/-- When the functor keeps monomorphisms, the lift of its right adjoint keeps K-injective
complexes. -/
theorem isKInjective_map_liftFunctor [Θ.PreservesMonomorphisms]
    (I : CochainComplex (SheafOfModules.{u} E') ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((h'.liftFunctor hφ' hπ' h hφ hπ hG hd).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) := by
  have adj' := h.liftAdjunction hφ hπ h' hφ' hπ' hΘ hc hG hd adj
  have := adj'.isLeftAdjoint
  have := preservesMonomorphisms_of_restrictScalarsIso
    (h.liftFunctorIso hφ hπ h' hφ' hπ' hΘ hc)
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels
    (h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc)
  have := Functor.preservesFiniteLimits_of_preservesHomology
    (h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc)
  have := Functor.preservesFiniteColimits_of_preservesHomology
    (h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc)
  exact Adjunction.isKInjective_map adj' I

end ClassicalLanglands.IsTensorPair

end
