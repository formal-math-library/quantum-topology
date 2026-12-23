import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Yoneda

/-!
# Free functors to modules

For `Q : K ⥤ Type` and `T : K ⥤ ModuleCat R`, the functor `x ↦ Q x →₀ T x`. For the functor of
maps out of an object and the constant functor `R` these are the free functors, which corepresent
evaluation; they show that `K ⥤ ModuleCat R` has enough projectives and a separator.

## Main definitions

* `CategoryTheory.Functor.finsuppProd`
* `CategoryTheory.Functor.freeAt`, `CategoryTheory.Functor.freeAtEquiv`
-/

universe v u

open CategoryTheory Opposite Limits

noncomputable section

namespace CategoryTheory.Functor

variable {K : Type (u + 1)} [Category.{u} K] {R : Type u} [CommRing R]

variable (R) in
/-- The modules in the universe above the ring have all limits of that size. -/
theorem hasLimits_moduleCat_succ : HasLimits (ModuleCat.{u + 1} R) :=
  ModuleCat.hasLimitsOfSize.{u + 1, u + 1, u + 1, u}

attribute [local instance 2000] hasLimits_moduleCat_succ

/-- The functor `x ↦ Q x →₀ T x`. -/
def finsuppProd (Q : K ⥤ Type u) (T : K ⥤ ModuleCat.{u + 1} R) : K ⥤ ModuleCat.{u + 1} R where
  obj x := ModuleCat.of R (Q.obj x →₀ T.obj x)
  map {x y} h := ModuleCat.ofHom
    ((Finsupp.mapRange.linearMap (T.map h).hom).comp
      (Finsupp.lmapDomain (T.obj x) R (Q.map h)))
  map_id x := ModuleCat.hom_ext <| Finsupp.lhom_ext fun q m => by simp
  map_comp f g := ModuleCat.hom_ext <| Finsupp.lhom_ext fun q m => by simp

/-- The functor `finsuppProd` on generators. -/
theorem finsuppProd_map_single (Q : K ⥤ Type u) (T : K ⥤ ModuleCat.{u + 1} R) {x y : K}
    (h : x ⟶ y) (q : Q.obj x) (m : T.obj x) :
    (finsuppProd Q T).map h (Finsupp.single q m) = Finsupp.single (Q.map h q) (T.map h m) :=
  (congrArg (Finsupp.mapRange.linearMap (T.map h).hom) Finsupp.mapDomain_single).trans
    (Finsupp.mapRange_single (hf := map_zero _))

/-- The map of `finsuppProd` induced by a map of the coefficients. -/
def finsuppProdMap (Q : K ⥤ Type u) {T T' : K ⥤ ModuleCat.{u + 1} R} (t : T ⟶ T') :
    finsuppProd Q T ⟶ finsuppProd Q T' where
  app x := ModuleCat.ofHom (Finsupp.mapRange.linearMap (t.app x).hom)
  naturality x y h := by
    refine ModuleCat.hom_ext <| Finsupp.lhom_ext fun q m => ?_
    have h' : t.app y (T.map h m) = T'.map h (t.app x m) := congr($(t.naturality h) m)
    change Finsupp.mapRange.linearMap (t.app y).hom
        ((finsuppProd Q T).map h (Finsupp.single q m)) =
      (finsuppProd Q T').map h (Finsupp.mapRange.linearMap (t.app x).hom (Finsupp.single q m))
    rw [finsuppProd_map_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, finsuppProd_map_single]
    exact congrArg (Finsupp.single _) h'

/-- The map induced by a map of the coefficients, on generators. -/
theorem finsuppProdMap_single (Q : K ⥤ Type u) {T T' : K ⥤ ModuleCat.{u + 1} R} (t : T ⟶ T')
    (x : K) (q : Q.obj x) (m : T.obj x) :
    (finsuppProdMap Q t).app x (Finsupp.single q m) = Finsupp.single q (t.app x m) :=
  Finsupp.mapRange_single (hf := map_zero _)

/-- Two maps out of `finsuppProd` agree if they agree on the generators. -/
theorem finsuppProd_hom_ext {Q : K ⥤ Type u} {T N : K ⥤ ModuleCat.{u + 1} R}
    {f g : finsuppProd Q T ⟶ N}
    (h : ∀ x (q : Q.obj x) (m : T.obj x),
      f.app x (Finsupp.single q m) = g.app x (Finsupp.single q m)) : f = g := by
  ext1
  ext1 x
  exact ModuleCat.hom_ext <| Finsupp.lhom_ext fun q m => h x q m

variable (R) in
/-- The free functor at `a`, `x ↦ Hom(a, x) →₀ R`. -/
abbrev freeAt (a : K) : K ⥤ ModuleCat.{u + 1} R :=
  finsuppProd (coyoneda.obj (op a)) ((Functor.const K).obj (ModuleCat.of R (ULift.{u + 1} R)))

/-- Maps out of the free functor at `a` are elements at `a`. -/
def freeAtEquiv (a : K) (N : K ⥤ ModuleCat.{u + 1} R) : (freeAt R a ⟶ N) ≃ N.obj a where
  toFun f := f.app a (Finsupp.single (𝟙 a) (ULift.up 1))
  invFun n :=
    { app := fun x => ModuleCat.ofHom <| Finsupp.lsum R fun g : a ⟶ x =>
        (LinearMap.toSpanSingleton R (N.obj x) (N.map g n)).comp ULift.moduleEquiv.toLinearMap
      naturality := fun x y h => by
        refine ModuleCat.hom_ext <| Finsupp.lhom_ext fun g m => ?_
        change (Finsupp.lsum R _) ((freeAt R a).map h (Finsupp.single g m)) =
          N.map h ((Finsupp.lsum R _) (Finsupp.single g m))
        rw [finsuppProd_map_single]
        refine (Finsupp.lsum_single _ _ _ _).trans ?_
        rw [Finsupp.lsum_single]
        change m.down • N.map (g ≫ h) n = N.map h (m.down • N.map g n)
        rw [map_smul, N.map_comp]
        rfl }
  left_inv f := by
    refine finsuppProd_hom_ext fun x g m => ?_
    refine (Finsupp.lsum_single _ _ _ _).trans ?_
    change m.down • N.map g (f.app a (Finsupp.single (𝟙 a) (ULift.up 1))) = _
    have h : f.app x ((freeAt R a).map g (Finsupp.single (𝟙 a) (ULift.up 1))) =
        N.map g (f.app a (Finsupp.single (𝟙 a) (ULift.up 1))) :=
      congr($(f.naturality g) (Finsupp.single (𝟙 a) (ULift.up 1)))
    rw [← h, finsuppProd_map_single]
    refine ((f.app x).hom.map_smul m.down _).symm.trans (congrArg (f.app x).hom ?_)
    exact (Finsupp.smul_single _ _ _).trans
      (congrArg₂ Finsupp.single (Category.id_comp g) (ULift.ext _ _ (mul_one m.down)))
  right_inv n := by
    refine (Finsupp.lsum_single _ _ _ _).trans ?_
    change (1 : R) • N.map (𝟙 a) n = n
    rw [one_smul, N.map_id]
    rfl

/-- Evaluating a composite out of the free functor at `a`. -/
theorem freeAtEquiv_comp (a : K) {N N' : K ⥤ ModuleCat.{u + 1} R} (f : freeAt R a ⟶ N)
    (g : N ⟶ N') : freeAtEquiv a N' (f ≫ g) = g.app a (freeAtEquiv a N f) :=
  rfl

/-- A map whose composites reach every map out of the free functors is an epimorphism. -/
theorem epi_of_freeAt {M N : K ⥤ ModuleCat.{u + 1} R} (g : M ⟶ N)
    (h : ∀ a (f : freeAt R a ⟶ N), ∃ l, l ≫ g = f) : Epi g := by
  have (x : K) : Epi (g.app x) := (ModuleCat.epi_iff_surjective _).2 fun n => by
    obtain ⟨l, hl⟩ := h x ((freeAtEquiv x N).symm n)
    refine ⟨freeAtEquiv x M l, ?_⟩
    rw [← freeAtEquiv_comp, hl, Equiv.apply_symm_apply]
  exact NatTrans.epi_of_epi_app g

/-- The free functors are projective. -/
instance (a : K) : Projective (freeAt R a) where
  factors {N M} f g _ := by
    obtain ⟨n, hn⟩ := (ModuleCat.epi_iff_surjective (g.app a)).1 inferInstance (freeAtEquiv a M f)
    refine ⟨(freeAtEquiv a N).symm n, (freeAtEquiv a M).injective ?_⟩
    rw [freeAtEquiv_comp, Equiv.apply_symm_apply, hn]

/-- Functors to modules have enough projectives. -/
instance enoughProjectives_functor : EnoughProjectives (K ⥤ ModuleCat.{u + 1} R) where
  presentation N := by
    let π : (∐ fun p : Σ a : K, N.obj a => freeAt R p.1) ⟶ N :=
      Sigma.desc fun p => (freeAtEquiv p.1 N).symm p.2
    have : Epi π := epi_of_freeAt π fun a f => ⟨Sigma.ι (fun p : Σ a : K, N.obj a => freeAt R p.1)
      ⟨a, freeAtEquiv a N f⟩, by simp [π]⟩
    exact ⟨{ p := _, f := π }⟩

/-- Functors to modules form a Grothendieck abelian category. -/
instance isGrothendieckAbelian_functor :
    IsGrothendieckAbelian.{u + 1} (K ⥤ ModuleCat.{u + 1} R) where
  ab5OfSize :=
    have : AB5OfSize.{u + 1, u + 1} (ModuleCat.{u + 1} R) := ⟨fun J _ _ =>
      HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat R) AddCommGrpCat.{u + 1})⟩
    ⟨fun J _ _ => inferInstance⟩
  hasSeparator := by
    refine ⟨⟨_, ObjectProperty.IsSeparating.isSeparator_coproduct
      (f := fun a : K => freeAt R a) fun M N f g h => ?_⟩⟩
    ext x m : 4
    have h' := congr(freeAtEquiv x N $(h (freeAt R x) ⟨x⟩ ((freeAtEquiv x M).symm m)))
    simpa only [freeAtEquiv_comp, Equiv.apply_symm_apply] using h'

end CategoryTheory.Functor
