import Canon.Lemmas.ComplementaryLemmas.Quasicategory.DiscreteGroup
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.CategoryMonoids
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Free modules as a geometry

The free modules `Rⁿ` over a commutative ring are a small additive category. In its geometry all
abelian varieties are groups. Over the field with two elements the line is the group with two
elements.

## Main definitions

* `ComplementaryLemmas.Spectral.FiniteSets.FreeModule`: the category.
* `ComplementaryLemmas.Spectral.FiniteSets.elementsOf`: the elements of a free module.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace ComplementaryLemmas.Spectral.FiniteSets

/-- A free module `Rⁿ` over a ring. -/
structure FreeModule (R : Type w) : Type w where
  /-- The rank. -/
  rank : ℕ

variable (R : Type w) [CommRing R]

instance : Category.{w} (FreeModule R) where
  Hom V W := (Fin V.rank → R) →ₗ[R] (Fin W.rank → R)
  id _ := LinearMap.id
  comp f g := g ∘ₗ f

instance : Preadditive (FreeModule R) where
  homGroup V W := inferInstanceAs (AddCommGroup ((Fin V.rank → R) →ₗ[R] (Fin W.rank → R)))
  add_comp _ _ _ f f' g := LinearMap.comp_add f f' g
  comp_add _ _ _ f g g' := LinearMap.add_comp f g' g

/-- The free modules, among all modules. -/
def toModuleCat : FreeModule R ⥤ ModuleCat.{w} R where
  obj V := ModuleCat.of R (Fin V.rank → R)
  map f := ModuleCat.ofHom f

instance : (toModuleCat R).Additive where

instance : (toModuleCat R).Full := ⟨fun f => ⟨f.hom, rfl⟩⟩

instance : (toModuleCat R).Faithful := ⟨fun h => congrArg ModuleCat.Hom.hom h⟩

/-- The elements of a free module. -/
abbrev elementsOf : FreeModule R ⥤ Type w := toModuleCat R ⋙ forget _

instance : HasFiniteProducts (FreeModule R) := by
  have : HasTerminal (FreeModule R) := (IsTerminal.ofUniqueHom (Y := (⟨0⟩ : FreeModule R))
    (fun _ => (0 : _ →ₗ[R] (Fin 0 → R))) fun _ f => LinearMap.ext fun _ =>
      Subsingleton.elim (α := Fin 0 → R) _ _).hasTerminal
  have {V W : FreeModule R} : HasLimit (pair V W) := by
    let e : ((Fin V.rank → R) × (Fin W.rank → R)) ≃ₗ[R] (Fin (V.rank + W.rank) → R) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin V.rank) (Fin W.rank) R R).symm.trans
        (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
    let c : BinaryFan V W := BinaryFan.mk (P := (⟨V.rank + W.rank⟩ : FreeModule R))
      (LinearMap.fst R _ _ ∘ₗ e.symm.toLinearMap) (LinearMap.snd R _ _ ∘ₗ e.symm.toLinearMap)
    refine ⟨c, BinaryFan.IsLimit.mk c
      (fun {T} (f : (Fin T.rank → R) →ₗ[R] _) (g : (Fin T.rank → R) →ₗ[R] _) =>
        e.toLinearMap ∘ₗ f.prod g) (fun f g => ?_) (fun f g => ?_) fun f g m h h' => ?_⟩
    · exact LinearMap.ext fun x => congrArg Prod.fst (e.symm_apply_apply _)
    · exact LinearMap.ext fun x => congrArg Prod.snd (e.symm_apply_apply _)
    · exact LinearMap.ext fun x => e.symm_apply_eq.1
        (Prod.ext (LinearMap.congr_fun h x) (LinearMap.congr_fun h' x))
  have := hasBinaryProducts_of_hasLimit_pair (FreeModule R)
  exact hasFiniteProducts_of_has_binary_and_terminal

instance [Finite R] (V : FreeModule R) : Finite ((elementsOf R).obj V) :=
  inferInstanceAs (Finite (Fin V.rank → R))

/-- The powers of the ring: a map of based sets takes sums over its fibres. -/
def ringPowers : FinBasedSet.Skel ⥤ FreeModule R where
  obj n := ⟨n⟩
  map {m n} f :=
    { toFun := fun (a : Fin m → R) (j : Fin n) => ∑ i with basedMap f (some i) = some j, a i
      map_add' _ _ := funext fun _ => Finset.sum_add_distrib
      map_smul' _ _ := funext fun _ => (Finset.smul_sum (M := R) (N := R)).symm }
  map_id n := LinearMap.ext fun a =>
    ConcreteCategory.congr_hom ((ComplementaryLemmas.powers R).map_id n) a
  map_comp f g := LinearMap.ext fun a =>
    ConcreteCategory.congr_hom ((ComplementaryLemmas.powers R).map_comp f g) a

/-- The elements of the powers are the families of elements. -/
def ringPowersElements : ringPowers R ⋙ elementsOf R ≅ ComplementaryLemmas.powers R :=
  NatIso.ofComponents (fun n => Iso.refl _) fun {m n} f => by
    ext a
    rfl

/-- The `n`-th power is the product of `n` copies of the ring. -/
theorem nonempty_isLimit_ringPowers (n : ℕ) : Nonempty (IsLimit
    ((ringPowers R).mapCone (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n)))) := by
  obtain ⟨h⟩ := nonempty_isLimit_powers (A := R) n
  exact ⟨isLimitOfReflects (elementsOf R) (IsLimit.mapConeEquiv (ringPowersElements R).symm h)⟩

end ComplementaryLemmas.Spectral.FiniteSets
