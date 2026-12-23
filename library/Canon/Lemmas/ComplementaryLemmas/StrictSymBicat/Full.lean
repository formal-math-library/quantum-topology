/-
A map of cells that commutes with all formal composites is a strict homomorphism.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.Adjunction
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Maps that commute with formal composites

* `ComplementaryLemmas.CellTypes.strictOfCompEq`: a map between the cells of two symmetric monoidal
  bicategories that commutes with the values of all formal composites, as a strict homomorphism.
* The comparison functor from symmetric monoidal bicategories and strict homomorphisms to the
  algebras of the monad on 2-globular sets is full.
-/

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas

namespace CellTypes

variable {M N : SymmetricMonoidalBicat.{0, 0, 0}}

section Generators

variable (M)

/-- The cells of a symmetric monoidal bicategory, as generators. -/
abbrev cells : CellTypes := ofGlobular (toGlobularSet M.carrier)

/-- Each cell of a symmetric monoidal bicategory, as its own value. -/
noncomputable abbrev own : (cells M).Map (.ofBicat M) := Map.ofGlobularMap (𝟙 _)

variable {M}

/-- A generating object. -/
abbrev gen₀ (a : M.carrier) : (cells M).Word := .of a

/-- A generating 1-cell. -/
abbrev gen₁ {a b : M.carrier} (f : a ⟶ b) : (cells M).Path₁ (gen₀ a) (gen₀ b) :=
  .of ⟨cell₁ f, rfl, rfl⟩

/-- A generating 2-cell. -/
abbrev gen₂ {a b : M.carrier} {f g : a ⟶ b} (η : f ⟶ g) : (cells M).Path₂ (gen₁ f) (gen₁ g) :=
  .of ⟨cell₂ η, rfl, rfl⟩

end Generators

section

variable {h : toGlobularSet M.carrier ⟶ toGlobularSet N.carrier}
  (hh : toGlobularSetMap (own M).toStrict.toPseudofunctor ≫ h =
    toGlobularSetMap (Map.ofGlobularMap h).toStrict.toPseudofunctor)

include hh

theorem app₀_val₀ (w : (cells M).Word) : app₀ h ((own M).val₀ w) = (Map.ofGlobularMap h).val₀ w :=
  congrArg (fun m => m.app globe₀ w) hh

theorem cell₁_eq_val₁ {a b : M.carrier} (f : a ⟶ b) {v w : (cells M).Word}
    (p : (cells M).Path₁ v w) (e : cell₁ f = cell₁ ((own M).val₁ p)) :
    cell₁ ((Map.ofGlobularMap h).val₁ (gen₁ f)) = cell₁ ((Map.ofGlobularMap h).val₁ p) :=
  (Map.cell₁_ofGlobularMap h _).trans ((congrArg (app₁ h) e).trans
    (congrArg (fun m => m.app globe₁ (cell₁ (free₁ p))) hh))

theorem cell₂_eq_val₂ {a b : M.carrier} {f g : a ⟶ b} (η : f ⟶ g) {v w : (cells M).Word}
    {p q : (cells M).Path₁ v w} (θ : (cells M).Path₂ p q)
    (e : cell₂ η = cell₂ ((own M).val₂ θ)) :
    cell₂ ((Map.ofGlobularMap h).val₂ (gen₂ η)) = cell₂ ((Map.ofGlobularMap h).val₂ θ) :=
  (Map.cell₂_ofGlobularMap h _).trans ((congrArg (app₂ h) e).trans
    (congrArg (fun m => m.app globe₂ (cell₂ (free₂ θ))) hh))

/-- A map of cells that commutes with the values of all formal composites, as a strict
homomorphism. -/
noncomputable def strictOfCompEq : StrictPseudofunctor M.carrier N.carrier := .mk'
  { obj a := app₀ h a
    map f := (Map.ofGlobularMap h).val₁ (gen₁ f)
    map₂ η := (Map.ofGlobularMap h).val₂ (gen₂ η)
    map₂_id f := cell₂_inj (cell₂_eq_val₂ hh (𝟙 f) (.id (gen₁ f)) rfl)
    map₂_comp η θ := cell₂_inj (cell₂_eq_val₂ hh (η ≫ θ) (.vcomp (gen₂ η) (gen₂ θ)) rfl)
    map_id a := cell₁_inj (cell₁_eq_val₁ hh (𝟙 a) (.id (gen₀ a)) rfl)
    map_comp f g := cell₁_inj (cell₁_eq_val₁ hh (f ≫ g) (.comp (gen₁ f) (gen₁ g)) rfl)
    map₂_whisker_left f _ _ η := cell₂_inj
      ((cell₂_eq_val₂ hh (f ◁ η) (.whiskerLeft (gen₁ f) (gen₂ η)) rfl).trans
        ((cell₂_eqToHom_comp _ _).trans (cell₂_comp_eqToHom _ _)).symm)
    map₂_whisker_right η g := cell₂_inj
      ((cell₂_eq_val₂ hh (η ▷ g) (.whiskerRight (gen₂ η) (gen₁ g)) rfl).trans
        ((cell₂_eqToHom_comp _ _).trans (cell₂_comp_eqToHom _ _)).symm)
    map₂_left_unitor f := cell₂_inj
      ((cell₂_eq_val₂ hh (λ_ f).hom (.cell (.leftUnit (O := (cells M).ops₁) (gen₁ f))) rfl).trans
        (cell₂_eqToHom_comp _ _).symm)
    map₂_right_unitor f := cell₂_inj
      ((cell₂_eq_val₂ hh (ρ_ f).hom (.cell (.rightUnit (O := (cells M).ops₁) (gen₁ f))) rfl).trans
        (cell₂_eqToHom_comp _ _).symm)
    map₂_associator f g k := cell₂_inj
      ((cell₂_eq_val₂ hh (α_ f g k).hom
        (.cell (.assoc (O := (cells M).ops₁) (gen₁ f) (gen₁ g) (gen₁ k))) rfl).trans
        ((cell₂_eqToHom_comp _ _).trans (cell₂_comp_eqToHom _ _)).symm) }

theorem keepsOperations_strictOfCompEq : KeepsOperations (strictOfCompEq hh) where
  tensorObj a b := app₀_val₀ hh (.tensor (gen₀ a) (gen₀ b))
  tensorHom f g := cell₁_eq_val₁ hh _ (.tensor (gen₁ f) (gen₁ g)) rfl
  tensorMap₂ η θ := cell₂_eq_val₂ hh _ (.tensor (gen₂ η) (gen₂ θ)) rfl
  tensorId a b :=
    cell₂_eq_val₂ hh _ (.cell (.tensorId (O := (cells M).ops₁) (gen₀ a) (gen₀ b))) rfl
  tensorComp f f' g g' := cell₂_eq_val₂ hh _
    (.cell (.tensorComp (O := (cells M).ops₁) (gen₁ f) (gen₁ f') (gen₁ g) (gen₁ g'))) rfl
  associator :=
    { hom_app x := cell₁_eq_val₁ hh _ (.assoc (gen₀ x.1.1) (gen₀ x.1.2) (gen₀ x.2)) rfl
      hom_naturality f := cell₂_eq_val₂ hh _
        (.cell (.assocNat (O := (cells M).ops₁) (gen₁ f.1.1) (gen₁ f.1.2) (gen₁ f.2))) rfl
      inv_app x := cell₁_eq_val₁ hh _ (.assocInv (gen₀ x.1.1) (gen₀ x.1.2) (gen₀ x.2)) rfl
      inv_naturality f := cell₂_eq_val₂ hh _
        (.cell (.assocInvNat (O := (cells M).ops₁) (gen₁ f.1.1) (gen₁ f.1.2) (gen₁ f.2))) rfl
      unit_app x := cell₂_eq_val₂ hh _
        (.cell (.assocUnit (O := (cells M).ops₁) (gen₀ x.1.1) (gen₀ x.1.2) (gen₀ x.2))) rfl
      counit_app x := cell₂_eq_val₂ hh _
        (.cell (.assocCounit (O := (cells M).ops₁) (gen₀ x.1.1) (gen₀ x.1.2) (gen₀ x.2))) rfl }
  pentagonator a b c d := cell₂_eq_val₂ hh _
    (.cell (.pentagonator (O := (cells M).ops₁) (gen₀ a) (gen₀ b) (gen₀ c) (gen₀ d))) rfl
  unit := app₀_val₀ hh .unit
  leftUnitor :=
    { hom_app x := cell₁_eq_val₁ hh _ (.left (gen₀ x)) rfl
      hom_naturality f :=
        cell₂_eq_val₂ hh _ (.cell (.leftNat (O := (cells M).ops₁) (gen₁ f))) rfl
      inv_app x := cell₁_eq_val₁ hh _ (.leftInv (gen₀ x)) rfl
      inv_naturality f :=
        cell₂_eq_val₂ hh _ (.cell (.leftInvNat (O := (cells M).ops₁) (gen₁ f))) rfl
      unit_app x := cell₂_eq_val₂ hh _ (.cell (.leftUnit₂ (O := (cells M).ops₁) (gen₀ x))) rfl
      counit_app x :=
        cell₂_eq_val₂ hh _ (.cell (.leftCounit (O := (cells M).ops₁) (gen₀ x))) rfl }
  rightUnitor :=
    { hom_app x := cell₁_eq_val₁ hh _ (.right (gen₀ x)) rfl
      hom_naturality f :=
        cell₂_eq_val₂ hh _ (.cell (.rightNat (O := (cells M).ops₁) (gen₁ f))) rfl
      inv_app x := cell₁_eq_val₁ hh _ (.rightInv (gen₀ x)) rfl
      inv_naturality f :=
        cell₂_eq_val₂ hh _ (.cell (.rightInvNat (O := (cells M).ops₁) (gen₁ f))) rfl
      unit_app x := cell₂_eq_val₂ hh _ (.cell (.rightUnit₂ (O := (cells M).ops₁) (gen₀ x))) rfl
      counit_app x :=
        cell₂_eq_val₂ hh _ (.cell (.rightCounit (O := (cells M).ops₁) (gen₀ x))) rfl }
  lambda a b := cell₂_eq_val₂ hh _ (.cell (.lambda (O := (cells M).ops₁) (gen₀ a) (gen₀ b))) rfl
  mu a b := cell₂_eq_val₂ hh _ (.cell (.mu (O := (cells M).ops₁) (gen₀ a) (gen₀ b))) rfl
  rho a b := cell₂_eq_val₂ hh _ (.cell (.rho (O := (cells M).ops₁) (gen₀ a) (gen₀ b))) rfl
  braiding :=
    { hom_app x := cell₁_eq_val₁ hh _ (.braid (gen₀ x.1) (gen₀ x.2)) rfl
      hom_naturality f := cell₂_eq_val₂ hh _
        (.cell (.braidNat (O := (cells M).ops₁) (gen₁ f.1) (gen₁ f.2))) rfl
      inv_app x := cell₁_eq_val₁ hh _ (.braidInv (gen₀ x.1) (gen₀ x.2)) rfl
      inv_naturality f := cell₂_eq_val₂ hh _
        (.cell (.braidInvNat (O := (cells M).ops₁) (gen₁ f.1) (gen₁ f.2))) rfl
      unit_app x := cell₂_eq_val₂ hh _
        (.cell (.braidUnit (O := (cells M).ops₁) (gen₀ x.1) (gen₀ x.2))) rfl
      counit_app x := cell₂_eq_val₂ hh _
        (.cell (.braidCounit (O := (cells M).ops₁) (gen₀ x.1) (gen₀ x.2))) rfl }
  hexR a b c :=
    cell₂_eq_val₂ hh _ (.cell (.hexR (O := (cells M).ops₁) (gen₀ a) (gen₀ b) (gen₀ c))) rfl
  hexS a b c :=
    cell₂_eq_val₂ hh _ (.cell (.hexS (O := (cells M).ops₁) (gen₀ a) (gen₀ b) (gen₀ c))) rfl
  syllepsis a b :=
    cell₂_eq_val₂ hh _ (.cell (.syllepsis (O := (cells M).ops₁) (gen₀ a) (gen₀ b))) rfl

theorem toGlobularSetMap_strictOfCompEq :
    toGlobularSetMap (strictOfCompEq hh).toPseudofunctor = h := by
  ext ⟨⟨k, hk⟩⟩ x
  match k with
  | 0 => rfl
  | 1 => exact Map.cell₁_ofGlobularMap h _
  | 2 => exact Map.cell₂_ofGlobularMap h _

end

end CellTypes

namespace StrictSymBicat

open CellTypes

instance : forget.Faithful := ⟨fun h => Hom.ext h⟩

theorem adjunction_homEquiv (Q : GlobularSet 2) (N : StrictSymBicat) :
    adjunction.homEquiv Q N = homEquiv Q N :=
  Equiv.ext fun φ => (adjunction.homEquiv_unit Q N φ).trans
    (congrArg (· ≫ forget.map φ) (Category.comp_id (generating Q).toGlobularMap))

/-- The value of a formal composite of cells is the composite of their values. -/
theorem map_map_comp_map_counit {Q : GlobularSet 2} {N : StrictSymBicat} (m : Q ⟶ forget.obj N) :
    forget.map (free.map m) ≫ forget.map (adjunction.counit.app N) =
      toGlobularSetMap (Map.ofGlobularMap m).toStrict.toPseudofunctor := by
  have h : free.map m ≫ adjunction.counit.app N = (homEquiv Q N).symm m :=
    (adjunction.homEquiv_counit Q N m).symm.trans
      (congrArg (fun e => e.symm m) (adjunction_homEquiv Q N))
  exact (forget.map_comp _ _).symm.trans (congrArg forget.map h)

/-- **Maps of algebras are strict homomorphisms**: the comparison functor of the adjunction between
symmetric monoidal bicategories and 2-globular sets is full. -/
instance : (Monad.comparison adjunction).Full where
  map_surjective {M N} f := by
    have hh : toGlobularSetMap (own M.of).toStrict.toPseudofunctor ≫ f.f =
        toGlobularSetMap (Map.ofGlobularMap f.f).toStrict.toPseudofunctor :=
      f.h.symm.trans (map_map_comp_map_counit f.f)
    exact ⟨⟨f.f, _, keepsOperations_strictOfCompEq hh, toGlobularSetMap_strictOfCompEq hh⟩, rfl⟩

end StrictSymBicat

end ComplementaryLemmas
