import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.Constant
import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.Stalk
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.CategoryTheory.Limits.Connected

/-!
# Stalks of constant adic sheaves

The stalk of a constant étale sheaf at a geometric point is its value, and a complete module is the
limit of the values `M ⧸ Iⁿ⁺¹M` of its constant adic sheaf.

## Main definitions

* `ComplementaryLemmas.AdicSheaves.constantSheafStalkIso`: the stalks of constant sheaves.
* `ComplementaryLemmas.AdicSheaves.isLimitQuotientCone`: a complete module as a limit.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace ComplementaryLemmas.AdicSheaves

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

section Stalk

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)

/-- The stalk of a constant presheaf is its value. -/
def constantPresheafStalkIso :
    Functor.const X.Etaleᵒᵖ ⋙ (pointSmallEtale x).presheafFiber (A := ModuleCat.{u} R) ≅ 𝟭 _ :=
  have : IsConnected ((pointSmallEtale x).fiber.Elements)ᵒᵖ := IsFiltered.isConnected _
  NatIso.ofComponents
    (fun M => colimit.isoColimitCocone ⟨constCocone _ M, isColimitConstCocone _ _⟩) fun f => by
      refine colimit.hom_ext fun j => ?_
      have h (M : ModuleCat.{u} R) := colimit.isoColimitCocone_ι_hom
        ⟨constCocone ((pointSmallEtale x).fiber.Elements)ᵒᵖ M, isColimitConstCocone _ _⟩ j
      refine (ι_colimMap_assoc _ _ _).trans ((congrArg (f ≫ ·) (h _)).trans ?_)
      exact (Category.comp_id f).trans ((Category.id_comp f).symm.trans
        ((congrArg (· ≫ f) (h _)).symm.trans (Category.assoc _ _ _)))

/-- The stalk of a constant sheaf is its value. -/
def constantSheafStalkIso :
    constantSheaf X.smallEtaleTopology (ModuleCat.{u} R) ⋙ sheafToPresheaf _ _ ⋙
      (pointSmallEtale x).presheafFiber ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft (Functor.const _)
    ((pointSmallEtale x).presheafToSheafCompSheafFiberIso (ModuleCat.{u} R)) ≪≫
      constantPresheafStalkIso x

end Stalk

/-- The quotients `M ⧸ Iⁿ⁺¹M` of a module as a cone. -/
@[simps]
def quotientCone (I : Ideal R) (M : ModuleCat.{u} R) : Cone ((quotientSystem I).obj M) where
  pt := M
  π := { app _ := ModuleCat.ofHom (Submodule.mkQ _)
         naturality _ _ _ := rfl }

section Limit

variable {I : Ideal R} {M : ModuleCat.{u} R} (s : Cone ((quotientSystem I).obj M))

/-- The components of a cone. -/
def coneMap (n : ℕ) : s.pt →ₗ[R] M ⧸ (I ^ (n + 1) • ⊤ : Submodule R M) :=
  (s.π.app (op n)).hom

/-- The components of a cone are compatible. -/
theorem factorPow_comp_coneMap (m : ℕ) :
    Submodule.factorPow I M (Nat.succ_le_succ m.le_succ) ∘ₗ coneMap s (m + 1) = coneMap s m := by
  have := congrArg ModuleCat.Hom.hom (s.w (homOfLE m.le_succ).op)
  rw [ModuleCat.hom_comp] at this
  exact this

theorem strictMono_succ : StrictMono (· + 1 : ℕ → ℕ) := fun _ _ h => Nat.succ_lt_succ h

/-- The map to a complete module given by a cone. -/
theorem exists_coneLift [IsAdicComplete I M] : ∃ g : s.pt →ₗ[R] M,
    (∀ n, Submodule.mkQ (I ^ (n + 1) • ⊤ : Submodule R M) ∘ₗ g = coneMap s n) ∧
      ∀ g' : s.pt →ₗ[R] M,
        (∀ n, Submodule.mkQ (I ^ (n + 1) • ⊤ : Submodule R M) ∘ₗ g' = coneMap s n) → g' = g :=
  ⟨IsAdicComplete.StrictMono.lift I strictMono_succ (coneMap s) (factorPow_comp_coneMap s _),
    fun _ => IsAdicComplete.StrictMono.mkQ_comp_lift I strictMono_succ (coneMap s) _,
    fun _ h => IsAdicComplete.StrictMono.eq_lift I strictMono_succ (coneMap s) _ h⟩

end Limit

/-- A complete module is the limit of these quotients. -/
def isLimitQuotientCone (I : Ideal R) (M : ModuleCat.{u} R) [IsAdicComplete I M] :
    IsLimit (quotientCone I M) where
  lift s := ModuleCat.ofHom (exists_coneLift s).choose
  fac s n := ModuleCat.hom_ext ((exists_coneLift s).choose_spec.1 n.unop)
  uniq s _ h := ModuleCat.hom_ext ((exists_coneLift s).choose_spec.2 _
    fun n => congrArg ModuleCat.Hom.hom (h (op n)))

/-- The scalars of the ring become those of the field. -/
def extendScalarsUnitIso (E : Type u) [CommRing E] [Algebra R E] :
    (ModuleCat.extendScalars (algebraMap R E)).obj (.of R R) ≅ ModuleCat.of E E :=
  (Functor.Monoidal.εIso (ModuleCat.extendScalars (algebraMap R E))).symm

end ComplementaryLemmas.AdicSheaves
