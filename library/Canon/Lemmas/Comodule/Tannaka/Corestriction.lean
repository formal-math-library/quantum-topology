/-
Corestriction of comodules along maps of coalgebras and of bialgebras.
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.Exact
import Canon.Lemmas.Comodule.FunctionalAction
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom

/-!
# Corestriction of comodules

A map of coalgebras `f : A → B` sends a finite-dimensional `A`-comodule to a `B`-comodule on the
same space by composing the coaction with `f`; for affine groups this is the restriction of a
representation along a homomorphism of groups. It is monoidal for a map of bialgebras.

* `FDComod.corestrict f`: the functor `FDComod k A ⥤ FDComod k B`.
* `FDComod.act_corestrictObj`: a functional `ψ` on `B` acts through `ψ ∘ f`.
* `FDComod.corestrictMonoidal`: the monoidal structure of the functor of a map of bialgebras.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v w

noncomputable section

namespace FDComod

section Coalgebra

variable {k : Type u} {A : Type v} {B : Type w} [Field k] [AddCommMonoid A] [Module k A]
  [Coalgebra k A] [AddCommMonoid B] [Module k B] [Coalgebra k B]

/-- A comodule over `A` as a comodule over `B`, along a map of coalgebras. -/
abbrev corestrictObj (f : A →ₗc[k] B) (M : FDComod k A) : FDComod k B where
  carrier := M
  coact := f.toLinearMap.lTensor M ∘ₗ M.coact
  coassoc := by
    have h1 : (f.toLinearMap.lTensor M ∘ₗ M.coact).rTensor B ∘ₗ f.toLinearMap.lTensor M =
        (f.toLinearMap.lTensor M).rTensor B ∘ₗ f.toLinearMap.lTensor (M ⊗[k] A) ∘ₗ
          M.coact.rTensor A := by
      apply TensorProduct.ext'
      intro m a
      simp
    have h2 : (TensorProduct.assoc k M B B).toLinearMap ∘ₗ (f.toLinearMap.lTensor M).rTensor B ∘ₗ
          f.toLinearMap.lTensor (M ⊗[k] A) =
        (TensorProduct.map f.toLinearMap f.toLinearMap).lTensor M ∘ₗ
          (TensorProduct.assoc k M A A).toLinearMap := by
      apply TensorProduct.ext_threefold
      intro m a b
      rfl
    calc (TensorProduct.assoc k M B B).toLinearMap ∘ₗ
          (f.toLinearMap.lTensor M ∘ₗ M.coact).rTensor B ∘ₗ f.toLinearMap.lTensor M ∘ₗ M.coact
        = ((TensorProduct.assoc k M B B).toLinearMap ∘ₗ (f.toLinearMap.lTensor M).rTensor B ∘ₗ
            f.toLinearMap.lTensor (M ⊗[k] A)) ∘ₗ M.coact.rTensor A ∘ₗ M.coact := by
          rw [← LinearMap.comp_assoc M.coact (f.toLinearMap.lTensor M), h1]
          rfl
      _ = (TensorProduct.map f.toLinearMap f.toLinearMap).lTensor M ∘ₗ
            ((TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A ∘ₗ M.coact) := by
          rw [h2]
          rfl
      _ = (Coalgebra.comul (R := k) (A := B)).lTensor M ∘ₗ f.toLinearMap.lTensor M ∘ₗ M.coact := by
          rw [M.coassoc, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp,
            ← LinearMap.lTensor_comp, f.map_comp_comul]
  counit := by
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, f.counit_comp, M.counit]

/-- Corestriction along a map of coalgebras, on finite-dimensional comodules. -/
def corestrict (f : A →ₗc[k] B) : FDComod k A ⥤ FDComod k B where
  obj M := corestrictObj f M
  map {M N} g := ofHom (M := corestrictObj f M) (N := corestrictObj f N)
    (Hom.toLinearMap (M := M) (N := N) g) <| by
    change (f.toLinearMap.lTensor N ∘ₗ N.coact) ∘ₗ Hom.toLinearMap g =
      (Hom.toLinearMap g).rTensor B ∘ₗ f.toLinearMap.lTensor M ∘ₗ M.coact
    rw [LinearMap.comp_assoc, Hom.comm g, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

@[simp]
theorem toLinearMap_corestrict_map (f : A →ₗc[k] B) {M N : FDComod k A} (g : M ⟶ N) :
    Hom.toLinearMap ((corestrict f).map g) = Hom.toLinearMap g :=
  rfl

/-- A functional on the target acts on a corestricted comodule through its composition with the
map of coalgebras. -/
theorem act_corestrictObj (f : A →ₗc[k] B) (ψ : B →ₗ[k] k) (M : FDComod k A) :
    act ψ (corestrictObj f M) = act (ψ ∘ₗ f.toLinearMap) M := by
  rw [act, act, LinearMap.lTensor_comp]
  rfl

end Coalgebra

section Bialgebra

variable {k : Type u} {A : Type v} {B : Type w} [Field k] [Semiring A] [Bialgebra k A]
  [Semiring B] [Bialgebra k B]

theorem lTensor_mulTensor (f : A →ₐc[k] B) (M N : FDComod k A) :
    f.toCoalgHom.toLinearMap.lTensor (M ⊗[k] N) ∘ₗ tensorCoact M N =
      tensorCoact (corestrictObj f.toCoalgHom M) (corestrictObj f.toCoalgHom N) := by
  change f.toCoalgHom.toLinearMap.lTensor (M ⊗[k] N) ∘ₗ mulTensor k M N A ∘ₗ
      TensorProduct.map M.coact N.coact = mulTensor k M N B ∘ₗ
      TensorProduct.map (f.toCoalgHom.toLinearMap.lTensor M ∘ₗ M.coact)
        (f.toCoalgHom.toLinearMap.lTensor N ∘ₗ N.coact)
  rw [TensorProduct.map_comp, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ TensorProduct.map M.coact N.coact)
    (lTensor_comp_mulTensor (k := k) (M := M) (N := N) (f : A →ₐ[k] B))

/-- Corestriction along a map of bialgebras leaves the tensor product in place. -/
def corestrictμIso (f : A →ₐc[k] B) (M N : FDComod k A) :
    (corestrict f.toCoalgHom).obj M ⊗ (corestrict f.toCoalgHom).obj N ≅
      (corestrict f.toCoalgHom).obj (M ⊗ N) :=
  isoOfLinearEquiv (LinearEquiv.refl k (M ⊗[k] N)) <| by
    refine LinearMap.ext fun x => ?_
    refine (LinearMap.congr_fun (lTensor_mulTensor f M N) x).trans ?_
    exact (LinearMap.congr_fun (LinearMap.rTensor_id (R := k) (M := B) (N := M ⊗[k] N)) _).symm

/-- Corestriction along a map of bialgebras leaves the unit in place. -/
def corestrictεIso (f : A →ₐc[k] B) :
    𝟙_ (FDComod k B) ≅ (corestrict f.toCoalgHom).obj (𝟙_ (FDComod k A)) :=
  isoOfLinearEquiv (LinearEquiv.refl k k) <| by
    refine LinearMap.ext fun c => ?_
    exact (congrArg (c ⊗ₜ[k] ·) (map_one (f : A →ₐ[k] B))).trans
      (LinearMap.congr_fun (LinearMap.rTensor_id (R := k) (M := B) (N := k)) _).symm

/-- Corestriction along a map of bialgebras is monoidal, by identities. -/
instance corestrictMonoidal (f : A →ₐc[k] B) : (corestrict f.toCoalgHom).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := corestrictεIso f
      μIso := corestrictμIso f
      μIso_hom_natural_left := fun _ _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun _ _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun _ _ _ => hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun M => hom_ext (TensorProduct.ext' fun x c => by
        exact (TensorProduct.rid_tmul x c).trans (TensorProduct.rid_tmul x c).symm) }

end Bialgebra

end FDComod
