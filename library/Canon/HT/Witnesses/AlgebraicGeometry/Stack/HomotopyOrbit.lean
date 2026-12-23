import Canon.AlgebraicGeometry.Stack.HomotopyOrbit
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite AlgebraicGeometry
open scoped MonObj

namespace HT.Witnesses.AlgebraicGeometry.Stack.HomotopyOrbit

/-- `Spec ℤ`. -/
abbrev specZ : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The multiplicative group `𝔾ₘ = Spec ℤ[T, T⁻¹]` over `Spec ℤ`. -/
abbrev Gm : Over specZ := (Spec (CommRingCat.of (LaurentPolynomial ℤ))).asOver specZ

open Scheme.HomotopyOrbit

/-- The trivial `𝔾ₘ`-torsor `𝔾ₘ ×_S 𝔾ₘ → 𝔾ₘ` over `U = 𝔾ₘ`, an object of `B𝔾ₘ = S ×_{𝔾ₘ} E𝔾ₘ`
(the image of `𝔾ₘ → S` under the presentation `q : S → B𝔾ₘ`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Example 3.2. -/
def bGm : Scheme.HomotopyOrbit Gm (𝟙_ (Over specZ)) :=
  orbitPoint Gm (toUnit Gm)

/-- The tautological automorphism of the trivial `𝔾ₘ`-torsor over `𝔾ₘ`: left multiplication by
the universal point `𝟙 𝔾ₘ`, i.e. `(u, g) ↦ (u, u g)`. It is not the identity: `B𝔾ₘ` has
automorphism sheaf `𝔾ₘ`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Example 3.2. -/
def gmAut : Scheme.HomotopyOrbit.Hom bGm bGm :=
  Hom.mk (𝟙 Gm) (lift (fst Gm Gm) ((fst Gm Gm ≫ 𝟙 Gm) * snd Gm Gm))
    ((Category.comp_id _).trans (lift_fst _ _).symm)
    (by
      rintro T (x : T ⟶ Gm ⊗ Gm) k
      show (lift x k ≫ lift (fst (Gm ⊗ Gm) Gm ≫ fst Gm Gm)
          ((fst (Gm ⊗ Gm) Gm ≫ snd Gm Gm) * snd (Gm ⊗ Gm) Gm)) ≫
          lift (fst Gm Gm) ((fst Gm Gm ≫ 𝟙 Gm) * snd Gm Gm) =
        lift (x ≫ lift (fst Gm Gm) ((fst Gm Gm ≫ 𝟙 Gm) * snd Gm Gm)) (k ≫ 𝟙 Gm) ≫
          lift (fst (Gm ⊗ Gm) Gm ≫ fst Gm Gm) ((fst (Gm ⊗ Gm) Gm ≫ snd Gm Gm) * snd (Gm ⊗ Gm) Gm)
      apply hom_ext <;> simp [MonObj.comp_mul, mul_assoc])
    (toUnit_unique _ _)

/-- The trivial right action of the trivial group `1 = 𝟙_` on `Y`. -/
@[instance_reducible]
def trivAct (Y : Over specZ) : RightActObj (𝟙_ (Over specZ)) Y where
  act := fst Y _
  act_one _ := lift_fst _ _
  act_mul _ _ _ := by simp

/-- `P ×^{𝔾ₘ} 1 = U`: the trivial `1`-torsor `𝟙 : U → U`, an object of `B1`. -/
def quotObj (a : Scheme.HomotopyOrbit Gm (𝟙_ (Over specZ))) :
    Scheme.HomotopyOrbit (𝟙_ (Over specZ)) (𝟙_ (Over specZ)) :=
  letI := trivAct a.base
  { base := a.base, tot := a.base, proj := 𝟙 _
    proj_act := by show fst _ _ ≫ 𝟙 _ = fst _ _ ≫ 𝟙 _; rfl
    existsUnique_act := fun x y h => ⟨toUnit _, by
      show lift x _ ≫ fst _ _ = y
      simpa using h, fun _ _ => toUnit_unique _ _⟩
    generate_mem_fpqcTopology := by
      show Sieve.generate (Presieve.singleton (𝟙 a.base.left)) ∈ _
      rw [(Sieve.id_mem_iff_eq_top (S := Sieve.generate (Presieve.singleton (𝟙 a.base.left)))).mp
        (Sieve.le_generate _ _ _ (Presieve.singleton_self _))]
      exact GrothendieckTopology.top_mem _ _
    orbit := toUnit _
    isEquivariant_orbit := fun _ _ => toUnit_unique _ _ }

/-- `(P, α) ↦ (U, 𝟙)` on objects and `f ↦ (f.base, f.base)` on morphisms: `B𝔾ₘ ⥤ B1`. -/
def quotFunctor :
    Scheme.HomotopyOrbit Gm (𝟙_ (Over specZ)) ⥤
      Scheme.HomotopyOrbit (𝟙_ (Over specZ)) (𝟙_ (Over specZ)) where
  obj := quotObj
  map {a b} f :=
    letI := trivAct a.base
    letI := trivAct b.base
    (Hom.mk f.base f.base ((Category.id_comp _).trans (Category.comp_id _).symm)
      (fun x g => by
        show (lift x g ≫ fst _ _) ≫ f.base = lift (x ≫ f.base) (g ≫ 𝟙 _) ≫ fst _ _
        simp)
      (toUnit_unique _ _) : Hom (quotObj a) (quotObj b))
  map_id _ := rfl
  map_comp _ _ := rfl

theorem quotFunctor_obj_tot (a : Scheme.HomotopyOrbit Gm (𝟙_ (Over specZ))) :
    (quotFunctor.obj a).tot = a.base := rfl

/-- The induced morphism `B𝔾ₘ → B1 = S` along `𝔾ₘ → 1` and `S → S`: `(P, α) ↦ (P ×^{𝔾ₘ} 1, qα)`
with `P ×^{𝔾ₘ} 1 = U` and `P → P ×^{𝔾ₘ} 1` the torsor projection.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 54, prose. -/
def toB1 : InducedMap (toUnit Gm) (toUnit (𝟙_ (Over specZ))) where
  functor := quotFunctor
  functor_comp_toBase := rfl
  incl a := a.proj
  incl_proj a := (Category.comp_id _).symm
  isEquivariant_incl a := by
    intro T x g
    show (lift x g ≫ RightActObj.act) ≫ (a.proj : a.tot ⟶ a.base) =
      lift (x ≫ a.proj) (g ≫ toUnit Gm) ≫ fst a.base (𝟙_ (Over specZ))
    rw [Category.assoc, a.proj_act, lift_fst_assoc]
    exact (lift_fst (x ≫ a.proj) (g ≫ toUnit Gm)).symm
  incl_orbit _ := toUnit_unique _ _
  incl_natural f := f.proj_comp

end HT.Witnesses.AlgebraicGeometry.Stack.HomotopyOrbit
