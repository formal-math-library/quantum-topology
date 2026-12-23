/-
The right unit composite of a central algebra of families.
-/
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.RegularEq
import Canon.Lemmas.BraidedDualizability.FamilyDual.CentralComposite
import Canon.PrTensor.RegularAlgebra

/-!
# The right unit composite of families

* `FamilyDual.compositeOfRegularEqRight`: a composite with a right factor equal to the regular
  central algebra, as a composite with the regular central algebra.
* `FamilyDual.exists_rightUnitConstraint_of_eq`: the right unit constraint for it.
* `FamilyDual.rightUnitComposite`, `FamilyDual.exists_rightUnitConstraint_rightUnitComposite`: the
  pairing `(x, y) ↦ x ⊗ y ∘ g` presents `famAlg f g` as its composite with the regular algebra,
  by the right unit constraint.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u

attribute [local instance] famPreadditive famLinear endofunctorMonoidalCategory sectLMonoidal
  sectRMonoidal CentralAlg.leftAction CentralAlg.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k]

section Transport

variable {A B : BrTensCat k} {F E : CentralAlg A B}

/-- A presentation whose right factor equals the regular central algebra, as one whose right
factor is the regular central algebra. -/
noncomputable def compositeOfRegularEqRight {D : CentralAlg B B}
    (h : CentralAlg.regular B = D) (c : CentralAlg.Composite F D E) :
    CentralAlg.Composite F (CentralAlg.regular B) E :=
  cast (congrArg (fun D => CentralAlg.Composite F D E) h.symm) c

/-- `compositeOfRegularEqRight h c` is `c`. -/
theorem compositeOfRegularEqRight_heq {D : CentralAlg B B} (h : CentralAlg.regular B = D)
    (c : CentralAlg.Composite F D E) : HEq (compositeOfRegularEqRight h c) c :=
  cast_heq _ _

/-- A central algebra on the tensor category of `B` itself, from its central functor. -/
def selfAlgebra (B : BrTensCat k) (Fc : B.carrier × B.bop.carrier ⥤ Center B.carrier)
    (M : Fc.Monoidal) (hb : TensorCat.IsProdBraided Fc)
    (hc : IsCocontinuousBilinear k (Functor.curry.obj (Fc ⋙ Center.forget B.carrier))) :
    CentralAlg B B where
  toTensCat := B.toTensCat
  functor := Fc
  monoidal := M
  isProdBraided := hb
  isCocontinuousBilinear := hc

/-- The right unit constraint is checked before moving to the regular central algebra. -/
theorem exists_rightUnitConstraint_of_eq {Fc : B.carrier × B.bop.carrier ⥤ Center B.carrier}
    {M : Fc.Monoidal} {hb : TensorCat.IsProdBraided Fc}
    {hc : IsCocontinuousBilinear k (Functor.curry.obj (Fc ⋙ Center.forget B.carrier))}
    (h : CentralAlg.regular B = selfAlgebra B Fc M hb hc)
    (r : CentralAlg.Composite F (selfAlgebra B Fc M hb hc) F)
    (r' : CentralAlg.Composite F (CentralAlg.regular B) F) (hr : r' = compositeOfRegularEqRight h r)
    (ψ : ∀ x : F.carrier, (r.balanced.functor.obj x).obj (𝟙_ B.carrier) ≅ x)
    (hψ : ∀ {x x' : F.carrier} (u : x ⟶ x'),
      (r.balanced.functor.map u).app (𝟙_ B.carrier) ≫ (ψ x').hom = (ψ x).hom ≫ u)
    (hμ : ∀ x x' : F.carrier,
      μ (Functor.uncurry.obj r.balanced.functor) (x, 𝟙_ B.carrier) (x', 𝟙_ B.carrier) ≫
          (Functor.uncurry.obj r.balanced.functor).map
              (Prod.mkHom (𝟙 (x ⊗ x')) (λ_ (𝟙_ B.carrier)).hom) ≫
            (ψ (x ⊗ x')).hom =
        (ψ x).hom ⊗ₘ (ψ x').hom)
    (hε : ε (Functor.uncurry.obj r.balanced.functor) ≫ (ψ (𝟙_ F.carrier)).hom =
      𝟙 (𝟙_ F.carrier))
    (w : ∀ b : B.carrier, ((selfAlgebra B Fc M hb hc).right.obj b).1 ⟶ b ⊙ₗ 𝟙_ B.carrier)
    (hw : ∀ b : B.carrier,
      HEq (w b) ((λ_ b).hom ≫ (ρ_ b).inv ≫ ((ρ_ b).inv ▷ 𝟙_ B.carrier)))
    (hc' : ∀ (a : A.carrier) (b : B.carrier),
      r.centralIso.hom.app (a, b) =
        (r.balanced.functor.obj (F.left.obj a).1).map (w b) ≫
          (r.balanced.balancing (F.left.obj a).1 b (𝟙_ B.carrier)).inv ≫
            (ψ ((F.left.obj a).1 ⊙ᵣ b)).hom ≫
              (μ F.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b)).f ≫
                (F.functor.map (Prod.mkHom (ρ_ a).hom (λ_ (b : B.bop.carrier)).hom)).f) :
    ∃ ψ : ∀ x : F.carrier, (r'.balanced.functor.obj x).obj (𝟙_ B.carrier) ≅ x,
      (∀ {x x' : F.carrier} (u : x ⟶ x'),
        (r'.balanced.functor.map u).app (𝟙_ B.carrier) ≫ (ψ x').hom = (ψ x).hom ≫ u) ∧
      (∀ x x' : F.carrier,
        μ (Functor.uncurry.obj r'.balanced.functor) (x, 𝟙_ B.carrier) (x', 𝟙_ B.carrier) ≫
            (Functor.uncurry.obj r'.balanced.functor).map
                (Prod.mkHom (𝟙 (x ⊗ x')) (λ_ (𝟙_ B.carrier)).hom) ≫
              (ψ (x ⊗ x')).hom =
          (ψ x).hom ⊗ₘ (ψ x').hom) ∧
      (ε (Functor.uncurry.obj r'.balanced.functor) ≫ (ψ (𝟙_ F.carrier)).hom =
        𝟙 (𝟙_ F.carrier)) ∧
      ∀ (a : A.carrier) (b : B.carrier),
        r'.centralIso.hom.app (a, b) =
          (r'.balanced.functor.obj (F.left.obj a).1).map
              ((λ_ b).hom ≫ (ρ_ b).inv ≫ ((ρ_ b).inv ▷ 𝟙_ B.carrier)) ≫
            (r'.balanced.balancing (F.left.obj a).1 b (𝟙_ B.carrier)).inv ≫
              (ψ ((F.left.obj a).1 ⊙ᵣ b)).hom ≫
                (μ F.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b)).f ≫
                  (F.functor.map
                    (Prod.mkHom (ρ_ a).hom (λ_ (b : B.bop.carrier)).hom)).f := by
  subst hr
  cases h
  refine ⟨ψ, hψ, hμ, hε, fun a b => ?_⟩
  refine (hc' a b).trans ?_
  rw [eq_of_heq (hw b)]
  rfl

end Transport

variable {S T K : Type u}

/-- A central algebra of families as its composite with the regular central algebra. -/
noncomputable def rightUnitComposite (f : K → S) (g : K → T) :
    CentralAlg.Composite (famAlg (k := k) f g) (CentralAlg.regular (famBr k T))
      (famAlg (k := k) f g) :=
  compositeOfRegularEqRight regular_eq_famAlg
    (centralComposite f g id id id g (fun _ => rfl) Function.injective_id Function.injective_id
      fun r _ _ => ⟨r, rfl⟩)

/-- A presentation of `famAlg f g` as its composite with the regular algebra that is the pairing
`(x, y) ↦ x ⊗ y ∘ g` is the right unit constraint, with the right unitor in every degree. -/
theorem exists_rightUnitConstraint_rightUnitComposite (f : K → S) (g : K → T)
    (r : CentralAlg.Composite (famAlg (k := k) f g) (CentralAlg.regular (famBr k T))
      (famAlg (k := k) f g))
    (hr : r = rightUnitComposite f g) :
    let A := famBr k S
    let B := famBr k T
    let F := famAlg (k := k) f g
    letI := (CentralAlg.regular B).leftAction
    letI := F.rightAction
    letI := F.monoidal
    letI := r.monoidal
    ∃ ψ : ∀ x : F.carrier, (r.balanced.functor.obj x).obj (𝟙_ B.carrier) ≅ x,
      (∀ {x x' : F.carrier} (u : x ⟶ x'),
        (r.balanced.functor.map u).app (𝟙_ B.carrier) ≫ (ψ x').hom = (ψ x).hom ≫ u) ∧
      (∀ x x' : F.carrier,
        μ (Functor.uncurry.obj r.balanced.functor) (x, 𝟙_ B.carrier) (x', 𝟙_ B.carrier) ≫
            (Functor.uncurry.obj r.balanced.functor).map
                (Prod.mkHom (𝟙 (x ⊗ x')) (λ_ (𝟙_ B.carrier)).hom) ≫
              (ψ (x ⊗ x')).hom =
          (ψ x).hom ⊗ₘ (ψ x').hom) ∧
      (ε (Functor.uncurry.obj r.balanced.functor) ≫ (ψ (𝟙_ F.carrier)).hom = 𝟙 (𝟙_ F.carrier)) ∧
      ∀ (a : A.carrier) (b : B.carrier),
        r.centralIso.hom.app (a, b) =
          (r.balanced.functor.obj (F.left.obj a).1).map
              ((λ_ b).hom ≫ (ρ_ b).inv ≫ ((ρ_ b).inv ▷ 𝟙_ B.carrier)) ≫
            (r.balanced.balancing (F.left.obj a).1 b (𝟙_ B.carrier)).inv ≫
              (ψ ((F.left.obj a).1 ⊙ᵣ b)).hom ≫
                (μ F.functor (a, 𝟙_ B.bop.carrier) (𝟙_ A.carrier, b)).f ≫
                  (F.functor.map
                    (Prod.mkHom (ρ_ a).hom (λ_ (b : B.bop.carrier)).hom)).f := by
  refine exists_rightUnitConstraint_of_eq (A := famBr k S) (B := famBr k T)
    (F := famAlg (k := k) f g) regular_eq_famAlg
    (centralComposite f g id id id g (fun _ => rfl) Function.injective_id Function.injective_id
      fun r _ _ => ⟨r, rfl⟩) r hr
    (fun x => isoMk fun s => ρ_ (x s)) (fun {x x'} u => funext fun s => ?_)
    (fun x x' => funext fun s => ?_) (funext fun s => ?_)
    (fun b => (λ_ b).hom ≫ (ρ_ b).inv ≫ ((ρ_ b).inv ▷ 𝟙_ (Fam k T))) (fun _ => HEq.rfl)
    fun a b => funext fun s => ?_
  · change (u s ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k))) ≫ (ρ_ (x' s)).hom = (ρ_ (x s)).hom ≫ u s
    rw [tensorHom_id, rightUnitor_naturality]
  · change tensorμ (x s) (𝟙_ _) (x' s) (𝟙_ _) ≫
      ((𝟙 (x s ⊗ x' s) ⊗ₘ 𝟙 (𝟙_ _ ⊗ 𝟙_ _)) ≫
        (𝟙 (x s ⊗ x' s) ⊗ₘ (λ_ (𝟙_ (ModuleCat.{u} k))).hom)) ≫
          (ρ_ (x s ⊗ x' s)).hom = (ρ_ (x s)).hom ⊗ₘ (ρ_ (x' s)).hom
    rw [id_tensorHom_id, Category.id_comp, id_tensorHom, rightUnitor_monoidal]
  · change (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫ (ρ_ (𝟙_ (ModuleCat.{u} k))).hom = 𝟙 _
    rw [← unitors_equal, Iso.inv_hom_id]
  · change ((ρ_ (a (f s))).hom ⊗ₘ (λ_ (b (g s))).hom) =
      (𝟙 (a (f s) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ₘ
          ((λ_ (b (g s))).hom ≫ (ρ_ (b (g s))).inv ≫
            (ρ_ (b (g s))).inv ▷ 𝟙_ (ModuleCat.{u} k))) ≫
        (move (a (f s) ⊗ 𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
          (eqToIso (congrArg b (rfl : g s = g s)))).inv ≫
        (ρ_ ((a (f s) ⊗ 𝟙_ (ModuleCat.{u} k)) ⊗ (𝟙_ (ModuleCat.{u} k) ⊗ b (g s)))).hom ≫
        (𝟙 _ ≫ tensorμ (a (f s)) (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) (b (g s))) ≫
        ((ρ_ (a (f s))).hom ⊗ₘ (λ_ (b (g s))).hom)
    simp only [move, tensorμ, braiding_tensorUnit_left, Iso.trans_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, Iso.symm_inv, eqToIso.inv, eqToHom_refl, id_tensorHom]
    monoidal

end BraidedDualizability.FamilyDual
