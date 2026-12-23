import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ContractibleIndex

/-!
# Colimits over products, one variable at a time

A map out of a finite product that carries given cylinders to colimit cylinders in each variable,
whatever the values of the other variables, carries their product to a colimit cylinder over the
product of the indices (Lurie, *Higher topos theory*, Lemma 5.5.2.3).

## Main definitions and results

* `InfinityCat.piCylinder`: the product of a family of cylinders.
* `InfinityCat.isColimitCylinder_piCylinder_comp`: colimits over a finite product.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

namespace InfinityCat

variable {ι κ : Type} {J X : ι → SSet.{u}} {Y : SSet.{u}}

/-- The product of a family of cylinders, on the product of their indices. -/
noncomputable def piCylinder (h : ∀ i, J i ⊗ Δ[1] ⟶ X i) : piSSet J ⊗ Δ[1] ⟶ piSSet X :=
  piSSetLift fun i => piSSetProj i ▷ Δ[1] ≫ h i

/-- A component of a product of cylinders. -/
theorem piCylinder_proj (h : ∀ i, J i ⊗ Δ[1] ⟶ X i) (i : ι) :
    piCylinder h ≫ piSSetProj i = piSSetProj i ▷ Δ[1] ≫ h i :=
  rfl

/-- The start of a product of cylinders is the product of their diagrams. -/
theorem ι₀_piCylinder (h : ∀ i, J i ⊗ Δ[1] ⟶ X i) :
    ι₀ ≫ piCylinder h = piSSetLift fun i => piSSetProj i ≫ ι₀ ≫ h i :=
  piSSet_hom_ext fun i => by
    rw [Category.assoc, piCylinder_proj, ι₀_comp_assoc, piSSetLift_proj]

/-- A product of cylinders is constant at the family of their vertices at the end. -/
theorem ι₁_piCylinder {h : ∀ i, J i ⊗ Δ[1] ⟶ X i} {z : (piSSet X) _⦋0⦌}
    (hz : ∀ i, ι₁ ≫ h i = SSet.const (z i)) : ι₁ ≫ piCylinder h = SSet.const z :=
  piSSet_hom_ext fun i => by
    rw [Category.assoc, piCylinder_proj, ι₁_comp_assoc, hz, SSet.comp_const, SSet.const_comp]
    rfl

/-- Reindexing a product along an equivalence of index types is an isomorphism. -/
theorem isIso_piSSetLift_equiv (X : ι → SSet.{u}) (e : κ ≃ ι) :
    IsIso (piSSetLift fun q => piSSetProj (X := X) (e q)) := by
  have : ∀ d, IsIso ((piSSetLift fun q => piSSetProj (X := X) (e q)).app d) := fun d =>
    (isIso_iff_bijective _).2 (Equiv.piCongrLeft (fun i => (X i).obj d) e).symm.bijective
  exact NatIso.isIso_of_isIso_app _

/-- **Colimits over a finite product are computed one variable at a time.**  If `G` carries each
cylinder `h i` to a colimit cylinder whatever the other variables are fixed at, it carries the
product of the cylinders to a colimit cylinder. -/
theorem isColimitCylinder_piCylinder_comp [SSet.Quasicategory Y] : ∀ (ι : Type) [Finite ι]
    (_ : DecidableEq ι) (J X : ι → SSet.{u}) (G : piSSet X ⟶ Y) (h : ∀ i, J i ⊗ Δ[1] ⟶ X i)
    (z : (piSSet X) _⦋0⦌), (∀ i, ι₁ ≫ h i = SSet.const (z i)) →
    (∀ (i : ι) (x : ∀ i', i' ≠ i → (X i') _⦋0⦌),
      IsColimitCylinder (h i ≫ piSSetInsert i x ≫ G) ((piSSetInsert i x ≫ G).app _ (z i))) →
    IsColimitCylinder (piCylinder h ≫ G) (G.app _ z) := by
  intro ι _
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    rename_i α β
    intro _ J X G h z hz hG
    classical
    let rX : piSSet X ⟶ piSSet (fun a => X (e a)) := piSSetLift fun a => piSSetProj (e a)
    let rJ : piSSet J ⟶ piSSet (fun a => J (e a)) := piSSetLift fun a => piSSetProj (e a)
    have : IsIso rX := isIso_piSSetLift_equiv X e
    have : IsIso rJ := isIso_piSSetLift_equiv J e
    let z' : (piSSet fun a => X (e a)) _⦋0⦌ := fun a => z (e a)
    have hz' : (inv rX).app _ z' = z :=
      (ConcreteCategory.congr_hom (congr_app (IsIso.hom_inv_id rX) (op ⦋0⦌)) z :)
    have key := ih (Classical.decEq α) _ _ (inv rX ≫ G) (fun a => h (e a)) z' (fun a => hz (e a))
      fun a x => ?_
    · rw [show (inv rX ≫ G).app _ z' = G.app _ z from congrArg (G.app _) hz'] at key
      have hk : ι₁ ≫ piCylinder (fun a => h (e a)) ≫ inv rX ≫ G = SSet.const (G.app _ z) := by
        rw [reassoc_of% ι₁_piCylinder (z := z') fun a => hz (e a), SSet.const_comp]
        exact congrArg (fun v => SSet.const (G.app _ v)) hz'
      have := (IsColimitCylinder.precomp_iff_rightAnodyne hk rJ (rightAnodyne.of_isIso rJ)).2 key
      rwa [← Category.assoc (rJ ▷ Δ[1]),
        show rJ ▷ Δ[1] ≫ piCylinder (fun a => h (e a)) = piCylinder h ≫ rX from rfl,
        Category.assoc, IsIso.hom_inv_id_assoc] at this
    · let y : (piSSet fun a => X (e a)) _⦋0⦌ := fun q => if hq : q = a then z' q else x q hq
      let w := (inv rX).app _ y
      have hw : ∀ q, w (e q) = y q := fun q => congrFun
        (ConcreteCategory.congr_hom (congr_app (IsIso.inv_hom_id rX) (op ⦋0⦌)) y :) q
      have ins : piSSetInsert a x ≫ inv rX = piSSetInsert (e a) fun b _ => w b := by
        rw [IsIso.comp_inv_eq]
        refine piSSet_hom_ext fun q => ?_
        rw [Category.assoc, piSSetLift_proj]
        by_cases hq : q = a
        · subst hq
          rw [piSSetInsert_proj_self, piSSetInsert_proj_self]
        · rw [piSSetInsert_proj_of_ne _ _ hq, piSSetInsert_proj_of_ne _ _ (e.injective.ne hq)]
          exact congrArg SSet.const ((hw q).trans (dif_neg hq)).symm
      rw [← Category.assoc (piSSetInsert a x), ins]
      exact hG (e a) _
  | h_empty =>
    intro _ J X G h z hz _
    have ht : IsTerminal (piSSet J) :=
      IsTerminal.ofUniqueHom (fun S => piSSetLift fun i => i.elim)
        fun S m => piSSet_hom_ext fun i => i.elim
    have hh : piCylinder h = SSet.const z := piSSet_hom_ext fun i => i.elim
    rw [hh, SSet.const_comp]
    exact isColimitCocone_iff_isColimitCylinder.1 (isColimitCocone_const_of_isTerminal ht _)
  | h_option ih =>
    rename_i α _
    intro _ J X G h z hz hG
    classical
    let glueX : X none ⊗ piSSet (fun a => X (some a)) ⟶ piSSet X := piSSetLift fun o =>
      match o with
      | none => fst _ _
      | some a => snd _ _ ≫ piSSetProj (X := fun a => X (some a)) a
    let glueJ : J none ⊗ piSSet (fun a => J (some a)) ⟶ piSSet J := piSSetLift fun o =>
      match o with
      | none => fst _ _
      | some a => snd _ _ ≫ piSSetProj (X := fun a => J (some a)) a
    let split : piSSet J ⟶ J none ⊗ piSSet (fun a => J (some a)) :=
      lift (piSSetProj none) (piSSetLift fun a => piSSetProj (some a))
    have : IsIso split := ⟨glueJ, piSSet_hom_ext fun o => by cases o <;> rfl,
      SSet.hom_ext fun _ => rfl⟩
    let z' : (piSSet fun a => X (some a)) _⦋0⦌ := fun a => z (some a)
    have hzz : glueX.app _ (z none, z') = z := funext fun o => by cases o <;> rfl
    let h' : ∀ a, J (some a) ⊗ Δ[1] ⟶ X (some a) := fun a => h (some a)
    have hz' : ι₁ ≫ piCylinder h' = SSet.const z' := ι₁_piCylinder fun a => hz (some a)
    have first : lift (𝟙 (X none)) (SSet.const z') ≫ glueX =
        piSSetInsert none fun o _ => z o := piSSet_hom_ext fun o => by
      cases o with
      | none => rw [piSSetInsert_proj_self]; rfl
      | some a =>
        rw [piSSetInsert_proj_of_ne _ _ (Option.some_ne_none a), Category.assoc, piSSetLift_proj]
        dsimp only
        rw [CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
        rfl
    have pair := isColimitCylinder_pairCylinder (glueX ≫ G) (hz none) hz' ?_ fun a => ?_
    · have hend : ι₁ ≫ pairCylinder (h none) (piCylinder h') ≫ glueX ≫ G =
          SSet.const ((glueX ≫ G).app _ (z none, z')) := by
        rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₁_comp_assoc, ι₁_comp_assoc,
          hz, hz', SSet.comp_const, SSet.comp_const]
        exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun q =>
          NatTrans.naturality_apply (glueX ≫ G) _
            ((z none, z') : (X none ⊗ piSSet fun a => X (some a)) _⦋0⦌)
      have := (IsColimitCylinder.precomp_iff_rightAnodyne hend split
        (rightAnodyne.of_isIso split)).2 pair
      have e : split ▷ Δ[1] ≫ pairCylinder (h none) (piCylinder h') ≫ glueX = piCylinder h :=
        piSSet_hom_ext fun o => by cases o <;> rfl
      rw [← e, Category.assoc, Category.assoc]
      rw [show G.app _ z = (glueX ≫ G).app _ (z none, z') from congrArg (G.app _) hzz.symm]
      exact this
    · have e : lift (𝟙 (X none)) (SSet.const z') ≫ glueX ≫ G =
          (piSSetInsert none fun o _ => z o) ≫ G := by rw [← first, Category.assoc]
      have hp := hG none fun o _ => z o
      rw [← e] at hp
      rwa [show (lift (𝟙 (X none)) (SSet.const z') ≫ glueX ≫ G).app _ (z none) =
        (glueX ≫ G).app _ (z none, z') from congrArg (fun v => (glueX ≫ G).app _ (z none, v))
          (SSet.const_app_vertex_o z' (z none))] at hp
    · let c := (ι₀ ≫ h none).app _ a
      have key := ih (Classical.decEq α) _ _
        (lift (SSet.const c) (𝟙 _) ≫ glueX ≫ G) h' z' (fun q => hz (some q)) fun i x => ?_
      · rwa [show (lift (SSet.const c) (𝟙 _) ≫ glueX ≫ G).app _ z' =
          (glueX ≫ G).app _ (c, z') from congrArg (fun v => (glueX ≫ G).app _ (v, z'))
            (SSet.const_app_vertex_o c z')] at key
      · let x' : ∀ o, o ≠ some i → (X o) _⦋0⦌ := fun o => match o with
          | none => fun _ => c
          | some q => fun hq => x q fun e => hq (congrArg some e)
        have e : piSSetInsert i x ≫ lift (SSet.const c) (𝟙 _) ≫ glueX = piSSetInsert (some i) x' :=
          piSSet_hom_ext fun o => by
            rw [Category.assoc, Category.assoc, piSSetLift_proj]
            cases o with
            | none =>
              dsimp only
              rw [piSSetInsert_proj_of_ne _ _ (Option.some_ne_none i).symm,
                CartesianMonoidalCategory.lift_fst, SSet.comp_const]
            | some q =>
              dsimp only
              rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
              by_cases hq : q = i
              · subst hq
                rw [piSSetInsert_proj_self, piSSetInsert_proj_self]
              · rw [piSSetInsert_proj_of_ne _ _ hq,
                  piSSetInsert_proj_of_ne _ _ fun e => hq (Option.some_injective α e)]
        rw [show piSSetInsert i x ≫ lift (SSet.const c) (𝟙 _) ≫ glueX ≫ G =
          piSSetInsert (some i) x' ≫ G by rw [← e, Category.assoc, Category.assoc]]
        exact hG (some i) x'

end InfinityCat
