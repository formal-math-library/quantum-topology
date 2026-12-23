import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.PointwiseCones
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.JoinPointCone
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Pointwise
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConstantCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# Cones on joins with a point

A map on the join of `K` with a point is left extended along the inclusion of `K` exactly when its
cone is a colimit; as the point is terminal, the cone is then a colimit as soon as restriction of
cocones to `K` is a trivial fibration.

## Main results

* `Canon.JoinFill.isLeftExtendedMap_inclLeft`
* `Canon.JoinFill.isColimitCylinder_joinCone_of_rlp`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open Limits (terminal)
open scoped CategoryTheory.Join

universe u

namespace Canon.JoinFill

open NerveSection (commaProj IsLeftExtendedMap)

variable {K : Type} [SmallCategory K]

/-- Arrows into the point are unique. -/
theorem subsingleton_hom_point (x : K ⋆ Fin 1) : Subsingleton (x ⟶ Join.right (0 : Fin 1)) := by
  constructor
  intro f g
  cases x with
  | left a => exact Subsingleton.elim (α := Join.left a ⟶ Join.right (0 : Fin 1)) f g
  | right r => exact Subsingleton.elim (α := ULift (r ⟶ (0 : Fin 1))) f g

/-- The prism on the objects over the point is that on `K`. -/
theorem prod_proj_joinCone : (𝟭 (Fin 2)).prod (CostructuredArrow.proj (Join.inclLeft K (Fin 1))
      (Join.right 0)) ⋙ joinCone K 0 = commaProj (Join.inclLeft K (Fin 1)) (Join.right 0) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨e, x⟩
    match e with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨e, x⟩ ⟨e', y⟩ ⟨h, f⟩
    match e, e' with
    | 0, 0 => exact HEq.rfl
    | 0, 1 => exact heq_of_eq ((subsingleton_hom_point _).elim _ _)
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact heq_of_eq ((subsingleton_hom_point _).elim _ _)

/-- The objects over the point are those of `K`. -/
theorem isWeakEquivalence_structuredArrow_proj (k : K) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow k
      (CostructuredArrow.proj (Join.inclLeft K (Fin 1)) (Join.right 0))))) := by
  let X₀ : StructuredArrow k (CostructuredArrow.proj (Join.inclLeft K (Fin 1)) (Join.right 0)) :=
    StructuredArrow.mk (Y := CostructuredArrow.mk (Join.edge k (0 : Fin 1))) (𝟙 k)
  let ν : (Functor.const _).obj X₀ ⟶ 𝟭 (StructuredArrow k
      (CostructuredArrow.proj (Join.inclLeft K (Fin 1)) (Join.right 0))) :=
    { app := fun Y ↦ StructuredArrow.homMk
        (CostructuredArrow.homMk Y.hom ((subsingleton_hom_point _).elim _ _))
        (Category.id_comp _)
      naturality := fun Y Y' f ↦ StructuredArrow.ext _ _ (CostructuredArrow.hom_ext _ _
        ((Category.id_comp _).trans (StructuredArrow.w f).symm)) }
  exact isWeakEquivalence_terminalFrom_nerve_of_natTrans _ X₀ ν (𝟙 _)

variable {Y : SSet.{u}}

/-- The cylinder of a map on the join over the point, read on `K`. -/
theorem whiskerRight_coneCylinder (g : SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1)) ⟶ Y) :
    SSet.uliftFunctor.{u, 0}.map
        (nerveMap (CostructuredArrow.proj (Join.inclLeft K (Fin 1)) (Join.right 0))) ▷ Δ[1] ≫
      nerveCylinder K ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (joinCone K 0)) ≫ g =
      nerveCylinder _ ≫ SSet.uliftFunctor.{u, 0}.map
        (nerveMap (commaProj (Join.inclLeft K (Fin 1)) (Join.right 0))) ≫ g := by
  rw [← prod_proj_joinCone]
  exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The cone of a map on the join ends at the value at the point. -/
theorem ι₁_coneCylinder (g : SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1)) ⟶ Y) :
    SSet.ι₁ ≫ nerveCylinder K ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (joinCone K 0)) ≫ g =
      SSet.const (g.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Join.right 0)⟩) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨y⟩ ↦ ?_
  let w : ComposableArrows (K ⋆ Fin 1) m.unop.len :=
    ((nerveCylinder.{u} K).app m ((SSet.ι₁ : _ ⟶ _ ⊗ Δ[1]).app m
      (⟨y⟩ : (SSet.uliftFunctor.{u, 0}.obj (nerve K)).obj m))).down ⋙ joinCone K 0
  have hw : (w : (nerve (K ⋆ Fin 1)).obj m) = (nerve (K ⋆ Fin 1)).map
      (SimplexCategory.const m.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ (Join.right 0)) :=
    nerve_eq_const _ _ (fun _ ↦ rfl) fun _ ↦ (subsingleton_hom_point _).elim _ _
  exact (congrArg (fun c ↦ g.app m ⟨c⟩) hw).trans
    (NatTrans.naturality_apply g (SimplexCategory.const m.unop ⦋0⦌ 0).op _)

variable [SSet.Quasicategory Y]

/-- A map on the join whose cone is a colimit is left extended along the inclusion of `K`. -/
theorem isLeftExtendedMap_inclLeft (g : SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1)) ⟶ Y)
    (hg : SSet.IsColimitCylinder (nerveCylinder K ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (joinCone K 0)) ≫ g)
      (g.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Join.right 0)⟩)) :
    IsLeftExtendedMap (Join.inclLeft K (Fin 1)) g := by
  intro d
  cases d with
  | left a =>
    let t : NerveSection (nerveMap (pointBase (K ⋆ Fin 1)))
        ((Functor.const (Discrete PUnit.{1})).obj Y) := NerveSection.ofMap g
    have : SSet.Quasicategory (((Functor.const (Discrete PUnit.{1})).obj Y).obj ⟨⟨⟩⟩) :=
      ‹SSet.Quasicategory Y›
    convert NerveSection.isColimitCylinder_atObject_obj (j := Join.inclLeft K (Fin 1)) t a
      (c := ⟨⟨⟩⟩) (𝟙 _) using 1
    all_goals rfl
  | right r =>
    obtain rfl : r = 0 := Subsingleton.elim _ _
    rw [← whiskerRight_coneCylinder]
    exact (SSet.IsColimitCylinder.precomp_iff (ι₁_coneCylinder g) _ fun H H' ↦
      SSet.coconeSpace_o.isColimitCocone_reindex_final _ isWeakEquivalence_structuredArrow_proj
        H H').2 hg

/-- The prism from the join to its point. -/
def toPointPrism (K : Type) [SmallCategory K] : Fin 2 × (K ⋆ Fin 1) ⥤ K ⋆ Fin 1 :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    ({ app := fun x ↦ match x with
        | .left a => Join.edge a 0
        | .right r => eqToHom (congrArg Join.right (Subsingleton.elim r 0))
       naturality := fun _ _ _ ↦ (subsingleton_hom_point _).elim _ _ } :
      𝟭 (K ⋆ Fin 1) ⟶ (Functor.const _).obj (Join.right 0)))

/-- If restriction of cocones to `K` is a trivial fibration, the cone of a map on the join is a
colimit. -/
theorem isColimitCylinder_joinCone_of_rlp
    (g : SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1)) ⟶ Y)
    (hg : (MorphismProperty.monomorphisms SSet.{u}).rlp (SSet.coconeSpace_o.reindex
      (SSet.uliftFunctor.{u, 0}.map (nerveMap (Join.inclLeft K (Fin 1)))) g)) :
    SSet.IsColimitCylinder (nerveCylinder K ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (joinCone K 0)) ≫ g)
      (g.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Join.right 0)⟩) := by
  let z := g.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Join.right (0 : Fin 1) : K ⋆ Fin 1)⟩
  let cyl := nerveCylinder (K ⋆ Fin 1) ≫
    SSet.uliftFunctor.{u, 0}.map (nerveMap (toPointPrism K)) ≫ g
  have hstart : SSet.ι₀ ≫ cyl = g := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨y⟩ ↦ ?_
    let w : ComposableArrows (K ⋆ Fin 1) m.unop.len :=
      ((nerveCylinder.{u} _).app m ((SSet.ι₀ : _ ⟶ _ ⊗ Δ[1]).app m
        (⟨y⟩ : (SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1))).obj m))).down ⋙ toPointPrism K
    suffices hw : w = y from congrArg (fun c ↦ g.app m ⟨c⟩) hw
    refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun a b f ↦ heq_of_eq ?_
    exact Category.id_comp ((show ComposableArrows (K ⋆ Fin 1) m.unop.len from y).map f)
  have hend : SSet.ι₁ ≫ cyl = SSet.const z := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨y⟩ ↦ ?_
    let w : ComposableArrows (K ⋆ Fin 1) m.unop.len :=
      ((nerveCylinder.{u} _).app m ((SSet.ι₁ : _ ⟶ _ ⊗ Δ[1]).app m
        (⟨y⟩ : (SSet.uliftFunctor.{u, 0}.obj (nerve (K ⋆ Fin 1))).obj m))).down ⋙ toPointPrism K
    have hw : (w : (nerve (K ⋆ Fin 1)).obj m) = (nerve (K ⋆ Fin 1)).map
        (SimplexCategory.const m.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ (Join.right 0)) :=
      nerve_eq_const _ _ (fun _ ↦ rfl) fun _ ↦ (subsingleton_hom_point _).elim _ _
    exact (congrArg (fun c ↦ g.app m ⟨c⟩) hw).trans
      (NatTrans.naturality_apply g (SimplexCategory.const m.unop ⦋0⦌ 0).op _)
  let H : SSet.Homotopy g (SSet.const z) := SSet.Homotopy.ofCylinder cyl hstart hend
  let Φ : Discrete PUnit.{1} ⥤ K ⋆ Fin 1 := (Functor.const _).obj (Join.right 0)
  have hΦ : ∀ l, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ))) := fun l ↦ by
    let e : l ⟶ Join.right (0 : Fin 1) := match l with
      | .left a => Join.edge a 0
      | .right r => eqToHom (congrArg Join.right (Subsingleton.elim r 0))
    exact isWeakEquivalence_terminalFrom_nerve_of_natTrans (𝟭 _)
      (StructuredArrow.mk (Y := ⟨⟨⟩⟩) e) (𝟙 _)
      { app := fun X ↦ StructuredArrow.homMk (Discrete.eqToHom (Subsingleton.elim _ _))
          ((subsingleton_hom_point _).elim _ _)
        naturality := fun _ _ _ ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _) }
  have hH : SSet.IsColimitCylinder cyl z := by
    refine (SSet.IsColimitCylinder.precomp_iff hend (SSet.uliftFunctor.{u, 0}.map (nerveMap Φ))
      fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final Φ hΦ H H').1 ?_
    convert isColimitCylinder_const
      (isWeakEquivalence_terminalFrom_nerve_of_natTrans (D := Discrete PUnit.{1}) (𝟭 _) ⟨⟨⟩⟩ (𝟙 _)
        { app := fun _ ↦ Discrete.eqToHom (Subsingleton.elim _ _)
          naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }) z using 1
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨y⟩, e⟩ ↦ ?_
    let w : ComposableArrows (K ⋆ Fin 1) m.unop.len :=
      ((nerveCylinder.{u} _).app m ((SSet.uliftFunctor.{u, 0}.map (nerveMap Φ) ▷ Δ[1]).app m
        ((⟨y⟩, e) : (SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1})) ⊗ Δ[1]).obj m))
          ).down ⋙ toPointPrism K
    have hobj : ∀ s : Fin 2,
        (toPointPrism K).obj (s, Join.right 0) = Join.right 0 := fun s ↦ by
      match s with
      | 0 => rfl
      | 1 => rfl
    have hw : (w : (nerve (K ⋆ Fin 1)).obj m) = (nerve (K ⋆ Fin 1)).map
        (SimplexCategory.const m.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ (Join.right 0)) :=
      nerve_eq_const _ _ (fun i ↦ hobj _) fun {i i'} f ↦
        have key : ∀ {a b : K ⋆ Fin 1}, b = Join.right 0 → ∀ p q : a ⟶ b, p = q := by
          rintro a _ rfl p q
          exact (subsingleton_hom_point a).elim p q
        key (hobj _) _ _
    exact (congrArg (fun c ↦ g.app m ⟨c⟩) hw).trans
      (NatTrans.naturality_apply g (SimplexCategory.const m.unop ⦋0⦌ 0).op _)
  let incl := SSet.uliftFunctor.{u, 0}.map (nerveMap (Join.inclLeft K (Fin 1)))
  let k := nerveCylinder K ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (joinCone K 0)) ≫ g
  have hk : incl ▷ Δ[1] ≫ cyl = k := by
    have e : (𝟭 (Fin 2)).prod (Join.inclLeft K (Fin 1)) ⋙ toPointPrism K = joinCone K 0 := by
      refine CategoryTheory.Functor.hext ?_ ?_
      · rintro ⟨e, x⟩
        match e with
        | 0 => rfl
        | 1 => rfl
      · rintro ⟨e, x⟩ ⟨e', y⟩ ⟨h, f⟩
        match e, e' with
        | 0, 0 => exact heq_of_eq ((Category.id_comp _).trans (Category.id_comp _).symm)
        | 0, 1 => exact heq_of_eq ((subsingleton_hom_point _).elim _ _)
        | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
        | 1, 1 => exact heq_of_eq ((subsingleton_hom_point _).elim _ _)
    show _ = nerveCylinder K ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (joinCone K 0)) ≫ g
    rw [← e]
    exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  let H' : SSet.Homotopy (incl ≫ g) (SSet.const z) := SSet.Homotopy.ofCylinder k
    (by rw [← hk, SSet.ι₀_comp_assoc, hstart])
    (by rw [← hk, SSet.ι₁_comp_assoc, hend, SSet.comp_const])
  have e : (SSet.coconeSpace_o.reindex incl g).app _ (SSet.coconeSpace_o.ofHomotopy H) =
      SSet.coconeSpace_o.ofHomotopy H' := by
    refine SSet.CoconeSimplex.ext rfl ?_
    show (incl ▷ _) ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ cyl = fst _ _ ▷ Δ[1] ≫ k
    rw [← hk, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerRight_fst]
  refine ⟨_, H', rfl, ?_⟩
  rw [← e]
  exact (SSet.isInitialVertex_map_iff_of_rlp hg _).2 ((SSet.isColimitCylinder_iff H).1 hH)

end Canon.JoinFill
