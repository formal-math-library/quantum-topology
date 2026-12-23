import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsSection
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.PushTrans

/-!
# Lifts along a natural transformation with inert components

When the finite pointed sets of the components of a natural transformation of functors into the
category of a rule are inert, lifts over the two functors pull an algebra over little discs back to
sections which are equivalent after pushing along the transformation.

## Main results

* `Canon.DiscAlgebra.isEquivalentTo_pushAlong_of_isInert`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon.DiscAlgebra

open LittleDiscs

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra n S)
  {J J' : Type} [SmallCategory J] [SmallCategory J'] {G : J ⥤ SegalGamma} {R : DiscRule n G}

/-- A section read through a lift to a rule sends the arrows with inert finite pointed sets to
equivalences. -/
theorem isEquivalenceEdge_of_lift {F : J' ⥤ J}
    (s : CategoryTheory.nerve J' ⟶ (R.part : SSet.{0})) (hs : s ≫ R.partBase = nerveMap F)
    (a : NerveSection (nerveMap (F ⋙ G)) S.diagram)
    (ha : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve J').obj m),
      a.app x ≍ D.toSection.app ((s ≫ R.partDiscs).app m x))
    (e : ComposableArrows J' 1) (he : SegalGamma.IsInert (G.map (F.map e.hom))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a.app (m := op ⦋1⦌) e)) := by
  have hσ : (s ≫ R.partDiscs) ≫ LittleDiscs.toGamma n = nerveMap (F ⋙ G) :=
    R.comp_part_toGamma s hs
  have hc : NerveSection.chain (LittleDiscs.toGamma n) ((s ≫ R.partDiscs).app (op ⦋1⦌) e) =
      (e ⋙ F ⋙ G : ComposableArrows SegalGamma 1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋1⦌)) e
  have key : ∀ w : ComposableArrows SegalGamma 1, w = e ⋙ F ⋙ G → SegalGamma.IsInert w.hom := by
    rintro _ rfl
    exact he
  exact SSet.isEquivalenceEdge_of_heq
    (congrArg (fun w : ComposableArrows SegalGamma 1 ↦ S.diagram.obj w.right) hc)
    (ha (m := op ⦋1⦌) e).symm (D.inert _ (key _ hc))

/-- **Lifts over the ends of a natural transformation with inert components give equivalent
sections**, after pushing along it. -/
theorem isEquivalentTo_pushAlong_of_isInert {P Q : J' ⥤ J} (τ : P ⟶ Q)
    (hτ : ∀ c, SegalGamma.IsInert (G.map (τ.app c)))
    (s : CategoryTheory.nerve J' ⟶ (R.part : SSet.{0})) (hs : s ≫ R.partBase = nerveMap P)
    (s' : CategoryTheory.nerve J' ⟶ (R.part : SSet.{0})) (hs' : s' ≫ R.partBase = nerveMap Q)
    (a : NerveSection (nerveMap (P ⋙ G)) S.diagram)
    (ha : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve J').obj m),
      a.app x ≍ D.toSection.app ((s ≫ R.partDiscs).app m x))
    (a' : NerveSection (nerveMap (Q ⋙ G)) S.diagram)
    (ha' : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve J').obj m),
      a'.app x ≍ D.toSection.app ((s' ≫ R.partDiscs).app m x)) :
    (NerveSection.pushAlong (K := 𝟭 SegalGamma) (G := P ⋙ G) a
      (Functor.whiskerRight τ G)).IsEquivalentTo a'.app := by
  let U := Functor.uncurry.obj (ComposableArrows.mk₁ τ)
  have hP : Prod.sectR (0 : Fin 2) J' ⋙ U = P :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (Category.id_comp _)
  have hQ : Prod.sectR (1 : Fin 2) J' ⋙ U = Q := sectR_one_uncurry_mk₁ τ
  obtain ⟨l, hl, hlb⟩ := SSet.exists_lift_of_family R.rlp_partBase (ι := Fin 2)
    (Z := fun _ ↦ CategoryTheory.nerve J') (fun i ↦ nerveMap (Prod.sectR i J'))
    ![s, s'] (nerveMap U)
    (fun i ↦ match i with
      | 0 => hs.trans (by rw [← hP]; rfl)
      | 1 => hs'.trans (by rw [← hQ]; rfl))
    fun i i' m z z' e ↦ by
      obtain rfl : i = i' := congrArg (fun w : ComposableArrows (Fin 2 × J') m.unop.len ↦
        (w.obj 0).1) e
      obtain rfl : z = z' := congrArg (fun w : ComposableArrows (Fin 2 × J') m.unop.len ↦
        w ⋙ CategoryTheory.Prod.snd (Fin 2) J') e
      rfl
  obtain ⟨w, hw⟩ := D.exists_ruleSection (R := R) (nerveMap U) l hlb
  let w' : NerveSection (nerveMap (U ⋙ G)) S.diagram := w
  let arrow : Prod.sectR (0 : Fin 2) J' ⟶ Prod.sectR (1 : Fin 2) J' :=
    { app := fun c ↦ (homOfLE (Fin.zero_le _), 𝟙 c)
      naturality := fun c c' f ↦ Prod.ext (Subsingleton.elim _ _)
        ((Category.comp_id f).trans (Category.id_comp f).symm) }
  have h₀ : Prod.sectR (0 : Fin 2) J' ⋙ U ⋙ G = P ⋙ G := congrArg (· ⋙ G) hP
  have h₁ : Prod.sectR (1 : Fin 2) J' ⋙ U ⋙ G = Q ⋙ G := congrArg (· ⋙ G) hQ
  have hu : ∀ c, U.map (arrow.app c) = τ.app c := fun c ↦
    (congrArg (τ.app c ≫ ·) (Q.map_id c)).trans (Category.comp_id _)
  have hL : a = w'.restrictAlong (Prod.sectR (0 : Fin 2) J') h₀ := by
    refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq ?_)
    refine (ha x).trans (((w'.restrictAlong_app _ _ x).trans ((hw _).trans ?_)).symm)
    exact NerveSection.app_congr_heq D.toSection (congrArg (fun z ↦ R.partDiscs.app m z)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hl 0) m) x))
  have hR : a' = w'.restrictAlong (Prod.sectR (1 : Fin 2) J') h₁ := by
    refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq ?_)
    refine (ha' x).trans (((w'.restrictAlong_app _ _ x).trans ((hw _).trans ?_)).symm)
    exact NerveSection.app_congr_heq D.toSection (congrArg (fun z ↦ R.partDiscs.app m z)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hl 1) m) x))
  subst hL hR
  refine NerveSection.isEquivalentTo_pushAlong_of_natTrans w' arrow h₀ h₁ _
    (fun c ↦ heq_of_eq (congrArg G.map (hu c)).symm) fun c ↦ ?_
  exact D.isEquivalenceEdge_of_lift l hlb w' hw (ComposableArrows.mk₁ (arrow.app c))
    ((congrArg G.map (hu c)).symm ▸ hτ c)

end Canon.DiscAlgebra
