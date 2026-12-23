/-
Consequences of a matching of the two ways of forming a triple composite of central algebras.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.AssociatedComposite

/-!
# Matched triple composites respect the balancings

Two ways of forming a triple composite of central algebras are matched by associativity when
isomorphisms between the two projections of triples respect tensor products, the outer central
structures and the middle isomorphisms. Such isomorphisms also carry the balancings over both
middle categories to each other, on all triples.

* `BraidedDualizability.assocIso`: the isomorphisms as one isomorphism of functors on triples.
* `BraidedDualizability.isAssociativity_balance_fst`, `isAssociativity_balance_snd`: the two
  balancings.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability

open Canon Canon.CentralAlgebraComposition

universe w v u v₁ v₂ u₁ u₂ t

/-- A monoidal natural transformation carries a whiskered middle morphism to a whiskered middle
morphism. -/
theorem whiskeredMiddle_app {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
    {T : Type u₂} [Category.{v₂} T] [MonoidalCategory T] {Φ Ψ : X ⥤ T} [Φ.Monoidal] [Ψ.Monoidal]
    (β : Φ ⟶ Ψ) [NatTrans.IsMonoidal β] {ι : Type t} {l r : ι → X}
    {m : ∀ i, Φ.obj (l i) ⟶ Φ.obj (r i)} {M : ∀ i, Ψ.obj (l i) ⟶ Ψ.obj (r i)}
    (h : ∀ i, m i ≫ β.app (r i) = β.app (l i) ≫ M i) (z : X) (i : ι) :
    whiskeredMiddle Φ m z i ≫ β.app (z ⊗ r i) =
      β.app (z ⊗ l i) ≫ whiskeredMiddle Ψ M z i := by
  have e₁ : δ Φ z (l i) ≫ (β.app z ⊗ₘ β.app (l i)) = β.app (z ⊗ l i) ≫ δ Ψ z (l i) := by
    rw [← cancel_epi (μ Φ z (l i)), Functor.Monoidal.μ_δ_assoc,
      reassoc_of% (NatTrans.IsMonoidal.tensor (τ := β) z (l i)), Functor.Monoidal.μ_δ,
      Category.comp_id]
  simp only [whiskeredMiddle, Category.assoc]
  rw [NatTrans.IsMonoidal.tensor (τ := β), ← reassoc_of% e₁, tensorHom_def', tensorHom_def']
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    ← whisker_exchange_assoc]

variable {k : Type w} [CommRing k] {A B E F : Canon.BraidedTensorCat.{w, v, u} k}
  {C : Canon.CentralAlgebra A B} {D : Canon.CentralAlgebra B E} {G : Canon.CentralAlgebra E F}
  {P : Canon.CentralAlgebra A E} {Q : Canon.CentralAlgebra B F} {T : Canon.CentralAlgebra A F}
  {γP : CentralAlgebraComposition C D P} {γT : CentralAlgebraComposition P G T}
  {γQ : CentralAlgebraComposition D G Q} {γT' : CentralAlgebraComposition C Q T}
  {α : ∀ (c : C.carrier) (d : D.carrier) (g : G.carrier),
    γT.proj.obj (γP.proj.obj (c, d), g) ≅ γT'.proj.obj (c, γQ.proj.obj (d, g))}
  (hα : IsAssociativity γP γT γQ γT' α)

/-- The isomorphisms of matched triple composites as an isomorphism of functors on triples. -/
noncomputable def assocIso : pairBox (C := C) γQ ⋙ γT'.proj ≅ tripleProj γP γT :=
  (NatIso.ofComponents (fun x => α x.1 x.2.1 x.2.2)
    (fun {x y} f => by obtain ⟨u, v, w⟩ := f; exact hα.naturality u v w)).symm

/-- The isomorphism of functors on triples is monoidal. -/
theorem assocIso_isMonoidal : NatTrans.IsMonoidal (assocIso hα).hom := by
  let β : tripleProj γP γT ≅ pairBox (C := C) γQ ⋙ γT'.proj :=
    NatIso.ofComponents (fun x => α x.1 x.2.1 x.2.2)
      (fun {x y} f => by obtain ⟨u, v, w⟩ := f; exact hα.naturality u v w)
  have : NatTrans.IsMonoidal β.hom := by
    refine { unit := ?_, tensor := fun x y => ?_ }
    · refine (congrArg (· ≫ _) (tripleProj_ε γP γT)).trans ?_
      refine (Category.assoc _ _ _).trans (hα.unit.trans ?_)
      exact (Functor.LaxMonoidal.comp_ε (pairBox (C := C) γQ) γT'.proj).symm
    · refine (congrArg (· ≫ _) (tripleProj_μ γP γT x y)).trans ?_
      refine (Category.assoc _ _ _).trans
        ((hα.tensor x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2).trans ?_)
      exact congrArg (_ ≫ ·)
        (Functor.LaxMonoidal.comp_μ (pairBox (C := C) γQ) γT'.proj x y).symm
  change NatTrans.IsMonoidal β.inv
  infer_instance

/-- The middle isomorphism over `B` of matched composites is the one read off on triples. -/
theorem compositeMiddle_assocIso_app (b : B.carrier) :
    (compositeMiddle γP γT γQ (assocIso hα)).hom.app b = γT'.middle.hom.app b := by
  have : IsIso (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  let K := γT'.proj
  let β := assocIso hα
  have : IsIso (K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b) ≫ β.hom.app (rightB b)) :=
    (K.mapIso (asIso (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b)) ≪≫
      β.app (rightB b)).isIso_hom
  refine (cancel_mono (K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b) ≫
    β.hom.app (rightB b))).1 ?_
  refine (compositeMiddle_junction γP γT γQ β b).trans ?_
  have h := hα.middle_fst b
  have hη : K.map (𝟙 (C.central.right.obj b).1 ×ₘ ε γQ.proj) ≫
      K.map (𝟙 (C.central.right.obj b).1 ×ₘ η γQ.proj) = 𝟙 _ :=
    (K.map_comp _ _).symm.trans ((congrArg K.map (Prod.ext (Category.id_comp _)
      (Functor.Monoidal.ε_η γQ.proj))).trans (K.map_id _))
  let a₁ := α (C.central.right.obj b).1 (𝟙_ D.carrier) (𝟙_ G.carrier)
  let a₂ := α (𝟙_ C.carrier) (D.central.left.obj b).1 (𝟙_ G.carrier)
  change K.map _ ≫ a₁.inv ≫ γT.proj.map (γP.middle.hom.app b ×ₘ 𝟙 _) =
    γT'.middle.hom.app b ≫ K.map _ ≫ a₂.inv
  have h' : a₁.inv ≫ γT.proj.map (γP.middle.hom.app b ×ₘ 𝟙 (𝟙_ G.carrier)) =
      (K.map (𝟙 (C.central.right.obj b).1 ×ₘ η γQ.proj) ≫ γT'.middle.hom.app b ≫
        K.map (𝟙 (𝟙_ C.carrier) ×ₘ γQ.leftIso.hom.app b)) ≫ a₂.inv := by
    refine (Iso.inv_comp_eq a₁).2 ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (Iso.eq_comp_inv a₂).2 h
  refine (congrArg (_ ≫ ·) h').trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hη).trans (Category.id_comp _))

/-- The middle isomorphisms over `E` are carried to each other on all triples. -/
theorem assocIso_middleE (z : C.carrier × (D.carrier × G.carrier)) (e : E.carrier) :
    γT'.proj.map (whiskeredMiddle (pairBox (C := C) γQ) (pairBoxMiddle γQ) z e) ≫
        (assocIso hα).hom.app (z ⊗ rightE e) =
      (assocIso hα).hom.app (z ⊗ leftE e) ≫
        whiskeredMiddle (tripleProj γP γT) (tripleMiddleE γP γT) z e := by
  have := assocIso_isMonoidal hα
  let K := γT'.proj
  let box := pairBox (C := C) γQ
  have hw : whiskeredMiddle (box ⋙ K) (fun e => K.map (pairBoxMiddle γQ e)) z e =
      K.map (whiskeredMiddle box (pairBoxMiddle γQ) z e) := by
    simp only [whiskeredMiddle, Functor.OplaxMonoidal.comp_δ, Functor.LaxMonoidal.comp_μ,
      Functor.comp_obj, Category.assoc]
    rw [μ_natural_right_assoc, Functor.Monoidal.δ_μ_assoc, Functor.map_comp, Functor.map_comp]
  refine (congrArg (· ≫ _) hw.symm).trans ?_
  refine whiskeredMiddle_app (assocIso hα).hom (fun e => ?_) z e
  let a₁ := α (𝟙_ C.carrier) (D.rightFunctor.obj e) (𝟙_ G.carrier)
  let a₂ := α (𝟙_ C.carrier) (𝟙_ D.carrier) (G.leftFunctor.obj e)
  change K.map (pairBoxMiddle γQ e) ≫ a₂.inv = a₁.inv ≫ tripleMiddleE γP γT e
  refine (Iso.eq_inv_comp a₁).2 ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (Iso.comp_inv_eq a₂).2 ?_
  have hM : γT.proj.map (γP.rightIso.hom.app e ×ₘ 𝟙 (𝟙_ G.carrier)) ≫
      tripleMiddleE γP γT e = γT.middle.hom.app e ≫
        γT.proj.map (ε γP.proj ×ₘ 𝟙 (G.leftFunctor.obj e)) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
    exact (γT.proj.map_comp _ _).symm.trans ((congrArg γT.proj.map (Prod.ext
      (γP.rightIso.hom_inv_id_app e) (Category.id_comp _))).trans (γT.proj.map_id _))
  have : IsIso (γP.rightIso.hom.app e ×ₘ 𝟙 (𝟙_ G.carrier)) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  refine (cancel_epi (γT.proj.map (γP.rightIso.hom.app e ×ₘ 𝟙 (𝟙_ G.carrier)))).1 ?_
  refine (hα.middle_snd e).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hM.symm).trans
    (Category.assoc _ _ _))

include hα in
/-- Matched triple composites carry the balancing over `B` of the first bracketing to that of
the second. -/
theorem isAssociativity_balance_fst (c : C.carrier) (b : B.carrier) (d : D.carrier)
    (g : G.carrier) :
    γT.proj.map ((middleBalance γP.middle c b d).hom ×ₘ 𝟙 g) ≫
        (α c ((D.central.left.obj b).1 ⊗ d) g).hom =
      (α (c ⊗ (C.central.right.obj b).1) d g).hom ≫
        (middleBalance γT'.middle c b (γQ.proj.obj (d, g))).hom ≫
          γT'.proj.map (𝟙 c ×ₘ (absorbLeft γQ.proj (H := Q.leftFunctor) (F := D.leftFunctor)
            (fun b ↦ γQ.leftIso.app b) b d g).hom) := by
  have := assocIso_isMonoidal hα
  have hm : compositeMiddle γP γT γQ (assocIso hα) = γT'.middle :=
    Iso.ext (NatTrans.ext (funext fun b => compositeMiddle_assocIso_app hα b))
  have h := compositeMiddle_balance γP γT γQ (assocIso hα)
    γT'.cocontinuousBilinear.cocontinuousLinear_left c b d g
  rw [hm] at h
  exact h

include hα in
/-- Matched triple composites carry the balancing over `E` of the first bracketing to that of
the second. -/
theorem isAssociativity_balance_snd (c : C.carrier) (d : D.carrier) (e : E.carrier)
    (g : G.carrier) :
    (middleBalance γT.middle (γP.proj.obj (c, d)) e g).hom ≫
        (α c d ((G.central.left.obj e).1 ⊗ g)).hom =
      γT.proj.map ((absorbRight γP.proj (H := P.rightFunctor) (G := D.rightFunctor)
          (fun e ↦ γP.rightIso.app e) c d e).hom ×ₘ 𝟙 g) ≫
        (α c (d ⊗ (D.central.right.obj e).1) g).hom ≫
          γT'.proj.map (𝟙 c ×ₘ (middleBalance γQ.middle d e g).hom) :=
  pairExtension_balance γP γT γQ (assocIso hα) (assocIso_middleE hα) c d e g

end BraidedDualizability
