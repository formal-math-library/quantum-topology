/-
The representation of Khovanov and Lauda's 2-category on categories of graded modules.
-/
import Canon.Bicategory.Shifted
import Canon.Bridge.Proofs.KacMoody.ActionEval
import Canon.Bridge.Proofs.KacMoody.GradedAction
import Canon.KacMoody.Grading
import Canon.Lemmas.KacMoody.Brundan.Subst
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Khovanov and Lauda's 2-category on graded modules

An action of the generators of `KacMoody.A` on modules that lifts to graded modules and under
which the relations of `KacMoody.U` vanish, read in `A` through the images of the generators,
gives a pseudofunctor from the shifted 1-morphisms of `U` to categories: a weight goes to its
graded modules, a shifted word to its functor and a 2-morphism of degree `n` to maps that raise
degrees by `n`.

## Main definitions

* `KacMoody.ActionBridge.evalHom`: the map of a 2-morphism at a module.
* `KacMoody.ActionBridge.gradedFunctor`: the pseudofunctor.

## Main statements

* `KacMoody.ActionBridge.gradedMap₂_add`, `KacMoody.ActionBridge.gradedMap₂_smul`: the
  transformations depend linearly on 2-morphisms.
-/

noncomputable section

open CategoryTheory Bicategory
open scoped ModuleCat.Algebra

namespace KacMoody.ActionBridge

open PresentedBicategory RouquierBridge
open Canon.TwoKacMoody (Action)

universe u v w v'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {B : Type v'}
  [Ring B] [Algebra k B] {A : Action k (ModuleCat.{v'} B) I} {α : I → X} {h : I → X →+ ℤ}
  {D : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (S : (model A h).GradedLift (act α) (Gen.reg (invReg h)) (Gen.deg D h (invDeg D h)))

/-- The relations of `U`, read in `A`, act by zero on the graded modules. -/
def Kills (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) : Prop :=
  ∀ {x : X} (M : S.Modules x) {a b : List (Letter I)}
    {σ : PreCell k (Letter I) (Gen I X (LeftGen I X))},
    σ ∈ KacMoody.U.rel α h k Q c x a b →
      (model A h).eval M.module a b (subst (imgUA k α h c) σ) = 0

/-- The morphisms of the generators are natural on the graded modules. -/
def IsNaturalOn : Prop :=
  ∃ W : ModuleCat.{v'} B → X → Prop, (model A h).IsWeighted (act α) (Gen.reg (invReg h)) W ∧
    ∀ {x : X} (M : S.Modules x), W M.module x

variable {S} (hkill : Kills S Q c) (hnat : IsNaturalOn S) {x y z : X}

/-- The map of a 2-morphism at a graded module. -/
def evalHom (M : S.Modules x) (a b : List (Letter I)) :
    Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) x a b →ₗ[k]
      (wordObj (model A h).map a M.module ⟶ wordObj (model A h).map b M.module) :=
  Submodule.liftQ _
    (((model A h).eval M.module a b ∘ₗ (subst (imgUA k α h c)).toLinearMap) ∘ₗ
      (cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) x a b).subtype)
    fun _ hm => hkill M hm

/-- The map of a class is the value of a representative. -/
theorem evalHom_mk (M : S.Modules x) {a b : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) x a b) :
    evalHom hkill M a b (Hom₂.mk _ m hm) =
      (model A h).eval M.module a b (subst (imgUA k α h c) m) :=
  rfl

/-- A span of diagrams of `U` gives a span of diagrams of `A`. -/
theorem subst_mem {a b : List (Letter I)} {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) x a b) :
    subst (imgUA k α h c) m ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) x a b :=
  subst_mem_cells (imgUA_mem_cells k α h c) hm

/-- The map of the empty diagram is the identity. -/
theorem evalHom_one (M : S.Modules x) (a : List (Letter I)) :
    evalHom hkill M a a (Hom₂.one _ x a) = 𝟙 _ := by
  rw [Hom₂.one, evalHom_mk, map_one, FunctorModel.eval_one]

/-- Stacked 2-morphisms give composed maps. -/
theorem evalHom_comp (M : S.Modules x) {a b d : List (Letter I)}
    (η : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) x a b)
    (θ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) x b d) :
    evalHom hkill M a d (Hom₂.comp η θ) = evalHom hkill M a b η ≫ evalHom hkill M b d θ := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk θ
  rw [Hom₂.comp_mk, evalHom_mk, evalHom_mk, evalHom_mk, map_mul]
  exact FunctorModel.eval_mul _ M.module (subst_mem hm) (subst_mem hn)

/-- A 2-morphism of degree `n` raises degrees by `n`. -/
theorem isHomogeneous_evalHom (M : S.Modules x) {a b : List (Letter I)} {n : ℤ}
    {η : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) x a b}
    (hη : η ∈ Hom₂.degree (Gen.deg D h (leftDeg D h)) _ x a b n) :
    Canon.TwoKacMoody.Tower.Grading.IsHomogeneous (S.pieces a x M.grade) (S.pieces b x M.grade) n
      (evalHom hkill M a b η) := by
  obtain ⟨m, hm, hmn, rfl⟩ := Hom₂.mem_degree_iff.1 hη
  rw [evalHom_mk]
  exact S.isHomogeneous_eval M.isGraded (subst_mem hm)
    (subst_mem_homogeneousPart (fun g => imgUA_mem_homogeneousPart g) hmn)

include hnat in
/-- The maps of a 2-morphism are natural. -/
theorem evalHom_natural {M N : S.Modules x} (φ : M ⟶ N) {a b : List (Letter I)}
    (η : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) x a b) :
    (model A h).wordMap a φ.hom ≫ evalHom hkill N a b η =
      evalHom hkill M a b η ≫ (model A h).wordMap b φ.hom := by
  obtain ⟨W, hE, hW⟩ := hnat
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  rw [evalHom_mk, evalHom_mk]
  exact hE.eval_natural (hW M) (hW N) φ.hom (subst_mem hm)

/-- A word written to the right is read at the module that it reaches. -/
theorem evalHom_whisker_right (M : S.Modules x) {a b : List (Letter I)} (v : List (Letter I))
    (hv : wordAct (act α) v x = y) (t : ℤ)
    (η : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) y a b) :
    evalHom hkill M (a ++ v) (b ++ v) (Hom₂.whisker [] v hv rfl rfl η) =
      eqToHom ((model A h).wordObj_append a v M.module) ≫
        evalHom hkill ((S.wordFunctor v hv t).obj M) a b η ≫
          eqToHom ((model A h).wordObj_append b v M.module).symm := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  rw [Hom₂.whisker_mk, evalHom_mk, evalHom_mk, subst_whisk]
  subst hv
  exact FunctorModel.eval_whisk _ M.module [] v (subst_mem hm)

/-- A word written to the left is applied to the map. -/
theorem evalHom_whisker_left (M : S.Modules x) {a b : List (Letter I)} (u : List (Letter I))
    (η : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) x a b) :
    evalHom hkill M (u ++ a) (u ++ b)
        (Hom₂.whisker u [] (wordAct_nil x) (List.append_nil _) (List.append_nil _) η) =
      eqToHom ((model A h).wordObj_append u a M.module) ≫
        (model A h).wordMap u (evalHom hkill M a b η) ≫
          eqToHom ((model A h).wordObj_append u b M.module).symm := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  rw [Hom₂.whisker_mk, evalHom_mk, evalHom_mk, subst_whisk]
  have key := FunctorModel.eval_whisk (model A h) M.module u [] (subst_mem (c := c) hm)
  have cast : ∀ {p q p' q' : List (Letter I)} (hp : p' = p) (hq : q' = q)
      (e : PreCell k (Letter I) (Gen I X (InvGen h))),
      (model A h).eval M.module p q e =
        eqToHom (congrArg (wordObj (model A h).map · M.module) hp.symm) ≫
          (model A h).eval M.module p' q' e ≫
            eqToHom (congrArg (wordObj (model A h).map · M.module) hq) := by
    rintro p q p' q' rfl rfl e
    simp
  rw [cast (List.append_nil (u ++ a)) (List.append_nil (u ++ b)), key]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

variable (hα : ∀ i j, h i (α j) = D.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![D.pairing i i, D.pairing j j]
    (Q i j) (-(2 * D.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The map of an equality of 1-morphisms is the cast. -/
theorem evalHom_eqToHom {p q : U k α h Q c} {f g : p ⟶ q} (e : f = g) (M : S.Modules p.as) :
    evalHom hkill M f.1 g.1 (eqToHom e) =
      eqToHom (congrArg (fun f : p ⟶ q => wordObj (model A h).map f.1 M.module) e) := by
  subst e
  exact evalHom_one hkill M f.1

section pseudofunctor

/-- The functor of a shifted 1-morphism. -/
abbrev gradedMap {p q : U k α h Q c} (f : p ⟶ q) (t : ℤ) : S.Modules p.as ⥤ S.Modules q.as :=
  S.wordFunctor f.1 f.2 t

/-- The natural transformation of a 2-morphism. -/
def gradedMap₂ {p q : U k α h Q c} {f g : p ⟶ q} {s t : ℤ} (η : f ⟶ g)
    (hη : (show Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) p.as f.1 g.1 from η) ∈
      Hom₂.degree (Gen.deg D h (leftDeg D h)) _ p.as f.1 g.1 (s - t)) :
    gradedMap (S := S) f s ⟶ gradedMap g t where
  app M := ⟨evalHom hkill M f.1 g.1 η, fun d m hm => by
    have h := isHomogeneous_evalHom hkill M hη (d - s) m hm
    rw [sub_add_sub_cancel] at h
    show _ ∈ S.pieces g.1 p.as M.grade (d + 0 - t)
    rwa [add_zero]⟩
  naturality _ _ φ := FunctorModel.GradedLift.Modules.hom_ext (evalHom_natural hkill hnat φ η)

/-- Weights go to their graded modules, shifted words to their functors and 2-morphisms to their
maps. -/
def gradedFunctor :
    letI := U.grading k α h Q c D hα hQ₀ hQ
    Pseudofunctor (Shifted (U k α h Q c)) Cat.{v', v' + 1} :=
  letI := U.grading k α h Q c D hα hQ₀ hQ
  { obj := fun p => Cat.of (S.Modules p.as.as)
    map := fun f => (gradedMap f.1 f.2).toCatHom
    map₂ := fun η => (gradedMap₂ hkill hnat η.1 η.2).toCatHom₂
    map₂_id := fun f => Cat.Hom₂.ext (NatTrans.ext (funext fun M =>
      FunctorModel.GradedLift.Modules.hom_ext (evalHom_one hkill M _)))
    map₂_comp := fun η θ => Cat.Hom₂.ext (NatTrans.ext (funext fun M =>
      FunctorModel.GradedLift.Modules.hom_ext (evalHom_comp hkill M η.1 θ.1)))
    mapId := fun p => Cat.Hom.isoMk (S.wordFunctorNilIso (wordAct_nil _))
    mapComp := fun f g => Cat.Hom.isoMk
      (S.wordFunctorCompIso g.1.1 f.1.1 f.1.2 g.1.2 (f ≫ g).1.2 g.2 f.2)
    map₂_whisker_left := fun {_ _ _} f {_ _} η => Cat.Hom₂.ext (NatTrans.ext (funext fun M =>
      FunctorModel.GradedLift.Modules.hom_ext
        (evalHom_whisker_right hkill M f.1.1 f.1.2 f.2 η.1)))
    map₂_whisker_right := fun {_ _ _ _ _} η g => Cat.Hom₂.ext (NatTrans.ext (funext fun M =>
      FunctorModel.GradedLift.Modules.hom_ext (evalHom_whisker_left hkill M g.1.1 η.1)))
    map₂_associator := fun {_ _ _ _} f g g' => Cat.Hom₂.ext (NatTrans.ext (funext fun M =>
      FunctorModel.GradedLift.Modules.hom_ext (by
        show evalHom hkill M _ _ (eqToHom (comp_assoc' f.1 g.1 g'.1) :
          ((f.1 ≫ g.1) ≫ g'.1 : _ ⟶ _) ⟶ f.1 ≫ g.1 ≫ g'.1) =
          eqToHom ((model A h).wordObj_append g'.1.1 (g.1.1 ++ f.1.1) M.module) ≫
            (model A h).wordMap g'.1.1
              (eqToHom ((model A h).wordObj_append g.1.1 f.1.1 M.module)) ≫
              𝟙 (wordObj (model A h).map g'.1.1 (wordObj (model A h).map g.1.1
                  (wordObj (model A h).map f.1.1 M.module))) ≫
                eqToHom ((model A h).wordObj_append g'.1.1 g.1.1
                  (wordObj (model A h).map f.1.1 M.module)).symm ≫
                  eqToHom ((model A h).wordObj_append (g'.1.1 ++ g.1.1) f.1.1 M.module).symm
        refine (evalHom_eqToHom hkill (comp_assoc' f.1 g.1 g'.1) M).trans ?_
        rw [FunctorModel.wordMap_eqToHom]
        erw [Category.id_comp, eqToHom_trans, eqToHom_trans, eqToHom_trans]
        )))
    map₂_left_unitor := fun {_ _} f => Cat.Hom₂.ext (NatTrans.ext (funext fun M =>
      FunctorModel.GradedLift.Modules.hom_ext (by
        show evalHom hkill M _ _ (eqToHom (id_comp' f.1) :
          (𝟙 _ ≫ f.1 : _ ⟶ _) ⟶ f.1) =
          eqToHom ((model A h).wordObj_append f.1.1 [] M.module) ≫
            (model A h).wordMap f.1.1 (𝟙 M.module) ≫ 𝟙 (wordObj (model A h).map f.1.1 M.module)
        refine (evalHom_eqToHom hkill (id_comp' f.1) M).trans ?_
        erw [FunctorModel.wordMap_id, Category.comp_id]
        rfl)))
    map₂_right_unitor := fun {_ _} f => Cat.Hom₂.ext (NatTrans.ext (funext fun M =>
      FunctorModel.GradedLift.Modules.hom_ext (by
        show evalHom hkill M _ _ (eqToHom (comp_id' f.1) :
          (f.1 ≫ 𝟙 _ : _ ⟶ _) ⟶ f.1) =
          eqToHom ((model A h).wordObj_append [] f.1.1 M.module) ≫
            𝟙 (wordObj (model A h).map f.1.1 M.module) ≫
              𝟙 (wordObj (model A h).map f.1.1 M.module)
        refine (evalHom_eqToHom hkill (comp_id' f.1) M).trans ?_
        exact (((Category.assoc _ _ _).symm.trans (Category.comp_id _)).trans
          (Category.comp_id _)).symm))) }

/-- The transformation of a sum is the sum of the transformations. -/
theorem gradedMap₂_add {p q : U k α h Q c} {f g : p ⟶ q} {s t : ℤ} (η θ : f ⟶ g)
    (hη : (show Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) p.as f.1 g.1 from η) ∈
      Hom₂.degree (Gen.deg D h (leftDeg D h)) _ p.as f.1 g.1 (s - t))
    (hθ : (show Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) p.as f.1 g.1 from θ) ∈
      Hom₂.degree (Gen.deg D h (leftDeg D h)) _ p.as f.1 g.1 (s - t)) :
    gradedMap₂ (s := s) (t := t) hkill hnat (η + θ) (add_mem hη hθ) =
      gradedMap₂ hkill hnat η hη + gradedMap₂ hkill hnat θ hθ :=
  NatTrans.ext (funext fun M => FunctorModel.GradedLift.Modules.hom_ext
    (map_add (evalHom hkill M f.1 g.1) η θ))

/-- The transformation of a multiple is the multiple of the transformation. -/
theorem gradedMap₂_smul {p q : U k α h Q c} {f g : p ⟶ q} {s t : ℤ} (r : k) (η θ : f ⟶ g)
    (hη : (show Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) p.as f.1 g.1 from η) ∈
      Hom₂.degree (Gen.deg D h (leftDeg D h)) _ p.as f.1 g.1 (s - t))
    (hθ : (show Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) p.as f.1 g.1 from θ) ∈
      Hom₂.degree (Gen.deg D h (leftDeg D h)) _ p.as f.1 g.1 (s - t))
    (e : θ = r • η) :
    gradedMap₂ (s := s) (t := t) hkill hnat θ hθ = r • gradedMap₂ hkill hnat η hη :=
  NatTrans.ext (funext fun M => FunctorModel.GradedLift.Modules.hom_ext
    ((congrArg (evalHom hkill M f.1 g.1) e).trans (map_smul (evalHom hkill M f.1 g.1) r η)))

end pseudofunctor

end KacMoody.ActionBridge
